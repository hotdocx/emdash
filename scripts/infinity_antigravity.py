#!/usr/bin/env python3
"""Adapt Antigravity CLI workspace hooks to the private Infinity response archive."""

from __future__ import annotations

import hashlib
import json
import os
import sys
import uuid
from pathlib import Path
from typing import Any, BinaryIO, Iterator

from infinity_archive import (
    ANTIGRAVITY, CODEX, GIT_ROOT, ArchiveError, append_event_audit, archive_lock,
    archive_response_unlocked, atomic_replace, json_bytes, load_json, run_cli,
)

CLI_BRAIN = Path.home() / ".gemini/antigravity-cli/brain"
EVENTS = ("PreInvocation", "Stop")
# Bound work inside the synchronous hook, including on unusually large tool records.
TAIL_LIMIT = 16 * 1024 * 1024


def recent_steps(handle: BinaryIO) -> Iterator[dict[str, Any]]:
    """Read complete JSONL records backwards, stopping as soon as the caller is done."""
    end = handle.seek(0, os.SEEK_END)
    start = max(0, end - TAIL_LIMIT)
    fragments: list[bytes] = []
    while end > start:
        size = min(end - start, 64 * 1024)
        end -= size
        handle.seek(end)
        rows = handle.read(size).split(b"\n")
        if len(rows) > 1:
            fragments.append(rows[-1])
            line = b"".join(reversed(fragments))
            fragments.clear()
            if line:
                yield decode_step(line)
            for line in reversed(rows[1:-1]):
                if line:
                    yield decode_step(line)
        fragments.append(rows[0])
    if start:
        raise ArchiveError("transcript tail exceeds the capture limit")
    first = b"".join(reversed(fragments))
    if first:
        yield decode_step(first)


def decode_step(line: bytes) -> dict[str, Any]:
    row = json.loads(line)
    if not isinstance(row, dict) or type(row.get("step_index")) is not int or row["step_index"] < 0:
        raise ArchiveError("unrecognized transcript step")
    return row


def transcript_for(payload: dict[str, Any], session: str, brain: Path) -> Path:
    directory = brain.resolve() / session / ".system_generated/logs"
    value = payload.get("transcriptPath")
    if not isinstance(value, str):
        raise ArchiveError("missing CLI transcript path")
    path = Path(value).expanduser()
    if not path.is_absolute() or path.resolve() not in (
        directory / "transcript_full.jsonl", directory / "transcript.jsonl",
    ):
        raise ArchiveError("transcript path does not belong to this CLI conversation")
    if not path.is_file():
        raise ArchiveError("CLI transcript is unavailable")
    return path


def response_text(row: dict[str, Any]) -> str:
    if (row.get("source"), row.get("type"), row.get("status")) != ("MODEL", "PLANNER_RESPONSE", "DONE"):
        raise ArchiveError("terminal transcript step is not a completed model response")
    truncated = row.get("truncated_fields", [])
    if (not isinstance(truncated, list) or "content" in truncated
            or row.get("tool_calls") or row.get("tool_call")):
        raise ArchiveError("terminal response is truncated or includes a tool call")
    message = row.get("content")
    if not isinstance(message, str) or not message:
        raise ArchiveError("terminal response has no text")
    return message


def final_step(path: Path, minimum_step: int) -> tuple[int, str]:
    with path.open("rb") as handle:
        row = next(recent_steps(handle), None)
    if row is None or row["step_index"] < minimum_step:
        raise ArchiveError("transcript has not published a response for this turn")
    return row["step_index"], response_text(row)


def continuation_anchor(index: int, text: str) -> dict[str, Any]:
    return {"step_index": index, "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()}


def start_boundary(path: Path, floor: int, waiting: dict[str, Any] | None) -> tuple[str, int] | None:
    """Match an explicit input or the exact checkpoint from a non-idle Stop."""
    with path.open("rb") as handle:
        for offset, row in enumerate(recent_steps(handle)):
            index = row["step_index"]
            if offset == 0:
                head = index
                if head < floor - 1:
                    return None
            if index != head - offset:
                return None
            # A callback may be delivered before or after PreInvocation samples
            # initialNumSteps. Only native context may intervene at this boundary.
            if (row.get("source") in ("SYSTEM", "SYSTEM_SDK")
                    and row.get("type") in ("SYSTEM_MESSAGE", "EPHEMERAL_MESSAGE")
                    and row.get("status", "DONE") == "DONE"):
                continue
            if index >= floor:
                return None
            if (row.get("source"), row.get("type"), row.get("status")) == ("USER_EXPLICIT", "USER_INPUT", "DONE"):
                return "context_emitted", head + 1
            if waiting and index == waiting.get("step_index") and waiting == continuation_anchor(index, response_text(row)):
                return "continuation_armed", head + 1
            return None
    return None


def recovery_pointers(root: Path, session: str) -> str:
    return (
        f"Read {GIT_ROOT / 'AGENTS.md'} and the active plan when resuming. "
        f"Peer review and handoff: {GIT_ROOT / 'docs/AGENT_COLLABORATION.md'}. "
        f"Local Antigravity archive: {root}. Current conversation: {session}. "
        f"Optional Codex archive: {CODEX.archive_root()}. "
        "Consult linked decision IDs as historical evidence."
    )


def pre_invocation(state_path: Path, payload: dict[str, Any], session: str, brain: Path) -> str:
    # Keep the previous checkpoint until a valid replacement is ready. On any
    # rejected start, disarm it before a later Stop can reuse it.
    admitted = False
    try:
        try:
            previous = load_json(state_path) if state_path.is_file() else {}
        except (ValueError, ArchiveError):
            previous = {}
        floor = payload.get("initialNumSteps")
        if type(floor) is not int or floor < 1:
            raise ArchiveError("missing initial transcript step count")
        waiting = previous.get("waiting")
        if not isinstance(waiting, dict):
            waiting = None
        start = start_boundary(transcript_for(payload, session, brain), floor, waiting)
        if start is None:
            return "no_explicit_turn"
        status, minimum = start
        state: dict[str, Any] = {"minimum_step": minimum}
        if status == "continuation_armed":
            # Retain the anchor for a duplicate PreInvocation at the same boundary.
            state["waiting"] = waiting
        atomic_replace(state_path, json_bytes(state))
        admitted = True
        return status
    finally:
        if not admitted:
            state_path.unlink(missing_ok=True)


def stop_candidate(
    state_path: Path, payload: dict[str, Any], session: str, brain: Path,
) -> tuple[str, tuple[int, str] | None]:
    idle = payload.get("fullyIdle")
    if (type(idle) is not bool or payload.get("error")
            or payload.get("terminationReason") not in ("NO_TOOL_CALL", "model_stop")):
        state_path.unlink(missing_ok=True)
        return "incomplete_stop", None
    if not state_path.is_file():
        return ("no_explicit_turn" if idle else "incomplete_stop"), None

    state = load_json(state_path)
    minimum = state["minimum_step"]
    selected = state.get("selected_step")
    if not idle and selected is not None:
        return "incomplete_stop", None
    waiting = state.get("waiting")
    if idle and waiting and minimum <= waiting["step_index"]:
        # A non-idle Stop recorded progress. Only a validated new invocation
        # can move the floor past that progress and select a terminal answer.
        return "waiting_for_completion", None
    if not idle:
        try:
            path = transcript_for(payload, session, brain)
            if waiting and minimum > waiting["step_index"]:
                boundary = start_boundary(path, minimum, waiting)
                if boundary and boundary[0] == "continuation_armed":
                    # A duplicate of the old Stop arrived after the wake-up.
                    return "waiting_for_completion", None
            index, text = final_step(path, minimum)
            state = {"minimum_step": minimum, "waiting": continuation_anchor(index, text)}
            atomic_replace(state_path, json_bytes(state))
        except (ArchiveError, OSError, ValueError):
            state_path.unlink(missing_ok=True)
            raise
        return "waiting_for_completion", None

    index, text = final_step(transcript_for(payload, session, brain), minimum)
    if selected is not None and index != selected:
        return "no_explicit_turn", None
    return "selected", (index, text)


def event_details(payload: dict[str, Any]) -> dict[str, Any]:
    details: dict[str, Any] = {"hasError": bool(payload.get("error"))}
    for name in ("fullyIdle", "continuationActive"):
        if type(payload.get(name)) is bool:
            details[name] = payload[name]
    for name in ("executionNum", "invocationNum", "initialNumSteps"):
        if type(payload.get(name)) is int:
            details[name] = payload[name]
    reason = payload.get("terminationReason")
    if isinstance(reason, str) and reason.isascii() and len(reason) <= 64 and reason.replace("_", "").isalpha():
        details["terminationReason"] = reason
    return details


def handle_event(
    root: Path, event: str, payload: dict[str, Any], *, brain: Path = CLI_BRAIN,
) -> dict[str, Any]:
    reply: dict[str, Any] = {"decision": "allow"} if event == "Stop" else {}
    workspaces = payload.get("workspacePaths")
    if not isinstance(workspaces, list) or not workspaces or not all(
        isinstance(p, str) and Path(p).is_absolute() and Path(p).resolve().is_relative_to(GIT_ROOT)
        for p in workspaces
    ):
        return reply
    # The App and IDE also discover .agents/hooks.json. Their native histories
    # belong to different products, even when they open the same worktree.
    supplied = payload.get("transcriptPath")
    if isinstance(supplied, str) and not Path(supplied).expanduser().is_relative_to(brain):
        return reply
    if event == "PreInvocation" and payload.get("invocationNum") != 0:
        return reply

    session = payload.get("conversationId")
    if not isinstance(session, str) or str(uuid.UUID(session)) != session:
        raise ArchiveError("expected a canonical CLI conversation UUID")
    if payload.get("hookEventName", event) != event:
        raise ArchiveError("hook event name does not match its handler")
    state_path = root / "state" / f"{session}.json"
    audit = {"hook_event_name": event, "session_id": session}
    details = event_details(payload)
    try:
        if event == "PreInvocation":
            with archive_lock(root, ANTIGRAVITY):
                status = pre_invocation(state_path, payload, session, brain)
            if status == "context_emitted":
                reply["injectSteps"] = [{"ephemeralMessage": recovery_pointers(root, session)}]
        else:
            with archive_lock(root, ANTIGRAVITY):
                status, candidate = stop_candidate(state_path, payload, session, brain)
                if candidate is not None:
                    index, message = candidate
                    turn = f"step-{index}"
                    audit["turn_id"] = turn
                    _, created = archive_response_unlocked(
                        root, ANTIGRAVITY, session_id=session, turn_id=turn, message=message,
                        cwd=workspaces[0], model=payload.get("modelName", ""),
                    )
                    # Seal only after publication. A repeat of this exact Stop remains
                    # eligible for idempotence and immutable-content conflict checks.
                    atomic_replace(state_path, json_bytes({"minimum_step": index, "selected_step": index}))
                    status = "archived" if created else "already_archived"
    except (OSError, KeyError, ValueError, ArchiveError) as error:
        append_event_audit(root, audit, provider=ANTIGRAVITY, context_emitted=False,
                           status="failed", note=str(error), details=details)
        raise
    append_event_audit(root, audit, provider=ANTIGRAVITY,
                       context_emitted="injectSteps" in reply, status=status, details=details)
    return reply


def command_hook(root: Path, event: str | None) -> int:
    assert event in EVENTS
    try:
        payload = json.load(sys.stdin)
        if not isinstance(payload, dict):
            raise ArchiveError("expected a JSON object on stdin")
        reply = handle_event(root, event, payload)
    except (ArchiveError, OSError, KeyError, TypeError, ValueError) as error:
        print(f"Infinity Antigravity: {error}", file=sys.stderr)
        reply = {"decision": "allow"} if event == "Stop" else {}
    print(json.dumps(reply))
    return 0


if __name__ == "__main__":
    raise SystemExit(run_cli(ANTIGRAVITY, command_hook, EVENTS))
