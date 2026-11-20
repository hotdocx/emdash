#!/usr/bin/env python3
"""Adapt Antigravity CLI workspace hooks to the private Infinity response archive."""

from __future__ import annotations

import json
import os
import sys
import uuid
from pathlib import Path
from typing import Any, BinaryIO, Iterator

from infinity_archive import (
    ANTIGRAVITY, CODEX, GIT_ROOT, ArchiveError, append_event_audit, archive_lock,
    archive_response, atomic_replace, json_bytes, load_json, run_cli,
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


def user_turn_start(path: Path, minimum_step: int) -> bool:
    # A SessionStart hook or the CLI can append system context around the user step.
    with path.open("rb") as handle:
        for offset, row in enumerate(recent_steps(handle), start=1):
            if row["step_index"] != minimum_step - offset:
                return False
            if row.get("source") == "SYSTEM" and row.get("type") in ("SYSTEM_MESSAGE", "EPHEMERAL_MESSAGE"):
                continue
            return (row.get("source"), row.get("type"), row.get("status")) == (
                "USER_EXPLICIT", "USER_INPUT", "DONE",
            )
    return False


def final_step(path: Path, minimum_step: int) -> tuple[str, str]:
    with path.open("rb") as handle:
        row = next(recent_steps(handle), None)
    if row is None or row["step_index"] < minimum_step:
        raise ArchiveError("transcript has not published a response for this turn")
    if (row.get("source"), row.get("type"), row.get("status")) != ("MODEL", "PLANNER_RESPONSE", "DONE"):
        raise ArchiveError("terminal transcript step is not a completed model response")
    truncated = row.get("truncated_fields", [])
    if (not isinstance(truncated, list) or "content" in truncated
            or row.get("tool_calls") or row.get("tool_call")):
        raise ArchiveError("terminal response is truncated or includes a tool call")
    message = row.get("content")
    if not isinstance(message, str) or not message:
        raise ArchiveError("terminal response has no text")
    return f"step-{row['step_index']}", message


def recovery_pointers(root: Path, session: str) -> str:
    return (
        f"Read {GIT_ROOT / 'AGENTS.md'} and the active plan when resuming. "
        f"Peer review and handoff: {GIT_ROOT / 'docs/AGENT_COLLABORATION.md'}. "
        f"Local Antigravity archive: {root}. Current conversation: {session}. "
        f"Optional Codex archive: {CODEX.archive_root()}. "
        "Consult linked decision IDs as historical evidence."
    )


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
    try:
        if event == "PreInvocation":
            with archive_lock(root, ANTIGRAVITY):
                # Invalidate the old turn first. A failed or implicit new turn must
                # never reuse the previous turn's lower bound.
                state_path.unlink(missing_ok=True)
                floor = payload.get("initialNumSteps")
                if type(floor) is not int or floor < 1:
                    raise ArchiveError("missing initial transcript step count")
                explicit = user_turn_start(transcript_for(payload, session, brain), floor)
                if explicit:
                    atomic_replace(state_path, json_bytes({"minimum_step": floor}))
            status = "no_explicit_turn"
            if explicit:
                reply["injectSteps"] = [{"ephemeralMessage": recovery_pointers(root, session)}]
                status = "context_emitted"
        elif (payload.get("fullyIdle") is not True or payload.get("error")
              or payload.get("terminationReason") not in ("NO_TOOL_CALL", "model_stop")):
            status = "incomplete_stop"
        else:
            with archive_lock(root, ANTIGRAVITY):
                candidate = None
                if state_path.is_file():
                    floor = load_json(state_path)["minimum_step"]
                    candidate = final_step(transcript_for(payload, session, brain), floor)
            status = "no_explicit_turn"
            if candidate:
                turn, message = candidate
                audit["turn_id"] = turn
                _, created = archive_response(
                    root, ANTIGRAVITY, session_id=session, turn_id=turn, message=message,
                    cwd=workspaces[0], model=payload.get("modelName", ""),
                )
                status = "archived" if created else "already_archived"
    except (OSError, KeyError, ValueError, ArchiveError) as error:
        # Keep raw payloads, prompts, reasoning and tool results out of diagnostics.
        append_event_audit(root, audit, provider=ANTIGRAVITY, context_emitted=False,
                           status="failed", note=str(error))
        raise
    append_event_audit(root, audit, provider=ANTIGRAVITY,
                       context_emitted="injectSteps" in reply, status=status)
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
