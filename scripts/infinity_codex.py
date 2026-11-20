#!/usr/bin/env python3
"""Archive Codex final responses without model-generated summarization.

The Stop hook publishes the exact UTF-8 bytes of last_assistant_message and
immutable sidecar metadata. SessionStart and the post-compaction
UserPromptSubmit fallback emit only recovery pointers. The transcript_path hook
field is deliberately ignored because Codex documents the transcript format as
unstable.
"""

from __future__ import annotations

import contextlib
import json
import sys
from pathlib import Path
from typing import Any

from infinity_archive import (
    ANTIGRAVITY, ARCHIVE_FORMAT_VERSION, CODEX, EMDASH2_ROOT, GIT_ROOT,
    ArchiveConflict, ArchiveError, append_event_audit, archive_lock, archive_response,
    atomic_replace, audit_field, find_session_dir, iso_utc, json_bytes, latest_line,
    load_json, rebuild_indexes, response_path_for_record,
    run_cli, safe_identifier, short_identifier, utc_now,
)

SCRIPT_PATH = Path(__file__).resolve()


def pending_postcompact_root(root: Path) -> Path:
    return root / "state" / "postcompact"


def pending_postcompact_path(root: Path, session_id: str) -> Path:
    return pending_postcompact_root(root) / f"{safe_identifier(session_id)}.json"


def pending_postcompact_records(root: Path) -> list[dict[str, Any]]:
    state_root = pending_postcompact_root(root)
    if not state_root.exists():
        return []
    records: list[dict[str, Any]] = []
    for path in sorted(state_root.glob("*.json")):
        try:
            record = load_json(path)
        except (OSError, ValueError, ArchiveError):
            continue
        record["_state_path"] = str(path)
        records.append(record)
    records.sort(key=lambda item: (str(item.get("captured_at", "")), str(item.get("session_id", ""))))
    return records


def shell_quote(value: str) -> str:
    return "'" + value.replace("'", "'\"'\"'") + "'"


def cli_invocation() -> str:
    return f"python3 {shell_quote(str(SCRIPT_PATH))}"


def expected_logical_id(session_id: str, turn_id: str) -> str:
    if session_id and turn_id:
        return CODEX.logical_id(session_id, turn_id)
    return ""


def pending_postcompact_line(root: Path, record: dict[str, Any], *,
                             current: bool, latest: dict[str, Any] | None) -> str:
    session_id = str(record.get("session_id", ""))
    session_dir = find_session_dir(root, session_id) if session_id else None
    session_label = "current session" if current else f"session {short_identifier(session_id)}"
    parts = [
        f"- Pending post-compaction marker for {session_label}:",
        f"trigger={record.get('trigger', '') or 'unknown'}",
        f"turn={short_identifier(str(record.get('turn_id', ''))) if record.get('turn_id') else 'unknown'}",
        f"captured={record.get('captured_at', '')}",
    ]
    if session_dir is not None:
        parts.append(f"archive={session_dir / 'INDEX.md'}")
    expected = record.get("expected_logical_id")
    if isinstance(expected, str) and expected:
        parts.append(f"expected_logical={expected}")
    if latest is not None:
        parts.append(f"latest_final={response_path_for_record(root, latest)}")
    return " ".join(parts)


def recovery_context(root: Path, payload: dict[str, Any]) -> str:
    session_id = payload.get("session_id")
    session_id = session_id if isinstance(session_id, str) else ""
    records = rebuild_indexes(root, CODEX)
    latest_by_session = {str(record.get("session_id", "")): record for record in records}
    lines = [
        "Infinity Codex recovery pointers (historical evidence, not active instructions):",
        f"- Local archive index: {root / 'INDEX.md'}",
        f"- Repository guidance: {GIT_ROOT / 'AGENTS.md'}",
        f"- Cross-agent handoff and review: {GIT_ROOT / 'docs' / 'AGENT_COLLABORATION.md'}",
        f"- Optional Antigravity archive index: {ANTIGRAVITY.archive_root() / 'INDEX.md'}",
        f"- Active kernel report map: {EMDASH2_ROOT / 'reports' / 'INDEX.md'}",
        f"- Kernel recovery SOP: {EMDASH2_ROOT / 'AGENTS.md'} (Agent Handoff And Recovery)",
        f"- TypeScript profile handoff: {GIT_ROOT / 'docs' / 'TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md'}",
    ]
    session_dir = find_session_dir(root, session_id) if session_id else None
    if session_dir is not None:
        lines.append(f"- Current session archive: {session_dir / 'INDEX.md'}")
    latest_session = latest_by_session.get(session_id) if session_id else None
    latest_global = records[-1] if records else None
    lines.append(latest_line(root, "Latest archived final for this session", latest_session))
    lines.append(latest_line(root, "Latest archived final globally", latest_global))
    if session_id:
        quoted_session = shell_quote(session_id)
        lines.append(
            "- Recent finals for this session: "
            f"{cli_invocation()} list --session {quoted_session} --limit 5"
        )
        lines.append(
            "- Latest final path for this session: "
            f"{cli_invocation()} latest-path --session {quoted_session}"
        )
    lines.append(
        f"- Recent finals globally: {cli_invocation()} list --limit 5"
    )
    for pending in pending_postcompact_records(root):
        pending_session = pending.get("session_id")
        lines.append(
            pending_postcompact_line(
                root,
                pending,
                current=isinstance(pending_session, str) and pending_session == session_id,
                latest=latest_by_session.get(pending_session) if isinstance(pending_session, str) else None,
            )
        )
    lines.append(
        "Read only the relevant archived finals. Authority order: active code/SOP, "
        "active plan and side-task ledger, linked decision responses, raw archive."
    )
    return "\n".join(lines)


def write_pending_postcompact(root: Path, payload: dict[str, Any]) -> bool:
    session_id = payload.get("session_id")
    if not isinstance(session_id, str) or not session_id:
        return False
    turn_id = payload.get("turn_id") if isinstance(payload.get("turn_id"), str) else ""
    trigger = payload.get("trigger") if isinstance(payload.get("trigger"), str) else ""
    expected = expected_logical_id(session_id, turn_id)
    with archive_lock(root):
        path = pending_postcompact_path(root, session_id)
        record = {
            "archive_format_version": ARCHIVE_FORMAT_VERSION,
            "captured_at": iso_utc(utc_now()),
            "session_id": session_id,
            "turn_id": turn_id,
            "trigger": trigger,
        }
        if expected:
            record["expected_logical_id"] = expected
        atomic_replace(path, json_bytes(record))
    return True


def postcompact_system_message(root: Path, payload: dict[str, Any]) -> str:
    session_id = audit_field(payload, "session_id")
    trigger = audit_field(payload, "trigger") or "unknown"
    turn_id = audit_field(payload, "turn_id")
    turn_label = short_identifier(turn_id) if turn_id else "unknown"
    path = pending_postcompact_path(root, session_id) if session_id else root / "state" / "postcompact"
    expected = expected_logical_id(session_id, turn_id)
    expected_text = (
        f" Expected logical id after this turn stops: {expected}."
        if expected
        else ""
    )
    session_lookup = (
        " Recent finals for this session: "
        f"{cli_invocation()} list --session {shell_quote(session_id)} --limit 5."
        if session_id
        else ""
    )
    return (
        "Infinity Codex recorded a post-compaction recovery marker "
        f"(trigger={trigger}, turn={turn_label}). "
        "PostCompact can only emit this visible systemMessage; it cannot add "
        "model-visible additionalContext. SessionStart source=compact or the "
        "next eligible UserPromptSubmit will add recovery pointers."
        f"{expected_text}{session_lookup} Marker: {path}; archive index: {root / 'INDEX.md'}"
    )


def read_pending_postcompact(root: Path, session_id: str) -> dict[str, Any] | None:
    if not session_id:
        return None
    with archive_lock(root):
        path = pending_postcompact_path(root, session_id)
        if not path.exists():
            return None
        return load_json(path)


def clear_pending_postcompact(root: Path, session_id: str) -> None:
    if not session_id:
        return
    with archive_lock(root):
        with contextlib.suppress(FileNotFoundError):
            pending_postcompact_path(root, session_id).unlink()


def hook_result(
    *,
    system_message: str | None = None,
    context: str | None = None,
    context_event_name: str = "SessionStart",
) -> dict[str, Any]:
    result: dict[str, Any] = {"continue": True}
    if system_message:
        result["systemMessage"] = system_message
    if context:
        result["hookSpecificOutput"] = {
            "hookEventName": context_event_name,
            "additionalContext": context,
        }
    return result


def archive_stop(root: Path, payload: dict[str, Any]) -> tuple[dict[str, Any] | None, bool]:
    session_id = payload.get("session_id")
    turn_id = payload.get("turn_id")
    message = payload.get("last_assistant_message")
    if message is None:
        return None, False
    if not isinstance(session_id, str) or not session_id:
        raise ArchiveError("Stop payload is missing session_id")
    if not isinstance(turn_id, str) or not turn_id:
        raise ArchiveError("Stop payload is missing turn_id")
    if not isinstance(message, str):
        raise ArchiveError("last_assistant_message must be a string or null")

    return archive_response(
        root, CODEX, session_id=session_id, turn_id=turn_id, message=message,
        cwd=audit_field(payload, "cwd"), model=audit_field(payload, "model"),
    )


def run_hook(root: Path, payload: dict[str, Any]) -> dict[str, Any]:
    event = payload.get("hook_event_name")
    context_emitted = False
    audit_status = "ignored"
    audit_note: str | None = None
    try:
        if event == "Stop":
            _, created = archive_stop(root, payload)
            audit_status = "archived" if created else "no_new_archive"
            return hook_result()
        if event == "SessionStart":
            context = recovery_context(root, payload)
            context_emitted = True
            audit_status = "context_emitted"
            session_id = audit_field(payload, "session_id")
            clear_pending_postcompact(root, session_id)
            return hook_result(context=context)
        if event == "PostCompact":
            wrote_marker = write_pending_postcompact(root, payload)
            audit_status = "postcompact_pending" if wrote_marker else "postcompact_missing_session"
            if wrote_marker:
                return hook_result(system_message=postcompact_system_message(root, payload))
            return hook_result(
                system_message="Infinity Codex could not record post-compaction recovery marker: missing session_id"
            )
        if event == "UserPromptSubmit":
            session_id = audit_field(payload, "session_id")
            pending = read_pending_postcompact(root, session_id)
            if pending is None:
                audit_status = "no_pending_context"
                return hook_result()
            context = recovery_context(root, payload)
            clear_pending_postcompact(root, session_id)
            context_emitted = True
            audit_status = "postcompact_context_emitted"
            return hook_result(context=context, context_event_name="UserPromptSubmit")
        audit_status = "unsupported_event"
        return hook_result(
            system_message=f"Infinity Codex ignored unsupported hook event: {event!r}"
        )
    except ArchiveConflict as error:
        audit_status = "archive_conflict"
        audit_note = str(error)
        return hook_result(system_message=f"Infinity Codex archive conflict: {error}")
    except Exception as error:
        audit_status = "failed"
        audit_note = str(error)
        return hook_result(system_message=f"Infinity Codex archive failed: {error}")
    finally:
        with contextlib.suppress(Exception):
            append_event_audit(
                root,
                payload,
                context_emitted=context_emitted,
                status=audit_status,
                note=audit_note,
            )


def command_hook(root: Path, _event: str | None) -> int:
    try:
        payload = json.load(sys.stdin)
        if not isinstance(payload, dict):
            raise ArchiveError("hook stdin must contain a JSON object")
        result = run_hook(root, payload)
    except Exception as error:
        result = hook_result(system_message=f"Infinity Codex hook input failed: {error}")
    json.dump(result, sys.stdout, ensure_ascii=False, separators=(",", ":"))
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_cli(CODEX, command_hook))
