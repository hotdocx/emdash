"""Local final-response storage and recovery commands shared by the two CLI adapters."""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import fcntl
import hashlib
import json
import os
import re
import stat
import sys
import tempfile
import uuid
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterator


ARCHIVE_FORMAT_VERSION = 1
GIT_ROOT = Path(__file__).resolve().parent.parent
EMDASH2_ROOT = GIT_ROOT / "emdash2"


@dataclass(frozen=True)
class Provider:
    name: str
    directory: str

    @property
    def prefix(self) -> str:
        return f"infinity-{self.name.lower()}"

    def archive_root(self, override: str | None = None) -> Path:
        value = override or os.environ.get(f"INFINITY_{self.name.upper()}_ARCHIVE_ROOT")
        return Path(value).expanduser().resolve() if value else EMDASH2_ROOT / "tmp" / self.directory

    def logical_id(self, session_id: str, turn_id: str) -> str:
        return f"{self.prefix}:{session_id}:{turn_id}"


CODEX = Provider("Codex", "ai-responses")
ANTIGRAVITY = Provider("Antigravity", "ai-responses-antigravity")
PRIVATE_DIR_MODE = 0o700
PRIVATE_FILE_MODE = 0o600
EVENT_AUDIT_FILE = "events.jsonl"


class ArchiveError(RuntimeError):
    """Base error for controlled CLI failures."""


class ArchiveConflict(ArchiveError):
    """An immutable turn id was observed with different response content."""


def utc_now(provider: Provider = CODEX) -> dt.datetime:
    override = os.environ.get(f"INFINITY_{provider.name.upper()}_NOW")
    if override:
        parsed = dt.datetime.fromisoformat(override.replace("Z", "+00:00"))
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=dt.timezone.utc)
        return parsed.astimezone(dt.timezone.utc)
    return dt.datetime.now(dt.timezone.utc)


def iso_utc(value: dt.datetime) -> str:
    return value.astimezone(dt.timezone.utc).isoformat().replace("+00:00", "Z")


def filename_timestamp(value: dt.datetime) -> str:
    return value.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H-%M-%SZ")


def safe_identifier(value: str) -> str:
    safe = re.sub(r"[^A-Za-z0-9._-]+", "_", value).strip("._")
    if not safe:
        raise ArchiveError("identifier contains no filename-safe characters")
    return safe


def short_identifier(value: str, length: int = 12) -> str:
    compact = re.sub(r"[^A-Za-z0-9]+", "", value)
    return (compact or hashlib.sha256(value.encode("utf-8")).hexdigest())[:length]


def parse_logical_id(value: str, provider: Provider) -> tuple[str, str]:
    parts = value.split(":", 2)
    if len(parts) != 3 or parts[0] != provider.prefix:
        raise ArchiveError(
            f"expected logical id {provider.prefix}:<session-id>:<turn-id>"
        )
    if not parts[1] or not parts[2]:
        raise ArchiveError("logical id contains an empty session or turn id")
    return parts[1], parts[2]


def ensure_private_dir(path: Path) -> None:
    path.mkdir(mode=PRIVATE_DIR_MODE, parents=True, exist_ok=True)
    os.chmod(path, PRIVATE_DIR_MODE)


def _write_temp(path: Path, data: bytes) -> Path:
    fd, temporary = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    temp_path = Path(temporary)
    try:
        os.fchmod(fd, PRIVATE_FILE_MODE)
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
    except Exception:
        with contextlib.suppress(FileNotFoundError):
            temp_path.unlink()
        raise
    return temp_path


def atomic_publish(path: Path, data: bytes) -> None:
    """Atomically publish a new immutable file without replacing an existing one."""

    ensure_private_dir(path.parent)
    temp_path = _write_temp(path, data)
    try:
        os.link(temp_path, path)
    finally:
        with contextlib.suppress(FileNotFoundError):
            temp_path.unlink()
    os.chmod(path, PRIVATE_FILE_MODE)


def replace_in_place(path: Path, data: bytes, mode: int) -> None:
    """Publish in an existing directory, preserving its access mode."""
    temp_path = _write_temp(path, data)
    try:
        os.chmod(temp_path, mode)
        os.replace(temp_path, path)
    finally:
        with contextlib.suppress(FileNotFoundError):
            temp_path.unlink()


def atomic_replace(path: Path, data: bytes) -> None:
    ensure_private_dir(path.parent)
    replace_in_place(path, data, PRIVATE_FILE_MODE)


def json_bytes(value: Any) -> bytes:
    return (
        json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")


def check_archive_provider(root: Path, provider: Provider) -> None:
    marker = root / ".provider"
    if marker.is_file():
        owner = marker.read_text(encoding="ascii").strip()
    else:
        # Archives created before provider markers already identify their writer
        # in every immutable response. Reading them requires no migration.
        existing = next((root / "sessions").glob("*/metadata/*.json"), None)
        if existing is None:
            return
        owner = str(load_json(existing).get("logical_id", "")).partition(":")[0]
    if owner != provider.prefix:
        raise ArchiveError(f"archive at {root} belongs to {owner}, expected {provider.prefix}")


@contextlib.contextmanager
def archive_lock(root: Path, provider: Provider = CODEX) -> Iterator[None]:
    ensure_private_dir(root)
    lock_path = root / ".lock"
    with lock_path.open("a+b") as handle:
        os.chmod(lock_path, PRIVATE_FILE_MODE)
        fcntl.flock(handle.fileno(), fcntl.LOCK_EX)
        try:
            check_archive_provider(root, provider)
            marker = root / ".provider"
            if not marker.exists():
                atomic_publish(marker, (provider.prefix + "\n").encode("ascii"))
            yield
        finally:
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


def session_directories(root: Path) -> list[Path]:
    sessions_root = root / "sessions"
    if not sessions_root.exists():
        return []
    return sorted(path for path in sessions_root.iterdir() if path.is_dir())


def load_json(path: Path) -> dict[str, Any]:
    value = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(value, dict):
        raise ArchiveError(f"expected a JSON object in {path}")
    return value


def find_session_dir(root: Path, session_id: str) -> Path | None:
    registry_path = root / "registry.json"
    if registry_path.exists():
        try:
            registry = load_json(registry_path)
            relative = registry.get("sessions", {}).get(session_id)
            if isinstance(relative, str):
                candidate = root / relative
                if candidate.is_dir():
                    return candidate
        except (OSError, ValueError, ArchiveError):
            pass

    for directory in session_directories(root):
        session_path = directory / "session.json"
        try:
            if load_json(session_path).get("session_id") == session_id:
                return directory
        except (OSError, ValueError, ArchiveError):
            continue
    return None


def allocate_session_dir(root: Path, session_id: str, captured_at: dt.datetime) -> Path:
    existing = find_session_dir(root, session_id)
    if existing is not None:
        return existing

    sessions_root = root / "sessions"
    ensure_private_dir(sessions_root)
    date_prefix = captured_at.strftime("%Y-%m-%d")
    compact = re.sub(r"[^A-Za-z0-9]+", "", session_id)
    compact = compact or hashlib.sha256(session_id.encode("utf-8")).hexdigest()
    for length in (12, 16, 24, len(compact)):
        candidate = sessions_root / f"{date_prefix}_{compact[:length]}"
        if not candidate.exists():
            ensure_private_dir(candidate)
            return candidate
        try:
            if load_json(candidate / "session.json").get("session_id") == session_id:
                return candidate
        except (OSError, ValueError, ArchiveError):
            continue
    candidate = sessions_root / f"{date_prefix}_{compact}_{uuid.uuid4().hex[:8]}"
    ensure_private_dir(candidate)
    return candidate


def metadata_paths(root: Path) -> list[Path]:
    return sorted((root / "sessions").glob("*/metadata/*.json"))


def load_records(root: Path, *, strict: bool = False) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    for path in metadata_paths(root):
        try:
            record = load_json(path)
            record["_metadata_path"] = str(path)
            records.append(record)
        except (OSError, ValueError, ArchiveError):
            if strict:
                raise
    records.sort(key=lambda item: (str(item.get("captured_at", "")), str(item.get("turn_id", ""))))
    return records


def next_sequence(session_dir: Path) -> int:
    highest = 0
    # A body can survive without its sidecar. Its printed number is still in use.
    for path in (session_dir / "responses").glob("*.md"):
        sequence, separator, _ = path.name.partition("_")
        if separator and sequence.isascii() and sequence.isdecimal():
            highest = max(highest, int(sequence))
    metadata_dir = session_dir / "metadata"
    if metadata_dir.exists():
        for path in metadata_dir.glob("*.json"):
            try:
                highest = max(highest, int(load_json(path).get("sequence", 0)))
            except (OSError, ValueError, TypeError, ArchiveError):
                continue
    return highest + 1


def write_session_metadata(
    session_dir: Path,
    *,
    session_id: str,
    cwd: str,
    model: str,
    captured_at: dt.datetime,
) -> None:
    path = session_dir / "session.json"
    if path.exists():
        try:
            value = load_json(path)
        except (OSError, ValueError, ArchiveError):
            value = {}
    else:
        value = {}
    value.update(
        {
            "archive_format_version": ARCHIVE_FORMAT_VERSION,
            "session_id": session_id,
            "first_captured_at": value.get("first_captured_at", iso_utc(captured_at)),
            "last_captured_at": iso_utc(captured_at),
            "cwd": value.get("cwd") or cwd,
            "first_model": value.get("first_model") or model,
            "last_model": model,
        }
    )
    atomic_replace(path, json_bytes(value))


def response_path_for_record(root: Path, record: dict[str, Any]) -> Path:
    relative = record.get("response_path")
    if not isinstance(relative, str):
        raise ArchiveError("metadata is missing response_path")
    path = (root / relative).resolve()
    root_resolved = root.resolve()
    if path != root_resolved and root_resolved not in path.parents:
        raise ArchiveError("metadata response_path escapes the archive root")
    return path


def write_conflict_diagnostic(
    root: Path, provider: Provider,
    *,
    session_id: str,
    turn_id: str,
    existing_hash: str | None,
    incoming_hash: str,
    reason: str,
) -> Path:
    diagnostics = root / "diagnostics"
    ensure_private_dir(diagnostics)
    now = utc_now(provider)
    name = (
        f"{filename_timestamp(now)}_{short_identifier(session_id)}_"
        f"{short_identifier(turn_id)}_{uuid.uuid4().hex[:8]}.json"
    )
    path = diagnostics / name
    atomic_publish(
        path,
        json_bytes(
            {
                "archive_format_version": ARCHIVE_FORMAT_VERSION,
                "captured_at": iso_utc(now),
                "session_id": session_id,
                "turn_id": turn_id,
                "existing_sha256": existing_hash,
                "incoming_sha256": incoming_hash,
                "reason": reason,
            }
        ),
    )
    return path


def archive_response(
    root: Path, provider: Provider, *, session_id: str, turn_id: str,
    message: str, cwd: str, model: str,
) -> tuple[dict[str, Any], bool]:
    with archive_lock(root, provider):
        return archive_response_unlocked(
            root, provider, session_id=session_id, turn_id=turn_id, message=message, cwd=cwd, model=model,
        )


def archive_response_unlocked(
    root: Path, provider: Provider, *, session_id: str, turn_id: str,
    message: str, cwd: str, model: str,
) -> tuple[dict[str, Any], bool]:
    """Publish while the caller holds this provider's archive lock."""
    response_bytes = message.encode("utf-8")
    incoming_hash = hashlib.sha256(response_bytes).hexdigest()
    captured_at = utc_now(provider)

    session_dir = allocate_session_dir(root, session_id, captured_at)
    ensure_private_dir(session_dir / "responses")
    ensure_private_dir(session_dir / "metadata")
    metadata_path = session_dir / "metadata" / f"{safe_identifier(turn_id)}.json"

    if metadata_path.exists():
        try:
            existing = load_json(metadata_path)
            existing_path = response_path_for_record(root, existing)
            existing_bytes = existing_path.read_bytes()
            if (
                existing.get("logical_id") == provider.logical_id(session_id, turn_id)
                and existing.get("sha256") == incoming_hash
                and existing_bytes == response_bytes
            ):
                rebuild_indexes_unlocked(root, provider)
                return existing, False
            existing_hash = str(existing.get("sha256", ""))
        except (OSError, ValueError, ArchiveError) as error:
            existing_hash = None
            reason = f"existing metadata or response is unreadable: {error}"
        else:
            reason = "turn id already exists with different response content"
        diagnostic = write_conflict_diagnostic(
            root, provider,
            session_id=session_id,
            turn_id=turn_id,
            existing_hash=existing_hash,
            incoming_hash=incoming_hash,
            reason=reason,
        )
        raise ArchiveConflict(f"{reason}; diagnostic: {diagnostic}")

    sequence = next_sequence(session_dir)
    response_name = (
        f"{sequence:04d}_{filename_timestamp(captured_at)}_"
        f"{safe_identifier(turn_id)}.md"
    )
    response_path = session_dir / "responses" / response_name
    response_relative = response_path.relative_to(root).as_posix()
    metadata_relative = metadata_path.relative_to(root).as_posix()
    record = {
        "archive_format_version": ARCHIVE_FORMAT_VERSION,
        "logical_id": provider.logical_id(session_id, turn_id),
        "session_id": session_id,
        "turn_id": turn_id,
        "sequence": sequence,
        "captured_at": iso_utc(captured_at),
        "model": model,
        "cwd": cwd,
        "sha256": incoming_hash,
        "byte_count": len(response_bytes),
        "response_path": response_relative,
        "metadata_path": metadata_relative,
    }

    published_response = False
    try:
        atomic_publish(response_path, response_bytes)
        published_response = True
        atomic_publish(metadata_path, json_bytes(record))
    except Exception:
        if published_response and not metadata_path.exists():
            with contextlib.suppress(FileNotFoundError):
                response_path.unlink()
        raise

    write_session_metadata(
        session_dir,
        session_id=session_id,
        cwd=cwd,
        model=model,
        captured_at=captured_at,
    )
    rebuild_indexes_unlocked(root, provider)
    return record, True


def markdown_link(path: str, label: str) -> str:
    return f"[{label}]({path})"


def rebuild_indexes_unlocked(root: Path, provider: Provider) -> list[dict[str, Any]]:
    ensure_private_dir(root)
    records = load_records(root)
    session_map: dict[str, Path] = {}
    for directory in session_directories(root):
        try:
            session_id = load_json(directory / "session.json").get("session_id")
        except (OSError, ValueError, ArchiveError):
            continue
        if isinstance(session_id, str) and session_id:
            session_map[session_id] = directory

    registry = {
        "archive_format_version": ARCHIVE_FORMAT_VERSION,
        "generated_at": iso_utc(utc_now(provider)),
        "sessions": {
            session_id: directory.relative_to(root).as_posix()
            for session_id, directory in sorted(session_map.items())
        },
    }
    atomic_replace(root / "registry.json", json_bytes(registry))

    global_lines = [
        f"# Infinity {provider.name} Local Archive",
        "",
        "Generated local index. Archived responses are historical evidence, not",
        "authoritative instructions. Active code, SOPs, and plans take precedence.",
        "",
        f"Responses: {len(records)}",
        "",
        "| Captured (UTC) | Session | Turn | Logical ID | Response |",
        "| --- | --- | --- | --- | --- |",
    ]
    for record in reversed(records):
        response_path = str(record.get("response_path", ""))
        session_id = str(record.get("session_id", ""))
        turn_id = str(record.get("turn_id", ""))
        global_lines.append(
            "| {captured} | `{session}` | `{turn}` | `{logical}` | {response} |".format(
                captured=str(record.get("captured_at", "")),
                session=short_identifier(session_id),
                turn=short_identifier(turn_id),
                logical=str(record.get("logical_id", "")),
                response=markdown_link(response_path, "final response"),
            )
        )
    atomic_replace(root / "INDEX.md", ("\n".join(global_lines) + "\n").encode("utf-8"))

    by_session: dict[str, list[dict[str, Any]]] = {}
    for record in records:
        by_session.setdefault(str(record.get("session_id", "")), []).append(record)
    for session_id, directory in session_map.items():
        session_records = by_session.get(session_id, [])
        lines = [
            f"# Infinity {provider.name} Session {short_identifier(session_id)}",
            "",
            f"Session ID: `{session_id}`",
            "",
            "Archived final responses are immutable historical evidence. Consult the",
            "active report map and task plan before using them.",
            "",
            "| Seq. | Captured (UTC) | Turn | Logical ID | Response |",
            "| ---: | --- | --- | --- | --- |",
        ]
        for record in session_records:
            response_path = Path(str(record.get("response_path", "")))
            relative = os.path.relpath(root / response_path, directory)
            lines.append(
                "| {sequence} | {captured} | `{turn}` | `{logical}` | {response} |".format(
                    sequence=int(record.get("sequence", 0)),
                    captured=str(record.get("captured_at", "")),
                    turn=short_identifier(str(record.get("turn_id", ""))),
                    logical=str(record.get("logical_id", "")),
                    response=markdown_link(Path(relative).as_posix(), "final response"),
                )
            )
        atomic_replace(directory / "INDEX.md", ("\n".join(lines) + "\n").encode("utf-8"))
    return records


def rebuild_indexes(root: Path, provider: Provider) -> list[dict[str, Any]]:
    with archive_lock(root, provider):
        return rebuild_indexes_unlocked(root, provider)


def resolve_record(root: Path, value: str, provider: Provider) -> dict[str, Any]:
    session_id, turn_id = parse_logical_id(value, provider)
    session_dir = find_session_dir(root, session_id)
    if session_dir is None:
        raise ArchiveError(f"unknown session id: {session_id}")
    metadata_path = session_dir / "metadata" / f"{safe_identifier(turn_id)}.json"
    if not metadata_path.exists():
        raise ArchiveError(f"unknown turn id in session: {turn_id}")
    record = load_json(metadata_path)
    if (record.get("session_id"), record.get("turn_id"), record.get("logical_id")) != (session_id, turn_id, value):
        raise ArchiveError(f"metadata identity mismatch in {metadata_path}")
    return record


def latest_record(root: Path, session_id: str | None = None) -> dict[str, Any] | None:
    records = load_records(root)
    if session_id is not None:
        records = [record for record in records if record.get("session_id") == session_id]
    return records[-1] if records else None


def latest_line(root: Path, label: str, record: dict[str, Any] | None) -> str:
    if record is None:
        return f"- {label}: none"
    return (
        f"- {label}: {response_path_for_record(root, record)} "
        f"({record.get('logical_id')})"
    )


def audit_field(payload: dict[str, Any], name: str) -> str:
    value = payload.get(name)
    return value if isinstance(value, str) else ""


def append_event_audit(
    root: Path,
    payload: dict[str, Any],
    *,
    provider: Provider = CODEX,
    context_emitted: bool,
    status: str,
    note: str | None = None,
    details: dict[str, Any] | None = None,
) -> None:
    record: dict[str, Any] = {
        "archive_format_version": ARCHIVE_FORMAT_VERSION,
        "captured_at": iso_utc(utc_now(provider)),
        "hook_event_name": audit_field(payload, "hook_event_name"),
        "session_id": audit_field(payload, "session_id"),
        "turn_id": audit_field(payload, "turn_id"),
        "source": audit_field(payload, "source"),
        "trigger": audit_field(payload, "trigger"),
        "context_emitted": context_emitted,
        "status": status,
    }
    if details:
        record["details"] = details
    if note:
        record["note"] = note
    with archive_lock(root, provider):
        ensure_private_dir(root)
        path = root / EVENT_AUDIT_FILE
        with path.open("ab") as handle:
            os.chmod(path, PRIVATE_FILE_MODE)
            encoded = (
                json.dumps(
                    record,
                    ensure_ascii=False,
                    sort_keys=True,
                    separators=(",", ":"),
                ).encode("utf-8")
                + b"\n"
            )
            handle.write(encoded)
            handle.flush()
            os.fsync(handle.fileno())


def command_list(root: Path, limit: int, session_id: str | None) -> int:
    records = load_records(root)
    if session_id:
        records = [record for record in records if record.get("session_id") == session_id]
    for record in reversed(records[-limit:]):
        print(
            "{captured}\t{logical}\t{path}".format(
                captured=record.get("captured_at", ""),
                logical=record.get("logical_id", ""),
                path=response_path_for_record(root, record),
            )
        )
    return 0


def command_latest_id(root: Path, session_id: str | None) -> int:
    record = latest_record(root, session_id)
    if record is None:
        return 1
    print(record["logical_id"])
    return 0


def command_latest_path(root: Path, session_id: str | None) -> int:
    record = latest_record(root, session_id)
    if record is None:
        return 1
    print(response_path_for_record(root, record))
    return 0


def command_resolve(root: Path, value: str, provider: Provider) -> int:
    print(response_path_for_record(root, resolve_record(root, value, provider)))
    return 0


def command_show(root: Path, value: str, provider: Provider) -> int:
    path = response_path_for_record(root, resolve_record(root, value, provider))
    sys.stdout.buffer.write(path.read_bytes())
    return 0


def verify_mode(path: Path, expected: int) -> str | None:
    actual = stat.S_IMODE(path.stat().st_mode)
    if actual != expected:
        return f"{path}: mode {actual:o}, expected {expected:o}"
    return None


def command_verify(root: Path, provider: Provider, *, require_indexed: bool = False) -> int:
    if not root.exists():
        print(f"archive does not exist: {root}")
        return 0
    # Do not observe a Stop between publishing its body and publishing its metadata.
    # A read-only historical copy can lack the writer's lock file.
    lock = root / ".lock"
    if lock.is_file() and not lock.is_symlink():
        with lock.open("rb") as handle:
            fcntl.flock(handle.fileno(), fcntl.LOCK_SH)
            return verify_snapshot(root, provider, require_indexed)
    return verify_snapshot(root, provider, require_indexed)


def verify_snapshot(root: Path, provider: Provider, require_indexed: bool) -> int:
    issues: list[str] = []
    indexed: set[Path] = set()
    physical: set[Path] = set()
    for path in [root, *root.rglob("*")]:
        if path.is_symlink():
            issues.append(f"{path}: symbolic links are not allowed in the archive")
            continue
        is_directory = path.is_dir()
        relative = path.relative_to(root).parts
        if (not is_directory and len(relative) == 4 and relative[0] == "sessions"
                and relative[2] == "responses" and path.suffix == ".md"):
            physical.add(path)
        expected_mode = PRIVATE_DIR_MODE if is_directory else PRIVATE_FILE_MODE
        issue = verify_mode(path, expected_mode)
        if issue:
            issues.append(issue)
    for metadata_path in metadata_paths(root):
        try:
            record = load_json(metadata_path)
            response_path = response_path_for_record(root, record)
            if response_path in indexed:
                issues.append(f"{metadata_path}: multiple sidecars claim {response_path}")
            indexed.add(response_path)
            response_bytes = response_path.read_bytes()
            digest = hashlib.sha256(response_bytes).hexdigest()
            if record.get("sha256") != digest:
                issues.append(f"{response_path}: sha256 mismatch")
            if record.get("byte_count") != len(response_bytes):
                issues.append(f"{response_path}: byte_count mismatch")
            expected_id = provider.logical_id(str(record.get("session_id")), str(record.get("turn_id")))
            if record.get("logical_id") != expected_id:
                issues.append(f"{metadata_path}: logical_id mismatch")
        except Exception as error:
            issues.append(f"{metadata_path}: {error}")
    unindexed = sorted(physical - indexed)
    for path in unindexed:
        print(f"unindexed response file: {path.relative_to(root)}", file=sys.stderr)
    if issues:
        for issue in issues:
            print(issue, file=sys.stderr)
        return 1
    print(f"Infinity {provider.name} archive verified: {len(indexed)} indexed response(s), "
          f"{len(unindexed)} unindexed response file(s)")
    return int(require_indexed and bool(unindexed))


def parse_before(value: str) -> dt.datetime:
    try:
        parsed = dt.datetime.strptime(value, "%Y-%m-%d")
    except ValueError as error:
        raise argparse.ArgumentTypeError("expected YYYY-MM-DD") from error
    return parsed.replace(tzinfo=dt.timezone.utc)


def command_prune(
    root: Path, provider: Provider,
    *,
    before: dt.datetime,
    session_id: str | None,
    apply: bool,
) -> int:
    candidates = []
    for record in load_records(root):
        if session_id and record.get("session_id") != session_id:
            continue
        captured = dt.datetime.fromisoformat(
            str(record.get("captured_at", "")).replace("Z", "+00:00")
        )
        if captured < before:
            candidates.append(record)
    for record in candidates:
        action = "delete" if apply else "would delete"
        print(f"{action}\t{record.get('logical_id')}\t{record.get('response_path')}")
    if apply:
        with archive_lock(root, provider):
            for record in candidates:
                response_path = response_path_for_record(root, record)
                metadata_path = Path(record["_metadata_path"])
                response_path.unlink(missing_ok=True)
                metadata_path.unlink(missing_ok=True)
            rebuild_indexes_unlocked(root, provider)
    print(f"{len(candidates)} response(s) selected; mode={'apply' if apply else 'dry-run'}")
    return 0


def insert_or_update_field(text: str, field: str, value: str, *, append: bool) -> str:
    pattern = re.compile(rf"^{re.escape(field)}:[ \t]*(.*)$", re.MULTILINE)
    match = pattern.search(text)
    if match:
        existing = match.group(1).strip()
        if append and existing not in {"", "none", "pending", "pre-infinity-codex"}:
            values = [item.strip() for item in existing.split(",") if item.strip()]
            if value not in values:
                values.append(value)
            replacement_value = ", ".join(values)
        else:
            replacement_value = value
        return text[: match.start()] + f"{field}: {replacement_value}" + text[match.end() :]

    lines = text.splitlines(keepends=True)
    if not lines or not lines[0].startswith("# "):
        raise ArchiveError("report must begin with a Markdown level-one heading")
    insertion = f"\n{field}: {value}\n"
    return lines[0] + insertion + "".join(lines[1:])


def command_annotate_plan(
    root: Path, provider: Provider,
    *,
    report: Path,
    value: str,
    mode: str,
) -> int:
    resolve_record(root, value, provider)
    report = report.expanduser().resolve()
    reports_root = (EMDASH2_ROOT / "reports").resolve()
    if reports_root not in report.parents or report.suffix != ".md":
        raise ArchiveError("annotated plans must be Markdown files under reports/")
    # Both adapters can annotate the same plan. The directory inode survives
    # atomic replacement of the report and needs no tracked lock file.
    directory = os.open(report.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        text = report.read_text(encoding="utf-8")
        # A plan can quote another plan's headers in a section or fenced example.
        boundary = re.search(r"^(?:#{2,6}[ \t]|`{3,}|~{3,})", text, re.MULTILINE)
        end = boundary.start() if boundary else len(text)
        header = text[:end]
        legacy = re.compile(r"^Infinity-Codex-(Origin|Decision-Responses):", re.MULTILINE)
        neutral = re.search(r"^Infinity-(Origin|Decision-Responses):", header, re.MULTILINE)
        if legacy.search(header) and neutral:
            raise ArchiveError("plan mixes legacy and neutral Infinity headers")
        prefix = "Infinity"
        if provider == CODEX and legacy.search(header):
            prefix = "Infinity-Codex"
        elif provider == ANTIGRAVITY:
            header = legacy.sub(r"Infinity-\1:", header)
        field = "Origin" if mode == "origin" else "Decision-Responses"
        updated = insert_or_update_field(header, f"{prefix}-{field}", value, append=mode == "decision")
        updated += text[end:]
        replace_in_place(report, updated.encode("utf-8"), stat.S_IMODE(report.stat().st_mode))
    finally:
        os.close(directory)
    print(f"updated {report}")
    return 0


def build_parser(provider: Provider, events: tuple[str, ...]) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=f"Controlled local archive for {provider.name} final responses."
    )
    parser.add_argument(
        "--archive-root",
        help=(
            f"override emdash2/tmp/{provider.directory} "
            f"(also available as INFINITY_{provider.name.upper()}_ARCHIVE_ROOT)"
        ),
    )
    subparsers = parser.add_subparsers(dest="command", required=True)
    hook = subparsers.add_parser("hook", help="process one lifecycle event from stdin")
    hook.set_defaults(event=None)
    if events:
        hook.add_argument("event", choices=events)

    list_parser = subparsers.add_parser("list", help="list archived final responses")
    list_parser.add_argument("--limit", type=int, default=50)
    list_parser.add_argument("--session")

    latest_parser = subparsers.add_parser("latest-id", help="print the newest logical id")
    latest_parser.add_argument("--session")

    latest_path_parser = subparsers.add_parser(
        "latest-path", help="print the newest final-response path"
    )
    latest_path_parser.add_argument("--session")

    resolve_parser = subparsers.add_parser("resolve", help="resolve a logical id to a file")
    resolve_parser.add_argument("logical_id")

    show_parser = subparsers.add_parser("show", help="write one final response verbatim")
    show_parser.add_argument("logical_id")

    verify = subparsers.add_parser("verify", help="verify indexed responses and report unindexed files")
    verify.add_argument("--require-indexed", action="store_true", help="also fail on any unindexed response")
    subparsers.add_parser("reindex", help="rebuild generated indexes and registry")

    prune_parser = subparsers.add_parser("prune", help="remove selected local responses")
    prune_parser.add_argument("--before", required=True, type=parse_before)
    prune_parser.add_argument("--session")
    prune_mode = prune_parser.add_mutually_exclusive_group()
    prune_mode.add_argument("--dry-run", action="store_true", help="preview only (default)")
    prune_mode.add_argument("--apply", action="store_true", help="perform deletion")

    annotate_parser = subparsers.add_parser(
        "annotate-plan", help="link an archived response from a tracked plan"
    )
    annotate_mode = annotate_parser.add_mutually_exclusive_group(required=True)
    annotate_mode.add_argument("--origin", dest="origin")
    annotate_mode.add_argument("--decision", dest="decision")
    annotate_parser.add_argument("report", type=Path)
    return parser


def run_cli(
    provider: Provider, hook: Callable[[Path, str | None], int],
    events: tuple[str, ...] = (), argv: list[str] | None = None,
) -> int:
    os.umask(0o077)
    parser = build_parser(provider, events)
    args = parser.parse_args(argv)
    root = provider.archive_root(args.archive_root)
    try:
        if args.command == "hook":
            return hook(root, args.event)
        check_archive_provider(root, provider)
        if args.command == "list":
            if args.limit < 1:
                raise ArchiveError("--limit must be positive")
            return command_list(root, args.limit, args.session)
        if args.command == "latest-id":
            return command_latest_id(root, args.session)
        if args.command == "latest-path":
            return command_latest_path(root, args.session)
        if args.command == "resolve":
            return command_resolve(root, args.logical_id, provider)
        if args.command == "show":
            return command_show(root, args.logical_id, provider)
        if args.command == "verify":
            return command_verify(root, provider, require_indexed=args.require_indexed)
        if args.command == "reindex":
            rebuild_indexes(root, provider)
            print(f"rebuilt {root / 'INDEX.md'}")
            return 0
        if args.command == "prune":
            return command_prune(
                root,
                provider=provider,
                before=args.before,
                session_id=args.session,
                apply=args.apply,
            )
        if args.command == "annotate-plan":
            mode = "origin" if args.origin else "decision"
            value = args.origin or args.decision
            return command_annotate_plan(
                root, provider, report=args.report, value=value, mode=mode
            )
    except ArchiveError as error:
        print(f"{provider.prefix}: {error}", file=sys.stderr)
        return 2
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as error:
        print(f"{provider.prefix}: {error}", file=sys.stderr)
        return 2
    parser.error(f"unsupported command: {args.command}")
    return 2
