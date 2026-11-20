#!/usr/bin/env python3
"""Reproduce the post-0331 history map. Reads a fixed local snapshot on demand."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


SESSION = "01a12a87-a47e-73f1-9351-1159597be30d"
FIRST_BYTE = 677662277  # Immediately after the completion event for final 0331.
END_BYTE = 1062368500  # End of the completion event for final 0477.
SLICE_SHA256 = "ee7732f71a16a9cc2058a767b4549b9170b1fca5b0a387066611a3c297a6ad6b"
REPO = Path(__file__).resolve().parents[4]
ARCHIVE = REPO / "emdash2/tmp/ai-responses/sessions/2026-10-11_01a12a87a47e"
ROLLOUT = Path.home() / ".codex/sessions/2026/10/11" / f"rollout-2026-10-11T06-34-54-{SESSION}.jsonl"


def message_text(payload, content_type):
    return "".join(item["text"] for item in payload["content"] if item["type"] == content_type)


def scan_rollout(path):
    turns = {}
    counts = Counter()
    user_kinds = Counter()
    user_hashes = set()
    slice_hash = hashlib.sha256()
    with path.open("rb") as stream:
        stream.seek(FIRST_BYTE)
        while (offset := stream.tell()) < END_BYTE:
            line = stream.readline(END_BYTE - offset)
            if not line or not line.endswith(b"\n"):
                raise ValueError(f"incomplete snapshot at byte {offset}")
            slice_hash.update(line)
            row = json.loads(line)
            kind = row["type"]
            payload = row["payload"]
            counts["records"] += 1
            if kind == "compacted":
                counts["compactions"] += 1
            if kind == "event_msg" and payload["type"] in ("task_started", "task_complete"):
                turn = turns.setdefault(payload["turn_id"], {})
                turn[payload["type"]] = offset
                if payload["type"] == "task_started":
                    turn["started_at"] = row["timestamp"]
                continue
            if kind != "response_item" or payload.get("type") != "message":
                continue
            metadata = payload.get("internal_chat_message_metadata_passthrough", {})
            if payload["role"] == "user":
                kinds = metadata.get("content_item_kinds", [])
                user_kinds.update(kinds)
                if "user.text" in kinds:
                    turn = turns.setdefault(metadata["turn_id"], {})
                    turn.setdefault("user_text_offsets", []).append(offset)
                    text = message_text(payload, "input_text")
                    user_hashes.add(hashlib.sha256(text.encode("utf-8")).hexdigest())
                    if text.lstrip().lower().startswith("(what is the overall status/progress"):
                        counts["status_question_prefix"] += 1
            elif payload["role"] == "assistant":
                turn = turns.setdefault(metadata["turn_id"], {})
                if payload.get("phase") == "commentary":
                    turn.setdefault("commentary_offsets", []).append(offset)
                    counts["commentary_records"] += 1
                elif payload.get("phase") == "final_answer":
                    if "final_offset" in turn:
                        raise ValueError(f"duplicate final for turn at byte {offset}")
                    turn["final_offset"] = offset
                    text = message_text(payload, "output_text")
                    turn["final_sha256"] = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if slice_hash.hexdigest() != SLICE_SHA256:
        raise ValueError("rollout bytes differ from the reviewed snapshot")
    return turns, {
        **counts, "user_content_kinds": dict(user_kinds), "distinct_user_texts": len(user_hashes),
        "turns_with_user_text": sum("user_text_offsets" in row for row in turns.values()),
    }


def reconcile_finals(directory, turns):
    if json.loads((directory / "session.json").read_bytes())["session_id"] != SESSION:
        raise ValueError("Infinity archive belongs to another session")
    finals = {tid: row for tid, row in turns.items() if "final_offset" in row}
    seen = set()
    unindexed = []
    total_bytes = 0
    for path in sorted((directory / "responses").glob("*.md")):
        sequence, _, turn_id = path.stem.split("_", 2)
        if not 332 <= int(sequence) <= 477:
            continue
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if turn_id in seen or turn_id not in finals or finals[turn_id]["final_sha256"] != digest:
            raise ValueError(f"archive/rollout final mismatch for {path.name}")
        seen.add(turn_id)
        total_bytes += len(data)
        row = finals[turn_id]
        row["response_file"] = path.name
        metadata = directory / "metadata" / f"{turn_id}.json"
        row["indexed"] = metadata.is_file()
        if not row["indexed"]:
            unindexed.append(path.name)
            continue
        record = json.loads(metadata.read_bytes())
        expected = {
            "session_id": SESSION, "turn_id": turn_id,
            "logical_id": f"infinity-codex:{SESSION}:{turn_id}",
            "sha256": digest, "byte_count": len(data), "sequence": int(sequence),
            "response_path": f"sessions/{ARCHIVE.name}/responses/{path.name}",
        }
        if any(record.get(key) != value for key, value in expected.items()):
            raise ValueError(f"sidecar mismatch for {path.name}")
    if seen != finals.keys():
        raise ValueError("a rollout final has no matching response file")
    return {"finals": len(seen), "indexed_finals": len(seen) - len(unindexed),
            "final_bytes": total_bytes, "unindexed_files": unindexed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rollout", type=Path, default=ROLLOUT)
    parser.add_argument("--session-dir", type=Path, default=ARCHIVE)
    parser.add_argument("--turns", action="store_true", help="include turn IDs, archive names and byte offsets")
    args = parser.parse_args()
    try:
        turns, summary = scan_rollout(args.rollout)
        summary.update(reconcile_finals(args.session_dir, turns))
    except (AttributeError, KeyError, OSError, TypeError, ValueError) as error:
        parser.exit(1, f"History map could not be verified: {error}\n")
    result = {"session_id": SESSION, "first_byte": FIRST_BYTE, "end_byte_exclusive": END_BYTE,
              "sha256": SLICE_SHA256, **summary}
    if args.turns:
        result["turns"] = turns
    json.dump(result, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
