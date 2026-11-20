from __future__ import annotations

import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


EMDASH2_ROOT = Path(__file__).resolve().parent.parent
GIT_ROOT = EMDASH2_ROOT.parent
SCRIPT = GIT_ROOT / "scripts" / "infinity_codex.py"
HOOKS = GIT_ROOT / ".codex" / "hooks.json"
LEGACY_HOOKS = EMDASH2_ROOT / ".codex" / "hooks.json"
sys.path.insert(0, str(GIT_ROOT / "scripts"))
import infinity_archive
import infinity_codex


class InfinityCodexTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.archive = Path(self.temporary.name) / "archive"

    def tearDown(self) -> None:
        self.temporary.cleanup()

    def run_cli(
        self,
        *arguments: str,
        stdin: bytes | None = None,
        now: str = "2026-06-23T12:34:56Z",
        check: bool = True,
    ) -> subprocess.CompletedProcess[bytes]:
        environment = os.environ.copy()
        environment["INFINITY_CODEX_NOW"] = now
        result = subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "--archive-root",
                str(self.archive),
                *arguments,
            ],
            cwd=EMDASH2_ROOT,
            env=environment,
            input=stdin,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if check and result.returncode != 0:
            self.fail(
                f"command failed ({result.returncode}): {result.stderr.decode()}"
            )
        return result

    def stop_payload(
        self,
        message: str | None,
        *,
        session_id: str = "019ef43a-0c30-78c2-8f2e-7be96cb03a12",
        turn_id: str = "turn-0001",
    ) -> dict[str, object]:
        return {
            "session_id": session_id,
            "turn_id": turn_id,
            "transcript_path": "/unstable/transcript.jsonl",
            "cwd": str(EMDASH2_ROOT),
            "hook_event_name": "Stop",
            "model": "gpt-test",
            "permission_mode": "default",
            "stop_hook_active": False,
            "last_assistant_message": message,
        }

    def run_hook(
        self, payload: dict[str, object], *, now: str = "2026-06-23T12:34:56Z"
    ) -> dict[str, object]:
        result = self.run_cli(
            "hook",
            stdin=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
            now=now,
        )
        return json.loads(result.stdout)

    def one_response(self) -> Path:
        responses = list(self.archive.glob("sessions/*/responses/*.md"))
        self.assertEqual(len(responses), 1)
        return responses[0]

    def one_metadata(self) -> Path:
        metadata = list(self.archive.glob("sessions/*/metadata/*.json"))
        self.assertEqual(len(metadata), 1)
        return metadata[0]

    def event_records(self) -> list[dict[str, object]]:
        path = self.archive / "events.jsonl"
        self.assertTrue(path.exists())
        return [
            json.loads(line)
            for line in path.read_text(encoding="utf-8").splitlines()
            if line
        ]

    def test_stop_preserves_exact_unicode_bytes_without_newline(self) -> None:
        message = "First line\nβ → ω\nfinal byte"
        result = self.run_hook(self.stop_payload(message))
        self.assertEqual(result, {"continue": True})

        response = self.one_response()
        expected = message.encode("utf-8")
        self.assertEqual(response.read_bytes(), expected)
        self.assertFalse(response.read_bytes().endswith(b"\n"))

        metadata = json.loads(self.one_metadata().read_text(encoding="utf-8"))
        self.assertEqual(metadata["byte_count"], len(expected))
        self.assertEqual(metadata["sha256"], hashlib.sha256(expected).hexdigest())
        self.assertEqual(
            metadata["logical_id"],
            "infinity-codex:019ef43a-0c30-78c2-8f2e-7be96cb03a12:turn-0001",
        )

    def test_null_message_creates_no_archive(self) -> None:
        result = self.run_hook(self.stop_payload(None))
        self.assertEqual(result, {"continue": True})
        self.assertEqual(list(self.archive.glob("sessions/*/responses/*.md")), [])
        self.assertEqual(self.event_records()[-1]["status"], "no_new_archive")

    def test_duplicate_turn_is_idempotent(self) -> None:
        payload = self.stop_payload("same response")
        self.run_hook(payload)
        first_path = self.one_response()
        self.run_hook(payload, now="2026-06-24T01:02:03Z")
        self.assertEqual(list(self.archive.glob("sessions/*/responses/*.md")), [first_path])
        self.assertEqual(len(list(self.archive.glob("sessions/*/metadata/*.json"))), 1)

    def test_conflicting_duplicate_is_preserved_and_diagnosed(self) -> None:
        payload = self.stop_payload("original")
        self.run_hook(payload)
        response = self.one_response()

        payload["last_assistant_message"] = "replacement"
        result = self.run_hook(payload, now="2026-06-24T01:02:03Z")
        self.assertIn("systemMessage", result)
        self.assertIn("archive conflict", str(result["systemMessage"]).lower())
        self.assertEqual(response.read_bytes(), b"original")
        self.assertEqual(len(list(self.archive.glob("diagnostics/*.json"))), 1)

    def test_resumed_session_reuses_directory_and_increments_sequence(self) -> None:
        session_id = "session-resumed-across-days"
        self.run_hook(
            self.stop_payload("first", session_id=session_id, turn_id="turn-a"),
            now="2026-06-23T23:59:59Z",
        )
        self.run_hook(
            self.stop_payload("second", session_id=session_id, turn_id="turn-b"),
            now="2026-06-24T00:00:01Z",
        )

        sessions = list(self.archive.glob("sessions/*"))
        self.assertEqual(len(sessions), 1)
        responses = sorted((sessions[0] / "responses").glob("*.md"))
        self.assertEqual([path.name[:4] for path in responses], ["0001", "0002"])
        self.assertTrue(sessions[0].name.startswith("2026-06-23_"))

    def test_logical_id_resolution_show_and_latest(self) -> None:
        message = "verbatim output"
        payload = self.stop_payload(message)
        self.run_hook(payload)
        logical = self.run_cli("latest-id").stdout.decode().strip()
        latest_path = Path(self.run_cli("latest-path").stdout.decode().strip())
        latest_session_path = Path(
            self.run_cli(
                "latest-path", "--session", str(payload["session_id"])
            ).stdout.decode().strip()
        )
        resolved = Path(self.run_cli("resolve", logical).stdout.decode().strip())
        self.assertEqual(latest_path, self.one_response())
        self.assertEqual(latest_session_path, self.one_response())
        self.assertEqual(resolved, self.one_response())
        self.assertEqual(self.run_cli("show", logical).stdout, message.encode())

    def test_session_start_injects_only_recovery_pointers(self) -> None:
        marker = "DO-NOT-INJECT-ARCHIVED-CONTENT"
        payload = self.stop_payload(marker)
        self.run_hook(payload)
        start_payload = {
            "session_id": payload["session_id"],
            "transcript_path": "/unstable/transcript.jsonl",
            "cwd": str(EMDASH2_ROOT),
            "hook_event_name": "SessionStart",
            "model": "gpt-test",
            "permission_mode": "default",
            "source": "compact",
        }
        result = self.run_hook(start_payload)
        context = result["hookSpecificOutput"]["additionalContext"]
        self.assertIn("Local archive index:", context)
        self.assertIn(f"Repository guidance: {GIT_ROOT / 'AGENTS.md'}", context)
        self.assertIn(
            f"Active kernel report map: {EMDASH2_ROOT / 'reports' / 'INDEX.md'}",
            context,
        )
        self.assertIn(
            f"TypeScript profile handoff: "
            f"{GIT_ROOT / 'docs' / 'TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md'}",
            context,
        )
        self.assertNotIn("TYPESCRIPT_ELABORATOR_V3_2_MASTER_PLAN.md", context)
        self.assertNotIn("REPORT_EMDASH_INFINITY_CODEX_IMPLEMENTATION_PLAN", context)
        self.assertIn("Latest archived final for this session:", context)
        self.assertIn("Latest archived final globally:", context)
        self.assertIn("Recent finals for this session:", context)
        self.assertIn("latest-path --session", context)
        self.assertIn("Recent finals globally:", context)
        self.assertIn(str(SCRIPT), context)
        self.assertIn("Authority order:", context)
        self.assertNotIn(marker, context)

    def test_postcompact_falls_back_to_next_user_prompt_once(self) -> None:
        marker = "DO-NOT-INJECT-ARCHIVED-CONTENT"
        secret_prompt = "DO-NOT-LOG-USER-PROMPT"
        payload = self.stop_payload(marker)
        self.run_hook(payload)
        compact_payload = {
            "session_id": payload["session_id"],
            "turn_id": "compact-turn",
            "transcript_path": "/unstable/transcript.jsonl",
            "cwd": str(EMDASH2_ROOT),
            "hook_event_name": "PostCompact",
            "model": "gpt-test",
            "trigger": "manual",
        }
        compact_result = self.run_hook(compact_payload)
        self.assertIn("systemMessage", compact_result)
        compact_message = str(compact_result["systemMessage"])
        self.assertIn("post-compaction recovery marker", compact_message)
        self.assertIn("visible systemMessage", compact_message)
        self.assertIn("model-visible additionalContext", compact_message)
        self.assertIn(
            "infinity-codex:019ef43a-0c30-78c2-8f2e-7be96cb03a12:compact-turn",
            compact_message,
        )
        self.assertIn("list --session", compact_message)

        prompt_payload = {
            "session_id": payload["session_id"],
            "turn_id": "prompt-turn",
            "transcript_path": "/unstable/transcript.jsonl",
            "cwd": str(EMDASH2_ROOT),
            "hook_event_name": "UserPromptSubmit",
            "model": "gpt-test",
            "permission_mode": "default",
            "prompt": secret_prompt,
        }
        result = self.run_hook(prompt_payload)
        context = result["hookSpecificOutput"]["additionalContext"]
        self.assertEqual(
            result["hookSpecificOutput"]["hookEventName"], "UserPromptSubmit"
        )
        self.assertIn("Latest archived final for this session:", context)
        self.assertIn("Latest archived final globally:", context)
        self.assertIn("Pending post-compaction marker for current session:", context)
        self.assertIn(
            "expected_logical=infinity-codex:019ef43a-0c30-78c2-8f2e-7be96cb03a12:compact-turn",
            context,
        )
        self.assertNotIn(marker, context)
        self.assertNotIn(secret_prompt, context)
        self.assertEqual(self.run_hook(prompt_payload), {"continue": True})

        events_text = (self.archive / "events.jsonl").read_text(encoding="utf-8")
        self.assertIn("postcompact_context_emitted", events_text)
        self.assertNotIn(marker, events_text)
        self.assertNotIn(secret_prompt, events_text)

    def test_session_start_reports_pending_postcompact_marker_from_other_session(self) -> None:
        session_a = "session-with-pending-compact"
        session_b = "session-that-resumes-later"
        self.run_hook(
            self.stop_payload("global latest from session a", session_id=session_a, turn_id="turn-a")
        )
        compact_result = self.run_hook(
            {
                "session_id": session_a,
                "turn_id": "compact-turn-a",
                "transcript_path": "/unstable/transcript.jsonl",
                "cwd": str(EMDASH2_ROOT),
                "hook_event_name": "PostCompact",
                "model": "gpt-test",
                "trigger": "auto",
            }
        )
        self.assertIn("systemMessage", compact_result)
        self.run_hook(
            self.stop_payload("current session latest", session_id=session_b, turn_id="turn-b")
        )
        start_result = self.run_hook(
            {
                "session_id": session_b,
                "transcript_path": "/unstable/transcript.jsonl",
                "cwd": str(EMDASH2_ROOT),
                "hook_event_name": "SessionStart",
                "model": "gpt-test",
                "permission_mode": "default",
                "source": "resume",
            }
        )
        context = start_result["hookSpecificOutput"]["additionalContext"]
        self.assertIn("Latest archived final for this session:", context)
        self.assertIn("Latest archived final globally:", context)
        self.assertIn("Pending post-compaction marker for session", context)
        self.assertIn("compactturna", context)

    def test_session_start_clears_postcompact_fallback(self) -> None:
        payload = self.stop_payload("session start handles compact")
        self.run_hook(payload)
        compact_result = self.run_hook(
            {
                "session_id": payload["session_id"],
                "turn_id": "compact-turn",
                "transcript_path": "/unstable/transcript.jsonl",
                "cwd": str(EMDASH2_ROOT),
                "hook_event_name": "PostCompact",
                "model": "gpt-test",
                "trigger": "auto",
            }
        )
        self.assertIn("systemMessage", compact_result)
        start_payload = {
            "session_id": payload["session_id"],
            "transcript_path": "/unstable/transcript.jsonl",
            "cwd": str(EMDASH2_ROOT),
            "hook_event_name": "SessionStart",
            "model": "gpt-test",
            "permission_mode": "default",
            "source": "compact",
        }
        result = self.run_hook(start_payload)
        self.assertIn("hookSpecificOutput", result)
        prompt_payload = {
            "session_id": payload["session_id"],
            "turn_id": "prompt-turn",
            "transcript_path": "/unstable/transcript.jsonl",
            "cwd": str(EMDASH2_ROOT),
            "hook_event_name": "UserPromptSubmit",
            "model": "gpt-test",
            "permission_mode": "default",
            "prompt": "no fallback should remain",
        }
        self.assertEqual(self.run_hook(prompt_payload), {"continue": True})

    def test_archive_permissions_and_verify(self) -> None:
        self.run_hook(self.stop_payload("private"))
        for path in [self.archive, *self.archive.rglob("*")]:
            expected = 0o700 if path.is_dir() else 0o600
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), expected, path)
        verify = self.run_cli("verify")
        self.assertIn(b"archive verified", verify.stdout)

    def test_unindexed_body_is_reported_and_its_sequence_is_reserved(self) -> None:
        self.run_hook(self.stop_payload("private original"))
        body = self.one_response()
        self.one_metadata().unlink()
        verify = self.run_cli("verify")
        self.assertIn(body.name.encode(), verify.stderr)
        self.assertIn(b"0 indexed response(s), 1 unindexed", verify.stdout)
        self.assertNotIn(b"private original", verify.stdout + verify.stderr)
        self.assertEqual(self.run_cli("verify", "--require-indexed", check=False).returncode, 1)
        self.run_hook(self.stop_payload("next", turn_id="next-turn"))
        self.assertEqual(sorted(p.name[:4] for p in body.parent.glob("*.md")), ["0001", "0002"])
        self.assertEqual(body.read_bytes(), b"private original")
        self.assertEqual(len(list(self.archive.glob("sessions/*/metadata/*.json"))), 1)

    def test_recovery_uses_one_metadata_scan_for_all_pending_sessions(self) -> None:
        for thread in ("first", "second"):
            self.run_hook(self.stop_payload(thread, session_id=thread))
            self.run_hook({"hook_event_name": "PostCompact", "session_id": thread, "turn_id": "pending"})
        with patch.object(infinity_archive, "load_records", wraps=infinity_archive.load_records) as load:
            context = infinity_codex.recovery_context(self.archive, {"session_id": "first"})
        self.assertEqual(load.call_count, 1)
        self.assertIn("Pending post-compaction marker for current session:", context)
        self.assertIn("Pending post-compaction marker for session second:", context)

    def test_verify_rejects_corrupt_metadata(self) -> None:
        self.run_hook(self.stop_payload("valid"))
        self.one_metadata().write_text("{not json", encoding="utf-8")
        verify = self.run_cli("verify", check=False)
        self.assertEqual(verify.returncode, 1)
        self.assertIn(b"Expecting property name", verify.stderr)

    def test_prune_is_dry_run_by_default_and_apply_is_explicit(self) -> None:
        self.run_hook(
            self.stop_payload("old"),
            now="2026-06-01T00:00:00Z",
        )
        preview = self.run_cli("prune", "--before", "2026-06-02", "--dry-run")
        self.assertIn(b"would delete", preview.stdout)
        self.assertTrue(self.one_response().exists())

        applied = self.run_cli("prune", "--before", "2026-06-02", "--apply")
        self.assertIn(b"mode=apply", applied.stdout)
        self.assertEqual(list(self.archive.glob("sessions/*/responses/*.md")), [])

    def test_annotate_plan_uses_logical_ids_and_preserves_mode(self) -> None:
        self.run_hook(self.stop_payload("decision"))
        logical = self.run_cli("latest-id").stdout.decode().strip()
        fd, name = tempfile.mkstemp(
            prefix="TMP_INFINITY_CODEX_PLAN_",
            suffix=".md",
            dir=EMDASH2_ROOT / "reports",
        )
        report = Path(name)
        try:
            os.close(fd)
            report.write_text(
                "# Temporary Plan\n\n"
                "Infinity-Codex-Origin: pending\n"
                "Infinity-Codex-Decision-Responses: none\n",
                encoding="utf-8",
            )
            os.chmod(report, 0o644)
            self.run_cli("annotate-plan", "--origin", logical, str(report))
            self.run_cli("annotate-plan", "--decision", logical, str(report))
            text = report.read_text(encoding="utf-8")
            self.assertIn(f"Infinity-Codex-Origin: {logical}", text)
            self.assertIn(f"Infinity-Codex-Decision-Responses: {logical}", text)
            self.assertEqual(stat.S_IMODE(report.stat().st_mode), 0o644)
        finally:
            report.unlink(missing_ok=True)

    def test_hook_configuration_has_expected_events(self) -> None:
        self.assertTrue(HOOKS.exists())
        self.assertFalse(LEGACY_HOOKS.exists())
        configuration = json.loads(HOOKS.read_text(encoding="utf-8"))
        hooks = configuration["hooks"]
        self.assertEqual(
            set(hooks), {"Stop", "SessionStart", "PostCompact", "UserPromptSubmit"}
        )
        self.assertEqual(hooks["SessionStart"][0]["matcher"], "resume|compact")
        self.assertEqual(hooks["PostCompact"][0]["matcher"], "manual|auto")
        for event in hooks.values():
            command = event[0]["hooks"][0]["command"]
            self.assertIn("scripts/infinity_codex.py", command)
            self.assertTrue(command.endswith(" hook"))
            self.assertIn("$PWD", command)
            self.assertIn("git rev-parse --show-toplevel", command)
            self.assertIn("$repo_root/scripts/infinity_codex.py", command)
            self.assertNotIn("emdash2/scripts/infinity_codex.py", command)
            self.assertNotIn(str(GIT_ROOT), command)

    def test_configured_stop_command_resolves_root_and_package_launches(self) -> None:
        configuration = json.loads(HOOKS.read_text(encoding="utf-8"))
        command = configuration["hooks"]["Stop"][0]["hooks"][0]["command"]
        environment = os.environ.copy()
        environment["INFINITY_CODEX_ARCHIVE_ROOT"] = str(self.archive)
        environment["INFINITY_CODEX_NOW"] = "2026-06-23T12:34:56Z"
        launches = [GIT_ROOT, EMDASH2_ROOT, EMDASH2_ROOT / "tests"]
        for index, launch in enumerate(launches, start=1):
            payload = self.stop_payload(
                f"launch {index}",
                turn_id=f"turn-launch-{index}",
            )
            payload["cwd"] = str(launch)
            result = subprocess.run(
                command,
                shell=True,
                cwd=launch,
                env=environment,
                input=json.dumps(payload).encode("utf-8"),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=False,
            )
            self.assertEqual(result.returncode, 0, result.stderr.decode())
            self.assertEqual(json.loads(result.stdout), {"continue": True})

        responses = sorted(self.archive.glob("sessions/*/responses/*.md"))
        self.assertEqual(
            [response.read_text(encoding="utf-8") for response in responses],
            ["launch 1", "launch 2", "launch 3"],
        )


if __name__ == "__main__":
    unittest.main()
