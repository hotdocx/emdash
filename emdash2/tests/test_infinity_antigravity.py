from __future__ import annotations

import concurrent.futures
import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

GIT_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(GIT_ROOT / "scripts"))
import infinity_antigravity as agy
import infinity_archive as archive

SESSION = "eb26714c-6db3-4868-b2f2-8e90a9c40a67"
ALLOW = {"decision": "allow"}


def user(index=0):
    return {"step_index": index, "source": "USER_EXPLICIT", "type": "USER_INPUT",
            "status": "DONE", "content": "private user prompt"}


def answer(index=1, text="α → β\n\n"):
    return {"step_index": index, "source": "MODEL", "type": "PLANNER_RESPONSE", "status": "DONE",
            "content": text, "thinking": "private reasoning"}


class InfinityAntigravityTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.temp = Path(tmp.name)
        self.root = self.temp / "archive"
        self.brain = self.temp / "brain"
        self.path = self.brain / SESSION / ".system_generated/logs/transcript_full.jsonl"
        self.path.parent.mkdir(parents=True)
        self.payload = {"conversationId": SESSION, "workspacePaths": [str(GIT_ROOT / "emdash2")],
                        "modelName": "test-model", "transcriptPath": str(self.path),
                        "lastUserInput": "private user prompt"}
        self.stop = {"fullyIdle": True, "terminationReason": "NO_TOOL_CALL",
                     "executionNum": 0, "error": ""}

    def rows(self, *rows):
        self.path.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")

    def hook(self, event, **fields):
        return agy.handle_event(self.root, event, self.payload | fields, brain=self.brain)

    def start(self, *rows):
        self.rows(*rows)
        return self.hook("PreInvocation", invocationNum=0, initialNumSteps=len(rows))

    def cli(self, *args, provider="antigravity", check=True):
        return subprocess.run(
            [sys.executable, str(GIT_ROOT / f"scripts/infinity_{provider}.py"),
             "--archive-root", str(self.root), *args],
            check=check, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )

    def test_fresh_resumed_and_replayed_turns_keep_only_completed_text(self):
        self.assertNotEqual(archive.ANTIGRAVITY.archive_root(), archive.CODEX.archive_root())
        pointers = self.start(user())["injectSteps"][0]["ephemeralMessage"]
        for pointer in (str(self.root), "ai-responses", "AGENT_COLLABORATION.md"):
            self.assertIn(pointer, pointers)
        self.assertEqual(self.hook("PreInvocation", invocationNum=1), {})
        self.rows(user(), answer())
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            futures = [pool.submit(self.hook, "Stop", **self.stop) for _ in range(3)]
            self.assertEqual([job.result() for job in futures], [ALLOW] * 3)
        logical = f"infinity-antigravity:{SESSION}:step-1"
        self.assertEqual(self.cli("latest-id").stdout.decode().strip(), logical)
        self.assertEqual(self.cli("show", logical).stdout, "α → β\n\n".encode())
        # executionNum restarts at zero. A different transcript step with identical
        # text represents a new user turn, including after a process restart.
        self.start(user(), answer(), user(2))
        with self.assertRaisesRegex(archive.ArchiveError, "this turn"):
            self.hook("Stop", **self.stop)
        tool = {"step_index": 3, "source": "MODEL", "type": "RUN_COMMAND", "content": "private tool output"}
        self.rows(user(), answer(), user(2), tool, answer(4))
        self.assertEqual(self.hook("Stop", **self.stop), ALLOW)
        self.assertEqual(len(self.cli("list").stdout.splitlines()), 2)
        self.assertEqual(self.cli("latest-id", "--session", SESSION).stdout.decode().strip(),
                         f"infinity-antigravity:{SESSION}:step-4")
        self.cli("verify")
        self.cli("reindex")
        self.assertIn("Infinity Antigravity", (self.root / "INDEX.md").read_text())
        for p in self.root.rglob("*"):
            if p.is_file():
                self.assertEqual(stat.S_IMODE(p.stat().st_mode), 0o600)
                self.assertNotIn(b"private ", p.read_bytes())
        wrong = logical.replace("antigravity", "codex")
        self.assertNotEqual(self.cli("resolve", wrong, check=False).returncode, 0)
        self.assertNotEqual(self.cli("resolve", logical, provider="codex", check=False).returncode, 0)
        self.assertNotEqual(self.cli("prune", "--before", "2099-01-01", "--apply",
                                     provider="codex", check=False).returncode, 0)
        self.assertEqual(len(self.cli("list").stdout.splitlines()), 2)
        (self.root / ".provider").unlink()
        self.assertNotEqual(self.cli("reindex", provider="codex", check=False).returncode, 0)
        self.cli("verify")

    def test_incomplete_unknown_stale_and_conflicting_responses(self):
        for change in ({"fullyIdle": False}, {"fullyIdle": 1}, {"terminationReason": "ERROR"},
                       {"terminationReason": "MAX_INVOCATIONS"}, {"error": "private error"}):
            self.start(user())
            self.rows(user(), answer())
            self.assertEqual(self.hook("Stop", **(self.stop | change)), ALLOW)
        self.start(user())
        for change in ({"status": "RUNNING"}, {"source": "SYSTEM"}, {"type": "OTHER"},
                       {"truncated_fields": ["content"]}, {"tool_calls": ["tool"]}, {"content": ""}):
            self.rows(user(), answer() | change)
            with self.assertRaises(archive.ArchiveError):
                self.hook("Stop", **self.stop)
        with self.path.open("ab") as handle:
            handle.write(b'{"step_index":')
        with self.assertRaises(ValueError):
            self.hook("Stop", **self.stop)
        self.assertEqual(self.cli("list").stdout, b"")
        self.rows(user(), answer())
        self.hook("Stop", **(self.stop | {"terminationReason": "model_stop"}))
        self.rows(user(), answer(text="different"))
        with self.assertRaises(archive.ArchiveConflict):
            self.hook("Stop", **self.stop)
        self.assertEqual(len(list((self.root / "diagnostics").glob("*.json"))), 1)
        self.assertEqual(self.cli("show", self.cli("latest-id").stdout.decode().strip()).stdout,
                         "α → β\n\n".encode())
        self.start(user(), answer(), user(2))
        self.rows(user(), answer())
        with self.assertRaisesRegex(archive.ArchiveError, "this turn"):
            self.hook("Stop", **self.stop)
        # A stale snapshot during the next PreInvocation cannot re-arm an old floor.
        self.rows(user())
        self.assertEqual(self.hook("PreInvocation", invocationNum=0, initialNumSteps=3), {})
        self.rows(user(), answer(4))
        self.assertEqual(self.hook("Stop", **self.stop), ALLOW)
        self.assertEqual(len(self.cli("list").stdout.splitlines()), 1)

    def test_background_wakeups_archive_only_the_main_agents_final(self):
        # agy may run PreInvocation before publishing the task notification,
        # after it, or while the hook's supplied count still precedes it.
        for notification_visible, floor in ((False, 4), (True, 5), (True, 4)):
            with self.subTest(notification_visible=notification_visible, floor=floor):
                self.root = self.temp / f"archive-{notification_visible}-{floor}"
                self.start(user())
                before = [user(), answer(1) | {"tool_calls": ["tool"]},
                          {"step_index": 2, "source": "MODEL", "type": "GENERIC", "status": "RUNNING"},
                          answer(3, "private progress")]
                notification = {"step_index": 4, "source": "SYSTEM", "type": "SYSTEM_MESSAGE",
                                "status": "DONE", "content": "private task result"}
                self.rows(*before)
                non_idle = self.stop | {"fullyIdle": False}
                self.assertEqual(self.hook("Stop", **non_idle), ALLOW)
                self.assertEqual(self.hook("Stop", **non_idle), ALLOW)
                # A repeated Stop before resumption cannot publish that progress.
                self.assertEqual(self.hook("Stop", **self.stop), ALLOW)
                self.assertEqual(self.cli("list").stdout, b"")
                if notification_visible:
                    self.rows(*before, notification)
                for _ in range(2):
                    self.assertEqual(self.hook("PreInvocation", invocationNum=0, initialNumSteps=floor), {})
                self.assertEqual(self.hook("Stop", **non_idle), ALLOW)
                # A second wake-up can cross another process lifetime and another task result.
                before += [notification, answer(5, "private progress again")]
                self.rows(*before)
                self.hook("Stop", **non_idle)
                self.hook("PreInvocation", invocationNum=0, initialNumSteps=6)
                self.rows(*before, notification | {"step_index": 6}, answer(7, "final without a goal marker\n"))
                self.assertEqual(self.hook("Stop", **self.stop), ALLOW)
                self.assertEqual(self.hook("Stop", **self.stop), ALLOW)
                self.assertEqual(self.cli("show", f"infinity-antigravity:{SESSION}:step-7").stdout,
                                 b"final without a goal marker\n")
                self.assertEqual(len(self.cli("list").stdout.splitlines()), 1)
                events = [json.loads(line) for line in (self.root / "events.jsonl").read_bytes().splitlines()]
                self.assertTrue(any(e["status"] == "waiting_for_completion" and
                                    e["details"]["fullyIdle"] is False for e in events))
                self.assertTrue(any(e["status"] == "continuation_armed" and
                                    e["details"]["initialNumSteps"] == floor for e in events))
                self.assertEqual(events[-1]["details"]["terminationReason"], "NO_TOOL_CALL")
                self.assertEqual(events[-1]["status"], "already_archived")
                for p in self.root.rglob("*"):
                    if p.is_file():
                        self.assertNotIn(b"private ", p.read_bytes())

    def test_interruption_does_not_authorize_later_system_only_output(self):
        message = answer(1, "waiting")
        wake = {"step_index": 2, "source": "SYSTEM", "type": "SYSTEM_MESSAGE", "status": "DONE"}
        for name, failure in (
            ("closed_without_stop", None), ("quota", {"terminationReason": "ERROR", "error": "private quota error"}),
            ("cancelled", {"terminationReason": "USER_CANCELED"}), ("limit", {"terminationReason": "MAX_INVOCATIONS"}),
        ):
            with self.subTest(name=name):
                self.root = self.temp / name
                self.start(user())
                self.rows(user(), message)
                if failure is not None:
                    self.hook("Stop", **(self.stop | {"fullyIdle": False}))
                    self.hook("Stop", **(self.stop | failure))
                self.rows(user(), message, wake)
                self.hook("PreInvocation", invocationNum=0, initialNumSteps=3)
                unconfirmed = answer(3, "<!-- GOAL_COMPLETE -->")
                self.rows(user(), message, wake, unconfirmed)
                self.hook("Stop", **self.stop)
                self.assertEqual(self.cli("list").stdout, b"")
                self.assertNotIn(b"private quota error", (self.root / "events.jsonl").read_bytes())
                self.assertIn("injectSteps", self.start(user(), message, wake, unconfirmed, user(4)))
                self.rows(user(), message, wake, unconfirmed, user(4), answer(5, "resumed"))
                self.hook("Stop", **self.stop)
                self.assertEqual(self.cli("show", f"infinity-antigravity:{SESSION}:step-5").stdout, b"resumed")

    def test_replaced_or_unrelated_transcript_cannot_inherit_a_pending_turn(self):
        prior = answer(1, "intermediate")
        wake = {"step_index": 2, "source": "SYSTEM", "type": "SYSTEM_MESSAGE", "status": "DONE"}
        for suffix in ([answer(1, "changed"), wake], [prior, wake | {"step_index": 3}],
                       [prior, wake | {"source": "MODEL"}], [prior, user(2) | {"source": "USER_IMPLICIT"}]):
            self.start(user())
            self.rows(user(), prior)
            self.hook("Stop", **(self.stop | {"fullyIdle": False}))
            self.rows(user(), *suffix)
            self.hook("PreInvocation", invocationNum=0, initialNumSteps=suffix[-1]["step_index"] + 1)
            self.rows(user(), *suffix, answer(4))
            self.hook("Stop", **self.stop)
            self.assertEqual(self.cli("list").stdout, b"")

    def test_failed_publication_can_retry_and_a_published_turn_does_not_reopen(self):
        self.start(user())
        self.rows(user(), answer())
        with patch.object(agy, "archive_response_unlocked", side_effect=OSError("storage unavailable")):
            with self.assertRaises(OSError):
                self.hook("Stop", **self.stop)
        self.assertNotIn("selected_step", archive.load_json(self.root / "state" / f"{SESSION}.json"))
        self.hook("Stop", **self.stop)
        self.rows(user(), answer(), answer(2, "unrelated output"))
        self.hook("Stop", **(self.stop | {"fullyIdle": False}))
        self.hook("Stop", **self.stop)
        self.assertEqual(len(self.cli("list").stdout.splitlines()), 1)
        self.assertEqual(self.cli("latest-id").stdout.decode().strip(), f"infinity-antigravity:{SESSION}:step-1")

    def test_scope_paths_and_explicit_user_turns(self):
        self.rows(user())
        other = self.temp / "transcript.jsonl"
        other.write_bytes(self.path.read_bytes())
        self.assertEqual(self.hook("PreInvocation", invocationNum=0, initialNumSteps=1,
                                   transcriptPath=str(other)), {})
        self.assertFalse(self.root.exists())
        for path in (self.path.parent / "other.jsonl", self.brain / "other" / self.path.name):
            with self.assertRaisesRegex(archive.ArchiveError, "does not belong"):
                self.hook("PreInvocation", invocationNum=0, initialNumSteps=1, transcriptPath=str(path))
        self.path.unlink()
        self.path.symlink_to(other)
        with self.assertRaisesRegex(archive.ArchiveError, "does not belong"):
            self.hook("PreInvocation", invocationNum=0, initialNumSteps=1)
        self.path.unlink()
        self.path = self.path.with_name("transcript.jsonl")
        self.payload["transcriptPath"] = str(self.path)
        self.assertEqual(self.start(user() | {"source": "SYSTEM"}), {})
        self.rows(user(), answer())
        self.assertEqual(self.hook("Stop", **self.stop), ALLOW)
        self.assertEqual(self.cli("list").stdout, b"")
        self.assertEqual(self.hook("PreInvocation", invocationNum=0, initialNumSteps=1,
                                   workspacePaths=[str(GIT_ROOT), "/elsewhere"]), {})
        system = {"step_index": 1, "source": "SYSTEM", "type": "SYSTEM_MESSAGE"}
        self.assertIn("injectSteps", self.start(user(), system))

    def test_tail_across_blocks_and_bound(self):
        long = answer(text="λ" * 70000)
        buf = b"\n".join(json.dumps(row).encode() for row in [user(), long]) + b"\n"
        self.assertEqual(list(agy.recent_steps(io.BytesIO(buf))), [long, user()])
        with patch.object(agy, "TAIL_LIMIT", 100):
            with self.assertRaisesRegex(archive.ArchiveError, "capture limit"):
                next(agy.recent_steps(io.BytesIO(buf)))

    def test_native_hook_commands_and_fail_open_protocol(self):
        config = GIT_ROOT / ".agents/hooks.json"
        hooks = json.loads(config.read_text())["infinity-antigravity"]
        self.assertEqual(set(hooks), set(agy.EVENTS))
        self.assertFalse((GIT_ROOT / "emdash2/.agents/hooks.json").exists())
        for event, handlers in hooks.items():
            self.assertEqual(len(handlers), 1)
            p = subprocess.run(handlers[0]["command"], cwd=config.parent, shell=True,
                               env=os.environ | {"INFINITY_ANTIGRAVITY_ARCHIVE_ROOT": str(self.root)},
                               input=b"broken json", stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
            self.assertEqual(json.loads(p.stdout), ALLOW if event == "Stop" else {})
            self.assertIn(b"Infinity Antigravity", p.stderr)
        self.assertFalse(self.root.exists())

    def test_both_plugin_manifests_launch_the_same_mcp_runtime(self):
        plugin = GIT_ROOT / "plugins/emdash"
        codex = json.loads((plugin / ".codex-plugin/plugin.json").read_text())
        google = json.loads((plugin / ".antigravity-plugin/plugin.json").read_text())
        self.assertEqual(codex["name"], google["name"])
        launcher = plugin / "scripts/start-mcp.mjs"
        self.assertTrue(launcher.is_file())
        for config in (codex["mcpServers"], "mcp_config.json"):
            server = json.loads((plugin / config).read_text())["mcpServers"]["emdash-local"]
            self.assertEqual(server["command"], "node")
            script, = server["args"]
            self.assertEqual((plugin / script.replace("${PLUGIN_ROOT}/", "")).resolve(), launcher)
        ignored = subprocess.run(
            ["git", "check-ignore", "-q", "emdash2/tmp/ai-responses-antigravity/INDEX.md"],
            cwd=GIT_ROOT,
        )
        self.assertEqual(ignored.returncode, 0)

    def test_cross_provider_decisions_and_legacy_report(self):
        self.start(user())
        self.rows(user(), answer())
        self.hook("Stop", **self.stop)
        agy_id = self.cli("latest-id").stdout.decode().strip()
        codex_root = self.temp / "codex"
        rec, _ = archive.archive_response(codex_root, archive.CODEX, session_id=SESSION,
                                          turn_id="turn", message="decision", model="", cwd="")
        reports = self.temp / "reports"
        reports.mkdir(mode=0o755)
        report = reports / "plan.md"
        example = "\n## Quoted example\n\nInfinity-Codex-Origin: historical example\n"
        report.write_text(f"# Plan\n\nInfinity-Codex-Origin: {rec['logical_id']}\n"
                          "Infinity-Codex-Decision-Responses: none\n" + example)
        mode = reports.stat().st_mode
        with patch.object(archive, "EMDASH2_ROOT", self.temp):
            archive.command_annotate_plan(self.root, archive.ANTIGRAVITY, report=report, value=agy_id, mode="decision")
            archive.command_annotate_plan(codex_root, archive.CODEX, report=report, value=rec["logical_id"], mode="decision")
        text = report.read_text()
        self.assertIn(f"Infinity-Origin: {rec['logical_id']}", text)
        self.assertIn(f"Infinity-Decision-Responses: {agy_id}, {rec['logical_id']}", text)
        self.assertTrue(text.endswith(example))
        self.assertEqual(reports.stat().st_mode, mode)


if __name__ == "__main__":
    unittest.main()
