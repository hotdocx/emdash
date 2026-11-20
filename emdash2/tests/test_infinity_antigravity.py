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
        self.start(user())
        self.rows(user(), answer())
        for change in ({"fullyIdle": False}, {"fullyIdle": 1}, {"terminationReason": "ERROR"},
                       {"terminationReason": "MAX_INVOCATIONS"}, {"error": "private error"}):
            self.assertEqual(self.hook("Stop", **(self.stop | change)), ALLOW)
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
