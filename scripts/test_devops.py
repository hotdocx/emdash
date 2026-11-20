from __future__ import annotations

from contextlib import redirect_stdout, redirect_stderr
import importlib.util
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("emdash_devops", Path(__file__).with_name("devops.py"))
devops = importlib.util.module_from_spec(spec)
spec.loader.exec_module(devops)


class DevOpsTests(unittest.TestCase):
    def test_doctor_reports_package_manager_and_checks_independent_formal_tools(self):
        def executable(name):
            return None if name in {"corepack", "pnpm", "qpdf"} else f"/fixture/{name}"

        output = StringIO()
        checked = subprocess.CompletedProcess([], 0, '{"sourcePinMatches":true}', "")
        with (
            patch.object(shutil, "which", executable),
            patch.object(subprocess, "check_output", return_value="v24.11.1"),
            patch.object(subprocess, "run", return_value=checked),
            redirect_stdout(output), redirect_stderr(StringIO()),
        ):
            self.assertEqual(devops.doctor(formal=True, printing=True), 1)
        report = json.loads(output.getvalue())
        self.assertIsNone(report["packageManagerLauncher"])
        self.assertTrue(report["formalVerification"]["sourcePinMatches"])

    @unittest.skipUnless(shutil.which("node") and (devops.ROOT / "node_modules/ts-node/register").is_dir(),
                         "requires a bootstrapped contributor workspace")
    def test_math_launcher_reads_a_relative_input_from_an_external_workspace(self):
        with TemporaryDirectory() as directory:
            cwd = Path(directory)
            (cwd / "tsconfig.json").write_text('{"compilerOptions":{"invalidOption":true}}')
            cli = [str(devops.ROOT / "scripts/emdash"), "benchmark"]
            env = dict(os.environ, NODE_PATH="", TS_NODE_PROJECT="")
            reference = subprocess.run(cli + ["reference"], cwd=cwd, env=env, capture_output=True,
                                       text=True, timeout=60, check=True)
            report = json.loads(reference.stdout)
            # The benchmark's interchange format is compact UTF-8 JSON with one final newline.
            run = json.dumps(report["run"], ensure_ascii=False, separators=(",", ":")) + "\n"
            (cwd / "local run.json").write_text(run, encoding="utf-8")
            evaluated = subprocess.run(cli + ["evaluate", "--run-file", "local run.json"], cwd=cwd,
                                       env=env, capture_output=True, text=True, timeout=60)
            self.assertEqual(evaluated.returncode, 0, evaluated.stderr)
            self.assertEqual(json.loads(evaluated.stdout), report)

    def test_document_links_preserve_code_labels_but_ignore_inline_math_code(self):
        self.assertEqual(devops.markdown_links(
            '[`owner.ts`](owner.ts) and `F[x](y)`\n```text\n[example](missing)\n```\n[guide](guide.md)'
        ), ['owner.ts', 'guide.md'])

    def test_document_links_ignore_math_but_keep_real_links_and_prices(self):
        self.assertEqual(devops.markdown_links(
            r'$E[p](u)$ and [$F[x](y)$](math.md)' + '\n'
            '$$\nD[p](u)\\longrightarrow E[q](v)\n$$\n'
            r'Costs \$5 [guide](guide.md); $5 and $7 [missing](missing.md).' + '\n'
            '$unclosed [still checked](unclosed.md)'
        ), ['math.md', 'guide.md', 'missing.md', 'unclosed.md'])

    def test_document_links_respect_list_and_quote_fences_and_exact_code_delimiters(self):
        self.assertEqual(devops.markdown_links(
            "1. Example\n\n   ````text\n   ```\n> ````\n   D[p](u)\n   ````\n"
            "> ~~~\n> [example](hidden.md)\n\n"
            "See [the guide](guide.md) and [``a ` b``](owner.ts).\n\n"
            "An unmatched ` stays literal.\n\nSee[license](LICENSE)."
        ), ["guide.md", "owner.ts", "LICENSE"])

    def gates(self, *paths):
        return {row["gate"] for row in devops.select_gates(list(paths))["include"]}

    def test_agent_hook_and_plugin_definitions_select_their_tooling_checks(self):
        tooling = devops.contract()["gates"]["tooling"]["inputs"]
        for path in (".agents/hooks.json", ".codex/hooks.json", "plugins/emdash/mcp_config.json",
                     "plugins/emdash/codex-mcp.json", "plugins/emdash/.antigravity-plugin/plugin.json"):
            with self.subTest(path=path):
                self.assertEqual(self.gates(path), {"tooling", "docs"})
                self.assertTrue(any(devops.matches(path, pattern) for pattern in tooling))

    def test_document_changes_do_not_select_semantic_or_render_aggregates(self):
        self.assertEqual(self.gates("docs/review.md", "README.md"), {"docs"})
        self.assertEqual(self.gates(".cursorrules", ".rgignore"), {"docs"})

    def test_nested_lp_and_semantic_typescript_changes_widen_validation(self):
        self.assertTrue({"formal", "conformance", "scale-conformance"} <= self.gates("emdash2/examples/example.lp"))
        self.assertNotIn("formal-smoke", self.gates("emdash2/emdash3_2.lp"))
        self.assertTrue({"typescript", "package", "reviewer", "conformance", "scale-conformance"}
                        <= self.gates("src/v3_2/checker.ts"))

    def test_runner_and_print_changes_preserve_their_own_boundaries(self):
        self.assertIn("formal-smoke", self.gates("emdash2/scripts/check_registry.py"))
        self.assertNotIn("formal", self.gates("emdash2/scripts/check_registry.py"))
        self.assertEqual(self.gates("emdash2/book/chapters/01-introduction.md"), {"docs", "book"})
        self.assertEqual(self.gates("emdash2/print/src/App.tsx"), {"docs", "print"})

    def test_unknown_paths_fail_closed_into_full_selection(self):
        expected = {row["gate"] for row in devops.select_gates([], full=True)["include"]}
        self.assertEqual(self.gates("new-system/engine.rs"), expected)

    def test_validation_policy_changes_cannot_reuse_a_narrow_gate_set(self):
        expected = {row["gate"] for row in devops.select_gates([], full=True)["include"]}
        for name in ("devops/gates.json", "scripts/devops.py", ".github/workflows/validate.yml"):
            with self.subTest(name=name):
                self.assertEqual(self.gates(name), expected)

    def test_tooling_receipts_fingerprint_the_publication_policy_under_test(self):
        inputs = devops.gate_inputs(devops.contract()["gates"]["tooling"])
        for name in (".github/scripts/validation_artifacts.py", ".github/workflows/validate.yml",
                     ".github/workflows/pages.yml"):
            self.assertIn(name, inputs)

    def test_no_basename_aliasing_or_duplicate_commands(self):
        self.assertFalse(devops.matches("vendor/package.json", "package.json"))
        self.assertFalse(devops.matches("emdash2/audits/private.lp", "emdash2/*.lp"))
        self.assertFalse(devops.matches("vendor/emdash2/AGENTS.md", "emdash2/AGENTS.md"))
        self.assertEqual(self.gates("vendor/emdash2/AGENTS.md"), self.gates("new-system/engine.rs"))
        plan = devops.select_gates(["package.json", "package.json", "src/v3_2/probe.ts"])
        names = [row["gate"] for row in plan["include"]]
        self.assertEqual(len(names), len(set(names)))

    def test_empty_required_gate_is_invalid(self):
        data = devops.contract()
        data["gates"]["docs"]["commands"] = []
        with patch.object(devops.json, "loads", return_value=data), self.assertRaisesRegex(ValueError, "no commands"):
            devops.contract()

    def test_github_matrix_bounds_transport_and_retains_the_full_local_reasons(self):
        small = devops.select_gates(["README.md"])["include"]
        self.assertEqual(json.loads(devops.github_matrix(small))["include"], small)
        paths = [f"new/{n}-unclassified.md" for n in range(1500)]
        rows = devops.select_gates(paths)["include"]
        serialized = devops.github_matrix(rows)
        self.assertLess(len(serialized.encode()), 64 * 1024)
        for full, compact in zip(rows, json.loads(serialized)["include"], strict=True):
            self.assertEqual(compact, {**full, "reasons": compact["reasons"]})
            self.assertIn(str(len(paths)), compact["reasons"][0])
            self.assertIn("unclassified path: " + paths[-1], full["reasons"])

    def test_explicit_gate_explanation_matches_the_requested_execution(self):
        output = StringIO()
        with patch.object(sys, "argv", ["devops", "check", "--gate", "formal-smoke", "--explain",
                                        "--paths", "README.md"]), redirect_stdout(output):
            self.assertEqual(devops.main(), 0)
        self.assertEqual([row["gate"] for row in json.loads(output.getvalue())["include"]], ["formal-smoke"])

    def test_zero_base_uses_the_requested_tree_and_only_current_checkout_changes(self):
        with TemporaryDirectory() as directory, patch.object(devops, "ROOT", Path(directory)):
            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                     "-c", "commit.gpgsign=false", *args], cwd=directory, text=True
                ).strip()
            git("init", "--quiet")
            (Path(directory) / "first.md").touch()
            git("add", "first.md")
            git("commit", "--quiet", "-m", "first")
            first = git("rev-parse", "HEAD")
            git("mv", "first.md", "second.md")
            git("commit", "--quiet", "-m", "second")
            (Path(directory) / "local.md").touch()
            self.assertEqual(devops.changed_paths("0" * 40, first), ["first.md"])
            self.assertEqual(devops.changed_paths("0" * 40), ["local.md", "second.md"])

    def test_documents_keep_explicit_empty_and_legacy_inline_paths(self):
        with patch.dict(os.environ, {"EMDASH_DEVOPS_CHANGED_PATHS": "[]"}, clear=True), \
                patch.object(devops, "changed_paths", side_effect=AssertionError("unexpected rediscovery")):
            self.assertEqual(devops.document_paths(), [])
            os.environ["EMDASH_DEVOPS_CHANGED_PATHS"] = '["docs/with spaces.md"]'
            self.assertEqual(devops.document_paths(), ["docs/with spaces.md"])
        with patch.dict(os.environ, {"EMDASH_DEVOPS_CHANGED_PATHS": "null"}, clear=True), \
                patch.object(devops, "changed_paths", return_value=["README.md"]):
            self.assertEqual(devops.document_paths(), ["README.md"])

    def test_large_path_set_reaches_child_and_temporary_manifest_is_removed(self):
        paths = ["docs/line\nbreak.md", *[f"docs/{n:04d}-" + "x" * 80 for n in range(2200)]]
        with TemporaryDirectory() as directory:
            script_dir = str(Path(devops.__file__).parent)
            child = (f"import sys; sys.path.insert(0, {script_dir!r}); import devops, json, os; "
                     "print(os.environ['EMDASH_DEVOPS_CHANGED_PATHS_FILE']); print(json.dumps(devops.document_paths()))")
            gate = {"commands": [[sys.executable, "-c", child]], "timeoutSeconds": 5}
            with (
                patch.object(devops, "ROOT", Path(directory)),
                patch.object(devops, "contract", return_value={"gates": {"fixture": gate}}),
                patch.object(devops, "gate_inputs", return_value={}),
                patch.object(devops, "revision", return_value="test"),
                redirect_stdout(StringIO()),
            ):
                receipt = devops.run_gate("fixture", paths)
            self.assertEqual(receipt["outcome"], "passed-fresh")
            filename, received = (Path(directory) / receipt["log"]).read_text().splitlines()
            self.assertEqual(json.loads(received), paths)
            self.assertFalse(Path(filename).exists())

    def test_failed_gate_stops_and_persists_failure(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            marker = root / "must-not-run"
            gate = {"commands": [[sys.executable, "-c", "raise SystemExit(7)"],
                                 [sys.executable, "-c", f"open({str(marker)!r}, 'w').close()"]],
                    "inputs": [], "timeoutSeconds": 5}
            with patch.object(devops, "ROOT", root), patch.object(devops, "contract", return_value={"gates": {"fixture": gate}}), \
                 patch.object(devops, "gate_inputs", return_value={}), patch.object(devops, "revision", return_value="baseline"), \
                 redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                receipt = devops.run_gate("fixture", [])
            self.assertFalse(marker.exists())
            self.assertEqual(receipt["outcome"], "failed")
            self.assertEqual(len(receipt["commands"]), 1)
            saved = next((root / "emdash2/logs/devops").glob("*.json"))
            self.assertEqual(json.loads(saved.read_text())["commands"][0]["exit"], 7)

    def test_missing_command_still_leaves_a_failure_receipt(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            gate = {"commands": [[str(root / "missing")]], "timeoutSeconds": 5}
            with (
                patch.object(devops, "ROOT", root),
                patch.object(devops, "contract", return_value={"gates": {"fixture": gate}}),
                patch.object(devops, "gate_inputs", return_value={}),
                patch.object(devops, "revision", return_value="test"),
                redirect_stdout(StringIO()), redirect_stderr(StringIO()),
            ):
                receipt = devops.run_gate("fixture", [])
            self.assertEqual(receipt["outcome"], "failed")
            self.assertEqual(receipt["commands"][0]["exit"], 127)
            self.assertIn("Unable to start", (root / receipt["log"]).read_text())

    def test_success_with_changed_inputs_is_not_passed(self):
        with TemporaryDirectory() as directory:
            gate = {"commands": [[sys.executable, "-c", "pass"]], "timeoutSeconds": 5}
            with patch.object(devops, "ROOT", Path(directory)), patch.object(devops, "contract", return_value={"gates": {"fixture": gate}}), \
                 patch.object(devops, "gate_inputs", side_effect=[{"input": "before"}, {"input": "after"}]), \
                 patch.object(devops, "revision", return_value="baseline"), redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(devops.run_gate("fixture", [])["outcome"], "inputs-changed")

    @unittest.skipUnless(sys.platform == "linux" and shutil.which("node"), "Linux/Node process-group check")
    def test_deadline_stops_reporter_and_busy_test_worker_without_claiming_success(self):
        reporter = Path(__file__).with_name("test-progress.mjs").resolve()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            worker_pid = root / "worker.pid"
            fixture = root / "busy.mjs"
            fixture.write_text(
                "import test from 'node:test'; import { writeFileSync } from 'node:fs';\n"
                "test('busy worker', () => {\n"
                f"writeFileSync({json.dumps(str(worker_pid))}, String(process.pid));\n"
                "while (true) {}\n});\n"
            )
            gate = {"commands": [[shutil.which("node"), "--test", "--test-reporter=" + str(reporter), str(fixture)]],
                    "timeoutSeconds": 1}
            with patch.object(devops, "ROOT", root), patch.object(devops, "contract", return_value={"gates": {"fixture": gate}}), \
                 patch.object(devops, "gate_inputs", return_value={}), patch.object(devops, "revision", return_value="baseline"), \
                 patch.dict(devops.os.environ, {"EMDASH_TEST_PROGRESS_INTERVAL_MS": "50"}), \
                 redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                receipt = devops.run_gate("fixture", [])
            self.assertEqual(receipt["outcome"], "timeout")
            self.assertEqual(receipt["commands"][0]["exit"], 124)
            self.assertIn("[progress] parent alive", (root / receipt["log"]).read_text())
            pid = int(worker_pid.read_text())
            state = Path(f"/proc/{pid}/stat")
            try:
                self.assertEqual(state.read_text().split()[2], "Z", "worker still running")
            except FileNotFoundError:
                pass  # The exited worker has already been reaped.


if __name__ == "__main__":
    unittest.main()
