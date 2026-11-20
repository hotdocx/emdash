#!/usr/bin/env python3
"""Shared local/CI gate selection, execution receipts and source-owned status."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from urllib.parse import unquote, urlsplit
import uuid

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "devops/gates.json"


def contract() -> dict:
    data = json.loads(CONTRACT.read_text())
    if data.get("version") != 1 or data.get("unknownPolicy") != "all-gates":
        raise ValueError("unsupported DevOps contract")
    for name, gate in data["gates"].items():
        if not re.fullmatch(r"[a-z][a-z-]+", name) or not 1 <= gate["timeoutSeconds"] <= 21600:
            raise ValueError("invalid gate identity or deadline")
        if not gate["commands"]:
            raise ValueError(f"required gate has no commands: {name}")
        for command in gate["commands"]:
            if not command or not all(isinstance(arg, str) and arg for arg in command):
                raise ValueError(f"invalid command in {name}")
    for rule in data["rules"]:
        if not set(rule["gates"]) <= set(data["gates"]):
            raise ValueError("rule names unknown gate")
    return data


def matches(path: str, pattern: str) -> bool:
    if pattern.endswith("/**"):
        return path.startswith(pattern[:-2])
    if not any(mark in pattern for mark in "*?["):
        return path == pattern
    # Relative pathlib patterns also match suffixes in an unrelated subtree.
    return PurePosixPath("/", path).match("/" + pattern)


def gate_row(name: str, gate: dict, reasons: list[str]) -> dict:
    # Include setup time within the six-hour Actions job limit.
    minutes = min(360, math.ceil(gate["timeoutSeconds"] / 60) + 10)
    return {"gate": name, **gate["requirements"], "minutes": minutes, "reasons": sorted(set(reasons))}


def select_gates(paths: list[str], data: dict | None = None, *, full: bool = False) -> dict:
    data = data or contract()
    policy_changes = [path for path in paths if any(matches(path, pattern) for pattern in data.get("fullValidationPaths", []))]
    full = full or bool(policy_changes)
    selected: dict[str, list[str]] = {}
    if full:
        reason = ["validation policy changed: " + path for path in policy_changes] or ["explicit full selection"]
        selected = {name: list(reason) for name in data["gates"]}
    else:
        for path in paths:
            matched = False
            for rule in data["rules"]:
                if any(matches(path, pattern) for pattern in rule["paths"]):
                    matched = True
                    for name in rule["gates"]:
                        selected.setdefault(name, []).append(path)
            if any(path.startswith(prefix) for prefix in data["semanticTypeScriptPrefixes"]) and path not in data["semanticTypeScriptExclusions"]:
                for name in ("conformance", "scale-conformance"):
                    selected.setdefault(name, []).append(path)
            if not matched:
                for name in data["gates"]:
                    selected.setdefault(name, []).append(f"unclassified path: {path}")
    selected.setdefault("docs", ["diff and changed-document hygiene"])
    for owner, covered in data["dominates"].items():
        if owner in selected:
            for name in covered:
                selected.pop(name, None)
    rows = [gate_row(name, gate, selected[name]) for name, gate in data["gates"].items() if name in selected]
    return {"schema": "emdash-gate-plan-v1", "paths": sorted(set(paths)), "include": rows}


def github_matrix(rows: list[dict]) -> str:
    # The summary job receives this matrix as a single environment variable.
    # Keep full explanations in the plan log, even for very large diffs.
    compact = []
    for row in rows:
        reasons = row["reasons"]
        if len(json.dumps(reasons)) > 2048:
            reasons = [f"{len(reasons)} selection reasons (see the plan log)"]
        compact.append({**row, "reasons": reasons})
    return json.dumps({"include": compact}, separators=(",", ":"))


def revision(name: str) -> str:
    return subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", name + "^{commit}"],
                                   cwd=ROOT, text=True, stderr=subprocess.PIPE).strip()


def changed_paths(base: str | None, head: str = "HEAD") -> list[str]:
    if base:
        tip = revision(head)
        if set(base) == {"0"}:
            arguments = ["git", "ls-tree", "-r", "--name-only", "-z", tip]
        else:
            arguments = ["git", "diff", "--no-renames", "--name-only", "-z", revision(base), tip, "--"]
        paths = set(subprocess.check_output(arguments, cwd=ROOT).decode().split("\0")) - {""}
        if tip == revision("HEAD"):
            paths.update(changed_paths(None))
        return sorted(paths)
    changed = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z", "HEAD", "--"], cwd=ROOT)
    untracked = subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard", "-z"], cwd=ROOT)
    return sorted(set((changed + untracked).decode().split("\0")) - {""})


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def gate_inputs(gate: dict) -> dict[str, str]:
    names = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT).decode().split("\0")
    return {name: digest(ROOT / name) for name in sorted(set(names))
            if name and (ROOT / name).is_file() and any(matches(name, pattern) for pattern in gate["inputs"])}


def markdown_links(content: str) -> list[str]:
    # Fences in lists and block quotes can be indented; a shorter run inside
    # the example cannot close its fence.
    prose = []
    fence = ""
    fence_depth = 0
    for line in content.splitlines():
        prefix = re.match(r"^(?: {0,3}>[ \t]?)*", line)[0]
        depth = prefix.count(">")
        if fence and depth < fence_depth:
            fence = ""
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line[len(prefix):])
        if fence:
            if depth == fence_depth and marker and marker[1].startswith(fence) and not marker[2].strip():
                fence = ""
        elif marker and (marker[1].startswith("~") or "`" not in marker[2]):
            fence = marker[1]
            fence_depth = depth
            prose.append("")
        else:
            prose.append(line)
    content = "\n".join(prose)
    # Code is opaque, including inside link labels. A placeholder retains
    # labels such as [`owner.ts`](owner.ts) while hiding F[x](y) examples.
    inline = re.compile(r"(?<!`)(`+)(?!`).*?(?<!`)\1(?!`)", re.S)
    content = "\n\n".join(inline.sub("CODE", paragraph) for paragraph in re.split(r"\n[ \t]*\n", content))
    # The book's math is opaque too: D[p](u) is application, not a link.
    # Keep placeholders so a mathematical link label still exposes its URL.
    content = re.sub(r"(?<!\\)\$\$.*?(?<!\\)\$\$", "MATH", content, flags=re.S)
    content = re.sub(r"(?<![\\$])\$(?![\s$])(?:\\.|[^\\$\n])*?(?<!\s)\$(?!\d)",
                     "MATH", content)
    return re.findall(r"(?<!!)\[[^\]\n]+\]\(([^\s)]+)\)", content)


def check_documents(paths: list[str]) -> int:
    if os.environ.get("EMDASH_DEVOPS_BASE"):
        subprocess.run(["git", "diff", "--check", os.environ["EMDASH_DEVOPS_BASE"],
                        os.environ["EMDASH_DEVOPS_HEAD"], "--"], cwd=ROOT, check=True)
    subprocess.run(["git", "diff", "--check"], cwd=ROOT, check=True)
    subprocess.run(["git", "diff", "--cached", "--check"], cwd=ROOT, check=True)
    issues = []
    count = 0
    for name in paths:
        path = ROOT / name
        if path.suffix != ".md" or not path.is_file():
            continue
        for target in markdown_links(path.read_text()):
            url = urlsplit(target.strip("<>"))
            if url.scheme or not url.path or url.netloc:
                continue
            resolved = path.parent / unquote(url.path)
            count += 1
            if not resolved.exists():
                issues.append(f"{name}: missing local link {target}")
    if any(name.startswith("emdash2/reports/") for name in paths):
        subprocess.run(["python3", "emdash2/scripts/lint_report_headers.py"], cwd=ROOT, check=True)
    if issues:
        print("\n".join(issues), file=sys.stderr)
        return 1
    print(f"Document hygiene passed: {count} local links in changed Markdown files.")
    return 0


def document_paths() -> list[str]:
    manifest = os.environ.get("EMDASH_DEVOPS_CHANGED_PATHS_FILE")
    if manifest:
        paths = json.loads(Path(manifest).read_text(encoding="utf-8"))
    elif "EMDASH_DEVOPS_CHANGED_PATHS" in os.environ:
        paths = json.loads(os.environ["EMDASH_DEVOPS_CHANGED_PATHS"])
        if paths is None:
            return changed_paths(None)
    else:
        return changed_paths(None)
    if not isinstance(paths, list) or not all(isinstance(path, str) for path in paths):
        raise ValueError("expected a JSON array of changed paths")
    return paths


def run_gate(name: str, paths: list[str]) -> dict:
    gate = contract()["gates"][name]
    inputs = gate_inputs(gate)
    run_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ") + "-" + uuid.uuid4().hex
    directory = ROOT / "emdash2/logs/devops"
    directory.mkdir(parents=True, exist_ok=True)
    log = directory / f"{name}-{run_id}.log"
    receipt_path = directory / f"{name}-{run_id}.json"
    started = time.monotonic()
    results = []
    with log.open("x") as stream, tempfile.NamedTemporaryFile(mode="w", encoding="utf-8") as manifest:
        json.dump(paths, manifest)
        manifest.flush()
        env = dict(os.environ, EMDASH_DEVOPS_CHANGED_PATHS_FILE=manifest.name)
        env.pop("EMDASH_DEVOPS_CHANGED_PATHS", None)
        for command in gate["commands"]:
            print(f"{name}: {' '.join(command)}; log {log}", flush=True)
            remaining = gate["timeoutSeconds"] - (time.monotonic() - started)
            try:
                process = subprocess.Popen(command, cwd=ROOT, env=env, stdout=stream,
                                           stderr=subprocess.STDOUT, start_new_session=True)
            except OSError as error:
                print(f"Unable to start {command[0]}: {error}", file=stream)
                results.append({"command": command, "exit": 127 if isinstance(error, FileNotFoundError) else 126})
                break
            try:
                code = process.wait(timeout=max(0.001, remaining))
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                code = 124 if isinstance(error, subprocess.TimeoutExpired) else 130
            results.append({"command": command, "exit": code})
            if code:
                break
    stable = inputs == gate_inputs(gate)
    succeeded = len(results) == len(gate["commands"]) and all(row["exit"] == 0 for row in results)
    outcome = "passed-fresh" if succeeded and stable else "inputs-changed" if succeeded else "failed"
    if any(row["exit"] == 124 for row in results):
        outcome = "timeout"
    elif any(row["exit"] == 130 for row in results):
        outcome = "cancelled"
    receipt = {"schema": "emdash-gate-receipt-v1", "gate": name, "id": run_id,
               "revision": revision("HEAD"), "inputs": inputs, "commands": results,
               "outcome": outcome, "wallSeconds": time.monotonic() - started,
               "log": str(log.relative_to(ROOT)), "logSha256": digest(log),
               "qualification": "operational gate evidence; mathematical/profile boundaries remain"}
    with receipt_path.open("x") as stream:
        json.dump(receipt, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(f"{name}: {outcome}; receipt {receipt_path}", flush=True)
    if outcome != "passed-fresh":
        print("\n".join(log.read_text(errors="replace").splitlines()[-60:]), file=sys.stderr)
    return receipt


def doctor(formal: bool = False, printing: bool = False) -> int:
    required = ["git", "python3", "node", "bash", "timeout", "prlimit", "flock", "nice"]
    if formal:
        required += ["lambdapi", "ocamlc", "opam"]
    if printing:
        required += ["qpdf", "pdfinfo", "pdftotext", "pdffonts", "pdftoppm"]
    report = {"schema": "emdash-doctor-v1", "tools": {name: shutil.which(name) for name in required},
              "packageManager": json.loads((ROOT / "package.json").read_text())["packageManager"],
              "packageManagerLauncher": shutil.which("corepack") or shutil.which("pnpm"),
              "workspaceInstalled": (ROOT / "node_modules").is_dir(),
              "guardPolicy": "per-invocation serial guard; 2GiB/90s default; named exceptions in emdash2/checks.json",
              "bookOwners": ["emdash2/book/book.json", "emdash2/book/expansion.json", "emdash2/book/evidence.json"]}
    versions = {"python": sys.version.split()[0]}
    if report["tools"]["node"]:
        versions["node"] = subprocess.check_output(["node", "--version"], text=True, timeout=5).strip()
    report["versions"] = versions
    failed = any(path is None for path in report["tools"].values())
    if not report["packageManagerLauncher"]:
        print("Install Corepack or pnpm to bootstrap the contributor workspace.", file=sys.stderr)
        failed = True
    if versions.get("node"):
        major, minor = map(int, versions["node"].lstrip("v").split(".")[:2])
        if (major, minor) < (22, 13):
            print("Contributor Node must be >=22.13.", file=sys.stderr)
            failed = True
    if formal and all(report["tools"][name] for name in ("git", "python3", "lambdapi", "ocamlc", "opam")):
        verified = subprocess.run(["python3", "scripts/verification-toolchain.py", "verify"], cwd=ROOT,
                                  capture_output=True, text=True, timeout=60)
        try:
            report["formalVerification"] = json.loads(verified.stdout)
        except ValueError:
            report["formalVerification"] = {"output": verified.stdout, "error": verified.stderr}
        failed = failed or verified.returncode != 0
    print(json.dumps(report, indent=2))
    return int(failed)


def status(claim: str | None) -> None:
    records = []
    for directory in (ROOT / "emdash2/logs/check-runs", ROOT / "emdash2/logs/devops"):
        for path in sorted(directory.glob("*.json"), reverse=True):
            try:
                item = json.loads(path.read_text())
            except (OSError, ValueError):
                continue
            records.append({**item, "receipt": str(path.relative_to(ROOT))})
    if claim:
        book = json.loads((ROOT / "emdash2/book/evidence.json").read_text())
        entry = book["claims"][claim]
        reviews = []
        for reviewer in entry.get("reviewers", []):
            found = next((item for item in records if (item.get("target") == reviewer["file"]
                          or reviewer["file"] in item.get("targets", []))
                          and item.get("packageRoot") == str(ROOT / "emdash2")), None)
            reviews.append({"target": reviewer["file"], "receipt": found.get("receipt") if found else None,
                            "recordedOutcome": found.get("outcome") if found else "not-run",
                            "note": "recorded execution only; revalidate inputs/profile before reuse"})
        print(json.dumps({"claim": claim, "bookEvidence": entry, "executions": reviews}, indent=2))
    else:
        print(json.dumps({"schema": "emdash-status-v1", "recent": [
            {key: row.get(key) for key in ("id", "kind", "gate", "target", "targets", "packageRoot", "outcome", "receipt")}
            for row in sorted(records, key=lambda row: row.get("id", ""), reverse=True)[:20]],
            "note": "Historical receipts, not a fresh validation or consistency certificate."}, indent=2))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    doctor_parser = sub.add_parser("doctor")
    doctor_parser.add_argument("--formal", action="store_true")
    doctor_parser.add_argument("--print", dest="printing", action="store_true")
    for action in ("plan", "check"):
        command = sub.add_parser(action)
        command.add_argument("--base")
        command.add_argument("--head", default="HEAD")
        command.add_argument("--full", action="store_true")
        command.add_argument("--paths", nargs="*")
        if action == "plan":
            command.add_argument("--github-output", action="store_true")
        else:
            command.add_argument("--gate", choices=tuple(contract()["gates"]))
            command.add_argument("--explain", action="store_true")
    sub.add_parser("targets")
    sub.add_parser("docs")
    status_parser = sub.add_parser("status")
    status_parser.add_argument("--claim")
    args = parser.parse_args()
    if args.action == "doctor":
        return doctor(args.formal, args.printing)
    if args.action == "targets":
        return subprocess.run(["python3", "emdash2/scripts/check_registry.py", "--list", "all"], cwd=ROOT).returncode
    if args.action == "status":
        status(args.claim)
        return 0
    if args.action == "docs":
        return check_documents(document_paths())
    if args.action == "check" and revision(args.head) != revision("HEAD"):
        parser.error("check executes the current checkout; --head must resolve to HEAD")
    if args.base and set(args.base) != {"0"}:
        os.environ["EMDASH_DEVOPS_BASE"] = revision(args.base)
        os.environ["EMDASH_DEVOPS_HEAD"] = revision(args.head)
    paths = args.paths if args.paths is not None else changed_paths(args.base, args.head)
    if args.action == "check" and args.gate:
        row = gate_row(args.gate, contract()["gates"][args.gate], ["explicit --gate"])
        plan = {"schema": "emdash-gate-plan-v1", "paths": sorted(set(paths)), "include": [row]}
    else:
        plan = select_gates(paths, full=args.full)
    if args.action == "plan" or args.explain:
        print(json.dumps(plan, indent=2))
        if args.action == "plan" and args.github_output:
            with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
                stream.write("matrix=" + github_matrix(plan["include"]) + "\n")
        return 0
    for row in plan["include"]:
        if run_gate(row["gate"], paths)["outcome"] != "passed-fresh":
            return 1
    return 0


if __name__ == "__main__":
    def interrupted(_signal, _frame):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, interrupted)
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"DevOps command failed: {error}", file=sys.stderr)
        raise SystemExit(2)
