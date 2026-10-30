#!/usr/bin/env python3
"""Replay the actual native higher-Hom action and its pending comparisons."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
ROOT = HERE.parents[3]
REPO = ROOT.parent
sys.path.insert(0, str(ROOT / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]),
                        default=record.get("selectedMode", "qualification"))
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    for source, expected in record["parentInputs"].items():
        if digest(PARENT / source) != expected:
            raise SystemExit(f"actual-Hom parent drift: {source}")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"actual-Hom artifact drift: {source}")
    # Reuse the qualified owner assembly; no copied core or duplicate patches.
    output = subprocess.check_output([
        sys.executable, str(PARENT / "replay.py"), "--mode",
        record["parentMode"], "--assemble-only",
    ], cwd=REPO, text=True)
    prefix = f"Exact simplex {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines()
               if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot identify the verified parent package")
    package = Path(matches[0])
    programs = {**record["programs"], **mode.get("programOverrides", {})}
    for target, source in programs.items():
        # Keep exact receipt whitespace while tracked fragments stay tidy.
        suffix = record.get("artifactSuffixes", {}).get(source, "").encode()
        (package / target).write_bytes((HERE / source).read_bytes() + suffix)
    operations = mode.get("ownerOperations")
    if operations is None:
        operations = [{"kind": "insert", **item}
                      for item in mode.get("ownerInsertions", [])]
    for operation in operations:
        target = package / operation["owner"]
        if digest(target) != operation["parentSha256"]:
            raise SystemExit(f"actual-Hom operation parent drift: {operation['owner']}")
        content = target.read_text()
        if operation["kind"] == "replace":
            edits = json.loads((HERE / operation["editFile"]).read_text())
            edit = edits[operation["editIndex"]]
            if edit["owner"] != operation["owner"] or edit["parentSha256"] != operation["parentSha256"]:
                raise SystemExit("actual-Hom edit metadata differs from its operation")
            if content.count(edit["old"]) != 1:
                raise SystemExit("actual-Hom replacement source is not unique")
            target.write_text(content.replace(edit["old"], edit["new"], 1))
            continue
        if operation["kind"] != "insert":
            raise SystemExit(f"unknown actual-Hom operation: {operation['kind']}")
        anchor = operation["before"]
        if content.count(anchor) != 1:
            raise SystemExit(f"actual-Hom insertion anchor is not unique: {anchor!r}")
        source = operation["fragment"]
        fragment = (HERE / source).read_text()
        fragment += record.get("artifactSuffixes", {}).get(source, "")
        target.write_text(content.replace(anchor, fragment + anchor, 1))
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("actual-Hom assembly differs from its recorded inputs")
    print(f"Exact actual-Hom {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker_dir = Path(subprocess.check_output([
        sys.executable, str(REPO / "scripts/verification-toolchain.py"), "batch-path",
    ], cwd=REPO, text=True).strip())
    if digest(checker_dir / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("actual-Hom checker drift")
    env = os.environ.copy()
    env.update({
        "PATH": str(checker_dir) + os.pathsep + env.get("PATH", ""),
        "OCAMLRUNPARAM": "o=20,v=1024", "EMDASH_LAMBDAPI_WARNINGS": "1",
        "EMDASH_LAMBDAPI_FLAGS": "--too-long=0.5", "EMDASH_LP_MEMORY_MIB": "2048",
        "EMDASH_LP_FILE_MIB": "64", "EMDASH_LP_RESOURCE_BACKEND": "auto",
    })
    return subprocess.run([
        sys.executable, str(ROOT / "scripts/run_lambdapi.py"), "--no-colors", "--quiet",
        "--timeout-ms", str(mode["timeoutMs"]), "--package-root", str(package),
        mode["target"],
    ], cwd=REPO, env=env).returncode


if __name__ == "__main__":
    raise SystemExit(main())
