#!/usr/bin/env python3
"""Replay the current raw native higher-reconstruction boundary."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "cube_structural_eta/indexed_comparison"
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="view-admission")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("native-raw-reconstruction parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("native-raw-reconstruction parent replayer changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"native-raw-reconstruction artifact changed: {source}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact cube-indexed-comparison {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate exact corrected parent package")
    package = Path(matches[0])
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        (package / target).write_bytes((HERE / source).read_bytes())
    for source, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / source) != expected:
            raise SystemExit(f"unchanged parent source was modified: {source}")
    if mode.get("ownerEdits"):
        edit_record = json.loads((HERE / mode["ownerEdits"]).read_text())
        core = package / "emdash3_2.lp"
        if digest(core) != edit_record["baseCoreSha256"]:
            raise SystemExit("raw-review owner base changed")
        for edit in edit_record["edits"]:
            target = package / edit["target"]
            source = target.read_text()
            anchor = edit["anchor"]
            if source.count(anchor) != 1:
                raise SystemExit("raw-review owner anchor is not unique")
            target.write_text(source.replace(anchor,
                (HERE / edit["insertBefore"]).read_text()
                + edit.get("separator", "\n") + anchor, 1))
        if digest(core) != edit_record["candidateCoreSha256"]:
            raise SystemExit("raw-review owner edit differs from checked source")
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("native-raw-reconstruction assembly differs from recorded inputs")
    print(f"Exact native-raw-reconstruction {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("native-raw-reconstruction checker changed")
    env = os.environ.copy()
    env.update(PATH=str(checker) + os.pathsep + env.get("PATH", ""),
        OCAMLRUNPARAM="o=20,v=1024", CAMLRUNPARAM="", EMDASH_LAMBDAPI_WARNINGS="1",
        EMDASH_LAMBDAPI_FLAGS="--too-long=0.5", EMDASH_LP_MEMORY_MIB=str(mode["memoryMiB"]),
        EMDASH_LP_FILE_MIB="64", EMDASH_LP_RESOURCE_BACKEND="auto")
    result = subprocess.run([sys.executable, str(FORMAL / "scripts/run_lambdapi.py"),
        "--no-colors", "--quiet", "--timeout-ms", str(mode["timeoutMs"]),
        "--package-root", str(package), mode["target"]], cwd=REPO, env=env,
        capture_output=True, text=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    receipts = [line.removeprefix("receipt: ") for line in result.stdout.splitlines() if line.startswith("receipt: ")]
    if len(receipts) != 1:
        raise SystemExit("cannot locate native-raw-reconstruction receipt")
    receipt_path = Path(receipts[0]).resolve()
    if not receipt_path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("receipt outside the owning store")
    receipt = json.loads(receipt_path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("native-raw-reconstruction result differs from recorded boundary")
    log = (FORMAL / receipt["log"]).read_text()
    for expected in mode.get("normalForms", []):
        if expected not in log.splitlines():
            raise SystemExit("native-raw-reconstruction higher-data normal form changed")
    for expected in mode.get("failureContains", []):
        if expected not in log:
            raise SystemExit("native-raw-reconstruction omission failed at an unexpected boundary")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
