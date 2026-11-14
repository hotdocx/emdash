#!/usr/bin/env python3
"""Replay the cubical source integration and geometric coefficient action."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "coefficient_actions"
HISTORICAL = HERE.parent / "inverse_assembly_review"
FORMAL = HERE.parents[3]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="geometric-qualification")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("cube-geometric-coefficient parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("cube-geometric-coefficient parent replayer changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"cube-geometric-coefficient artifact changed: {source}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact cube-coefficient {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate exact corrected parent package")
    package = Path(matches[0])
    historical = json.loads((HISTORICAL / "verification.json").read_text())
    historical_mode = historical["modes"][record["historicalMode"]]
    encoded_historical = json.dumps(historical_mode, sort_keys=True,
        ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded_historical).hexdigest() != record["historicalModeSha256"]:
        raise SystemExit("cubical reference mode changed")
    if digest(HISTORICAL / "replay.py") != record["historicalReplaySha256"]:
        raise SystemExit("cubical reference replayer changed")
    historical_output = subprocess.check_output([sys.executable, str(HISTORICAL / "replay.py"),
        "--mode", record["historicalMode"], "--assemble-only"], cwd=REPO, text=True)
    historical_prefix = f"Exact inverse review {record['historicalMode']} assembly verified: "
    historical_matches = [line.removeprefix(historical_prefix) for line in historical_output.splitlines()
        if line.startswith(historical_prefix)]
    if len(historical_matches) != 1:
        raise SystemExit("cannot locate cubical reference package")
    historical_package = Path(historical_matches[0])
    current_inputs = parent["modes"][record["parentMode"]]["expectedInputs"]
    retained = record["retainedCurrent"]
    actual_imports = {}
    actual_differences = set()
    for target, expected in historical_mode["expectedInputs"].items():
        source = historical_package / target
        if digest(source) != expected:
            raise SystemExit(f"cubical reference input changed: {target}")
        if target in current_inputs:
            if current_inputs[target] != expected:
                actual_differences.add(target)
                if retained.get(target) != {"current": current_inputs[target], "earlierCubical": expected}:
                    raise SystemExit(f"unreviewed cubical source conflict: {target}")
            continue
        destination = package / target
        if destination.exists() and digest(destination) != expected:
            raise SystemExit(f"unused cubical source conflict: {target}")
        destination.write_bytes(source.read_bytes())
        actual_imports[target] = expected
    if actual_imports != record["importedInputs"] or actual_differences != set(retained):
        raise SystemExit("cubical source integration inventory changed")
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        (package / target).write_bytes((HERE / source).read_bytes())
    for source, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / source) != expected:
            raise SystemExit(f"unchanged parent source was modified: {source}")
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("cube-geometric-coefficient assembly differs from recorded inputs")
    print(f"Exact cube-geometric-coefficient {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("cube-geometric-coefficient checker changed")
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
        raise SystemExit("cannot locate cube-geometric-coefficient receipt")
    receipt_path = Path(receipts[0]).resolve()
    if not receipt_path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("receipt outside the owning store")
    receipt = json.loads(receipt_path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("cube-geometric-coefficient result differs from recorded boundary")
    log = (FORMAL / receipt["log"]).read_text()
    for expected in mode.get("normalForms", []):
        if expected not in log.splitlines():
            raise SystemExit("cube-geometric-coefficient higher-data normal form changed")
    for expected in mode.get("failureContains", []):
        if expected not in log:
            raise SystemExit("cube-geometric-coefficient omission failed at an unexpected boundary")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
