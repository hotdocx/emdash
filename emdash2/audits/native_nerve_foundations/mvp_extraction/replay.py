#!/usr/bin/env python3
"""Rebuild and optionally check the pinned native nerve extraction candidate."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
PARENT = HERE.parent / "native_negative_index_core"
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def output_path(output: str, prefix: str) -> Path:
    paths = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(paths) != 1:
        raise SystemExit(f"expected one output path: {prefix}")
    return Path(paths[0]).resolve()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    record = json.loads((HERE / "verification.json").read_text())
    for name, sha in record["artifacts"].items():
        if digest(HERE / name) != sha:
            raise SystemExit(f"MVP extraction artifact changed: {name}")
    if digest(REPO / record["sourceInventory"]) != record["sourceInventorySha256"]:
        raise SystemExit("MVP source inventory changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("MVP parent replayer changed")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", "coupled", "--assemble-only"], cwd=REPO, text=True)
    source = output_path(output, "Exact native-negative-core coupled assembly verified: ")
    output = subprocess.check_output([sys.executable, str(HERE / "extract.py"),
        "--source", str(source)], cwd=REPO, text=True)
    package = output_path(output, "Candidate: ")
    inputs = input_hashes([Path(record["target"])], package)
    if inputs != record["expectedInputs"]:
        raise SystemExit("MVP extracted source/dependency hashes differ")
    print(f"Exact native-nerve MVP extraction verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("MVP extraction checker changed")
    env = os.environ.copy()
    env.update(PATH=str(checker) + os.pathsep + env.get("PATH", ""),
        OCAMLRUNPARAM="o=20,v=1024", CAMLRUNPARAM="", EMDASH_LAMBDAPI_WARNINGS="1",
        EMDASH_LAMBDAPI_FLAGS="--too-long=0.5", EMDASH_LP_MEMORY_MIB=str(record["memoryMiB"]),
        EMDASH_LP_FILE_MIB="64", EMDASH_LP_RESOURCE_BACKEND="auto")
    result = subprocess.run([sys.executable, str(FORMAL / "scripts/run_lambdapi.py"),
        "--no-colors", "--quiet", "--timeout-ms", str(record["timeoutMs"]),
        "--package-root", str(package), record["target"]], cwd=REPO, env=env,
        capture_output=True, text=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    receipt_path = output_path(result.stdout, "receipt: ")
    if not receipt_path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("MVP receipt outside owning store")
    receipt = json.loads(receipt_path.read_text())
    if receipt["inputs"] != inputs or receipt["outcome"] != record["expectedOutcome"]:
        raise SystemExit("MVP extraction result changed")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
