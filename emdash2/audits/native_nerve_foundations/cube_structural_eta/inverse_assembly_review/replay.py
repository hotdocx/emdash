#!/usr/bin/env python3
"""Replay the inverse-owner review and the selected profiled inverse core."""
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
FORMAL = HERE.parents[3]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="selected-inverse-integration")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("review parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("review parent replayer changed")
    for path, expected in record["artifacts"].items():
        if digest(HERE / path) != expected:
            raise SystemExit(f"review artifact changed: {path}")
    output = subprocess.check_output([
        sys.executable, str(PARENT / "replay.py"), "--mode", record["parentMode"],
        "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact structural cube {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate parent package")
    package = Path(matches[0])
    for name, expected in record["extraSources"].items():
        if digest(FORMAL / name) != expected:
            raise SystemExit(f"review production dependency changed: {name}")
        destination = package / name
        if destination.exists() and digest(destination) != expected:
            raise SystemExit(f"review dependency conflicts: {name}")
        destination.write_bytes((FORMAL / name).read_bytes())
    kernel = package / "emdash3_2.lp"
    if digest(kernel) != record["auditKernelSha256"]:
        raise SystemExit("parent kernel changed")
    operation = mode["kernel"]
    if operation == "production":
        if digest(FORMAL / "emdash3_2.lp") != record["productionKernelSha256"]:
            raise SystemExit("production kernel changed")
        kernel.write_bytes((FORMAL / "emdash3_2.lp").read_bytes())
    elif operation in record["omissions"]:
        content = kernel.read_text()
        for removal in record["omissions"][operation]:
            chunk = ((PARENT / removal["parentArtifact"]).read_text() + removal.get("suffix", "")) if "parentArtifact" in removal else removal["text"]
            if content.count(chunk) != 1:
                raise SystemExit("non-unique omission")
            content = content.replace(chunk, "", 1)
        kernel.write_text(content)
    elif operation == "fixed":
        content = kernel.read_text()
        for addition in record["insertions"]:
            if content.count(addition["before"]) != 1:
                raise SystemExit("non-unique owning position")
            content = content.replace(addition["before"],
                (HERE / addition["source"]).read_text() + "\n" + addition["before"], 1)
        kernel.write_text(content)
    elif operation != "audit":
        raise SystemExit("unknown kernel operation")
    for target, source in record["programs"].items():
        (package / target).write_bytes((HERE / source).read_bytes())
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("review assembly differs from its recorded snapshot")
    print(f"Exact inverse review {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([
        sys.executable, str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("review checker changed")
    env = os.environ.copy()
    env.update(PATH=str(checker) + os.pathsep + env.get("PATH", ""),
        OCAMLRUNPARAM="o=20,v=1024", CAMLRUNPARAM="", EMDASH_LAMBDAPI_WARNINGS="1",
        EMDASH_LAMBDAPI_FLAGS="--too-long=0.5", EMDASH_LP_MEMORY_MIB=str(mode["memoryMiB"]),
        EMDASH_LP_FILE_MIB="64", EMDASH_LP_RESOURCE_BACKEND="auto")
    result = subprocess.run([sys.executable, str(FORMAL / "scripts/run_lambdapi.py"),
        "--no-colors", "--quiet", "--timeout-ms", str(mode["timeoutMs"]),
        "--package-root", str(package), mode["target"]], cwd=REPO, env=env,
        text=True, capture_output=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    receipts = [line.removeprefix("receipt: ") for line in result.stdout.splitlines() if line.startswith("receipt: ")]
    if len(receipts) != 1:
        raise SystemExit("cannot locate review receipt")
    receipt_path = Path(receipts[0]).resolve()
    if not receipt_path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("review receipt is outside its owning store")
    receipt = json.loads(receipt_path.read_text())
    if receipt["inputs"] != mode["expectedInputs"]:
        raise SystemExit("review check input snapshot changed")
    if receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("review outcome differs from the recorded boundary")
    if receipt["outcome"] == "passed-fresh":
        lines = (FORMAL / receipt["log"]).read_text().splitlines()
        for expected in mode.get("normalForms", []):
            if expected not in lines:
                raise SystemExit("review higher-data normal form changed")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
