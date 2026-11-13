#!/usr/bin/env python3
"""Replay derived whole native simplex face composition."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "face_coherence"
FORMAL = HERE.parents[3]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="composition-integration")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("simplex-face parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("simplex-face parent replayer changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"simplex-face artifact changed: {source}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact simplex-coherence {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate exact corrected parent package")
    package = Path(matches[0])
    for target, source in record["programs"].items():
        content = (HERE / source).read_text()
        # Preserve exact checked bytes of the two adapted proof slices;
        # tracked sources omit trailing spaces on their blank lines.
        if target in record.get("checkedBlankLineIndents", {}):
            lines = content.splitlines(keepends=True)
            for patch in record["checkedBlankLineIndents"][target]:
                index, spaces = patch["line"] - 1, patch["spaces"]
                if lines[index] != "\n" or not 0 < spaces <= 32:
                    raise SystemExit("invalid checked blank-line format")
                lines[index] = " " * spaces + "\n"
            content = "".join(lines)
        (package / target).write_text(content)
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("simplex-face assembly differs from recorded inputs")
    print(f"Exact simplex-composition {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("simplex-face checker changed")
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
        raise SystemExit("cannot locate simplex-face receipt")
    receipt_path = Path(receipts[0]).resolve()
    if not receipt_path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("receipt outside the owning store")
    receipt = json.loads(receipt_path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("simplex-face result differs from recorded boundary")
    log = (FORMAL / receipt["log"]).read_text()
    for expected in mode.get("normalForms", []):
        if expected not in log.splitlines():
            raise SystemExit("simplex-face higher-data normal form changed")
    for expected in mode.get("failureContains", []):
        if expected not in log:
            raise SystemExit("simplex-face omission failed at an unexpected boundary")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
