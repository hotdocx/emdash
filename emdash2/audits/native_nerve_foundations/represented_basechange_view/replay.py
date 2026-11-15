#!/usr/bin/env python3
"""Replay the represented-frame and family views at their original owners."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "native_precomposition_assembly"
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default=record["defaultMode"])
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("represented-basechange-view parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("represented-basechange-view parent replayer changed")
    for name, expected in record["artifacts"].items():
        if digest(HERE / name) != expected:
            raise SystemExit(f"represented-basechange-view artifact changed: {name}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact native-precomposition {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate represented-basechange-view parent package")
    package = Path(matches[0])
    for name, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / name) != expected:
            raise SystemExit(f"represented-basechange-view parent source changed: {name}")
    if digest(package / "emdash3_2.lp") != record["baseCoreSha256"]:
        raise SystemExit("represented-basechange-view base core changed")
    for edit_name in record["stages"][mode["stage"]]:
        edit = json.loads((HERE / edit_name).read_text())
        core = package / "emdash3_2.lp"
        if digest(core) != edit["baseCoreSha256"]:
            raise SystemExit("represented-basechange-view edit base changed")
        source = core.read_text()
        if source.count(edit["anchor"]) != 1:
            raise SystemExit("represented-basechange-view owner is not unique")
        source = source.replace(edit["anchor"],
            (HERE / edit["insert"]).read_text() + "\n" + edit["anchor"], 1)
        core.write_text(source)
        if digest(core) != edit["candidateCoreSha256"]:
            raise SystemExit("represented-basechange-view candidate core differs")
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        data = (HERE / source).read_bytes()
        data += record.get("programSuffixes", {}).get(target, "").encode()
        (package / target).write_bytes(data)
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("represented-basechange-view inputs differ from recorded scope")
    print(f"Exact represented-basechange-view {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("represented-basechange-view checker changed")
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
    paths = [line.removeprefix("receipt: ") for line in result.stdout.splitlines()
             if line.startswith("receipt: ")]
    if len(paths) != 1:
        raise SystemExit("cannot locate represented-basechange-view receipt")
    path = Path(paths[0]).resolve()
    if not path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("represented-basechange-view receipt outside owning store")
    receipt = json.loads(path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("represented-basechange-view result differs from recorded boundary")
    lines = (FORMAL / receipt["log"]).read_text().splitlines()
    for expected in mode.get("normalForms", []):
        if expected not in lines:
            raise SystemExit("represented-basechange-view higher observation changed")
    hashes = {hashlib.sha256(line.encode()).hexdigest() for line in lines if line.startswith("λ ")}
    for expected in mode.get("normalFormHashes", []):
        if expected not in hashes:
            raise SystemExit("represented-basechange-view raw normal form changed")
    for expected in mode.get("failureContains", []):
        if not any(expected in line for line in lines):
            raise SystemExit("represented-basechange-view failure moved")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
