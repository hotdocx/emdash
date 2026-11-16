#!/usr/bin/env python3
"""Replay separation of native Sigma-Hom type formation and map-carrier admission."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "native_duality_stability"
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="inferred")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("native-sigma-statement parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("native-sigma-statement parent replayer changed")
    for name, expected in record["artifacts"].items():
        if digest(HERE / name) != expected:
            raise SystemExit(f"native-sigma-statement artifact changed: {name}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact native-duality-stability {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate native-sigma-statement parent package")
    package = Path(matches[0])
    for name, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / name) != expected:
            raise SystemExit(f"native-sigma-statement parent source changed: {name}")
    if digest(package / "emdash3_2.lp") != record["coreSha256"]:
        raise SystemExit("native-sigma-statement core changed")
    for edit_file in record["stages"][mode["stage"]]:
        edits = json.loads((HERE / edit_file).read_text())
        if not isinstance(edits, list):
            edits = [edits]
        for edit in edits:
            core = package / edit["file"]
            if digest(core) != edit["baseSha256"]:
                raise SystemExit(f"native-sigma-statement edit base changed: {edit_file}")
            source = core.read_text()
            if "append" in edit:
                source += edit.get("separator", "") + (HERE / edit["append"]).read_text()
            elif "replace" in edit:
                before = (HERE / edit["replace"]).read_text().rstrip("\n")
                after = (HERE / edit["with"]).read_text().rstrip("\n")
                if source.count(before) != 1:
                    raise SystemExit("native-sigma-statement replacement is not unique")
                source = source.replace(before, after, 1)
            else:
                if source.count(edit["anchor"]) != 1:
                    raise SystemExit("native-sigma-statement owner is not unique")
                inserted = (HERE / edit["insert"]).read_text()
                if edit.get("require"):
                    inserted = f"require open emdash.{edit['require']};\n\n" + inserted
                if edit.get("position") == "after":
                    source = source.replace(edit["anchor"], edit["anchor"] + "\n" + inserted, 1)
                else:
                    source = source.replace(edit["anchor"], inserted + "\n" + edit["anchor"], 1)
            core.write_text(source)
            if digest(core) != edit["candidateSha256"]:
                raise SystemExit("native-sigma-statement candidate core differs")
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        data = (HERE / source).read_bytes()
        data += record.get("programSuffixes", {}).get(target, "").encode()
        (package / target).write_bytes(data)
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit(f"native-sigma-statement inputs differ: {args.mode}")
    print(f"Exact native-sigma-statement {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("native-sigma-statement checker changed")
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
        raise SystemExit("cannot locate native-sigma-statement receipt")
    path = Path(paths[0]).resolve()
    if not path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("native-sigma-statement receipt outside owning store")
    receipt = json.loads(path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("native-sigma-statement result differs from recorded boundary")
    lines = (FORMAL / receipt["log"]).read_text().splitlines()
    hashes = {hashlib.sha256(line.encode()).hexdigest() for line in lines if line.startswith("λ ")}
    for expected in mode.get("normalFormHashes", []):
        if expected not in hashes:
            raise SystemExit("native-sigma-statement readback changed")
    line_hashes = {hashlib.sha256(line.encode()).hexdigest() for line in lines}
    for proof in mode.get("printedCarrierProofs", {}).values():
        if proof["bodySha256"] not in line_hashes:
            raise SystemExit("native-sigma-statement inferred proof body changed")
    for expected in mode.get("failureContains", []):
        if not any(expected in line for line in lines):
            raise SystemExit("native-sigma-statement failure moved")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
