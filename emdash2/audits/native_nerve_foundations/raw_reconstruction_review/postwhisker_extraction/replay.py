#!/usr/bin/env python3
"""Replay ordinary fixed-postwhiskering extraction and its open readbacks."""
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
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="coupled")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("postwhisker extraction parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("postwhisker extraction parent replayer changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"postwhisker extraction artifact changed: {source}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact native-raw-reconstruction {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate exact postwhisker parent package")
    package = Path(matches[0])
    for source, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / source) != expected:
            raise SystemExit(f"parent source changed before owner edits: {source}")
    edits = json.loads((HERE / "owner_edits.json").read_text())
    core = package / "emdash3_2.lp"
    if digest(core) != edits["baseCoreSha256"]:
        raise SystemExit("extraction core base changed")
    source = core.read_text()
    if source.count(edits["anchor"]) != 1:
        raise SystemExit("extraction owner anchor is not unique")
    body = "\n".join((HERE / name).read_text() for name in edits["insertFragments"]) + "\n"
    core.write_text(source.replace(edits["anchor"], body + edits["anchor"], 1))
    if digest(core) != edits["candidateCoreSha256"]:
        raise SystemExit("extraction core differs from the checked candidate")
    if mode.get("pairBeta"):
        experiment = json.loads((HERE / "pair_beta_experiment.json").read_text())
        if digest(core) != experiment["baseCoreSha256"]:
            raise SystemExit("pair-beta experiment base changed")
        source = core.read_text()
        for edit in experiment["changes"]:
            if source.count(edit["old"]) != 1:
                raise SystemExit("pair-beta experiment anchor changed")
            source = source.replace(edit["old"], edit["new"], 1)
        core.write_text(source)
        if digest(core) != experiment["candidateCoreSha256"]:
            raise SystemExit("pair-beta experiment source changed")
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        (package / target).write_bytes((HERE / source).read_bytes())
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("postwhisker extraction inputs differ from the recorded scope")
    print(f"Exact postwhisker-extraction {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("postwhisker extraction checker changed")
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
        raise SystemExit("cannot locate postwhisker extraction receipt")
    path = Path(receipts[0]).resolve()
    if not path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("receipt outside owning store")
    receipt = json.loads(path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("postwhisker extraction result differs from the recorded boundary")
    log = (FORMAL / receipt["log"]).read_text()
    for expected in mode.get("normalForms", []):
        if expected not in log.splitlines():
            raise SystemExit("postwhisker extraction higher-data readback changed")
    for expected in mode.get("failureContains", []):
        if expected not in log:
            raise SystemExit("postwhisker diagnostic failed at a different boundary")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
