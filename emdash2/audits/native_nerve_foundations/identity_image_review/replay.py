#!/usr/bin/env python3
"""Replay the native source-family and guarded identity-image review."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "classified_identity_projection"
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
        raise SystemExit("identity image parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("identity image parent replayer changed")
    for name, expected in record["artifacts"].items():
        if digest(HERE / name) != expected:
            raise SystemExit(f"identity image artifact changed: {name}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact classified-identity {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate identity image parent package")
    package = Path(matches[0])
    for name, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / name) != expected:
            raise SystemExit(f"identity image parent source changed: {name}")
    edits = []
    if mode.get("stage", "before") in ("evaluation", "unit", "absorption", "target"):
        edits.append("edit.json")
    if mode.get("stage") in ("unit", "absorption", "target"):
        edits.append("identity_edit.json")
    if mode.get("stage") in ("absorption", "target"):
        edits.append("absorption_edit.json")
    core = package / "emdash3_2.lp"
    for name in edits:
        edit = json.loads((HERE / name).read_text())
        if digest(core) != edit["baseCoreSha256"]:
            raise SystemExit(f"identity image base changed before {name}")
        source = core.read_text()
        if source.count(edit["anchor"]) != 1:
            raise SystemExit("identity image owner anchor is not unique")
        core.write_text(source.replace(edit["anchor"],
            (HERE / edit["insert"]).read_text() + "\n" + edit["anchor"], 1))
        if digest(core) != edit["candidateCoreSha256"]:
            raise SystemExit(f"identity image source differs after {name}")
    if mode.get("stage") == "target":
        edit = json.loads((HERE / "target_edit.json").read_text())
        if digest(core) != edit["baseCoreSha256"]:
            raise SystemExit("target identity comparison base changed")
        source = core.read_text()
        old = (HERE / edit["replace"]).read_text()
        new = (HERE / edit["with"]).read_text()
        if source.count(old) != 1:
            raise SystemExit("target identity comparison owner is not unique")
        core.write_text(source.replace(old, new, 1))
        if digest(core) != edit["candidateCoreSha256"]:
            raise SystemExit("target identity comparison source differs")
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        (package / target).write_bytes((HERE / source).read_bytes())
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("identity image inputs differ from recorded scope")
    print(f"Exact identity-image {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("identity image checker changed")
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
        raise SystemExit("cannot locate identity image receipt")
    path = Path(receipts[0]).resolve()
    if not path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("receipt outside owning store")
    receipt = json.loads(path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("identity image result differs from recorded boundary")
    log = (FORMAL / receipt["log"]).read_text()
    for expected in mode.get("normalForms", []):
        if expected not in log.splitlines():
            raise SystemExit("identity image normal form changed")
    hashes = {
        hashlib.sha256(line.encode()).hexdigest()
        for line in log.splitlines() if line.startswith("λ ")
    }
    for expected in mode.get("normalFormHashes", []):
        if expected not in hashes:
            raise SystemExit("identity image diagnostic normal form changed")
    for expected in mode.get("failureContains", []):
        if expected not in log:
            raise SystemExit("identity image failure moved")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
