#!/usr/bin/env python3
"""Replay cube inverses and scoped mixed-closure interface continuations."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "simplex_core/actual_hom_action/structural_interface"
ROOT = HERE.parents[2]
REPO = ROOT.parent
sys.path.insert(0, str(ROOT / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="integration")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    extension = {"extraSources": {}, "programs": {}, "ownerInsertions": []}
    chain = []
    seen = set()
    key = mode.get("extension")
    while key is not None:
        if key in seen:
            raise SystemExit("cyclic audit extension")
        seen.add(key)
        part = record["extensions"][key]
        chain.append(part)
        key = part.get("extends")
    for part in reversed(chain):
        extension["extraSources"].update(part.get("extraSources", {}))
        extension["programs"].update(part.get("programs", {}))
        extension["ownerInsertions"].extend(part.get("ownerInsertions", []))
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("selected structural-interface mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("selected structural-interface replay changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"cube artifact changed: {source}")
    output = subprocess.check_output([
        sys.executable, str(PARENT / "replay.py"), "--mode",
        record["parentMode"], "--assemble-only",
    ], cwd=REPO, text=True)
    prefix = f"Exact structural interface {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines()
               if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot identify structural-interface parent assembly")
    package = Path(matches[0])
    for source, expected in (record["extraSources"] | extension.get("extraSources", {})).items():
        actual = ROOT / source
        if digest(actual) != expected:
            raise SystemExit(f"production dependency changed: {source}")
        target = package / source
        if target.exists() and digest(target) != expected:
            raise SystemExit(f"parent dependency conflicts: {source}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(actual.read_bytes())
    for target, spec in (record["programs"] | extension.get("programs", {})).items():
        content = (HERE / spec["source"]).read_text()
        if "startAt" in spec:
            if content.count(spec["startAt"]) != 1:
                raise SystemExit(f"non-unique retained source slice: {target}")
            content = content[content.index(spec["startAt"]):]
        for old, new in spec.get("replacements", []):
            if content.count(old) != 1:
                raise SystemExit(f"non-unique import update: {target}")
            content = content.replace(old, new, 1)
        (package / target).write_text(spec.get("prefix", "") + content + spec.get("suffix", ""))
    for op in extension.get("ownerInsertions", []):
        owner = package / op["owner"]
        if digest(owner) != op["parentSha256"]:
            raise SystemExit(f"extension owner changed: {op['owner']}")
        content = owner.read_text()
        if content.count(op["before"]) != 1:
            raise SystemExit(f"non-unique extension owner position: {op['owner']}")
        fragment = (HERE / op["fragment"]).read_text() + op.get("suffix", "")
        owner.write_text(content.replace(op["before"], fragment + op["before"], 1))
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("cube assembly differs from its checked snapshot")
    print(f"Exact structural cube {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([
        sys.executable, str(REPO / "scripts/verification-toolchain.py"), "batch-path",
    ], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("cube checker changed")
    env = os.environ.copy()
    env.update({
        "PATH": str(checker) + os.pathsep + env.get("PATH", ""),
        "OCAMLRUNPARAM": mode["ocamlrunparam"], "CAMLRUNPARAM": "",
        "EMDASH_LAMBDAPI_WARNINGS": "1", "EMDASH_LAMBDAPI_FLAGS": "--too-long=0.5",
        "EMDASH_LP_MEMORY_MIB": str(mode["memoryMiB"]), "EMDASH_LP_FILE_MIB": "64",
        "EMDASH_LP_RESOURCE_BACKEND": "auto",
    })
    result = subprocess.run([
        sys.executable, str(ROOT / "scripts/run_lambdapi.py"), "--no-colors", "--quiet",
        "--timeout-ms", str(mode["timeoutMs"]), "--package-root", str(package), mode["target"],
    ], cwd=REPO, env=env, text=True, capture_output=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    if result.returncode == 0:
        receipts = [line.removeprefix("receipt: ") for line in result.stdout.splitlines()
                    if line.startswith("receipt: ")]
        if len(receipts) != 1:
            raise SystemExit("cannot locate cube qualification receipt")
        receipt_path = Path(receipts[0]).resolve()
        if not receipt_path.is_relative_to((ROOT / "logs/check-runs").resolve()):
            raise SystemExit("cube receipt is outside the owning log store")
        receipt = json.loads(receipt_path.read_text())
        if receipt["inputs"] != mode["expectedInputs"]:
            raise SystemExit("cube check input snapshot changed")
        lines = (ROOT / receipt["log"]).read_text().splitlines()
        for expected in mode.get("normalForms", record["normalForms"]):
            if expected not in lines:
                raise SystemExit(f"missing independent pre-eta normal form: {expected}")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
