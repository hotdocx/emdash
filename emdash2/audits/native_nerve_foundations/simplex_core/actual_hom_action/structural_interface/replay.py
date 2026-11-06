#!/usr/bin/env python3
"""Replay the native-arrow structural interface and its retained inverse data."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "constant_section_action"
ROOT = HERE.parents[4]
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
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("PathOut cone index parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("PathOut cone index parent replay changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"Structural interface artifact changed: {source}")

    def artifact(source: str) -> bytes:
        return ((HERE / source).read_bytes()
                + record["artifactSuffixes"].get(source, "").encode())

    output = subprocess.check_output([
        sys.executable, str(PARENT / "replay.py"), "--mode",
        record["parentMode"], "--assemble-only",
    ], cwd=REPO, text=True)
    prefix = f"Exact constant-section action {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines()
               if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot identify PathOut cone index parent assembly")
    package = Path(matches[0])
    for index, original in enumerate(record["ownerOperations"][:mode["ownerOperationCount"]]):
        op = original | mode.get("ownerOperationOverrides", {}).get(str(index), {})
        target = package / op["owner"]
        if digest(target) != op["parentSha256"]:
            raise SystemExit(f"PathOut cone index owner input changed: {op['owner']}")
        content = target.read_text()
        if op["kind"] == "insert":
            if content.count(op["before"]) != 1:
                raise SystemExit("PathOut cone index insertion owner is not unique")
            target.write_text(content.replace(
                op["before"], artifact(op["fragment"]).decode() + op.get("suffix", "") + op["before"], 1))
        elif op["kind"] == "replace":
            edit = json.loads((HERE / op["editFile"]).read_text())
            if edit["owner"] != op["owner"] or edit["parentSha256"] != op["parentSha256"]:
                raise SystemExit("PathOut cone index replacement metadata differs")
            if content.count(edit["old"]) != 1:
                raise SystemExit("PathOut cone index replacement source is not unique")
            target.write_text(content.replace(edit["old"], edit["new"], 1))
        else:
            raise SystemExit(f"unknown PathOut cone index operation: {op['kind']}")
    for source, expected in record.get("extraSources", {}).items():
        actual = ROOT / source
        if digest(actual) != expected:
            raise SystemExit(f"extra production source changed: {source}")
        target = package / source
        if target.exists() and digest(target) != expected:
            raise SystemExit(f"parent extra source differs: {source}")
        target.write_bytes(actual.read_bytes())
    for target, source in (record["programs"] | mode.get("programs", {})).items():
        if isinstance(source, str):
            content = artifact(source)
        else:
            content = (source["prefix"].encode()
                       + source["separator"].encode().join(
                           artifact(part) for part in source["fragments"]))
        (package / target).write_bytes(content)
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("Structural interface assembly differs from checked inputs")
    print(f"Exact structural interface {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([
        sys.executable, str(REPO / "scripts/verification-toolchain.py"), "batch-path",
    ], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("PathOut cone index checker changed")
    env = os.environ.copy()
    env.update({
        "PATH": str(checker) + os.pathsep + env.get("PATH", ""),
        "OCAMLRUNPARAM": mode["ocamlrunparam"], "CAMLRUNPARAM": "",
        "EMDASH_LAMBDAPI_WARNINGS": "1",
        "EMDASH_LAMBDAPI_FLAGS": "--too-long=0.5", "EMDASH_LP_MEMORY_MIB": str(mode["memoryMiB"]),
        "EMDASH_LP_FILE_MIB": "64", "EMDASH_LP_RESOURCE_BACKEND": "auto",
    })
    # Failed diagnostic modes preserve their actual nonzero status. Selected
    # compute observations are checked in the exact source-pinned raw log.
    result = subprocess.run([
        sys.executable, str(ROOT / "scripts/run_lambdapi.py"), "--no-colors", "--quiet",
        "--timeout-ms", str(mode["timeoutMs"]), "--package-root", str(package),
        mode["target"],
    ], cwd=REPO, env=env, text=True, capture_output=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    if mode.get("normalForms"):
        receipts = [line.removeprefix("receipt: ") for line in result.stdout.splitlines()
                    if line.startswith("receipt: ")]
        if len(receipts) != 1:
            raise SystemExit("cannot locate the normal-form observation receipt")
        receipt_path = Path(receipts[0]).resolve()
        if not receipt_path.is_relative_to((ROOT / "logs/check-runs").resolve()):
            raise SystemExit("normal-form receipt is outside the owning log store")
        receipt = json.loads(receipt_path.read_text())
        if receipt["inputs"] != mode["expectedInputs"]:
            raise SystemExit("normal-form observation input snapshot changed")
        lines = (ROOT / receipt["log"]).read_text().splitlines()
        for expected in mode["normalForms"]:
            if expected not in lines:
                raise SystemExit(f"missing checked normal form: {expected}")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
