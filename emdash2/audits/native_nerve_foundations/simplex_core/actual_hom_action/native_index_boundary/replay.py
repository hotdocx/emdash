#!/usr/bin/env python3
"""Replay the unselected native fixed-square component boundary."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "sigma_intro_index"
ROOT = HERE.parents[4]
REPO = ROOT.parent
sys.path.insert(0, str(ROOT / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default="boundary")
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("native component boundary parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("native component boundary parent replay changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"native component boundary artifact changed: {source}")

    def artifact(source: str) -> bytes:
        return ((HERE / source).read_bytes()
                + record["artifactSuffixes"].get(source, "").encode())

    output = subprocess.check_output([
        sys.executable, str(PARENT / "replay.py"), "--mode",
        record["parentMode"], "--assemble-only",
    ], cwd=REPO, text=True)
    prefix = f"Exact Sigma introduction index {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines()
               if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot identify native component boundary parent assembly")
    package = Path(matches[0])
    for index, original in enumerate(record["ownerOperations"][:mode["ownerOperationCount"]]):
        op = original | mode.get("ownerOperationOverrides", {}).get(str(index), {})
        target = package / op["owner"]
        if digest(target) != op["parentSha256"]:
            raise SystemExit(f"native component boundary owner input changed: {op['owner']}")
        content = target.read_text()
        if op["kind"] == "insert":
            if content.count(op["before"]) != 1:
                raise SystemExit("native component boundary insertion owner is not unique")
            target.write_text(content.replace(
                op["before"], artifact(op["fragment"]).decode() + op["before"], 1))
        elif op["kind"] == "replace":
            edit = json.loads((HERE / op["editFile"]).read_text())
            if edit["owner"] != op["owner"] or edit["parentSha256"] != op["parentSha256"]:
                raise SystemExit("native component boundary replacement metadata differs")
            if content.count(edit["old"]) != 1:
                raise SystemExit("native component boundary replacement source is not unique")
            target.write_text(content.replace(edit["old"], edit["new"], 1))
        else:
            raise SystemExit(f"unknown native component boundary operation: {op['kind']}")
    for target, source in (record["programs"] | mode.get("programs", {})).items():
        (package / target).write_bytes(artifact(source))
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("native component boundary assembly differs from checked inputs")
    print(f"Exact native component boundary {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([
        sys.executable, str(REPO / "scripts/verification-toolchain.py"), "batch-path",
    ], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("native component boundary checker changed")
    env = os.environ.copy()
    env.update({
        "PATH": str(checker) + os.pathsep + env.get("PATH", ""),
        "OCAMLRUNPARAM": "o=20,v=1024", "EMDASH_LAMBDAPI_WARNINGS": "1",
        "EMDASH_LAMBDAPI_FLAGS": "--too-long=0.5", "EMDASH_LP_MEMORY_MIB": "2048",
        "EMDASH_LP_FILE_MIB": "64", "EMDASH_LP_RESOURCE_BACKEND": "auto",
    })
    # Failed diagnostic modes preserve their actual nonzero status.
    return subprocess.run([
        sys.executable, str(ROOT / "scripts/run_lambdapi.py"), "--no-colors", "--quiet",
        "--timeout-ms", str(mode["timeoutMs"]), "--package-root", str(package),
        mode["target"],
    ], cwd=REPO, env=env).returncode


if __name__ == "__main__":
    raise SystemExit(main())
