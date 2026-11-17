#!/usr/bin/env python3
"""Assemble a pinned comma-rule diagnostic; never edit production or run checks."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
PARENT = HERE.parent / "mvp_owner_integration"
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    cases = json.loads((HERE / "cases.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", required=True, choices=sorted(cases))
    args = parser.parse_args()
    case = cases[args.mode]
    record = json.loads((HERE / "verification.json").read_text())
    if digest(PARENT / "prepare.py") != record["parentPrepareSha256"]:
        raise SystemExit("parent preparation changed; review source pins")
    output = subprocess.check_output(
        [sys.executable, str(PARENT / "prepare.py"), *case["parentOptions"]],
        cwd=REPO, text=True,
    )
    prefix = "Prepared native nerve owner candidate: "
    paths = [line.removeprefix(prefix) for line in output.splitlines()
             if line.startswith(prefix)]
    if len(paths) != 1:
        raise SystemExit("cannot locate parent candidate")
    package = Path(paths[0]).resolve()
    for edit in case["edits"]:
        target = package / edit["file"]
        if digest(target) != edit["baseSha256"]:
            raise SystemExit(f"edit base changed: {edit['file']}")
        text = target.read_text()
        replacements = edit.get("replacements", [edit])
        for change in replacements:
            if text.count(change["before"]) != 1:
                raise SystemExit(f"edit occurrence is not unique: {edit['file']}")
            text = text.replace(change["before"], change["after"], 1)
        target.write_text(text)
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit(f"edit result changed: {edit['file']}")
    for name, fragment in case["programs"].items():
        target = package / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((HERE / fragment).read_bytes())
    inputs = input_hashes([Path(case["target"])], package)
    if inputs != case["expectedInputs"]:
        changed = sorted(name for name in set(inputs) | set(case["expectedInputs"])
                         if inputs.get(name) != case["expectedInputs"].get(name))
        raise SystemExit(f"source/dependency closure changed: {changed}")
    print(f"Exact comma-rule {args.mode} candidate: {package}")
    print(f"Target: {case['target']}; recorded outcome: {case['outcome']}")


if __name__ == "__main__":
    main()
