#!/usr/bin/env python3
"""Prepare exact baseline sources plus the explicit-unifier-type candidate."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
BASE = "80b616200ac0243637b242c4067ddc2d314b62c4"
BEFORE = "3e125389e5b716dee0b53fac47c90ae03862ed20b81f5cf12c963d5cab8186e9"
AFTER = "9d2e502ecb91ba1f80026644df49810332dfcdab77a22dbd2f6917b5b9019427"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", action="store_true",
                        help="also prepare the recorded library-owner candidate and coupled consumers")
    args = parser.parse_args()
    names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", BASE, "emdash2"],
        cwd=ROOT, text=True,
    ).splitlines()
    names = [name for name in names if re.fullmatch(
        r"emdash2/(?:[^/]+\.lp|examples/[^/]+\.lp|lambdapi\.pkg)", name
    )]
    archive = subprocess.check_output(
        ["git", "archive", "--format=tar", BASE, "--", *names], cwd=ROOT,
    )
    destination = Path(tempfile.mkdtemp(
        prefix="mvp-cache-replay-", dir=ROOT / "emdash2/tmp/probes/native_nerve_foundations",
    ))
    with tarfile.open(fileobj=io.BytesIO(archive)) as source:
        for member in source:
            if member.isdir():
                continue
            if not member.isfile() or member.name not in names:
                raise ValueError(f"unexpected archive member: {member.name}")
            target = destination / Path(member.name).relative_to("emdash2")
            target.parent.mkdir(parents=True, exist_ok=True)
            stream = source.extractfile(member)
            assert stream is not None
            target.write_bytes(stream.read())
    core = destination / "emdash3_2.lp"
    assert hashlib.sha256(core.read_bytes()).hexdigest() == BEFORE
    subprocess.run(
        ["patch", "--batch", "-p1", "-i", str(HERE / "explicit-unifier-types.patch")],
        cwd=destination, check=True,
    )
    assert hashlib.sha256(core.read_bytes()).hexdigest() == AFTER
    if args.library:
        inventory = json.loads((HERE / "library-candidate-inventory.json").read_text())
        for owner in inventory["owners"]:
            assert hashlib.sha256((destination / owner["file"]).read_bytes()).hexdigest() == owner["baselineSha256"]
        subprocess.run(
            ["patch", "--batch", "-p1", "-i", str(HERE / "library-owner-repair.patch")],
            cwd=destination, check=True,
        )
        for owner in inventory["owners"]:
            assert hashlib.sha256((destination / owner["file"]).read_bytes()).hexdigest() == owner["candidateSha256"]
        (destination / "cache_library_consumers.lp").write_bytes(
            (HERE / "compiled-consumers.lpfragment").read_bytes()
        )
    minimal = destination / "minimal"
    minimal.mkdir()
    (minimal / "lambdapi.pkg").write_bytes((destination / "lambdapi.pkg").read_bytes())
    for variant in ("typed", "untyped"):
        (minimal / f"{variant}.lp").write_bytes((HERE / f"{variant}-lambda.lpfragment").read_bytes())
    record = {"baseline": BASE, "packageRoot": str(destination),
              "beforeCoreSha256": BEFORE, "candidateCoreSha256": AFTER,
              "copiedSources": len(names), "libraryCandidate": args.library,
              "checksRun": False}
    (destination / "prepare.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
