#!/usr/bin/env python3
"""Verify the alternate-leg audit body against its pinned constructor normal form."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
record = json.loads((HERE / "normal_origin.json").read_text())
lines = (FORMAL / "logs/check-runs" / (record["sourceReceipt"] + ".log")).read_text().splitlines()
normal = [line for line in lines if line.startswith("λ K E D FF x y u v, ")]
assert len(normal) == 1
assert hashlib.sha256(normal[0].encode()).hexdigest() == record["normalFormSha256"]
body = normal[0].split(", ", 1)[1]
change = record["replacement"]
assert body.count(change["old"]) == change["occurrences"] == 1
expected = body.replace(change["old"], change["new"])
source = (HERE / "unit_controls.lpfragment").read_text()
actual = source.split("≔ ", 1)[1].split(";\n\n// The other leg", 1)[0]
assert actual == expected
print("Exact alternate-leg normal-form body verified")
