#!/usr/bin/env python3
"""Check the recorded diagnostic readbacks without claiming type checking."""
from pathlib import Path
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
record = json.loads((HERE / "readback.json").read_text())
helper = HERE.parent / "native_reconstruction_assembly/compare_readbacks.py"
assert hashlib.sha256(helper.read_bytes()).hexdigest() == record["comparisonScriptSha256"]
spec = importlib.util.spec_from_file_location("native_readback_comparison", helper)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
lines = (FORMAL / "logs/check-runs" / (record["receipt"] + ".log")).read_text().splitlines()
values = [line for line in lines if line.startswith("λ C x y ")]
assert len(values) >= 2
assert hashlib.sha256(values[-2].encode()).hexdigest() == record["originalMiddleNormalFormSha256"]
assert hashlib.sha256(values[-1].encode()).hexdigest() == record["mappedSourceNormalFormSha256"]
assert module.alpha_value(values[-2]) == module.alpha_value(values[-1])
print("Original and mapped-source readbacks agree modulo bound names; separate Lambdapi proof evidence is required.")
