#!/usr/bin/env python3
"""Author an exact whole-functor diagnostic from the pinned normal-form query."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]


def build(log_path=None):
    spec = importlib.util.spec_from_file_location("native_identity_inspection", HERE / "inspect.py")
    inspection = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inspection)
    record = json.loads((HERE / "explicit_arguments.json").read_text())
    log_path = log_path or (FORMAL / "logs/check-runs" / (record["receipt"] + ".log"))
    log = log_path.read_text()
    normal = [line for line in log.splitlines() if line.startswith("λ C x y ")]
    assert len(normal) == 1
    normal = normal[0]
    assert hashlib.sha256(normal.encode()).hexdigest() == record["normalFormSha256"]
    parts = inspection.parts
    action = parts(parts(normal.split(", ", 1)[1])[-2])
    identity = parts(action[-1])
    source_total = parts(parts(parts(action[1])[1])[1])
    identity_total = parts(identity[1])
    source_hom = parts(parts(source_total[2])[2])
    identity_hom = parts(parts(identity_total[2])[2])
    assert source_hom[:4] == identity_hom[:4]
    domain, target, left, right = source_hom[3], source_hom[1], source_hom[4], identity_hom[4]
    terms = " ".join([domain, target, left, right])
    assert not re.search(r"\b(?:a|a2|b|b2|alpha|beta|A|theta)\b", terms)
    return (
        "/* Exact native transport comparison; diagnostic, not an operational alias. */\n"
        "require open emdash.native_intrinsic_dual_source_unit_controls;\n"
        "require open emdash.native_actual_graph_higher;\n"
        "require open emdash.native_const_section_comp_unit_overlap;\n"
        "symbol native_actual_transport_comparison [C : Cat]\n"
        " (x y x2 y2 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x2 y2))\n"
        f" : τ (@= (Functor {domain} {target})\n   {left}\n   {right})\n"
        "≔ @eq_refl _ _;\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--log", type=Path)
    args = parser.parse_args()
    source = build(args.log)
    args.output.write_text(source)
    print(f"Authored {len(source.encode())} bytes; SHA256 {hashlib.sha256(source.encode()).hexdigest()}")
