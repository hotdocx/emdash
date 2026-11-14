#!/usr/bin/env python3
"""Reproduce the exact proof-only Sigma-map target from its pinned normal form."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
SOURCE_RECEIPT = "20261114T143802Z-cde57543ebf4425ab28db47a19993451"
NORMAL_SHA = "7ccf3d6ee66eb42a91b30eefa258adc51130ef1ab61328dd337547865de6f121"
PARAMS = """[C : Cat]
 (x y x2 y2 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x2 y2))
 (a a2 : τ (Hom C x x2)) (b b2 : τ (Hom C y y2))
 (alpha : τ (Obj (@homdc_square_fibre C x x2 y y2 u v a b)))
 (beta : τ (Obj (@homdc_square_fibre C x x2 y y2 u v a2 b2)))
 (A : τ (Hom (Hom_cat C x x2) a a2))
 (theta : τ (Obj (@native_current_moving_fibre C x y x2 y2 u v a a2 b b2 alpha beta A)))"""
ARGS = "C x y x2 y2 u v a a2 b b2 alpha beta A theta"


def build(log_path=None):
    spec = importlib.util.spec_from_file_location("native_identity_inspection",
        HERE.parent / "identity_image_review" / "inspect.py")
    inspection = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inspection)
    log_path = log_path or FORMAL / "logs/check-runs" / (SOURCE_RECEIPT + ".log")
    normals = [line for line in log_path.read_text().splitlines() if line.startswith("λ C x y ")]
    assert len(normals) == 1
    normal = normals[0]
    assert hashlib.sha256(normal.encode()).hexdigest() == NORMAL_SHA
    parts = inspection.parts
    outer = parts(normal.split(", ", 1)[1])
    action = parts(parts(outer[-1])[-1])
    assert action[0] == "@fapp1_fapp0"
    mapper = parts(action[3])
    assert mapper[0] == "@sigma_map_func"
    base, family, _, _ = mapper[1:]
    target = action[5]
    source = """/* Exact native Sigma-map target extracted from a retained normal form.
   Diagnostic reference only; no operational owner or rewrite is introduced. */
require open emdash.native_intrinsic_dual_source_unit_controls;
require open emdash.native_actual_graph_higher;
require open emdash.native_const_section_comp_unit_overlap;

"""
    source += f"symbol native_sigma_endpoint_base {PARAMS} : Cat ≔ {base};\n\n"
    source += f"symbol native_sigma_endpoint_family {PARAMS}\n : τ (Catd (@native_sigma_endpoint_base {ARGS})) ≔ {family};\n\n"
    source += f"symbol native_sigma_endpoint_value {PARAMS}\n : τ (Obj (@Sigma_cat (@native_sigma_endpoint_base {ARGS}) (@native_sigma_endpoint_family {ARGS})))\n≔ {target};\n"
    short = f"(@native_sigma_endpoint_value {ARGS})"
    base_ref = f"(@native_sigma_endpoint_base {ARGS})"
    family_ref = f"(@native_sigma_endpoint_family {ARGS})"
    control = "require open emdash.native_sigma_endpoint_reference;\n\n" + f"""symbol native_sigma_endpoint_pair_path {PARAMS}
 : τ (@= (Obj (@Sigma_cat {base_ref} {family_ref}))
    {short}
    (@Struct_sigma (Obj {base_ref}) (λ k : τ (Obj {base_ref}), Obj (@Fibre_cat {base_ref} {family_ref} k))
      (@sigma_obj_base {base_ref} {family_ref} {short})
      (@sigma_obj_fibre {base_ref} {family_ref} {short})))
≔ @eq_refl _ _;
"""
    report = {
        "schema": "emdash-native-sigma-endpoint-inspection-v1",
        "sourceReceipt": SOURCE_RECEIPT, "normalFormSha256": NORMAL_SHA,
        "sigmaMapBase": inspection.signature(base), "sigmaMapFamily": inspection.signature(family),
        "sourceEndpoint": inspection.signature(action[4]), "targetEndpoint": inspection.signature(target),
        "rawArrowBeforeIdentityRepair": inspection.signature(action[6]),
        "referenceSha256": hashlib.sha256(source.encode()).hexdigest(),
        "boundary": "Exact old normal-form subterm, checked against the current qualified source. Pair comparison is an experiment, not a supplied eta rule or a new operation."
    }
    return source, control, report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    reference, comparison, report = build(args.log)
    if args.output_dir:
        args.output_dir.mkdir(parents=True, exist_ok=True)
        (args.output_dir / "reference.lpfragment").write_text(reference)
        (args.output_dir / "pair_comparison.lpfragment").write_text(comparison)
        (args.output_dir / "inspection.json").write_text(json.dumps(report, indent=2) + "\n")
    else:
        assert reference == (HERE / "reference.lpfragment").read_text()
        assert comparison == (HERE / "pair_comparison.lpfragment").read_text()
        assert report == json.loads((HERE / "inspection.json").read_text())
    print(f"Exact Sigma endpoint reference verified: {len(reference.encode())} bytes")
