#!/usr/bin/env python3
"""Reproduce the exact native whole-map reference from the pinned normal form."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
SOURCE_RECEIPT = "20261114T143802Z-cde57543ebf4425ab28db47a19993451"
NORMAL_SHA = "7ccf3d6ee66eb42a91b30eefa258adc51130ef1ab61328dd337547865de6f121"


def build(log_path=None):
    spec = importlib.util.spec_from_file_location("native_inspection",
        HERE.parent / "identity_image_review" / "inspect.py")
    inspection = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inspection)
    log_path = log_path or FORMAL / "logs/check-runs" / (SOURCE_RECEIPT + ".log")
    normals = [line for line in log_path.read_text().splitlines() if line.startswith("λ C x y ")]
    assert len(normals) == 1
    normal = normals[0]
    assert hashlib.sha256(normal.encode()).hexdigest() == NORMAL_SHA
    parts = inspection.parts
    action = parts(parts(parts(normal.split(", ", 1)[1])[-1])[-1])
    assert action[0] == "@fapp1_fapp0" and parts(action[3])[0] == "@sigma_map_func"
    target = parts(action[5])
    assert target[0] == "@hom_precomp_along_fapp0"
    functor = target[3]
    assert not any(re.search(r"\b" + v + r"\b", functor)
                   for v in ["a", "a2", "b", "b2", "alpha", "beta", "A", "theta"])
    params = """[C : Cat] (x y x2 y2 : τ (Obj C))
 (u : τ (Hom C x y)) (v : τ (Hom C x2 y2))"""
    w, q, r = "(@LaxArrow_cat C)", "(@lax_edge C x y u)", "(@lax_edge C x2 y2 v)"
    h, total = f"(Hom_cat {w} {q} {r})", f"(@PathOut_cat {w} {q})"
    type_ = f"(Functor (TotalOp_cat {h}) (TotalOp_cat {total}))"
    actual = "(@native_represented_exact_map C x y x2 y2 u v)"
    frame = f"(@native_represented_negative_frame {w} {q} {r})"
    fibre = f"(@TotalOp_func {h} {total} (@sigma_intro_tapp0_func {w} (@hom_ {w} {w} (@id_func {w}) {q}) {r}))"
    source = """/* Exact map from the native endpoint: compare whole maps, not observations. */
require open emdash.native_represented_fibre_negative;
require open emdash.native_intrinsic_dual_source_unit_controls;
require open emdash.native_actual_graph_higher;
require open emdash.native_const_section_comp_unit_overlap;

""" + f"""symbol native_represented_exact_map {params}
 : τ {type_}
≔ {functor};

symbol native_represented_exact_frame_path {params}
 : τ (@= {type_} {actual} {frame})
≔ @eq_refl _ _;

symbol native_represented_exact_fibre_path {params}
 : τ (@= {type_} {actual} {fibre})
≔ @eq_trans _ _ _ _ (@native_represented_exact_frame_path C x y x2 y2 u v)
    (@native_represented_negative_frame_path {w} {q} {r});
"""
    report = {"sourceReceipt": SOURCE_RECEIPT, "normalFormSha256": NORMAL_SHA,
        "extractedFunctor": inspection.signature(functor),
        "referenceSha256": hashlib.sha256(source.encode()).hexdigest(),
        "freeDataBoundary": "The map depends only on C,x,y,x2,y2,u,v. It does not contain the moving square/cell parameters. Exact source matching remains a proof obligation."}
    return source, report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    source, report = build(args.log)
    if args.output_dir:
        args.output_dir.mkdir(parents=True, exist_ok=True)
        (args.output_dir / "native.lpfragment").write_text(source)
        (args.output_dir / "native_origin.json").write_text(json.dumps(report, indent=2) + "\n")
    else:
        assert source == (HERE / "native.lpfragment").read_text()
        assert report == json.loads((HERE / "native_origin.json").read_text())
    print(f"Exact native whole-map source verified: {len(source.encode())} bytes")
