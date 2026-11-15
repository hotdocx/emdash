#!/usr/bin/env python3
"""Recover the exact two frame maps in the pinned native reconstruction.

The generated declarations are audit references, not operational encodings.
The proof uses the generic whole represented-base-change comparison.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
RECEIPT = "20261115T012408Z-2b48788e14614b46a3897c22c820d342"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build():
    inspection = load("native_inspection", HERE.parent / "identity_image_review/inspect.py")
    old = load("native_parameters", HERE.parent / "sigma_map_endpoint_review/build_reference.py")
    parts = inspection.parts
    rows = [s for s in (FORMAL / "logs/check-runs" / (RECEIPT + ".log")).read_text().splitlines()
            if s.startswith("λ C x y ")]
    assert len(rows) == 1
    normal = rows[0]
    pin = json.loads((HERE.parent / "native_reconstruction_assembly/inspection.json").read_text())
    assert hashlib.sha256(normal.encode()).hexdigest() == pin["normalFormSha256"]
    assert normal.split(", ", 1)[0][2:].split() == old.ARGS.split()
    outer = parts(normal.split(", ", 1)[1])
    left = parts(outer[-2])
    t = parts(parts(left[-1])[2])
    z = parts(outer[4])
    assert t[0] == z[0] == "@hom_precomp_along_fapp0"
    assert t[1] == z[1] and t[5:8] == z[5:8]

    def leaves(term):
        fields = parts(term)
        if fields[0] == "@comp_fapp0" and fields[1] == "Cat_cat":
            return leaves(fields[-2]) + leaves(fields[-1])
        return [term]

    source, target = leaves(t[3]), leaves(z[3])
    assert len(source) == len(target) == 6 and source[5] == target[5]
    tele = parts(parts(parts(source[4])[3])[3])
    assert tele[0] == "@hom_int_precomp_tele_func"
    coefficient, base, functor, y, x = tele[1:]
    assert coefficient == "C" and x == "x" and y == "x2"
    observed = parts(parts(source[0])[3])
    observed_target = parts(parts(target[0])[3])
    assert observed[0] == observed_target[0] == "@fapp0_func"
    point, target_point = parts(observed[-1]), parts(observed_target[-1])
    assert point[0] == target_point[0] == "@Struct_sigma"
    k, v = point[-2:]
    target_k, target_v = target_point[-2:]
    assert v == target_v == "v" and target_k == "y2"
    params, args = old.PARAMS, old.ARGS
    ref = lambda name: f"(@native_basechange_{name} {args})"
    def decl(name, typ, body):
        return f"symbol native_basechange_{name} {params}\n : {typ}\n≔ {body};\n\n"
    output = """/* Exact frame maps from the original higher-cell reconstruction.
   Proof-only references.  No primitive, rewrite, or operational proof input. */
require open emdash.native_rep_basechange_negative;
require open emdash.native_intrinsic_dual_source_unit_controls;
require open emdash.native_actual_graph_higher;
require open emdash.native_const_section_comp_unit_overlap;

// Type the total-dual base change before its actual functor argument unfolds.
symbol native_rep_negative_total [K C : Cat] (F : τ (Functor K C)) (x : τ (Obj C))
 : τ (Functor (TotalOp_cat (@Sigma_cat K (@hom_ C K F x)))
    (TotalOp_cat (@Sigma_cat C (@hom_ C C (@id_func C) x))))
≔ @TotalOp_func (@Sigma_cat K (@hom_ C K F x)) (@Sigma_cat C (@hom_ C C (@id_func C) x))
    (@sigma_pullback_total_func K C F (@hom_ C C (@id_func C) x));

"""
    output += decl("base", "Cat", base)
    output += decl("functor", f"τ (Functor {ref('base')} C)", functor)
    output += decl("object", f"τ (Obj {ref('base')})", k)
    output += decl("index", "Cat", t[1])
    output += decl("tail", f"τ (Functor {ref('index')} (TotalOp_cat (Hom_cat C x x2)))", source[5])
    output += decl("source_frame", f"τ (Functor {ref('index')} {t[2]})", t[3])
    output += decl("target_frame", f"τ (Functor {ref('index')} {z[2]})", z[3])
    output += decl("total", f"τ (Functor {t[2]} {z[2]})",
                   f"@native_rep_negative_total {ref('base')} C {ref('functor')} x")
    output += f"""symbol native_basechange_native_frame_path {params}
 : τ (@= (Functor {ref('index')} {z[2]})
    (@comp_cat_fapp0 _ _ _ {ref('total')} {ref('source_frame')})
    {ref('target_frame')})
≔
begin
  assume {args};
  simplify;
  refine @eq_trans _ _ _ _
    (@comp_assoc Cat_cat {ref('index')} (TotalOp_cat (Hom_cat C x x2)) {t[2]} {z[2]}
      {ref('total')}
      (@native_rep_negative_frame {ref('base')} C {ref('functor')} x x2 {ref('object')} v)
      {ref('tail')})
    (@eq_ap
    (Functor (TotalOp_cat (Hom_cat C x x2)) {z[2]})
    (Functor {ref('index')} {z[2]})
    (λ L, @comp_cat_fapp0 _ _ _ L {ref('tail')})
    _ _ (@native_rep_negative_basechange_path {ref('base')} C {ref('functor')}
      x x2 {ref('object')} v))
end;
"""
    return output, {"receipt": RECEIPT, "normalFormSha256": pin["normalFormSha256"],
                    "sourceFrameSha256": hashlib.sha256(t[3].encode()).hexdigest(),
                    "targetFrameSha256": hashlib.sha256(z[3].encode()).hexdigest(),
                    "commonTailSha256": hashlib.sha256(source[5].encode()).hexdigest(),
                    "referenceSha256": hashlib.sha256(output.encode()).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source, record = build()
    if args.write:
        (HERE / "native.lpfragment").write_text(source)
        (HERE / "native_origin.json").write_text(json.dumps(record, indent=2) + "\n")
    else:
        assert source == (HERE / "native.lpfragment").read_text()
        assert record == json.loads((HERE / "native_origin.json").read_text())
    print(f"Exact native frame maps verified: {len(source.encode())} bytes")
