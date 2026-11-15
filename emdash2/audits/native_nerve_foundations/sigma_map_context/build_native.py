#!/usr/bin/env python3
"""Extract the real Sigma-map data and instantiate the generic whole comparison."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
PARENT = HERE.parent / "sigma_map_endpoint_review"

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def build():
    old = module("endpoint_builder", PARENT / "build_reference.py")
    inspect = module("endpoint_inspection", HERE.parent / "identity_image_review" / "inspect.py")
    lines = (FORMAL / "logs/check-runs" / (old.SOURCE_RECEIPT + ".log")).read_text().splitlines()
    normal = [s for s in lines if s.startswith("λ C x y ")]
    assert len(normal) == 1
    assert hashlib.sha256(normal[0].encode()).hexdigest() == old.NORMAL_SHA
    outer = inspect.parts(normal[0].split(", ", 1)[1])
    action = inspect.parts(inspect.parts(outer[-1])[-1])
    mapper = inspect.parts(action[3])
    assert action[0] == "@fapp1_fapp0" and mapper[0] == "@sigma_map_func"
    params, args = old.PARAMS, old.ARGS
    w = "(@LaxArrow_cat C)"
    q = "(@lax_edge C x y u)"
    r = "(@lax_edge C x2 y2 v)"
    a = "(@lax_square C x x2 y y2 u v a b alpha)"
    b = "(@lax_square C x x2 y y2 u v a2 b2 beta)"
    h = f"(fapp0 (@native_current_moving_lift {args.removesuffix(' theta')}) theta)"
    k = f"(TotalOp_cat (Hom_cat {w} {q} {r}))"
    e = f"(@native_sigma_context_family {w} {q} {r} {b})"
    d = f"(@native_sigma_actual_target_family {args})"
    ff = f"(@native_sigma_actual_displayed {args})"
    src = f"(@native_sigma_actual_source {args})"
    dst = f"(@native_sigma_endpoint_value {args})"
    total_e, total_d = f"(@Sigma_cat {k} {e})", f"(@Sigma_cat {k} {d})"
    functor = f"(@sigma_map_func {k} {e} {d} {ff})"
    domain = f"(Hom_cat {total_e} {src} {dst})"
    codomain = f"(Hom_cat {total_d} (fapp0 {functor} {src}) (fapp0 {functor} {dst}))"
    local_args = f"{w} {q} {r} {a} {b} {h} {d} {ff}"
    source = """/* Exact native Sigma-map data; diagnostic aliases, no new operational owners. */
require open emdash.native_sigma_context_controls;
require open emdash.native_fibre_precomp_native;

"""
    source += f"symbol native_sigma_actual_source_family_path {params}\n : τ (@= (Catd {k}) (@native_sigma_endpoint_family {args}) {e})\n≔ @eq_refl _ _;\n\n"
    source += f"symbol native_sigma_actual_target_family {params}\n : τ (Catd {k})\n≔ {mapper[3]};\n\n"
    source += f"symbol native_sigma_actual_displayed {params}\n : τ (Functord {e} {d})\n≔ {mapper[4]};\n\n"
    source += f"symbol native_sigma_actual_source {params}\n : τ (Obj {total_e})\n≔ {action[4]};\n\n"
    source += f"symbol native_sigma_actual_source_path {params}\n : τ (@= (Obj {total_e}) {src} (@native_sigma_context_source {w} {q} {r} {b}))\n≔ @eq_refl _ _;\n\n"
    source += f"symbol native_sigma_actual_hom {params}\n : τ (Functor {domain} {codomain})\n≔ @fapp1_func {total_e} {total_d} {functor} {src} {dst};\n\n"
    source += f"symbol native_sigma_actual_hom_path {params}\n : τ (@= (Functor {domain} {codomain})\n    (@native_sigma_actual_hom {args})\n    (@native_sigma_context_retyped_pair {local_args}))\n≔ @native_sigma_context_hom_path {local_args};\n"
    projection = "require open emdash.native_sigma_context_native;\n\n"
    projection += f"symbol native_sigma_actual_action_path {params}\n (t : τ (Obj {domain}))\n : τ (@= (Obj {codomain})\n    (fapp0 (@native_sigma_actual_hom {args}) t)\n    (fapp0 (@native_sigma_context_retyped_pair {local_args}) t))\n≔ @eq_ap (Functor {domain} {codomain}) (Obj {codomain})\n    (λ L, fapp0 L t) _ _ (@native_sigma_actual_hom_path {args});\n"
    report = {"sourceReceipt": old.SOURCE_RECEIPT, "sourceNormalFormSha256": old.NORMAL_SHA,
              "targetFamily": inspect.signature(mapper[3]), "displayedMap": inspect.signature(mapper[4]),
              "sourceEndpoint": inspect.signature(action[4]), "sourceSha256": hashlib.sha256(source.encode()).hexdigest(),
              "projectionSha256": hashlib.sha256(projection.encode()).hexdigest(),
              "boundary": "Exact existing whole map data with derived generic comparison; original raw arrow is not reconstructed or replaced here."}
    return source, projection, report

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source, projection, report = build()
    if args.write:
        (HERE / "native.lpfragment").write_text(source)
        (HERE / "native_action.lpfragment").write_text(projection)
        (HERE / "native_origin.json").write_text(json.dumps(report, indent=2) + "\n")
    else:
        assert (HERE / "native.lpfragment").read_text() == source
        assert (HERE / "native_action.lpfragment").read_text() == projection
        assert json.loads((HERE / "native_origin.json").read_text()) == report
    print(f"Exact native Sigma-map consumer verified: {len(source.encode())} bytes")
