#!/usr/bin/env python3
"""Author the exact endpoint's existing raw-composition comparison and query."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build(log_path=None):
    origin = load_module("endpoint_origin", HERE / "build_reference.py")
    inspect = load_module("identity_inspection", HERE.parent / "identity_image_review" / "inspect.py")
    log_path = log_path or origin.FORMAL / "logs/check-runs" / (origin.SOURCE_RECEIPT + ".log")
    normal = [line for line in log_path.read_text().splitlines() if line.startswith("λ C x y ")]
    assert len(normal) == 1 and hashlib.sha256(normal[0].encode()).hexdigest() == origin.NORMAL_SHA
    parts = inspect.parts
    action = parts(parts(parts(normal[0].split(", ", 1)[1])[-1])[-1])
    mapper = parts(action[3])
    value = parts(action[5])
    assert value[0] == "@hom_precomp_along_fapp0" and len(value) == 9
    a, b, f, z, x, y, h, g = value[1:]
    assert a == mapper[1]
    params, args = origin.PARAMS, origin.ARGS
    ref = lambda name: f"(@native_sigma_endpoint_{name} {args})"
    base, family = ref("base"), ref("family")
    ambient, functor, apex = ref("ambient"), ref("map"), ref("apex")
    left, right, step, tail = ref("left"), ref("right"), ref("step"), ref("tail")
    source = """/* Reuse ordinary precomposition's existing raw-composition view.
   All extracted aliases below are diagnostic references, not new operations. */
require open emdash.native_sigma_endpoint_reference;

symbol native_precomp_raw_value_path [A B : Cat] (F : τ (Functor A B))
 (Z : τ (Obj B)) (X Y : τ (Obj A)) (h : τ (Hom A X Y))
 (g : τ (Hom B (fapp0 F Y) Z))
 : τ (@= (Obj (Hom_cat B (fapp0 F X) Z))
    (@hom_precomp_along_fapp0 A B F Z X Y h g)
    (@comp_fapp0 B (fapp0 F X) (fapp0 F Y) Z g (@fapp1_fapp0 A B F X Y h)))
≔ @eq_refl _ _;

"""
    aliases = [
        ("ambient", "Cat", b),
        ("map", f"τ (Functor {base} {ambient})", f),
        ("apex", f"τ (Obj {ambient})", z),
        ("left", f"τ (Obj {base})", x),
        ("right", f"τ (Obj {base})", y),
        ("step", f"τ (Obj (Hom_cat {base} {left} {right}))", h),
        ("tail", f"τ (Obj (Hom_cat {ambient} (fapp0 {functor} {right}) {apex}))", g),
    ]
    for name, type_, body in aliases:
        source += f"symbol native_sigma_endpoint_{name} {params}\n : {type_}\n≔ {body};\n\n"
    source += f"""symbol native_sigma_endpoint_composite {params}
 : τ (Obj (@Sigma_cat {base} {family}))
≔ @comp_fapp0 {ambient} (fapp0 {functor} {left}) (fapp0 {functor} {right}) {apex}
    {tail} (@fapp1_fapp0 {base} {ambient} {functor} {left} {right} {step});

symbol native_sigma_endpoint_composite_path {params}
 : τ (@= (Obj (@Sigma_cat {base} {family})) {ref('value')} {ref('composite')})
≔ @native_precomp_raw_value_path {base} {ambient} {functor} {apex} {left} {right} {step} {tail};

flag "print_implicits" off;
flag "print_domains" off;
"""
    # Reuse the original native binder telescope, preserving the observable variables.
    query = (HERE.parent / "identity_transfor_action" / "raw_normal_form.lpfragment").read_text()
    prefix = query[query.index("compute λ C : Cat,"):query.index(" sigma_Snd (fapp0")]
    prefix = prefix.replace("x1", "x2").replace("y1", "y2").replace("a1", "a2").replace("b1", "b2")
    source += prefix + f" {ref('composite')};\n"
    return source


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--log", type=Path)
    args = parser.parse_args()
    source = build(args.log)
    args.output.write_text(source)
    print(f"Exact composite reference authored: {len(source.encode())} bytes")
