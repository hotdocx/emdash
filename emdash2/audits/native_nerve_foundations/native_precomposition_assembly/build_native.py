#!/usr/bin/env python3
"""Retain the exact native precomposition input and its mapped-tail consumer."""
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
    inspector = load("native_inspector", HERE.parent / "identity_image_review/inspect.py")
    old = load("native_parameters", HERE.parent / "sigma_map_endpoint_review/build_reference.py")
    parts = inspector.parts
    lines = (FORMAL / "logs/check-runs" / (RECEIPT + ".log")).read_text().splitlines()
    normals = [s for s in lines if s.startswith("λ C x y ")]
    assert len(normals) == 1
    normal = normals[0]
    pin = json.loads((HERE.parent / "native_reconstruction_assembly/inspection.json").read_text())
    assert hashlib.sha256(normal.encode()).hexdigest() == pin["normalFormSha256"]
    assert normal.split(", ", 1)[0][2:].split() == old.ARGS.split()
    outer = parts(normal.split(", ", 1)[1])
    left = parts(outer[-2])
    h = parts(left[3])
    pullback = parts(h[3])
    xp, yp = parts(h[4]), parts(h[5])
    family = parts(pullback[4])
    t = parts(parts(left[-1])[2])
    z = parts(outer[4])
    assert t[0] == z[0] == "@hom_precomp_along_fapp0"
    assert t[1] == z[1] and t[5:8] == z[5:8]
    pair = parts(t[-1])
    fibre = parts(parts(pair[2])[-1])
    assert pair[0] == "@Struct_sigma" and pair[-1] == "alpha"
    assert fibre[0] == "Hom_cat"
    params, args = old.PARAMS, old.ARGS
    ref = lambda name: f"(@native_image_{name} {args})"
    bc = lambda name: f"(@native_basechange_{name} {args})"
    recon = lambda name: f"(@native_recon_{name} {args})"
    def decl(name, typ, body):
        return f"symbol native_image_{name} {params}\n : {typ}\n≔ {body};\n\n"
    source = """/* Exact precomposition parameters from the original reconstruction.
   These are proof-only references to existing operations and native data. */
require open emdash.native_precomp_image;
require open emdash.native_precomp_total;
require open emdash.native_rep_basechange_native;
require open emdash.native_recon_unit_reference;

"""
    source += decl("source_cat", "Cat", t[2])
    source += decl("target_cat", "Cat", z[2])
    source += decl("total", f"τ (Functor {ref('source_cat')} {ref('target_cat')})",
                   f"@native_precomp_total {bc('base')} C {bc('functor')} x")
    source += decl("fixed", f"τ (Obj {ref('source_cat')})", t[4])
    source += decl("p", f"τ (Obj {bc('index')})", t[5])
    source += decl("q", f"τ (Obj {bc('index')})", t[6])
    source += decl("cell", f"τ (Hom {bc('index')} {ref('p')} {ref('q')})", t[7])
    gp = f"(fapp0 {bc('source_frame')} {ref('p')})"
    gq = f"(fapp0 {bc('source_frame')} {ref('q')})"
    fv = f"(fapp0 {ref('total')} {ref('fixed')})"
    fp = f"(fapp0 {ref('total')} {gp})"
    fq = f"(fapp0 {ref('total')} {gq})"
    tail = (f"@native_recon_tail_staged {bc('base')} C {bc('functor')} "
            f"{family[-1]} {xp[-2]} {yp[-2]} {xp[-1]} {fibre[-1]} {pair[-2]} {pair[-1]}")
    source += decl("tail", f"τ (Hom {ref('source_cat')} {gq} {ref('fixed')})", tail)
    source += decl("mapped_tail", f"τ (Hom {ref('target_cat')} {fq} {fv})",
                   f"@fapp1_fapp0 {ref('source_cat')} {ref('target_cat')} {ref('total')} {gq} {ref('fixed')} {ref('tail')}")
    source += decl("intermediate", f"τ (Obj {recon('ambient')})",
                   f"@hom_precomp_along_fapp0 {bc('index')} {ref('target_cat')} "
                   f"(@comp_cat_fapp0 {bc('index')} {ref('source_cat')} {ref('target_cat')} {ref('total')} {bc('source_frame')}) "
                   f"{fv} {ref('p')} {ref('q')} {ref('cell')} {ref('mapped_tail')}")
    source += decl("mapped_source", f"τ (Obj {recon('ambient')})",
                   f"@fapp1_fapp0 {ref('source_cat')} {ref('target_cat')} {ref('total')} {gp} {ref('fixed')} "
                   f"(@hom_precomp_along_fapp0 {bc('index')} {ref('source_cat')} {bc('source_frame')} "
                   f"{ref('fixed')} {ref('p')} {ref('q')} {ref('cell')} {ref('tail')})")
    explicit = (HERE.parent / "native_reconstruction_assembly/explicit_normal.lpfragment").read_text()
    command = explicit[explicit.index("compute λ C"):]
    old_value = "sigma_Snd (fapp0 (@native_current_graph_fibre_action C x y x1 y1 u v a a1 b b1 alpha beta A) theta)"
    assert command.count(old_value) == 1
    source += 'flag "print_implicits" on;\nflag "print_domains" off;\n'
    for name in ['native_recon_middle', 'native_image_mapped_source']:
        source += command.replace(old_value, f"@{name} C x y x1 y1 u v a a1 b b1 alpha beta A theta") + '\n'
    source += 'flag "print_implicits" off;\n'
    source += f"""symbol native_image_total_path {params}
 : τ (@= (Functor {ref('source_cat')} {ref('target_cat')}) {ref('total')} {bc('total')})
≔
begin
  assume {args};
  simplify;
  refine @native_precomp_total_path {bc('base')} C {bc('functor')} x
end;

symbol native_image_frame_path {params}
 : τ (@= (Functor {bc('index')} {ref('target_cat')})
    (@comp_cat_fapp0 {bc('index')} {ref('source_cat')} {ref('target_cat')} {ref('total')} {bc('source_frame')}) {bc('target_frame')})
≔
begin
  assume {args};
  simplify;
  refine @native_precomp_total_frame_along_path {bc('index')} {bc('base')} C {bc('functor')}
    x x2 {bc('object')} v {bc('tail')}
end;

"""
    source += f"""symbol native_image_intertwiner_path {params}
 : τ (@= (Obj {recon('ambient')}) {recon('middle')} {ref('intermediate')})
≔
begin
  assume {args};
  simplify;
  refine @native_precomp_image_path {bc('index')} {ref('source_cat')} {ref('target_cat')}
    {ref('total')} {bc('source_frame')} {ref('fixed')} {ref('p')} {ref('q')} {ref('cell')} {ref('tail')}
end;

symbol native_image_tail_path {params}
 : τ (@= (Hom {ref('target_cat')} {fq} {fv}) {ref('mapped_tail')} {z[-1]})
≔
begin
  assume {args};
  simplify;
  refine @eq_refl _ _
end;
"""
    boundary = 'require open emdash.native_precomp_native;\nflag "print_implicits" on;\n\n' + f"""symbol native_image_boundary_path {params}
 : τ (@= (Obj {recon('ambient')}) {recon('middle')} {recon('target')})
≔
begin
  assume {args};
  rewrite (@native_image_intertwiner_path {args});
  simplify native_image_intermediate;
  simplify rule off;
  rewrite (@native_image_frame_path {args});
  rewrite (@native_image_tail_path {args});
  simplify;
  refine @eq_refl _ _
end;
"""
    return source, boundary, {"receipt": RECEIPT, "normalFormSha256": pin["normalFormSha256"],
                              "nativeSha256": hashlib.sha256(source.encode()).hexdigest(),
                              "boundarySha256": hashlib.sha256(boundary.encode()).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source, boundary, record = build()
    for name, data in [("native.lpfragment", source), ("boundary.lpfragment", boundary),
                       ("origin.json", json.dumps(record, indent=2) + "\n")]:
        if args.write:
            (HERE / name).write_text(data)
        else:
            assert (HERE / name).read_text() == data, name
    print(f"Exact native precomposition input verified: {len(source.encode())} bytes")
