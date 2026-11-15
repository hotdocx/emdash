#!/usr/bin/env python3
"""Build exact, shared references for the native reconstruction's first factor."""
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

def build(before=False, tail=True, unit=True):
    old = load("endpoint", HERE.parent / "sigma_map_endpoint_review" / "build_reference.py")
    inspect = load("inspect_native", HERE.parent / "identity_image_review" / "inspect.py")
    record = json.loads((HERE / "inspection.json").read_text())
    normals = [s for s in (FORMAL / "logs/check-runs" / (RECEIPT + ".log")).read_text().splitlines() if s.startswith("λ C x y ")]
    assert len(normals) == 1
    normal = normals[0]
    assert hashlib.sha256(normal.encode()).hexdigest() == record["normalFormSha256"]
    assert normal.split(", ", 1)[0][2:].split() == old.ARGS.split()
    parts = inspect.parts
    outer = parts(normal.split(", ", 1)[1])
    left, right = parts(outer[-2]), parts(outer[-1])
    identity, h = parts(left[-1]), parts(left[3])
    pullback = parts(h[3])
    assert outer[0] == "@comp_fapp0" and len(outer) == 7
    assert left[0] == right[0] == "@fapp1_fapp0"
    assert left[1:4] == right[1:4]
    assert identity[0] == "id" and left[4] == left[5] == identity[2] == right[4]
    assert h[0] == "@fapp1_func" and pullback[0] == "@sigma_pullback_total_func"
    dual = parts(left[2])
    assert dual[0] == "CoAbove2_cat" and parts(dual[1])[0] == "Op_cat"
    assert parts(dual[1])[1] == outer[1]
    assert "(@fapp1_fapp0 " + " ".join(h[1:]) + " " + identity[2] + ")" == outer[3]
    xp, yp = parts(h[4]), parts(h[5])
    assert xp[0] == yp[0] == "@Struct_sigma"
    fam = parts(pullback[4])
    assert fam[0] == "@hom_"
    params, args = old.PARAMS, old.ARGS
    ref = lambda name: f"(@native_recon_{name} {args})"
    def readback(name):
        template = (HERE / "explicit_normal.lpfragment").read_text()
        command = template[template.index("compute λ C"):]
        old_value = "sigma_Snd (fapp0 (@native_current_graph_fibre_action C x y x1 y1 u v a a1 b b1 alpha beta A) theta)"
        assert command.count(old_value) == 1
        command = command.replace(old_value,
            f"@native_recon_{name} C x y x1 y1 u v a a1 b b1 alpha beta A theta")
        return 'flag "print_implicits" on;\nflag "print_domains" off;\n' + command + '\nflag "print_implicits" off;\n\n'
    source = """/* Exact original data shared by the mapped-unit and composition consumers.
   These are diagnostic definitions, not new operational interfaces. */
require open emdash.native_intrinsic_dual_source_unit_controls;
require open emdash.native_actual_graph_higher;
require open emdash.native_const_section_comp_unit_overlap;
require open emdash.native_transport_unit_image;

"""
    if not before:
        source += "require open emdash.native_recon_hom_staged;\nrequire open emdash.native_recon_hom_family_paths;\n\n"
        if tail:
            source += "require open emdash.native_recon_tail_staged;\n\n"
            if unit:
                source += "require open emdash.native_recon_unit_value_staged;\n\n"
    def decl(name, typ, body):
        return f"symbol native_recon_{name} {params}\n : {typ}\n≔ {body};\n\n"
    source += decl("ambient", "Cat", outer[1])
    source += decl("domain", "Cat", left[1])
    source += decl("base", "Cat", pullback[1])
    source += decl("base_map", f"τ (Functor {ref('base')} {pullback[2]})", pullback[3])
    map_body = left[3] if before else (
        f"@native_recon_hom_staged {ref('base')} {pullback[2]} {ref('base_map')} "
        f"{fam[-1]} {xp[-2]} {yp[-2]} {xp[-1]} {yp[-1]}")
    source += decl("map", f"τ (Functor {ref('domain')} (TotalOp_cat {ref('ambient')}))", map_body)
    if not before and tail:
        source += readback("map")
    source += decl("unit_total", "Cat", identity[1])
    argument_body = identity[2]
    if not before and tail:
        precomp = parts(argument_body)
        assert precomp[0] == "@hom_precomp_along_fapp0" and len(precomp) == 9
        pair = parts(precomp[-1])
        assert pair[0] == "@Struct_sigma" and len(pair) == 5 and pair[-1] == "alpha"
        family_body = parts(parts(pair[2])[-1])
        assert family_body[0] == "Hom_cat" and len(family_body) == 4
        tail_value = (f"(@native_recon_tail_staged {ref('base')} {pullback[2]} {ref('base_map')} "
                      f"{fam[-1]} {xp[-2]} {yp[-2]} {xp[-1]} {family_body[-1]} {pair[-2]} {pair[-1]})")
        argument_body = "fapp0 (@hom_precomp_along_func " + " ".join(precomp[1:8]) + ") " + tail_value
    source += decl("argument", f"τ (Obj {ref('domain')})", argument_body)
    if not before and tail:
        source += readback("argument")
    source += decl("middle", f"τ (Obj {ref('ambient')})", f"fapp0 {ref('map')} {ref('argument')}")
    source += decl("target", f"τ (Obj {ref('ambient')})", outer[4])
    carrier = f"(Obj (Hom_cat (TotalOp_cat {ref('ambient')}) {ref('middle')} {ref('middle')}))"
    unit_arguments = (f"{ref('base')} {pullback[2]} (TotalOp_cat {ref('ambient')})\n    "
                      f"{ref('base_map')} {fam[-1]} {xp[-2]} {yp[-2]} {xp[-1]} {yp[-1]} {ref('map')} {ref('argument')}")
    left_body = (f"@native_recon_unit_value_staged {unit_arguments}" if not before and tail and unit else
        f"fapp0 (@fapp1_func {ref('domain')} (TotalOp_cat {ref('ambient')}) {ref('map')} {ref('argument')} {ref('argument')}) (@id {ref('unit_total')} {ref('argument')})")
    source += decl("left", f"τ {carrier}", left_body)
    if not before and tail and unit:
        source += readback("left")
    source += decl("left_unit_path", f"τ (@= {carrier} {ref('left')} (@id (TotalOp_cat {ref('ambient')}) {ref('middle')}))",
        f"@native_transport_unit_image {unit_arguments}")
    boundary = "require open emdash.native_recon_unit_reference;\n\n" + decl("boundary_path",
        f"τ (@= (Obj {ref('ambient')}) {ref('middle')} {ref('target')})", "@eq_refl _ _")
    report = {"receipt": RECEIPT, "normalFormSha256": record["normalFormSha256"],
              "staged": not before, "tailStaged": not before and tail,
              "unitStaged": not before and tail and unit,
              "originalMapSha256": hashlib.sha256(left[3].encode()).hexdigest(),
              "originalArgumentSha256": hashlib.sha256(identity[2].encode()).hexdigest(),
              "originalLeftSha256": hashlib.sha256(outer[-2].encode()).hexdigest(),
              "sourceSha256": hashlib.sha256(source.encode()).hexdigest(),
              "boundarySha256": hashlib.sha256(boundary.encode()).hexdigest(),
              "facts": {"sameWholeMapInBothFactors": True, "mapTargetIsTotalDualOfAmbient": True,
                        "middleIsWholeMapObjectProjection": True,
                        "unitObjectIsRightMapSource": True},
              "boundary": "Actual first factor only; middle/target agreement is checked separately, not assumed."}
    return source, boundary, report

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--before", action="store_true")
    parser.add_argument("--hom-only", action="store_true")
    parser.add_argument("--tail-only", action="store_true")
    args = parser.parse_args()
    assert sum([args.before, args.hom_only, args.tail_only]) <= 1
    source, boundary, report = build(before=args.before, tail=not args.hom_only,
                                   unit=not args.tail_only)
    suffix = "_before" if args.before else "_hom" if args.hom_only else "_tail" if args.tail_only else ""
    source_path = HERE / ("unit_reference" + suffix + ".lpfragment")
    boundary_path = HERE / ("boundary" + suffix + ".lpfragment")
    report_path = HERE / ("reference_origin" + suffix + ".json")
    if args.write:
        source_path.write_text(source.rstrip() + "\n")
        boundary_path.write_text(boundary.rstrip() + "\n")
        report_path.write_text(json.dumps(report, indent=2) + "\n")
    else:
        # The replayer restores the checked trailing blank line. Git stores
        # canonical one-newline fragments while receipt input bytes stay exact.
        assert source_path.read_text() + "\n" == source
        assert boundary_path.read_text() + "\n" == boundary
        assert json.loads(report_path.read_text()) == report
    print(f"Exact mapped-unit references verified: {len(source.encode())} bytes")
