#!/usr/bin/env python3
"""Rebuild the reviewed owner candidate without editing production sources."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "mvp_extraction"
FORMAL = HERE.parents[2]
REPO = FORMAL.parent


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace-comma", action="store_true",
                        help="diagnostic-only type queries in the existing comma owner")
    parser.add_argument("--canonical-comma-family", action="store_true",
                        help="test the canonical represented-family alias and its old-view agreement")
    parser.add_argument("--without-sigma-map-identities", action="store_true",
                        help="isolate the two newly proposed whole Sigma-map identity rewrites")
    parser.add_argument("--stable-section-owner", action="store_true",
                        help="unselected control restoring the production section owner and its original projections")
    parser.add_argument("--comma-link-formation", action="store_true",
                        help="diagnostic-only formation of the localized comma-link type, without its proof body")
    args = parser.parse_args()
    if args.trace_comma and args.canonical_comma_family:
        parser.error("select one recorded comma variant")
    if args.stable_section_owner and (args.trace_comma or args.canonical_comma_family or args.without_sigma_map_identities):
        parser.error("the stable-section control is recorded separately")
    if args.comma_link_formation and (args.trace_comma or args.canonical_comma_family or args.without_sigma_map_identities or args.stable_section_owner):
        parser.error("the comma-link formation control is recorded separately")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--assemble-only"], cwd=REPO, text=True)
    prefix = "Exact native-nerve MVP extraction verified: "
    paths = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(paths) != 1:
        raise SystemExit("cannot locate the pinned MVP extraction")
    package = Path(paths[0]).resolve()
    for edit_file in ["sigma_inclusion_edit.json", "diagram_evaluation_edit.json"]:
        edit = json.loads((HERE / edit_file).read_text())
        target = package / edit["file"]
        before = (HERE / edit["replace"]).read_text()
        after = (HERE / edit["with"]).read_text()
        if digest(target) != edit["baseSha256"] or target.read_text() != before:
            raise SystemExit(f"reviewed owner base changed: {edit['file']}")
        target.write_text(after)
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit(f"reviewed owner result changed: {edit['file']}")
    if args.without_sigma_map_identities:
        edit = json.loads((HERE / "sigma_map_identity_edit.json").read_text())
        target = package / edit["file"]
        if digest(target) != edit["baseSha256"]:
            raise SystemExit("Sigma identity control base changed")
        before = (HERE / edit["replace"]).read_text() + edit.get("replaceSuffix", "")
        after = (HERE / edit["with"]).read_text() + edit.get("withSuffix", "")
        text = target.read_text()
        if text.count(before) != 1:
            raise SystemExit("Sigma identity control owner is not unique")
        target.write_text(text.replace(before, after, 1))
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit("Sigma identity control result changed")
    if args.stable_section_owner:
        for edit in json.loads((HERE / "stable_section_edits.json").read_text()):
            target = package / edit["file"]
            if digest(target) != edit["baseSha256"]:
                raise SystemExit("stable section control base changed")
            before = (HERE / edit["replace"]).read_text() + edit.get("replaceSuffix", "")
            after = (HERE / edit["with"]).read_text() + edit.get("withSuffix", "")
            text = target.read_text()
            if text.count(before) != 1:
                raise SystemExit("stable section control owner is not unique")
            target.write_text(text.replace(before, after, 1))
            if digest(target) != edit["candidateSha256"]:
                raise SystemExit("stable section control result changed")
    for edit in json.loads((HERE / "module_headers.json").read_text()):
        target = package / edit["file"]
        if digest(target) != edit["baseSha256"]:
            raise SystemExit(f"MVP module changed: {edit['file']}")
        text = target.read_text()
        if not text.startswith(edit["oldHeader"]):
            raise SystemExit("missing original extraction header")
        target.write_text(text.replace(edit["oldHeader"], edit["newHeader"], 1))
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit("MVP production header mismatch")
    # Protected-helper observations stay at their original semantic owner.
    edit = json.loads((HERE / "square_owner_checks_edit.json").read_text())
    target = package / edit["file"]
    if digest(target) != edit["baseSha256"]:
        raise SystemExit("square control owner changed")
    target.write_text(target.read_text() + (HERE / edit["append"]).read_text())
    if digest(target) != edit["candidateSha256"]:
        raise SystemExit("square control placement result changed")
    # Preserve candidate owner overrides; add only missing production dependencies.
    production = json.loads((HERE / "production_diagnostic_source.json").read_text())["inputs"]
    for name, expected in production.items():
        if digest(FORMAL / name) != expected:
            raise SystemExit(f"production diagnostic source changed: {name}")
        target = package / name
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(FORMAL / name, target)
    additional = json.loads((HERE / "production_additional_inputs.json").read_text())
    for name, expected in additional.items():
        if digest(FORMAL / name) != expected:
            raise SystemExit(f"production reviewer changed: {name}")
        target = package / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(FORMAL / name, target)
    programs = {
        "native_mvp_promotion_controls.lp": "promotion_controls.lpfragment",
        "native_mvp_comma_link_formation.lp": "comma_link_formation_driver.lpfragment",
        "native_mvp_owner_controls.lp": "controls.lpfragment",
        "emdash3_2_native_nerve_mvp.lp": "entrypoint.lpfragment",
        "examples/native_nerve_mvp.lp": "public_controls.lpfragment",
        "examples/native_nerve_pre_eta_higher.lp": "pre_eta_higher.lpfragment",
        "examples/native_nerve_pre_eta_square.lp": "pre_eta_square.lpfragment",
        "native_mvp_comma_prefix_trace.lp": "comma_prefix_trace.lpfragment",
        "native_mvp_comma_prefix_minimal.lp": "comma_prefix_minimal.lpfragment",
    }
    for name, source in programs.items():
        target = package / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((HERE / source).read_bytes())
    if args.trace_comma:
        edit = json.loads((HERE / "comma_trace_edit.json").read_text())
        target = package / edit["file"]
        if digest(target) != edit["baseSha256"]:
            raise SystemExit("comma trace source changed")
        target.write_bytes((HERE / edit["with"]).read_bytes())
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit("comma trace result changed")
    if args.canonical_comma_family:
        edit = json.loads((HERE / "comma_family_edit.json").read_text())
        target = package / edit["file"]
        if digest(target) != edit["baseSha256"]:
            raise SystemExit("canonical comma source changed")
        before = (HERE / edit["replace"]).read_text().rstrip("\n")
        after = (HERE / edit["with"]).read_text().rstrip("\n")
        text = target.read_text()
        if text.count(before) != 1:
            raise SystemExit("canonical comma owner is not unique")
        target.write_text(text.replace(before, after, 1))
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit("canonical comma result changed")
    if args.comma_link_formation:
        edit = json.loads((HERE / "comma_link_formation_edit.json").read_text())
        target = package / edit["file"]
        if digest(target) != edit["baseSha256"]:
            raise SystemExit("comma-link formation source changed")
        before = (HERE / edit["replace"]).read_text().rstrip("\n")
        after = (HERE / edit["with"]).read_text().rstrip("\n")
        source = target.read_text()
        if source.count(before) != 1:
            raise SystemExit("comma-link definition is not unique")
        target.write_text(source[:source.index(before)] + after + edit["trailer"])
        if digest(target) != edit["candidateSha256"]:
            raise SystemExit("comma-link formation result changed")
    print(f"Prepared native nerve owner candidate: {package}")


if __name__ == "__main__":
    main()
