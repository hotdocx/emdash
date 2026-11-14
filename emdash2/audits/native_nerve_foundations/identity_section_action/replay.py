#!/usr/bin/env python3
"""Replay canonical identity-section component and naturality experiments."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "raw_reconstruction_review/postwhisker_extraction"
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
sys.path.insert(0, str(FORMAL / "scripts"))
from check_registry import input_hashes  # noqa: E402


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise SystemExit("identity-section edit anchor is not unique")
    return source.replace(old, new, 1)


def edit_core(core, name):
    edit = json.loads((HERE / name).read_text())
    if digest(core) != edit["baseCoreSha256"]:
        raise SystemExit(f"identity-section base changed before {name}")
    source = core.read_text()
    if "replace" in edit:
        source = replace_once(source, (HERE / edit["replace"]).read_text(),
            (HERE / edit["with"]).read_text() + edit["separator"])
    else:
        if "replaceScalar" in edit:
            source = replace_once(source, edit["replaceScalar"], edit["withScalar"])
        source = replace_once(source, edit["anchor"],
            (HERE / edit["insert"]).read_text() + "\n" + edit["anchor"])
        if "projectionAnchor" in edit:
            source = replace_once(source, edit["projectionAnchor"],
                (HERE / edit["projectionInsert"]).read_text() + "\n" + edit["projectionAnchor"])
    core.write_text(source)
    if digest(core) != edit["candidateCoreSha256"]:
        raise SystemExit(f"identity-section edited source differs after {name}")


def main():
    record = json.loads((HERE / "verification.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=tuple(record["modes"]), default=record["defaultMode"])
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    mode = record["modes"][args.mode]
    parent = json.loads((PARENT / "verification.json").read_text())
    encoded = json.dumps(parent["modes"][record["parentMode"]], sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != record["parentModeSha256"]:
        raise SystemExit("identity-section parent mode changed")
    if digest(PARENT / "replay.py") != record["parentReplaySha256"]:
        raise SystemExit("identity-section parent replayer changed")
    for source, expected in record["artifacts"].items():
        if digest(HERE / source) != expected:
            raise SystemExit(f"identity-section artifact changed: {source}")
    output = subprocess.check_output([sys.executable, str(PARENT / "replay.py"),
        "--mode", record["parentMode"], "--assemble-only"], cwd=REPO, text=True)
    prefix = f"Exact postwhisker-extraction {record['parentMode']} assembly verified: "
    matches = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    if len(matches) != 1:
        raise SystemExit("cannot locate the exact identity-section parent package")
    package = Path(matches[0])
    for name, expected in parent["modes"][record["parentMode"]]["expectedInputs"].items():
        if digest(package / name) != expected:
            raise SystemExit(f"parent source changed before section edits: {name}")
    core = package / "emdash3_2.lp"
    stage = mode["stage"]
    if stage != "baseline":
        edit_core(core, "component_edit.json")
    if stage == "before-owner-order":
        edit_core(core, "naturality_before_owner_order.json")
    elif stage in ("naturality", "constant", "ordinary", "comparison", "inverse-cart"):
        edit_core(core, "naturality_edit.json")
    if stage in ("constant", "ordinary", "comparison", "inverse-cart"):
        edit_core(core, "constant_edit.json")
    if stage in ("ordinary", "comparison", "inverse-cart"):
        edit_core(core, "ordinary_edit.json")
    if stage == "comparison":
        edit_core(core, "comparison_edit.json")
    if stage == "inverse-cart":
        edit = json.loads((HERE / "inverse_cart_edit.json").read_text())
        owner = package / edit["owner"]
        if digest(owner) != edit["baseSha256"]:
            raise SystemExit("Cartesian inverse owner changed")
        owner.write_text(replace_once(owner.read_text(), edit["anchor"],
            (HERE / edit["insert"]).read_text() + "\n" + edit["anchor"]))
        if digest(owner) != edit["candidateSha256"]:
            raise SystemExit("Cartesian inverse edited source differs")
    for target, source in record["programs"].items():
        source = mode.get("programOverrides", {}).get(target, source)
        suffix = record.get("programSuffixes", {}).get(target, "").encode()
        (package / target).write_bytes((HERE / source).read_bytes() + suffix)
    if input_hashes([Path(mode["target"])], package) != mode["expectedInputs"]:
        raise SystemExit("identity-section inputs differ from the recorded scope")
    print(f"Exact identity-section {args.mode} assembly verified: {package}", flush=True)
    if args.assemble_only:
        return 0
    checker = Path(subprocess.check_output([sys.executable,
        str(REPO / "scripts/verification-toolchain.py"), "batch-path"], cwd=REPO, text=True).strip())
    if digest(checker / "lambdapi") != record["checkerSha256"]:
        raise SystemExit("identity-section checker changed")
    env = os.environ.copy()
    env.update(PATH=str(checker) + os.pathsep + env.get("PATH", ""),
        OCAMLRUNPARAM="o=20,v=1024", CAMLRUNPARAM="", EMDASH_LAMBDAPI_WARNINGS="1",
        EMDASH_LAMBDAPI_FLAGS="--too-long=0.5", EMDASH_LP_MEMORY_MIB=str(mode["memoryMiB"]),
        EMDASH_LP_FILE_MIB="64", EMDASH_LP_RESOURCE_BACKEND="auto")
    result = subprocess.run([sys.executable, str(FORMAL / "scripts/run_lambdapi.py"),
        "--no-colors", "--quiet", "--timeout-ms", str(mode["timeoutMs"]),
        "--package-root", str(package), mode["target"]], cwd=REPO, env=env,
        capture_output=True, text=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    receipts = [line.removeprefix("receipt: ") for line in result.stdout.splitlines() if line.startswith("receipt: ")]
    if len(receipts) != 1:
        raise SystemExit("cannot locate identity-section receipt")
    path = Path(receipts[0]).resolve()
    if not path.is_relative_to((FORMAL / "logs/check-runs").resolve()):
        raise SystemExit("receipt outside owning store")
    receipt = json.loads(path.read_text())
    if receipt["inputs"] != mode["expectedInputs"] or receipt["outcome"] != mode["expectedOutcome"]:
        raise SystemExit("identity-section result differs from recorded boundary")
    log = (FORMAL / receipt["log"]).read_text()
    for expected in mode.get("normalForms", []):
        if expected not in log.splitlines():
            raise SystemExit("identity-section higher-data normal form changed")
    normalized_lines = {
        hashlib.sha256(line.encode()).hexdigest()
        for line in log.splitlines() if line.startswith("λ ")
    }
    for expected in mode.get("normalFormHashes", []):
        if expected not in normalized_lines:
            raise SystemExit("identity-section diagnostic normal form changed")
    for expected in mode.get("failureContains", []):
        if expected not in log:
            raise SystemExit("identity-section diagnostic failed at a different boundary")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
