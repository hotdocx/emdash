#!/usr/bin/env python3
"""Compare the printed whole-composite action with the original right factor.

This is syntactic diagnostic evidence. Lambdapi owns typing and equality proofs.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def compare(receipt):
    origin = json.loads((HERE.parent / "native_reconstruction_cancellation" /
                         "right_origin.json").read_text())
    parser = module("right_parts", HERE.parent / "identity_image_review" / "inspect.py")
    alpha = module("right_alpha", HERE.parent / "native_reconstruction_assembly" /
                   "compare_readbacks.py")
    old = [line for line in (FORMAL / "logs/check-runs" /
                            (origin["sourceReceipt"] + ".log")).read_text().splitlines()
           if line.startswith("λ C x y ")]
    assert len(old) == 1
    assert hashlib.sha256(old[0].encode()).hexdigest() == origin["normalFormSha256"]
    old_header, old_body = old[0].split(", ", 1)
    outer = parser.parts(old_body)
    assert outer[0] == "@comp_fapp0" and len(outer) == 7
    expected = outer[-1]
    assert hashlib.sha256(expected.encode()).hexdigest() == origin["originalRightSha256"]
    lines = (FORMAL / "logs/check-runs" / (receipt + ".log")).read_text().splitlines()
    observed = [line for line in lines if line.startswith("λ C x y ")]
    if len(observed) < 4:
        raise ValueError("new right-action observation has not been reached")
    actual = observed[-1]
    new_header, new_body = actual.split(", ", 1)
    want = alpha.alpha_value(old_header + ", " + expected)
    got = alpha.alpha_value(actual)
    a, b = parser.parts(expected), parser.parts(new_body)
    arguments = []
    if a[0] == b[0] == "@fapp1_fapp0" and len(a) == len(b) == 7:
        for name, before, after in zip(
                ("sourceCategory", "targetCategory", "functor", "sourceObject",
                 "targetObject", "arrow"), a[1:], b[1:]):
            x = alpha.alpha_value(old_header + ", " + before)
            y = alpha.alpha_value(new_header + ", " + after)
            arguments.append({"name": name, "sameModuloBinders": x == y,
                              "beforeValueHash": alpha.digest(x),
                              "afterValueHash": alpha.digest(y)})
    return {
        "receipt": receipt,
        "sourceReceipt": origin["sourceReceipt"],
        "qualification": "Printed values only; no typing or equality theorem is inferred.",
        "observationCount": len(observed),
        "samePrintedValueModuloBinders": want == got,
        "expectedValueHash": alpha.digest(want),
        "actualValueHash": alpha.digest(got),
        "expectedHead": a[0],
        "actualHead": b[0],
        "expectedBytes": len(expected.encode()),
        "actualBytes": len(new_body.encode()),
        "arguments": arguments,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipt")
    args = cli.parse_args()
    print(json.dumps(compare(args.receipt), indent=2))
