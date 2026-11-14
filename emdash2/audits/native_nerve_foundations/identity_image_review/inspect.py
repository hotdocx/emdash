#!/usr/bin/env python3
"""Read exact first-factor metadata from the retained explicit native normal form."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
RECEIPT = "20261114T143802Z-cde57543ebf4425ab28db47a19993451"


def parts(source):
    source = source.strip()
    if source.startswith("("):
        depth = 0
        for index, char in enumerate(source):
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
                if not depth:
                    break
        if index == len(source) - 1:
            return parts(source[1:-1])
    depth, start, result = 0, None, []
    for index, char in enumerate(source):
        if char in "([{":
            depth += 1
        elif char in ")]}" :
            depth -= 1
        if char.isspace() and not depth:
            if start is not None:
                result.append(source[start:index])
                start = None
        elif start is None:
            start = index
    if start is not None:
        result.append(source[start:])
    return result


def signature(term):
    return {"bytes": len(term.encode()), "sha256": hashlib.sha256(term.encode()).hexdigest(),
            "head": parts(term)[0]}


def inspect(log_path=None):
    log_path = log_path or (FORMAL / "logs/check-runs" / (RECEIPT + ".log"))
    lines = log_path.read_text().splitlines()
    candidates = [line for line in lines if line.startswith("λ C x y ")]
    if len(candidates) != 1:
        raise SystemExit("explicit normal form is not unique")
    normal = candidates[0]
    outer = parts(normal.split(", ", 1)[1])
    assert len(outer) == 7 and outer[0] == "@comp_fapp0"
    action = parts(outer[-2])
    assert len(action) == 7 and action[0] == "@fapp1_fapp0"
    identity = parts(action[-1])
    image_target = parts(action[2])
    target_is_dual = (image_target[0] == "CoAbove2_cat" and
                      parts(image_target[1])[0] == "Op_cat" and
                      parts(image_target[1])[1] == outer[1])
    assert len(identity) == 3 and identity[0] == "id"
    values = dict(zip(["source", "target", "functor", "from", "to"], action[1:6]))
    values.update(identityCategory=identity[1], identityObject=identity[2])
    reversed_source = parts(values["source"])
    assert reversed_source[0] == "CoAbove2_cat"
    transposed = parts(reversed_source[1])
    assert transposed[0] == "Op_cat"
    source_total, identity_total = parts(transposed[1]), parts(identity[1])
    assert source_total[0] == identity_total[0] == "@Sigma_cat"
    source_family, identity_family = parts(source_total[2]), parts(identity_total[2])
    assert source_family[0] == identity_family[0] == "@TotalOp_catd"
    source_hom, identity_hom = parts(source_family[2]), parts(identity_family[2])
    assert source_hom[0] == identity_hom[0] == "@hom_con"
    assert len(source_hom) == len(identity_hom) == 5
    return {
        "schema": "emdash-native-identity-argument-inspection-v1", "receipt": RECEIPT,
        "normalFormBytes": len(normal.encode()),
        "normalFormSha256": hashlib.sha256(normal.encode()).hexdigest(),
        "arguments": {key: signature(value) for key, value in values.items()},
        "imageTargetIsTotalDualOfCompositionCategory": target_is_dual,
        "identicalEndpoints": values["from"] == values["to"] == values["identityObject"],
        "sourceIsTotalDualOfIdentityCategory": transposed[1] == identity[1],
        "sameSigmaBase": source_total[1] == identity_total[1],
        "sameFamilyDualBase": source_family[1] == identity_family[1],
        "sameHomCategoryPointAndDomain": source_hom[1:4] == identity_hom[1:4],
        "sameHomFunctor": source_hom[4] == identity_hom[4],
        "differingFunctors": {"source": signature(source_hom[4]), "identity": signature(identity_hom[4])},
        "boundary": "Exact syntactic inspection only. The differing whole transport functors must be compared before claiming the source-category unit condition."
    }


def inspect_identity_transfor(log_path=None):
    """Locate the later identity-action annotation mismatch, without guessing a law."""
    log_path = log_path or (FORMAL / "logs/check-runs" / (RECEIPT + ".log"))
    normal = [line for line in log_path.read_text().splitlines()
              if line.startswith("λ C x y ")]
    if len(normal) != 1:
        raise SystemExit("explicit normal form is not unique")
    normal = normal[0]
    start = normal.find("(@tapp1_fapp0 ")
    if start < 0:
        raise SystemExit("identity off-diagonal action not found")
    depth = 0
    for end in range(start, len(normal)):
        if normal[end] == "(":
            depth += 1
        elif normal[end] == ")":
            depth -= 1
            if depth == 0:
                break
    action = parts(normal[start:end + 1])
    assert len(action) == 9
    identity = parts(action[-2])
    assert identity[0] == "id"
    category = parts(identity[1])
    assert category[0] == "Functor_cat"

    def first_difference(left, right, path=()):
        if left == right:
            return None
        a, b = parts(left), parts(right)
        if len(a) != len(b) or len(a) == 1 or a[0] != b[0]:
            return {"path": list(path), "left": signature(left), "right": signature(right),
                    "leftPrefix": left[:220], "rightPrefix": right[:220]}
        for index, (x, y) in enumerate(zip(a, b)):
            difference = first_difference(x, y, (*path, index))
            if difference:
                return difference
        return None

    return {
        "schema": "emdash-native-identity-transfor-inspection-v1",
        "sourceReceipt": log_path.stem,
        "normalFormSha256": hashlib.sha256(normal.encode()).hexdigest(),
        "sameSource": action[1] == category[1],
        "sameTarget": action[2] == category[2],
        "targetDifference": first_difference(action[2], category[2]),
        "boundary": "Syntactic inspection only; the same-target typing and strict identity action must be tested before relaxing the owner pattern. No identification of arbitrary dual categories is licensed."
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--identity-transfor", action="store_true")
    args = parser.parse_args()
    result = inspect_identity_transfor(args.log) if args.identity_transfor else inspect(args.log)
    print(json.dumps(result, ensure_ascii=False, indent=2))
