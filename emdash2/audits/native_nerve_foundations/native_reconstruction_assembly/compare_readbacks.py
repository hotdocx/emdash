#!/usr/bin/env python3
"""Compare domain-elided printed LF values modulo binder names; diagnostic only.

Lambdapi separately owns typing and proof checking. This reader accepts only
application/parenthesis/lambda value syntax and rejects types, holes and products.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
TOKEN = re.compile(r"λ|[(),]|[^\sλ(),]+")


def alpha_value(source):
    tokens = TOKEN.findall(source)
    if any(any(c in t for c in ":[]{}") or t in ("Π", "→") or t.startswith(("?", "$")) for t in tokens):
        raise ValueError("unsupported printed syntax")
    index = 0
    def expression(env, stop=None):
        nonlocal index
        if index >= len(tokens):
            raise ValueError("empty expression")
        if tokens[index] == "λ":
            index += 1
            names = []
            while index < len(tokens) and tokens[index] != ",":
                name = tokens[index]
                if name in ("λ", "(", ")"):
                    raise ValueError("unsupported binder")
                names.append(name if name != "_" else None)
                index += 1
            if not names or index >= len(tokens):
                raise ValueError("missing lambda body")
            index += 1
            body = expression(env + names, stop)
            for _ in names:
                body = ("lambda", body)
            return body
        items = []
        while index < len(tokens) and tokens[index] != stop:
            token = tokens[index]
            if token == "(":
                index += 1
                item = expression(env, ")")
                if index >= len(tokens) or tokens[index] != ")":
                    raise ValueError("unclosed group")
                index += 1
            elif token == "λ":
                item = expression(env, stop)
            elif token in (",", ")", "_"):
                raise ValueError("unexpected token " + token)
            else:
                index += 1
                item = ("bound", env[::-1].index(token)) if token in env else ("symbol", token)
            items.append(item)
        if not items:
            raise ValueError("empty application")
        result = items[0]
        for item in items[1:]:
            result = ("apply", result, item)
        return result
    result = expression([])
    if index != len(tokens):
        raise ValueError("trailing tokens")
    return result


def digest(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()


def main():
    assert alpha_value("λ x, f x") == alpha_value("λ y, f y")
    assert alpha_value("λ x, (λ x, x)") == alpha_value("λ a, (λ b, b)")
    assert alpha_value("λ x, y") != alpha_value("λ y, y")
    assert alpha_value("λ x, f x") != alpha_value("λ x, g x")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt")
    args = parser.parse_args()
    record = json.loads((HERE / "inspection.json").read_text())
    original = [s for s in (FORMAL / "logs/check-runs" / (record["receipt"] + ".log")).read_text().splitlines() if s.startswith("λ C x y ")]
    assert len(original) == 1 and hashlib.sha256(original[0].encode()).hexdigest() == record["normalFormSha256"]
    spec = importlib.util.spec_from_file_location("inspection", HERE.parent / "identity_image_review" / "inspect.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    outer = module.parts(original[0].split(", ", 1)[1])
    left = module.parts(outer[-2])
    expected = [left[3], module.parts(left[-1])[2], outer[-2]]
    header = original[0].split(", ", 1)[0]
    observed = [s for s in (FORMAL / "logs/check-runs" / (args.receipt + ".log")).read_text().splitlines() if s.startswith("λ C x y ")]
    if not 1 <= len(observed) <= len(expected):
        raise ValueError("unexpected readback count")
    result = []
    for name, term, actual in zip(["map", "argument", "left"], expected, observed):
        want, got = alpha_value(header + ", " + term), alpha_value(actual)
        result.append({"name": name, "samePrintedValueModuloBinders": want == got,
                       "expectedValueHash": digest(want), "actualValueHash": digest(got)})
    print(json.dumps({"receipt": args.receipt, "qualification": "Printed value syntax only; typing/proofs are checked separately by Lambdapi.", "readbacks": result}, indent=2))
    if not all(r["samePrintedValueModuloBinders"] for r in result):
        raise SystemExit("printed value differs")


if __name__ == "__main__":
    main()
