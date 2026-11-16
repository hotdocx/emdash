#!/usr/bin/env python3
"""Extract a source-pinned native nerve candidate; this is not a proof checker."""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2]
REPO = FORMAL.parent
INVENTORY = REPO / "docs/EMDASH_NATIVE_NERVE_MVP_SOURCE_INVENTORY.json"
CONTROLS = (
    "native_cube_indexed_coefficient_controls.lp",
    "native_indexed_coefficient_controls.lp",
    "native_comparison_coefficient_controls.lp",
)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def mask_comments(source: str) -> str:
    """Mask comments, retaining offsets/newlines and literal strings."""
    out = list(source)
    i, block, quoted = 0, 0, False
    while i < len(source):
        if block:
            if source.startswith("/*", i):
                out[i:i + 2] = "  "
                block += 1
                i += 2
            elif source.startswith("*/", i):
                out[i:i + 2] = "  "
                block -= 1
                i += 2
            else:
                if source[i] != "\n":
                    out[i] = " "
                i += 1
        elif quoted:
            if source[i] == "\\":
                i += 2
            else:
                quoted = source[i] != '"'
                i += 1
        elif source.startswith("/*", i):
            out[i:i + 2] = "  "
            block = 1
            i += 2
        elif source.startswith("//", i):
            end = source.find("\n", i)
            end = len(source) if end < 0 else end
            out[i:end] = " " * (end - i)
            i = end
        elif source[i] == '"':
            quoted = True
            i += 1
        else:
            i += 1
    if block or quoted:
        raise ValueError("unterminated comment/string")
    return "".join(out)


def commands(source: str) -> list[dict]:
    masked = mask_comments(source)
    if re.search(r"\bbegin\b", masked):
        raise ValueError("proof blocks require an explicit extraction review")
    start, depth, quoted, escaped = 0, [], False, False
    result = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for i, char in enumerate(masked):
        if quoted:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                quoted = False
            continue
        if char == '"':
            quoted = True
        elif char in "([{":
            depth.append(char)
        elif char in ")]}":
            if not depth or depth.pop() != pairs[char]:
                raise ValueError("unbalanced command delimiters")
        elif char == ";" and not depth:
            body = masked[start:i + 1].strip()
            declaration = re.match(r"(?:(?:injective|constant|opaque|private|protected)\s+)*symbol\s+([^\s:(\[]+)", body)
            kind = "symbol" if declaration else body.split(None, 1)[0]
            names = [declaration[1]] if declaration else []
            if kind == "inductive":
                datatype = re.match(r"inductive\s+([A-Za-z_][A-Za-z_0-9']*)\b", body)
                if not datatype or re.search(r"\bwith\b", body):
                    raise ValueError("inductive form requires explicit review")
                names = [datatype[1]] + re.findall(r"\|\s*([A-Za-z_][A-Za-z_0-9']*)\b", body)
            if kind not in {"symbol", "inductive", "require", "open", "rule", "unif_rule", "assert", "assertnot", "flag", "compute", "print", "type"}:
                raise ValueError(f"unreviewed command: {body[:100]}")
            if kind == "flag" and not re.fullmatch(r'flag\s+"print_(?:implicits|domains)"\s+(?:on|off)\s*;', body):
                raise ValueError(f"semantic flag needs explicit review: {body}")
            if declaration and not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", declaration[1]):
                raise ValueError("non-ASCII declaration needs explicit token review")
            result.append({"raw": source[start:i + 1], "body": body,
                           "kind": kind, "name": names[0] if names else None, "names": names,
                           "line": source.count("\n", 0, start) + 1})
            start = i + 1
    if masked[start:].strip() or depth or quoted:
        raise ValueError("unclosed final command")
    return result


def refs(command: dict) -> set[str]:
    body = re.sub(r'"(?:\\.|[^"\\])*"', " ", command["body"])
    return set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*", body))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--conservative-rules", action="store_true",
                        help="retain every audit rule, including unused diagnostic heads")
    args = parser.parse_args()
    inventory = json.loads(INVENTORY.read_text())
    exports = json.loads((HERE / "exports.json").read_text())["modules"]
    if not set(exports) <= inventory["inputs"].keys():
        raise SystemExit("MVP export is outside the qualified source inventory")
    source = args.source.resolve()
    for name, expected in inventory["inputs"].items():
        if digest((source / name).read_bytes()) != expected:
            raise SystemExit(f"pinned extraction input differs: {name}")

    # Existing production files are retained whole in this temporary candidate.
    # Their owner diffs require separate review before any production mutation.
    existing = {name for name in inventory["inputs"] if (FORMAL / name).is_file()}
    audit = set(inventory["inputs"]) - existing
    parsed = {name: commands((source / name).read_text()) for name in sorted(audit)}
    declarations = defaultdict(list)
    retained: set[tuple[str, int]] = set()
    observations: dict[str, list[dict]] = {}
    for name, cmds in parsed.items():
        for index, cmd in enumerate(cmds):
            for declared in cmd["names"]:
                declarations[declared].append((name, index))
            if args.conservative_rules and cmd["kind"] in {"rule", "unif_rule"}:
                retained.add((name, index))
            if name in exports and cmd["names"]:
                retained.add((name, index))
        if name in (*inventory["rootModules"], *CONTROLS):
            observations[name] = [c for c in cmds if c["kind"] in {"assert", "assertnot"}]

    # Conservative lexical closure: ambiguous names retain all definitions.
    # Modules and their relative import order remain distinct; this is not a
    # resolver, a semantic dependency proof, or a reason to drop any rule.
    pending = [parsed[n][i] for n, i in retained]
    pending += [c for cs in observations.values() for c in cs]
    needed = set()
    for name in existing:
        if name.endswith(".lp"):
            needed.update(refs({"body": mask_comments((source / name).read_text())}) & declarations.keys())
    rules = {}
    for name, cmds in parsed.items():
        for i, cmd in enumerate(cmds):
            if cmd["kind"] in {"rule", "unif_rule"}:
                if "↪" not in cmd["body"]:
                    raise ValueError("unreviewed rule syntax")
                rules[(name, i)] = refs({"body": cmd["body"].split("↪", 1)[0]}) & declarations.keys()
    while True:
        while pending:
            cmd = pending.pop()
            needed.update(refs(cmd))
            needed.update(cmd.get("names", []))
            for ref in refs(cmd) | set(cmd.get("names", [])):
                for key in declarations.get(ref, ()):
                    if key not in retained:
                        retained.add(key)
                        pending.append(parsed[key[0]][key[1]])
        # Generic rules remain. A rule guarded only by absent audit heads is
        # not exported; if another retained body introduces a guard, the next
        # iteration retains its complete rule family and dependencies.
        for key, guards in rules.items():
            if key not in retained and (not guards or guards & needed):
                retained.add(key)
                pending.append(parsed[key[0]][key[1]])
        if not pending:
            break
    selected = {name for name, _ in retained}
    renamed = {name: "emdash3_2_" + name for name in selected}
    requirements = {}
    for name, cmds in parsed.items():
        reqs = []
        seen_math = False
        for cmd in cmds:
            if cmd["kind"] in {"require", "open"}:
                if seen_math:
                    raise ValueError(f"late import requires an owner-order review: {name}")
                match = re.fullmatch(r"require\s+open\s+emdash\.([A-Za-z_0-9]+)\s*;", cmd["body"])
                if not match:
                    raise ValueError(f"unreviewed import in {name}: {cmd['body']}")
                reqs.append(match[1] + ".lp")
            elif cmd["kind"] in {"symbol", "inductive", "rule", "unif_rule"}:
                seen_math = True
            if cmd["kind"] not in {"require", "open"} and "emdash." in cmd["body"]:
                raise ValueError(f"qualified term needs explicit module renaming: {name}")
        requirements[name] = reqs

    def imports(name: str, trail: tuple[str, ...] = ()) -> list[str]:
        if name in trail:
            raise ValueError("cyclic source imports")
        result = []
        for dep in requirements.get(name, []):
            if dep in existing:
                result.append(dep)
            elif dep in selected:
                result.append(renamed[dep])
            else:
                result += imports(dep, (*trail, name))
        # Lambdapi rec_open ignores an already opened path. Preserve the first
        # occurrence when bypassing an empty audit wrapper.
        return [d for i, d in enumerate(result) if d not in result[:i]]

    out = Path(tempfile.mkdtemp(prefix="nerve-mvp-", dir=FORMAL / "tmp/probes/native_nerve_foundations"))
    for name in sorted(existing):
        shutil.copy2(source / name, out / name)
    mapping = []
    for name in sorted(selected):
        chunks = [f"/* Extracted native nerve candidate from {name}; source map: extraction.json. */\n"]
        chunks += [f"require open emdash.{Path(d).stem};\n" for d in imports(name)]
        for i, cmd in enumerate(parsed[name]):
            if (name, i) in retained:
                leading = cmd["raw"][:len(cmd["raw"]) - len(cmd["raw"].lstrip())]
                mapping.append({"source": name, "command": i, "sourceLine": cmd["line"],
                                "sourceTextLine": cmd["line"] + leading.count("\n"),
                                "targetTextLine": "".join(chunks).count("\n") + 2,
                                "textLines": len(cmd["raw"].strip().splitlines()),
                                "kind": cmd["kind"], "symbol": cmd["name"],
                                "form": ("defined-symbol" if "≔" in cmd["body"] else "declared-symbol")
                                    if cmd["kind"] == "symbol" else cmd["kind"],
                                "target": renamed[name], "sha256": digest(cmd["raw"].encode())})
                chunks += ["\n", cmd["raw"].strip(), "\n"]
        (out / renamed[name]).write_text("".join(chunks))

    reviewers = []
    for name, cmds in observations.items():
        target = "mvp_review_" + name
        reviewers.append(target)
        deps = imports(name)
        if name in selected:
            deps.append(renamed[name])
        text = "/* Preserved public-interface observations; not new structural laws. */\n"
        text += "".join(f"require open emdash.{Path(d).stem};\n" for d in deps)
        text += "\n\n".join(c["raw"].strip() for c in cmds) + "\n"
        (out / target).write_text(text)
    public_targets = [renamed[name] for name in exports]
    (out / "native_nerve_mvp_review.lp").write_text("\n".join(
        f"require open emdash.{Path(n).stem};" for n in [*public_targets, *reviewers]) + "\n")
    record = {"status": "source extraction map; execution qualification is recorded separately; no production files modified",
              "sourceInventorySha256": digest(INVENTORY.read_bytes()),
              "rootModules": {n: renamed[n] for n in inventory["rootModules"]},
              "exportModules": {n: renamed[n] for n in exports},
              "existingFiles": sorted(existing), "moduleMap": renamed,
              "existingOwnerChanges": {name: {
                  "productionSha256": digest((FORMAL / name).read_bytes()),
                  "candidateSha256": inventory["inputs"][name],
                  "status": "pending production owner review"}
                  for name in sorted(existing)
                  if digest((FORMAL / name).read_bytes()) != inventory["inputs"][name]},
              "retainedCommands": mapping,
              "ruleSelection": "all" if args.conservative_rules else "generic-and-reachable-guards",
              "omittedRules": [{"source": n, "command": i, "guards": sorted(guards)}
                  for (n, i), guards in rules.items() if (n, i) not in retained],
              "omittedDeclarations": [{"source": n, "symbol": c["name"]}
                  for n, cmds in parsed.items() for i, c in enumerate(cmds)
                  if c["names"] and (n, i) not in retained],
              "reviewers": reviewers,
              "observationCount": sum(map(len, observations.values())),
              "duplicateNames": {n: keys for n, keys in declarations.items() if len(keys) > 1}}
    record["outputHashes"] = {p.name: digest(p.read_bytes()) for p in sorted(out.glob("*.lp"))}
    (out / "extraction.json").write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n")
    print(f"Extracted {len(selected)} theory modules and {len(mapping)} mathematical commands; "
          f"{record['observationCount']} preserved public controls; "
          f"{len(record['omittedDeclarations'])} unused declarations omitted.")
    print(f"Candidate: {out}")


if __name__ == "__main__":
    main()
