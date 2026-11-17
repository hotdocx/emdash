#!/usr/bin/env python3
"""Compare selected native commands; this is an inventory, not qualification."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'emdash2/scripts'))
from audit_rule_lhs import strip_comments


def commands(source):
    masked = strip_comments(source)
    masked = re.sub(r'"(?:\\.|[^"\\])*"', lambda m: ' ' * len(m.group()), masked)
    start = depth = 0
    result = []
    for i, char in enumerate(masked):
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
        elif char == ';' and depth == 0:
            raw = masked[start:i + 1]
            first = start + len(raw) - len(raw.lstrip())
            result.append({'text': re.sub(r'\s+', ' ', raw.strip()),
                           'line': source.count('\n', 0, first) + 1})
            start = i + 1
    assert depth == 0
    return result


def declarations(items):
    result = {}
    for item in items:
        match = re.match(r'(?:(?:injective|constant|protected|opaque|private)\s+)*symbol\s+(\S+)', item['text'])
        if match:
            result[match.group(1)] = item
        elif item['text'].startswith('inductive '):
            owner = re.match(r'inductive\s+(\S+)', item['text'])
            assert owner
            result[owner.group(1)] = item
            for constructor in re.finditer(r'\|\s*(\S+)', item['text']):
                result[constructor.group(1)] = item
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selection', type=Path,
                        default=ROOT / 'emdash2/tmp/probes/pi-sigma-frontend-20261117/selected_modules.json')
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('source_review.json'))
    args = parser.parse_args()
    old = subprocess.check_output(['git', 'show', 'f0e22340:emdash2/emdash3_2.lp'], cwd=ROOT, text=True)
    current = (ROOT / 'emdash2/emdash3_2.lp').read_text()
    assert hashlib.sha256(old.encode()).hexdigest() == '70b7a550b6d932dcfca561300b3ac0cf37f28dfca14afc2429249141eff5182e'
    previous = declarations(commands(old))
    current_commands = commands(current)
    active = declarations(current_commands)
    selection = json.loads(args.selection.read_text())
    rows, rules = [], []
    compact = lambda text: re.sub(r'\s+', '', text)
    for module in selection['modules']:
        for declaration in module['declarations']:
            name = declaration['name']
            native = 'Obj_func' if name == 'Obj_func__displayed_chain_mirror' else name
            before, after = previous.get(native), active.get(native)
            state = 'unchanged' if before and after and before['text'] == after['text'] else 'changed' if before and after else 'missing'
            rows.append({'module': module['name'], 'selectedName': name, 'nativeName': native,
                         'state': state, 'before': before, 'current': after,
                         'transferModifiers': declaration['modifiers'],
                         'transferBodyKind': declaration['bodyKind']})
        for rule in module['runtimeRules'] + module['proofRules']:
            fragment = compact(rule['sourceFragment'])
            matches = [c for c in current_commands if fragment in compact(c['text'])]
            rules.append({'module': module['name'], **rule,
                          'literalFragmentMatches': matches})
    report = {'status': 'selected command inventory; native/consumer qualification recorded separately',
              'baseline': 'f0e22340', 'baselineNativeSha256': hashlib.sha256(old.encode()).hexdigest(),
              'currentNativeSha256': hashlib.sha256(current.encode()).hexdigest(),
              'selectedModules': selection, 'declarations': rows, 'rules': rules}
    destination = args.output
    destination.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
    print('declarations:', {s: sum(r['state'] == s for r in rows) for s in ('unchanged', 'changed', 'missing')})
    print('rule fragments:', len(rules), 'unmatched:', sum(not r['literalFragmentMatches'] for r in rules))
    for rule in rules:
        if not rule['literalFragmentMatches']:
            print(rule['id'], rule['sourceFragment'])


if __name__ == '__main__':
    main()
