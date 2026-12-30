#!/usr/bin/env python3
import re
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit('usage: check_axioms.py Verify.lean axioms.log')
source = Path(sys.argv[1]).read_text()
log = Path(sys.argv[2]).read_text()
expected = sum(line.lstrip().startswith('#print axioms ') for line in source.splitlines())
pattern = re.compile(
    r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[(.*?)\])",
    re.S,
)
rows = pattern.findall(log)
if len(rows) != expected:
    raise SystemExit(f'axiom reports parsed={len(rows)}, expected={expected}')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, body in rows:
    axioms = set() if body is None else {
        item.strip() for item in body.replace('\n', ' ').split(',') if item.strip()
    }
    unknown = axioms - allowed
    if unknown:
        raise SystemExit(f'{name}: forbidden axioms {sorted(unknown)}')
if 'sorryAx' in log:
    raise SystemExit('sorryAx found in axiom report')
print(f'OK: {len(rows)}/{expected} axiom reports; only propext, Classical.choice, Quot.sound')
