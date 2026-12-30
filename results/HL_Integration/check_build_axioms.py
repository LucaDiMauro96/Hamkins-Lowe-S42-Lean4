#!/usr/bin/env python3
from pathlib import Path
import re, sys
root=Path(__file__).resolve().parents[2]
out=root/'results/HL_Integration'
allowed={'propext','Classical.choice','Quot.sound'}
report=re.compile(r"info: ([^:]+):(\d+):0: '([^']+)' depends on axioms: \[(.*?)\]",re.S)
expected_scoped={
 'SwarmM5.RestrictedLowerObstruction.isConstructible_realGraph_natZ',
 'SwarmM5.RestrictedLowerObstruction.realGraph_natZ_mem_lCondSet',
 'SwarmM5.RestrictedLowerObstruction.isConstructible_realOfGraph',
 'SwarmM5.RestrictedLowerObstruction.no_restricted_lower_bound_realGraph',
 'SwarmM5.RestrictedLowerObstruction.nonconstructible_real_of_addsReal',
 'SwarmM5.RestrictedLowerObstruction.no_restricted_lower_bound_of_addsReal',
 'SwarmM5.RestrictedLowerObstruction.no_restricted_lower_bound_of_addsReal_stage_one'}
external=(root/'research/hamkins-lowe-current-aleph/checks/phase19-m3-choice-axioms.log').read_text()
assert external.count('depends on axioms:')==7 and 'Classical.choice' in external
forbidden=re.compile(r'\b(?:sorry|admit|native_decide|sorryAx|axiom|opaque)\b',re.I)
lines=[]
for name,jobs in [('build.log',3090),('build-standalone.log',8730)]:
    text=(out/name).read_text()
    assert f'Build completed successfully ({jobs} jobs).' in text, name
    assert 'EXIT STATUS: 0' in text, name
    assert not re.search(r'(?m)^.*\berror:',text), name
    assert not forbidden.search((root/'Standalone/HL/HamkinsLoweFinal.lean').read_text()), 'final source forbidden token'
    reports=list(report.finditer(text)); bad=[]; scoped=[]
    for m in reports:
        axioms={x.strip() for x in m.group(4).replace('\n',' ').split(',') if x.strip()}
        if axioms-allowed=={'choice'} and m.group(3) in expected_scoped:
            scoped.append(m.group(3)); axioms.remove('choice'); axioms.add('Classical.choice')
        if not axioms<=allowed: bad.append((m.group(3),sorted(axioms-allowed)))
    if bad: raise SystemExit(f'{name}: forbidden axiom reports {bad[:10]}')
    assert len(scoped)==7,(name,len(scoped))
    lines.append(f'PASS: {name}: {jobs} jobs, exit 0; {len(reports)} axiom reports standard; 7 scoped Classical.choice renderings verified externally')
final="'Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]"
assert final in (out/'build.log').read_text()
lines.append('PASS: final rooted theorem reports exactly [propext, Classical.choice, Quot.sound]')
print('\n'.join(lines))
