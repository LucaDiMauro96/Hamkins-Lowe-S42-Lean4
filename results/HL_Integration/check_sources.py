#!/usr/bin/env python3
"""Scan HL source code, excluding comments and strings from command checks."""
from pathlib import Path
import re, sys

def code_only(text):
    out=[]; i=0; state='code'; depth=0
    while i < len(text):
        c=text[i]; n=text[i+1] if i+1<len(text) else ''
        if state=='code':
            if c=='/' and n=='-': out.extend('  '); i+=2; state='block'; depth=1; continue
            if c=='-' and n=='-': out.extend('  '); i+=2; state='line'; continue
            if c=='"': out.append(' '); i+=1; state='string'; continue
            out.append(c); i+=1; continue
        if state=='line':
            if c=='\n': out.append('\n'); state='code'
            else: out.append(' ')
            i+=1; continue
        if state=='block':
            if c=='/' and n=='-': out.extend('  '); i+=2; depth+=1; continue
            if c=='-' and n=='/':
                out.extend('  '); i+=2; depth-=1
                if depth==0: state='code'
                continue
            out.append('\n' if c=='\n' else ' '); i+=1; continue
        if state=='string':
            if c=='\\': out.extend('  ' if n else ' '); i+=2 if n else 1; continue
            if c=='"': out.append(' '); i+=1; state='code'; continue
            out.append('\n' if c=='\n' else ' '); i+=1
    if state in {'block','string'}:
        raise ValueError(f'unclosed lexical state: {state}')
    return ''.join(out)

files=sorted(Path('Standalone/HL').glob('*.lean'))
assert len(files)==17
proof=re.compile(r'\b(?:sorry|admit|native_decide|sorryAx)\b',re.I)
commands=re.compile(r'\b(?:sorry|admit|native_decide|sorryAx|axiom|opaque)\b',re.I)
prose=re.compile(r'\b(?:axiom|opaque)\b',re.I)
raw_hits=[]; code_hits=[]; prose_hits=[]
for p in files:
    text=p.read_text()
    for m in proof.finditer(text):
        raw_hits.append((str(p),text.count('\n',0,m.start())+1,m.group()))
    clean=code_only(text)
    for m in commands.finditer(clean):
        code_hits.append((str(p),clean.count('\n',0,m.start())+1,m.group()))
    for m in prose.finditer(text):
        prose_hits.append((str(p),text.count('\n',0,m.start())+1,m.group()))
print(f'HL LEAN FILES: {len(files)}')
print(f'RAW sorry/admit/native_decide/sorryAx HITS: {len(raw_hits)}')
print(f'CODE sorry/admit/native_decide/sorryAx/axiom/opaque HITS: {len(code_hits)}')
print(f'INFORMATIONAL axiom/opaque WORDS ANYWHERE (comments included): {len(prose_hits)}')
for row in raw_hits+code_hits: print('FORBIDDEN:',row)
if raw_hits or code_hits: sys.exit(1)
print('PASS: no forbidden declarations or tactics; axiom/opaque occurrences are prose only')
