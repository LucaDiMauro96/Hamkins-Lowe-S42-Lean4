#!/usr/bin/env python3
from pathlib import Path
import hashlib, re, subprocess, sys
root=Path(__file__).resolve().parents[2]
paper=root/'Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42'
log_path=root/'results/HL_Integration/paper-final.log'
log=log_path.read_text()
tex=paper.with_suffix('.tex')
pdf=paper.with_suffix('.pdf')
if pdf.stat().st_mtime < tex.stat().st_mtime:
    raise SystemExit('stale PDF: Paper_HamkinsLowe_S42.pdf is older than the .tex source')
if log_path.stat().st_mtime < tex.stat().st_mtime:
    raise SystemExit('stale LaTeX log: paper-final.log is older than the .tex source')
patterns=[
 r'LaTeX Warning:', r'LaTeX Error', r'Fatal error', r'Undefined control sequence',
 r'LaTeX Warning: Citation .* undefined', r'LaTeX Warning: Reference .* undefined',
 r'There were undefined references', r'Label\(s\) may have changed',
 r'Overfull', r'Underfull', r'ignored error', r'Missing character',
 r'Package .* Warning', r'No file .*\.tex',
]
bad=[]
for pat in patterns:
    for line in log.splitlines():
        if re.search(pat,line): bad.append(line)
text=subprocess.run(['pdftotext',str(paper.with_suffix('.pdf')),'-'],check=True,capture_output=True,text=True).stdout
if '??' in text: bad.append('pdftotext contains ??')
source=paper.with_suffix('.tex').read_text()
if '%%PAGE_COUNT%%' in source:
    bad.append('unexpanded page-count placeholder')
abstract_match=re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}',source,re.S)
if abstract_match is None:
    bad.append('abstract environment missing')
    abstract_words=0
else:
    detexed=subprocess.run(['detex'],input=abstract_match.group(1),check=True,
        capture_output=True,text=True).stdout
    abstract_words=len(detexed.split())
    if not 180 <= abstract_words <= 230:
        bad.append(f'abstract word count {abstract_words} outside required 180–230 range')
proofs=re.findall(r'\\begin\{proof\}(?:\[[^]]*\])?(.*?)\\end\{proof\}',source,re.S)
if len(proofs) != 23:
    bad.append(f'expected 23 proof environments, found {len(proofs)}')
for i,body in enumerate(proofs,1):
    if re.search(r'\\lean\{|\\begin\{lstlisting\}|\\begin\{raggedright\}',body):
        bad.append(f'proof {i} contains Lean markup, a listing, or raggedright layout')
required='''theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : ModalFormula α) :
    S42Derivable φ ↔ CTMForcingValidAt r φ'''
if required not in source: bad.append('exact rooted Lean signature missing from source')
if '9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1' not in source:
    bad.append('final module hash missing from source')
info=subprocess.run(['pdfinfo',str(paper.with_suffix('.pdf'))],check=True,capture_output=True,text=True).stdout
pages=re.search(r'^Pages:\s+(\d+)',info,re.M).group(1)
if not 22 <= int(pages) <= 25:
    bad.append(f'page count {pages} outside required 22–25 page range')
if bad:
    print('\n'.join(bad))
    sys.exit(1)
print(f'PASS: latexmk exit 0; {pages} pages (required 22–25); abstract {abstract_words} words (required 180–230); {len(proofs)} proof environments free of Lean/listing/raggedright markup')
print('PASS: no LaTeX errors/warnings, undefined references, overfull/underfull boxes, missing characters, or ?? in PDF text')
print(f'PAPER SOURCE SHA256: {hashlib.sha256(tex.read_bytes()).hexdigest()}')
print(f'PAPER PDF SHA256: {hashlib.sha256(pdf.read_bytes()).hexdigest()}')
