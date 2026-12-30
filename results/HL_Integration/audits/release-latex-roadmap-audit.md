# Final direction-3 audit — release, LaTeX, roadmaps, and repository hygiene

Audit snapshot: 2026-12-29 23:20 UTC; HEAD
`8263a5b0b62d0e47ac823be0f7d3229876c3cb47`. Documents and release scripts were
being corrected externally during the audit. I made no edit to any repository
source, paper, roadmap, or release file. I wrote only my member-local audit and
isolated LaTeX diagnostics.

## Verdict

The completed Lean artifact and its documentary scope check out. The main hash,
rooted statement, builds, source manifest, forbidden-token scan, principal
axiom reports, and 20-file pre-edit source baseline all pass. The paper and both
roadmaps now describe the rooted Phase 19 result rather than the old six-module
conditional snapshot.

Several mechanical release defects found during the audit were corrected by the
release editor: the old six-target `verify.sh`, missing Phase 19 principals,
non-mutating inventory checking, scratch-only PDL baseline, LaTeX warnings,
stale-PDF detection, and missing build command/exit markers. The corrected gate
then completed successfully at 23:14 with both builds, all axiom checks, source
integrity, LaTeX quality, and documentation hashes passing.

Subsequent post-gate edits have repeatedly invalidated the documentation
manifest. A second full gate passed at 23:18, but later edits again changed the
paper source, release README, and script; my latest independent recheck reports
those entries `FAILED`. The source/PDF pair in `latex-quality.log` is therefore
no longer the newest paper source. The pipeline works when run, but the release
must be frozen only after edits stop and the current gate has passed once more.
This is an evidence-freezing issue, not a mathematical objection.

## 1. Verified mathematical and build anchors

| Item | Exact reference | Independently observed result |
|---|---|---|
| Final declaration | `Standalone/HL/HamkinsLoweFinal.lean:51928-51934` | `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`, with `(r : CTM.{u})`, `hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u}`, and conclusion `S42Derivable φ ↔ CTMForcingValidAt r φ` |
| Constructor | `HamkinsLoweFinal.lean:51922-51926` | `concreteSmallSectionNameBoundConstructor` is supplied concretely |
| Final source hash | `HamkinsLoweFinal.lean` | `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`, exactly as requested |
| Source axiom reports | `HamkinsLoweFinal.lean:51936-51937` | Constructor and final theorem both printed |
| Ledger | `research/hamkins-lowe-current-aleph/checks/phase19-final-ledger-gate.log:1-3` | `PROVED #272`, Lean and model checks accepted |
| Recorded target build | `research/.../build-target-phase19-final.log:1-2,4752-4754` | `lake --wfail build Standalone.HL.HamkinsLoweFinal`; 3090 jobs; exit 0 |
| Recorded full build | `research/.../build-standalone-phase19-final.log:1-2,4862-4864` | `lake --wfail build Standalone`; 8730 jobs; exit 0 |
| Scope boundary | `phase19-final-verification.log:33-36` | Rooted cone; no original-button independence, universal full-product preservation, or full-frame controls |
| Lake registration | `lakefile.toml:22-45` | All 17 HL roots registered; final root at line 44 |

“Unconditional” must never be presented as unrooted or assumption-free: the
root realization of the closed `V=L` sentence is in the theorem itself.

## 2. Read-only checks that pass on the current sources

I ran the following checks without executing the mutating release script:

- `sha256sum -c results/HL_Integration/SHA256SUMS`: **18/18 OK** — 17 HL files
  plus `lakefile.toml` (`SHA256SUMS:1-18`; final source at line 17).
- `python3 results/HL_Integration/check_sources.py`: **PASS** — 17 files; zero
  raw `sorry/admit/native_decide/sorryAx`; zero code
  `sorry/admit/native_decide/sorryAx/axiom/opaque`; 11 informational prose
  occurrences of `axiom/opaque` reported separately.
- `python3 results/HL_Integration/check_axioms.py ...`: **108/108 OK**, with
  only `propext`, `Classical.choice`, and `Quot.sound`, possibly in subset.
  `axiom-commands.txt` imports all 17 modules and includes the final theorem.
- `python3 results/HL_Integration/check_document_identifiers.py`: **PASS**;
  the final gate records 142 Lean-like tokens checked.
- `sha256sum -c results/HL_Integration/STANDALONE_LEAN_BASELINE.SHA256SUMS`:
  **20/20 OK** — all 17 HL and all 3 verified PDL Standalone sources. The
  packaged baseline is byte-identical to the pre-edit baseline in
  `.scratch/hl-release/standalone-lean-before.SHA256SUMS`.
- `standalone-integrity.log:1-20` now records those 20 successful comparisons.

A focused read-only `lake env lean --stdin` check also verified the following
additional cited declarations with standard axioms only:
`HamkinsLoweComplete.ctmForcingFrame_notS42`,
`HamkinsLoweComplete.sentenceForcingFrame_notS42`,
`SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence_persistent`,
`SwarmM1.PointwiseCondensation.collapse_canonicalLLevel`,
`SwarmM1.PointwiseCondensation.finiteCanonicalGCH_of_VEqualsL`,
`SwarmM1.Phase17NormalizedNames.internalInj_square_currentLAlephCardinal`,
all 12 Phase 19 name/factor/pattern principals listed in
`phase19-final-verification.log:14-26`, and the final theorem. Thus earlier
missing names were an audit-coverage issue, not nonexistent declarations.

The 108-name representative set now covers the key finite-pattern and semantic
declarations. The two build logs themselves contain the broader 2176/2238
axiom-report sets, so there is no need to claim that 108 is exhaustive.

## 3. Release script audit after corrections

The latest `results/HL_Integration/verify.sh` is syntactically valid (`bash -n`)
and now has the right architecture:

- line 6: `generate_inventory.py --check`;
- lines 7-12: both correct `lake --wfail` builds with command and zero-exit
  markers;
- line 13: build-wide axiom analysis;
- lines 14-15: all-17-import stdin axiom run and 108-report parser;
- lines 16-19: all-source scan, frozen 18-entry hash check, and documentary
  identifier audit;
- lines 21-26: forced LaTeX rebuild and quality check;
- lines 28-34: removal of untracked HL-paper LaTeX auxiliaries only;
- lines 36-37: required packaged 20-file baseline check;
- later lines: documentation manifest and final status logs.

Other confirmed fixes:

- `generate_inventory.py:81-91` now exits after a successful `--check`, before
  the generation writes at lines 93 onward. It no longer rewrites expected
  hashes/documents during a check.
- `check_latex_quality.py:9-12` rejects a PDF or final log older than the
  `.tex`; lines 13-18 include generic `LaTeX Warning:`; lines 40-42 record page
  count and source/PDF hashes.
- The fallback that previously checked only 17 HL files when the scratch
  baseline was unavailable has been removed. The baseline is now a required,
  packaged 20-entry file and is included in `DOCUMENTATION_SHA256SUMS`.

### Confirmed prior execution failure and diagnostic result

The preceding script version reached `check_build_axioms.py` after successful
3090/8730 builds and failed at line 23 because fresh logs lacked
`EXIT STATUS: 0`; `build-axioms-summary.log` was empty. The corrected script now
writes that marker only after a successful build, which is sound under
`set -e`.

For diagnosis only, I bypassed that single assertion in memory. Every remaining
build-wide check then passed:

- `build.log`: 3090 jobs, **2176** standard axiom reports, seven scoped `choice`
  reports resolved through the external `Classical.choice` evidence;
- `build-standalone.log`: 8730 jobs, **2238** standard reports, same seven
  resolved reports;
- exact final theorem report `[propext, Classical.choice, Quot.sound]`.

This diagnostic was followed by a genuine corrected run. Its final
`documentation-verification.log:1-6` reports all six PASS lines, and
`build-axioms-summary.log:1-3` independently confirms 2176/2238 standard
reports and the exact final-theorem axioms. That run is valid evidence for the
script and documents as they stood at 23:14; the three later file edits still
require the final refresh described above.

### Small remaining hardening items

These do not invalidate the source, but should be considered before freezing
the package:

1. `DOCUMENTATION_SHA256SUMS` includes the principal scripts and baseline but,
   at the inspected version, not `document-identifiers.txt`, even though the
   lexical gate depends on it. Add it for completeness. The newly copied
   `audits/` reports should likewise be included if they are release inputs.
2. A targeted `.gitignore:19` exception now unignores
   `results/HL_Integration/*.log`, so the logs are visible to a selective
   commit. Preserve the other pre-existing `.gitignore` changes and keep this
   rule narrowly scoped.
3. The final summary prints expected job/report counts. The frozen source
   manifest makes those counts stable for this release; nevertheless the
   build-wide checker, rather than the echo text, should remain authoritative.
4. After each successful run, further edits invalidated hashed files again.
   Regenerate and independently recheck the documentation manifest only after
   the current paper, README, generator, and `verify.sh` reach their final
   bytes.
5. `verify.sh:28-34` deletes the untracked paper `.log` after running the
   quality checker. Consequently a standalone rerun of
   `check_latex_quality.py` after the gate currently raises
   `FileNotFoundError` at line 6. Either preserve/copy the final log into the
   release directory for independent rechecking, or explicitly document that
   the checker is gate-only and always requires the preceding LaTeX rebuild.

## 4. Paper and LaTeX status

The current paper has the correct scientific structure:

- `Paper_HamkinsLowe_S42.tex:45-76`: rooted abstract and explicit exclusions;
- `:85-136`: exact rooted theorem and proof overview;
- `:138-181`: all 17 canonical modules and current line counts;
- `:184-408`: the five discovery sections;
- `:414-458`: claim-to-Lean [P]/[C]/not-claimed table;
- `:464-496`: current builds, 108 representative reports, 18 source hashes, and
  release artifacts;
- `:498-537`: bibliography, including distinct Hamkins–Leibman–Löwe and
  Friedman–Fuchino–Sakai sources.

The bibliography correctly assigns the original-button independence caveat to
arXiv:1207.5841 §4 aside and FSS2 Proposition 5.1 to arXiv:1607.01625. The
latest edits also add the source hypotheses around GCH below `aleph_omega` and
finite `aleph_n = aleph_n^L`; retain those qualifications.

### Independent LaTeX diagnostics

I compiled only in my member-local scratch directory. An intermediate version
failed on text-mode Unicode `Δ`; a later version had an underfull box and a
longtable split diagnostic. Those defects were corrected. A clean isolated
build of source SHA-256
`21791be71dcfb86d60f0ff71290933a7876c7de1c85429738d962d466edfc60f`
then succeeded with 8 pages and no persistent LaTeX/package warnings,
undefined references, overfull/underfull boxes, ignored split errors, or `??`.

The paper has received further documentary edits since that exact hash, so
this is not a claim that the newest source has already been independently
compiled by me. At one later inspection the `.tex` was newer than both PDF and
log, while the old quality script still said PASS. The corrected freshness
check now rejects exactly that situation, and `latexmk -g` in the final gate
will force the needed rebuild.

The genuine gates rebuilt their then-current papers successfully. The latest
`latex-quality.log:1-3` records 8 pages, no errors/warnings/undefined
references/box or split diagnostics/`??`, source SHA-256
`8574247663f628e5fe570df49b6f6e89329d62ba33957ccddf6cb3d10e30e031`, and PDF
SHA-256 `8567fb6cfe1b6cb164b6df8c35008b155ba57ca36f95e53655d0dd9f164056ba`.
A later paper edit produced source SHA-256
`f539cfd319ed33a129384c80f686c312408e1d56641b3b5ce1e6c1f2b9c06bf7`, so that
quality log is now historical and the current documentation manifest rejects
the `.tex` entry. There is no demonstrated mathematical or persistent LaTeX
defect, but the newest source still requires its own rebuild and quality log.

`verify.sh:28-34` now removes only untracked HL-paper LaTeX auxiliaries after
the quality check, while retaining the source/PDF and release logs. This avoids
accidentally packaging `.aux`, `.fdb_latexmk`, `.fls`, and `.toc`; it does not
touch the analogous pre-existing PDL byproducts.

## 5. Roadmaps and top-level documentation

### Tau Ceti completion roadmap

`Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md` is now a Phase 19 completion
document, with the exact theorem and scope at lines 1-27, current DAG at
41-66, completed scientific nodes at 68-236, honest ergodic boundary at
238-255, verification snapshot at 257-270, and claim boundaries/references at
276-304 (subsequent qualification edits shift only the tail lines).

Two wording cautions remain worth preserving during copy edits:

- Use the intended fully qualified square-code declaration. Both
  `SwarmM1.Phase17NormalizedNames` and `SwarmM2.Phase17HighFactor` have an
  `internalInj_square_currentLAlephCardinal` theorem
  (`HamkinsLoweFinal.lean:46982,47505`).
- Compatibility reflection does not by itself create `SetAt P_m κ_n`:
  inactivity supplies the larger-factor chain condition, and reflection
  transports it backwards. The finite-pattern text should not drop that
  premise.

### PR companion roadmap

`Roadmaps/HamkinsLoweForcingModalLogic/README.md` has also been rewritten. Its
current 100-line version gives the exact rooted theorem at lines 3-19, all six
completed milestone groups at 30-52, honest boundaries at 54-67, the 108-report
verification summary at 69-88, and the two correct bibliographic sources at
90-100. The old proposed `opaque ZFC`, `opaque Con`, CH switch, and stale
`Standalone/HamkinsLoweModal.lean` material is no longer present.

Legacy `Suggested.lean` sketches may still contain `sorry`; the companion
correctly excludes them from release evidence at lines 83-85.

### Module and root READMEs

- `Standalone/HL/README.md:1-220` now inventories all 17 modules, and
  `:222-226` gives the canonical development rule and 3090/8730 build commands.
- Root `README.md:19,25,70,86-89,123` now points to the 17-module hierarchy,
  final theorem, release package, and current build commands. Obsolete
  `Standalone/HamkinsLoweModal.lean` paths have been removed.

For maximum precision, short root summaries should continue to say “above a
CTM root realizing `V=L`”, not merely “unconditional” or “complete”, especially
when read without the linked release report. This is a presentation safeguard,
not a missing theorem.

## 6. Dirty-tree safeguards

An initial full `git status --porcelain=v1 -z --untracked-files=all` scan found
1,359 entries: 28 modified, 12 deleted, and 1,319 untracked. Subsequent release
edits changed that count. The tree was never a safe target for `git clean`,
`git reset --hard`, or wholesale `git checkout --`.

Pre-existing unrelated or partially unrelated changes include:

- `.gitignore` and `lakefile.toml` modifications;
- multiple `Collatz/Level*/README.md` and `checks/*SHA256SUMS` changes, plus
  untracked `Collatz/Audit/` material;
- modified `Standalone/PDLFiniteCompleteness.lean`, with the other two PDL
  modules untracked (all three pass the frozen baseline);
- modified PDL papers/roadmaps and untracked PDL LaTeX byproducts;
- 74 untracked `DeltaZPK/` entries;
- a large pre-existing untracked `research/` collection, including Phase 19
  proof/source/check artifacts;
- deleted root audit CSV/JSON/log files with corresponding material under
  `Collatz/Audit/`;
- deleted legacy `Standalone/HamkinsLoweModal.lean`; stale documentation must
  not be “fixed” by restoring this parallel source.

All 17 canonical HL Lean sources are untracked. Therefore
`git diff --exit-code -- '*.lean'` cannot prove that they stayed unchanged.
The byte-for-byte 20-file baseline is the correct gate. Any later commit must
use an explicit allowlist and preserve unrelated work.

## 7. Final release checklist

The release editor should now perform, or record the results of, this final
sequence from the repository root:

1. **Run the latest post-edit gate once, end to end**:
   `results/HL_Integration/verify.sh`. The 23:14 version passed, but the script
   itself changed afterward. I did not execute either version because this
   audit is read-only and the script intentionally rewrites build/release
   evidence and the paper output directory.
2. **Builds:** require fresh command and `EXIT STATUS: 0` markers, 3090 target
   jobs, 8730 full jobs, and no errors under `--wfail`.
3. **Build-wide axioms:** require a nonempty `build-axioms-summary.log` with
   2176/2238 standard reports, seven scoped `choice` resolutions, and the exact
   rooted theorem report.
4. **Principal axioms:** require 108/108 (or a deliberately updated count)
   parsed reports, standard axioms only, and the final theorem explicitly
   present.
5. **Sources:** require 18/18 entries in `SHA256SUMS`, zero forbidden constructs
   across all 17 sources, and 20/20 entries in `standalone-integrity.log` using
   the frozen baseline. Never regenerate the baseline after documentation work.
6. **Identifiers:** require the documentary identifier audit to succeed. Keep
   actual Lean declarations fully qualified and kernel-checked; treat filenames
   and notation such as `P_k`, `P_m`, and `aleph_` as a separate allowance.
7. **LaTeX:** require the final `.tex` not to be newer than the PDF/log, no final
   LaTeX/package warnings or box/split diagnostics, no undefined references or
   `??`, and current source/PDF hashes in `latex-quality.log`.
8. **Documentation manifest:** regenerate `DOCUMENTATION_SHA256SUMS` only after
   all paper/PDF/roadmap/script edits, then require `sha256sum -c` to pass. Add
   `document-identifiers.txt` to the covered inputs. Do not hash a log and then
   append the checksum result to that same log.
9. **Scope review:** retain the `V=L` root; do not claim original-button
   independence, arbitrary infinite/full-support-product FSS2 patterns,
   universal full-product preservation, full-frame controls, or external-
   valuation S4.2. Keep general Markov/Birkhoff and forcing/CH frequency work
   out of scope rather than falsely calling them release dependencies.
10. **Git scope:** inspect status with an intended-file allowlist. Do not demand
    global cleanliness and do not change any PDL or `Standalone/HL` Lean source
    to make a documentary check pass.

## Bottom line

The mathematical release, scientific narrative, and completed gate runs are
accepted by this audit. The outstanding release action at 23:20 is process
freeze: stop documentary edits, rebuild the newest paper, rerun the latest
script, resolve the deleted-log/standalone-recheck policy, and require every
documentation hash to pass. Source integrity remains 20/20 and the source
manifest remains 18/18; no Lean edit is needed or authorized.
