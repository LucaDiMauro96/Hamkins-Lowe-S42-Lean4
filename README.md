# Hamkins–Löwe S4.2 in Lean 4

[![DOI](https://zenodo.org/badge/github/1517982426.svg)](https://doi.org/10.5281/zenodo.25830555)

A verified Lean 4/Mathlib formalization of the rooted Hamkins–Löwe theorem for the
modal logic of forcing, together with the 25-page monograph, the Tau Ceti roadmap,
and the release audit artifacts.

Repository: <https://github.com/LucaDiMauro96/Hamkins-Lowe-S42-Lean4>

## Main theorem

The final declaration is `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`
in `Standalone/HL/HamkinsLoweFinal.lean`:

```lean
theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : ModalFormula α) :
    S42Derivable φ ↔ CTMForcingValidAt r φ
```

For a countable transitive model `r` of ZFC that realizes the genuine closed
`V = L` sentence, Hilbert S4.2 derivability is exactly first-order sentence
validity on the forcing cone above `r`. The root and its `V = L` realization are
inputs: the theorem does not construct such a root or prove ZFC consistent.
There is no remaining selected-generic, normalized-name, shared-prefix, seed,
product-complement, or control-constructor premise.

The claim is deliberately **rooted**. It does not assert full-frame controls,
independence of the original noncardinal `ω_n^L` buttons, universal complement
preservation for the full FSS2 product, or completeness for arbitrary external
predicate valuations. It also does not package a decision procedure or a
choice-free unraveling algorithm.

## Repository layout

- `Standalone/HL/` — the 17 canonical modules (114,632 lines):
  modal S4.2 syntax and finite completeness; independent controls and
  baled-pre-tree unraveling; forcing models, names and generic extensions;
  products and two-step iteration; internal satisfaction and constructibility;
  Hessenberg codes and pointwise condensation; positive GCH switches and
  internal Delta-systems; normalized FSS2 names and finite patterns; and the
  final rooted assembly. `ForcingErgodicHL.lean` supplies the independent
  Bernoulli-shift/frequency layer.
- `DeltaLog/` — the four compatibility modules required by two HL imports:
  `DeltaLogicBase`, `ImproveModel`, `DLModalDynamic`, and `DLForcingNames`
  (13,398 lines). No other Delta-Logic, PDL, Collatz, or DeltaZPK targets are
  included.
- `Papers/Standalone/Hamkins-Lowe-S42/` — `Paper_HamkinsLowe_S42.tex` and the
  corresponding 25-page `Paper_HamkinsLowe_S42.pdf`, with source URL and the
  refined Figure 2.
- `Roadmaps/ModalLogicOfForcing/` — the six-layer Tau Ceti roadmap and metadata.
  `Suggested.lean` contains 49 checked target declarations whose bodies are
  `exact` re-exports of the verified supplier theorems, not proof sketches.
  The concrete box target writes `forcingBoxSentence.{u} φ` explicitly so that
  the universe of the box and of the CTM agrees with the supplier theorem.
- `results/HL_Integration/` — build logs, axiom reports, source manifests,
  verification scripts, module inventories, and mathematical/editorial audits.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.gitignore` — the
  project-only build configuration and exclusions.
- `LICENSE` — the original Apache License 2.0 file supplied by the remote
  repository, preserved unchanged. The paper carries its own CC BY 4.0 notice.

## Verified status

- The final rooted theorem uses exactly `propext`, `Classical.choice`, and
  `Quot.sound`.
- The release audit records 108/108 representative axiom reports confined to
  those standard axioms; build-wide reports contain 2,176 and 2,238 entries.
- The 17 canonical modules contain no `sorry`, `admit`, `native_decide`,
  `sorryAx`, custom axioms, or `opaque` declarations. The exported roadmap also
  compiles with zero `sorry` and zero warnings.
- The final module has SHA-256
  `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`.
- Fresh isolated verification: 3,090 jobs for the final target and 8,734 jobs
  for the complete exported build (8,730 canonical jobs plus four compatibility
  modules). Editorial changes affect only the paper and the sorry-free roadmap
  export, not the canonical Lean statements or proofs.
- The paper is 25 pages and its abstract is 201 words by `detex`.

See `results/HL_Integration/README.md`, `MODULES.md`, and `audits/` for the exact
claim boundaries and the distinction between pre-integration semantic audits
and checks on the released module.

## Build and check

The pinned toolchain is `leanprover/lean4:v4.33.1`. The Lake `mathlib`
requirement is the path `/opt/mathlib`, matching the verification environment;
install or point that path at a compatible local Mathlib checkout before
building elsewhere.

From the repository root:

```bash
lake build
lake build Standalone
lake --wfail build Standalone.HL.HamkinsLoweFinal
lake env lean Roadmaps/ModalLogicOfForcing/Suggested.lean
```

To rebuild the paper with pdfLaTeX (two passes are sufficient after references
stabilize):

```bash
cd Papers/Standalone/Hamkins-Lowe-S42
pdflatex -interaction=nonstopmode -halt-on-error Paper_HamkinsLowe_S42.tex
pdflatex -interaction=nonstopmode -halt-on-error Paper_HamkinsLowe_S42.tex
```

Generated Lake directories, LaTeX auxiliaries, proof sketches containing
`sorry`, files over 50 MB, and unrelated project targets are excluded from the
release. The files under `results/HL_Integration/` preserve the original
verification evidence; the commands above are the target-specific build entry
points.
