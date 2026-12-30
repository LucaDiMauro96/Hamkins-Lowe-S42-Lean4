# Release file manifest — Hamkins–Löwe S4.2

This directory preserves the release evidence for the standalone repository
`LucaDiMauro96/Hamkins-Lowe-S42-Lean4`. The root `README.md` is the authoritative
entry point for the main theorem, scope and build commands.

## Included in the release

- `LICENSE` (the original remote file, unchanged);
- `README.md`;
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.gitignore`;
- all 17 canonical modules under `Standalone/HL/`, including
  `Standalone/HL/README.md`;
- the four required compatibility modules under `DeltaLog/`:
  `DeltaLogicBase.lean`, `ImproveModel.lean`, `DLModalDynamic.lean`, and
  `DLForcingNames.lean`;
- `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex` and `.pdf`;
- `Roadmaps/ModalLogicOfForcing/README.md`, `metadata.toml`, and
  `Suggested.lean`;
- this complete `results/HL_Integration/` evidence directory.

`Suggested.lean` is not a draft in this release: its 49 bodies are checked
`exact` re-exports of the verified declarations. The concrete box target uses
`forcingBoxSentence.{u} φ` to retain the supplier's universe constraint.

## Excluded

- `.lake/`, `build/`, `.scratch/`, `.ultramath/`, editor files and temporary
  LaTeX auxiliaries;
- every Lean source containing `sorry`, `admit`, or `native_decide`;
- PDL, Collatz, DeltaZPK and unrelated Delta-Logic modules, papers, roadmaps,
  research notes and results;
- every file larger than 50 MB;
- credentials, authorization headers and local credential configuration.

The historical `Verify.lean` mentioned in older reports is not included. The
current axiom evidence is run through `axiom-commands.txt` via stdin and does
not require a generated Lean source file.

## Checks before commit

```bash
lake build
lake env lean Roadmaps/ModalLogicOfForcing/Suggested.lean
sha256sum -c results/HL_Integration/SHA256SUMS
sha256sum -c results/HL_Integration/STANDALONE_LEAN_BASELINE.SHA256SUMS
sha256sum -c results/HL_Integration/DOCUMENTATION_SHA256SUMS
```

The release is assembled in an isolated temporary clone so the main working
repository's remotes, index, working files and unrelated changes are untouched.
