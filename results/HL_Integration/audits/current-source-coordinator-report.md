# Current-source scientific audit: coordinator report

## Scope and outcome

The three-member Ultramath run `smya1l8j8`, using
`moonshotai/kimi-k3.1-pro`, audited the nine monograph sections against the
current Hamkins–Löwe sources. The final module inspected was
`Standalone/HL/HamkinsLoweFinal.lean`, SHA-256
`9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`.
All three reports were accepted after coordinator review; the run ended
solved.

The accepted reports are archived here as:

- `current-source-sections-1-4.md` (979 lines);
- `current-source-sections-5-7.md` (805 lines);
- `current-source-sections-8-9.md` (796 lines).

These are current-source scientific/documentary audits, not replacements for
Lean checking. Members worked read-only and did not rerun the release builds.
Their source readings were supplemented by the coordinator's declaration
checks and the separately recorded release verification.

## Review history and concrete corrections

The review was adversarial rather than a single approval pass.

1. Sections 1–4 required one resubmission. The reviewer identified stale TeX
   anchors and a misplaced evaluation in the external `.2` argument. The
   corrected report and the monograph now follow
   `HamkinsLoweComplete.lean:407–419`: `hvalid V M hdia` gives `□◇p` at `M`;
   applying that box to `K'` with `hMK` gives `◇p` at `K'`, from which the
   forbidden common extension is extracted.
2. Sections 5–7 required two resubmissions. The first corrected obsolete TeX
   mappings and the separate `ExistsInternalSectionCertificate` anchor. The
   second corrected the product-generic order in the `.2` construction. The
   accepted order is exactly `HamkinsLoweUnconditional.lean:635–665`:
   `hQP` for `(H,J)` comes first, `ProductSwap` produces `hPQ` for `(J,H)`,
   and only then does `hproj ... hPQ` make `H` generic over `E₀[J]`.
3. Sections 8–9 was accepted on its first submission. It verified the two
   distinct inactivity certificates, including `n=m+1`, and the finite-pattern
   wrapper's requirement that already pressed buttons remain requested true.

The coordinator also checked and corrected monograph explanations of the
truth-code filtration relation, the two canonical edges in the six-formula
counterexample, simple-path cluster construction, the Bernoulli-measure
argument, Woodin's forbidden order code, Hessenberg/current-cardinal coding,
pointwise condensation hypotheses, and the popular-fibre counterexample. The
popular-fibre Lean display now includes its internal product-membership
argument.

## Evidence provenance

This run must not be confused with the earlier independent semantic reviews in
`research/hamkins-lowe-current-aleph/checks/phase19-final-independent-audits.md`.
That manifest pins pre-integration candidate SHA
`ff50d7bd90cb491916df97ddbe8a71205d18dc3e9e2919ac81637b6127266231`;
its factor audit also records imported module SHA
`5d24946e1e3d938dd8b8bda7afa3fbef9c9d2e22ed87f743e6141ec2947d7fc0`.
Those earlier reports are not audits of the current `9bcb…` module. The
present reports inspect the current source, while integration, warning-as-error
builds and axiom reports are separate mechanical evidence.

## Coordinator checks and limits

The coordinator read all three reports, checked the review-critical Lean
passages directly, and elaborated ten additional names used by the document
with `lake env lean --stdin`. The documentary identifier inventory combines
2,222 distinct declarations from 2,238 full-build axiom reports with those
additional checked declarations. The current monograph's lexical identifier
check, LaTeX quality check, source hashes, baseline hashes and forbidden-token
scan are run separately by `results/HL_Integration/verify.sh`.

No member report is treated as a fresh build or as independent peer review of
ZFC consistency. The final theorem remains the rooted equivalence under its
explicit `V_eq_L_sentence` premise; it does not construct such a root, prove
ZFC consistent, establish original-button independence, or assert universal
full-product/full-frame controls.
