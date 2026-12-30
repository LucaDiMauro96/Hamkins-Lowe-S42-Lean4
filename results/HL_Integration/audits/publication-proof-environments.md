# Proof-environment audit — Hamkins–Löwe S4.2 monograph

## Scope, provenance, and bottom line

This is a **read-only mathematical publication audit** of
`Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex` and the pinned
sources in `Standalone/HL/`. I inspected all **23** `proof` environments and
traced the nontrivial claims to the Lean statements and proof bodies. I did not
edit the paper or any Lean source, run a release script, or compile anything.
The pinned final module was independently hashed during this audit:

```
Standalone/HL/HamkinsLoweFinal.lean
9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1
```

The paper was edited externally by the coordinator while this audit was in
progress. The recommendations below distinguish (A) corrections now visible in
the working source from (B) remaining edits. Line numbers refer to the final
snapshot identified in §7; subsection titles and quoted text are the stable
anchors if later edits shift lines.

**Current mathematical bottom line.** No counterexample was found to the final
Lean theorem. The exact conclusion remains

```lean
S42Derivable φ ↔ CTMForcingValidAt r φ
```

under `CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence`. It is neither a
verified decision procedure nor an AC-free unraveling. The proof-body cleanup
has succeeded: a direct scan of the current source finds **zero** `\lean{...}`,
`lstlisting`, and `raggedright` blocks inside `proof` environments. The main
remaining problems are eight proofs with no attached mathematical statement
environment, three statements with missing hypotheses or ambiguous binders,
and a small number of precision issues.

## 1. Required remaining edits, in priority order

### 1.1 Restore the two missing hypotheses in **Single-factor step**

**Anchor:** subsection `The one-factor preservation theorem`, theorem beginning
“For a generic extension of `fss2AddPoset w m` …”. The English statement omits
both the uniform name bound and initial falsity of the active button. These are
not optional: they are used in the higher-coordinate and chain-condition cases.

**Lean check:** `HamkinsLoweFinal.lean:51457–51467` has
`H : SingleFactorLowNameBound`, `E`, and `hm : ¬ FSS2Button w m`.

**Replace the theorem statement by:**

> **Theorem (Single-factor step).** Assume the uniform single-factor low-name-bound hypothesis. Let \(w\) be a CTM at which FSS2 button \(m\) is false. For every generic extension \(v\) of \(w\) by the recomputed bounded-Add factor \(P_m\), button \(m\) is true at \(v\), and for every \(n\neq m\), if button \(n\) was false at \(w\), then it remains false at \(v\).

The now-expanded proof at the same location is mathematically compatible with
this statement. Its final persistence sentence is an additional useful fact,
not a missing case.

### 1.2 Add the internal-injection premise to **Flattened-code injectivity**

**Anchor:** proposition beginning “The internal map from small-section names to
\(\mathcal P(D\times\kappa)\) is injective.” As written, \(e\) is unconstrained;
an arbitrary section-coding relation need not give an injective flattened map.
The proof itself correctly uses functionality and injectivity of \(e\).

**Lean check:** `HamkinsLoweFinal.lean:50653–50660` assumes
`he : IsInternalInj M e S (internalPowerset M κ hκ)`.

**Replace the proposition by:**

> **Proposition (Flattened-code injectivity).** Let \(e:S\to\mathcal P^M(\kappa)\) be an internal injection. Then the map sending each small-section name \(N\) to its flattened code in \(\mathcal P^M(D\times\kappa)\) is itself an internal injection.

No change is needed to the section-by-section proof, including its treatment
of empty coded subsets.

### 1.3 State the predecessor-GCH hypothesis in the canonical \(\Delta\)-system theorem

**Anchor:** theorem `Canonical internal generalized \(\Delta\)-systems`, currently
saying only that the interface “holds by pivotal recursion.” This describes the
proof method rather than the proposition and hides a semantic premise.

**Lean check:** `HamkinsLoweFinal.lean:24379–24385` defines the canonical
interface as `∀ w j, omegaAddGCH w.1 j → …`; the completed declaration is at
`:43826–43829`.

**Recommended statement:**

> **Theorem (Canonical internal generalized \(\Delta\)-systems).** At every CTM \(w\) and finite stage \(j\) satisfying the displayed predecessor-GCH package, the internal generalized \(\Delta\)-system property holds for the displayed cardinal \(\kappa\) and point set.

For a fully self-contained journal statement, spell out that every internal
family of \(\kappa\)-small subsets of the point set with no internal injection
into \(\kappa\) has a large internal subfamily with a common small root.
Move the final scope paragraph (“No popular-fibre bound … not … every arbitrary
family unconditionally”) out of the proof and append it to the existing
formalization/scope remark.

### 1.4 Add mathematical statements to the eight listing-only proofs

A `proof` should not inherit its assertion solely from a Lean listing. Insert
the following environments immediately before the corresponding proofs; leave
the Lean listings in the subsequent formalization remarks or before them as
artifact displays.

1. **Six-world absence of finite joins.** Use the exact relation from
   `HamkinsLoweIndependentControls.lean:859–892`:

   > **Proposition.** On \(W=\{0,1,2,3,4,5\}\), define
   > \[
   > xRy\quad\Longleftrightarrow\quad x=0\ \lor\ x=y\ \lor\ y=5\ \lor\
   > ((x=1\lor x=2)\land(y=3\lor y=4)).
   > \]
   > With the constantly false atomic valuation, this frame is S4.2, but it admits no finite-join preorder.

   The existing join proof is then complete: common upper bounds of \(1,2\) are
   \(3,4,5\), and none is below both \(3\) and \(4\). Move the methodological
   conclusion about what finite completeness alone supplies to the following
   prose if strict proof-only style is desired.

2. **Literal forcing frame is not S4.2** (after the Woodin theorem).

   > **Proposition.** Let \(M\) be a countable transitive ZFC model. For any external predicate valuation, the frame of transitive ZFC models with accessibility given by genuine forcing extension is not S4.2. Whenever the CTM carrier is nonempty (as witnessed by \(M\)), the same failure holds on the countable-CTM frame and on every first-order sentence-valued specialization.

   **Lean:** `HamkinsLoweComplete.lean:43–48, 357–373`. The proof correctly uses
   Woodin non-amalgamation rather than sentence-modal \(.2\).

3. **General two-step iteration.**

   > **Theorem.** Let \(M\) be a countable transitive ZFC model. If \(N\) is a forcing extension of \(M\) and \(K\) is a forcing extension of \(N\), then \(K\) is a forcing extension of \(M\).

   **Lean:** `HamkinsLoweMain.lean:2162–2177`. The existing iterated-filter
   argument is appropriate; the countability hypothesis belongs visibly here.

4. **Canonical-level absoluteness.**

   > **Proposition.** If \(M\subseteq N\) are transitive ZFC models and \(\alpha\in M\) is an ordinal, then the canonical constructible levels computed in the two models satisfy \(L^M_\alpha=L^N_\alpha\). In particular, this identity holds when \(N\) is a forcing extension of \(M\).

   **Lean:** `ZFCConstructibility.lean:1060–1093` and
   `ZFCSatisfactionAndSquares.lean:8640–8658`. The proof must continue to avoid
   calling a forcing extension an elementary extension; it uses absoluteness of
   finite approximants and uniqueness, not \(M\preceq N\).

5. **Condensation and finite canonical GCH.** The current proof establishes the
   conjunction, while only `canonicalCondensation_of_VEqualsL` is displayed
   before it and `finiteCanonicalGCH_of_VEqualsL` appears afterward. Place both
   displays before one theorem, or split the proof into two.

   > **Theorem.** Let \(M\models V=L\). For every finite \(n\) and every \(A\in\mathcal P^M(\aleph_n^L)\), one has \(A\in L_{\aleph_{n+1}^L}\). Moreover, for every \(n\), \(\mathcal P^M(\aleph_n^L)\) is internally bijective with \(\aleph_{n+1}^L\).

   **Lean:** condensation is `HamkinsLoweFinal.lean:22252–22256`; finite
   canonical GCH is `GCHAt` at `:20139–20140`, and the two exports are at
   `:41263–41276`. The current small-hull/condensation proof followed by the
   forward/Hartogs/Cantor–Bernstein argument supports this conjunction.

6. **Fixed-index obstruction.**

   > **Proposition.** No one-step control family with two independent switches can have those switches represented by the displayed existential GCH predicates at two fixed infinite ground ordinals.

   Add that the predicates are recomputed at each node as in the displayed
   declaration. **Lean:** `HamkinsLoweFinal.lean:2111–2138`. The revised proof’s
   switch pattern (first false, then second true with the first preserved
   false) accurately matches `:2089–2106`.

7. **Popular-fibre obstruction.**

   > **Proposition.** At every CTM and finite stage, the displayed popular-fibre bound fails for the canonical point set; no GCH premise is needed for this counterexample.

   For precision, introduce \(\kappa\) and the point set \(a\) from the listing.
   **Lean:** `HamkinsLoweFinal.lean:36398–36436`. Move the last sentence (“The
   counterexample refutes the shortcut, not …”) to the following scope prose.

8. **Ascending finite-pattern induction.**

   > **Theorem (Ascending realization).** Assume the uniform single-factor low-name-bound hypothesis and let \(\varepsilon:\mathbb N\to\mathrm{Bool}\) satisfy \(\varepsilon_k=\mathsf{false}\Rightarrow\neg B_k(w)\) for every \(k\). For every \(N\), there is a forcing extension \(v\) of \(w\) such that (i) \(B_k(v)\) holds for every \(k<N\) with \(\varepsilon_k=\mathsf{true}\), and (ii) \(B_k(v)\) fails for every \(k\) with \(\varepsilon_k=\mathsf{false}\).

   **Lean:** `HamkinsLoweFinal.lean:51755–51816`. In particular, the second
   invariant is global in \(k\), not restricted to \(k<N\). The proof now
   correctly includes two-step transitivity at `:51803`.

### 1.5 Complete the main soundness induction explicitly

**Anchor:** first paragraph of `Rooted Hamkins–Löwe equivalence`, beginning “For
soundness, reflexivity …”. Reflexivity, transitivity, and \(.2\) do not by
themselves cover the Hilbert calculus’s \(K\) scheme and modus ponens.

**Replace the first paragraph by:**

> For soundness, argue by induction on the S4.2 derivation. Propositional tautologies and modus ponens are immediate; the distribution scheme \(K\) follows directly from the box clause; and necessitation is preserved by quantifying over successors. Axiom \(T\) follows from reflexivity, axiom \(4\) from general two-step transitivity, and axiom \(.2\) from the sentence-modal product theorem. Thus every derivable formula is valid at \(r\) under every first-order sentence valuation.

**Lean check:** the induction cases are explicit in
`HamkinsLoweComplete.lean:513–534`; the concrete CTM wrapper is in
`HamkinsLoweMain.lean:2181–2190`.

The completeness paragraph now correctly includes generated-subframe
restriction. For extra precision, say that controls are chosen **one button and
one switch per world of the unraveled cover**, and that switch values are
normalized to the root copy when producing falsity at the root
(`HamkinsLoweMain.lean:238–311`).

### 1.6 Make the `.2` formalization cross-reference match the actual proof order

The mathematical `.2` proof now has the correct fresh-product order. Its
formalization remark names only `groundGroundProductProjection` and
`product_extension_eq_twoStep`, omitting the two declarations used to identify
\(L\) above \(K\) and above the fresh first-stage model.

Add to that remark:

> The extension of the initial stage to the product is `ProductCarrier.forcingExtends_initialStage_product`, using `product_extension_eq_twoStep`; equality of the two product orientations is `ProductSwap.productExtension_swap_eq`.

**Lean check:** `HamkinsLoweUnconditional.lean:649–679` uses exactly these for
`hNL` and `hKL`. Also consider replacing “Form the resulting common model” by
“Form the product model \(L\) above \(K\) and \(M[J]\)” so “common” cannot be
misread as amalgamation of the original branches \(N,K\).

### 1.7 Two small statement clarifications

* **Compatibility reflection:** change “If two conditions …” to
  “If \(p,q\in P_k\) have a common extension in \(P_{k+1}\) …”. State the chain-condition consequence as
  \(\operatorname{SetAt}(P_{k+1},\theta)\Rightarrow\operatorname{SetAt}(P_k,\theta)\).
  The mathematical padding equation is now correctly in the proof and the Lean
  definition is correctly outside it.
* **Hessenberg recursion:** define \(\kappa_n\) in the proposition as the
  current-cardinality representative of the canonical \(L\)-aleph, rather than
  leaving the symbol to the Lean listing. The separate sentences about the
  stages above \(\aleph_\omega\) can move to surrounding prose because they
  concern the later staged family, not the induction for finite canonical
  stages.

## 2. Complete audit of all 23 proof environments

Statuses: **OK** means no further mathematical or proof-style edit is required;
**EDIT** refers to the corresponding item in §1. “Remark” means the existing
`remark}[Formalization in Lean 4]` is the right location for artifact names.

| # | Proof / current anchor | Mathematical audit | Action |
|---|---|---|---|
| 1 | Rooted Hamkins–Löwe equivalence | Soundness needs all Hilbert constructors. Completeness now correctly passes through a generated rooted subframe, cover, controls, and sentence translation. | **EDIT §1.5.** No decision-procedure claim is made. |
| 2 | Finite-model completeness | Global MCS extension, canonical truth, and rooted truth-code filtration are correctly described. Reverse box direction uses filtration plus representative reflexivity. | **OK.** Lean identifiers are in the remark. |
| 3 | Raw finite-closure nontransitivity | Both edges and failure of composition are correct. Relative MCSs are not global MCSs. | **OK.** For a substantive example, add the explicit models in §3. |
| 4 | Six-world absence of finite joins | Join contradiction is correct but the frame currently appears only in prose/Lean. | **EDIT §1.4(1).** |
| 5 | Finite rooted pre-lattice cover | Prefix/back/surjectivity/truth induction are correct. Join split is now correctly “has an upper bound outside the bale cluster.” | **OK.** Noncomputability and `Classical.choice` are accurately acknowledged. |
| 6 | Bernoulli-shift ergodicity | Includes both shift invariance and 0–1 triviality of invariant events. No positivity assumption is needed. | **OK.** |
| 7 | Nondegenerate symbolic switch | Product Bernoulli measure gives full support for \(0<p<1\), shift ergodicity, and the strong-law frequency \(p\). It is not presented as a forcing/CH result. | **OK.** |
| 8 | Woodin non-amalgamation | Forbidden real, ordinal-height reconstruction, alternating Cohen decoding, and common-extension contradiction agree with Lean. | **OK.** Optionally write \(\operatorname{ht}(M)=M\cap\mathrm{Ord}\) instead of \(\operatorname{Ord}^M\). |
| 9 | `forcingFrame_notS42` | Directedness would amalgamate the Woodin pair. This does not conflict with sentence-modal \(.2\), which is weaker than literal frame directedness. | **EDIT §1.4(2).** |
| 10 | Sentence-modal \(.2\) | Fresh \(J\), product order \((H,J)\mapsto(J,H)\), projection, swapped-product equality, and truth at \(L\) are in the correct order. | **EDIT §1.6**, mathematical proof otherwise **OK**. |
| 11 | General two-step iteration | Composite filter genericity and evaluation back to the original final carrier are the required steps. | **EDIT §1.4(3).** |
| 12 | Uniform first-order coded satisfaction | Finite section certificates and forward/backward correctness are correctly scoped to coded satisfaction, not a global truth predicate. | **OK.** No incompleteness/undefinability claim is needed. |
| 13 | Canonical-level forcing absoluteness | Approximant absoluteness plus uniqueness is valid; forcing extensions need not be elementary. | **EDIT §1.4(4).** |
| 14 | Hessenberg recursion | Base pairing, max-lex predecessor bound, least-fresh recursion, and transport through the current/canonical bijection agree with `ZFCSatisfactionAndSquares.lean:717–825`. | **EDIT §1.7.** |
| 15 | Pointwise condensation | Collapse approximant, entry identification, and specialization to \((\beta,L_\beta)\) correctly prove \(c(L_\beta)=L_{c\beta}\), not a whole-collapse identity. | **OK.** |
| 16 | From condensation to finite GCH | Small-hull construction yields small canonical-level occurrence; forward and Hartogs injections followed by internal Cantor–Bernstein yield GCH. | **EDIT §1.4(5).** |
| 17 | Fixed-index obstruction | Common collapse makes both predicates CH-equivalent on a cone; independent one-step operations then force incompatible switch values. | **EDIT §1.4(6).** |
| 18 | Popular-fibre obstruction | Complete unordered-pair family, star injection, popularity of every point, and failure of the small popular-point bound are correct, including diagonal pairs. | **EDIT §1.4(7).** |
| 19 | Canonical internal \(\Delta\)-systems | Fresh candidate contradicts `NoPivotalGood`; minimality only licenses earlier values. Freshness gives an internal \(\theta\)-bijection; bounded traces and GCH give one root. | **EDIT §1.3.** |
| 20 | Flattened-code injectivity | Functionality identifies coded subsets; injectivity of \(e\) identifies sections; extensionality identifies names, including empty fibres. | **EDIT §1.2.** |
| 21 | Compatibility reflection | Agreement, finite/successor union, padding, two-way injection, internal Cantor–Bernstein, and backwards chain condition are correct. | **EDIT §1.7.** Embedded code has been removed from the proof. |
| 22 | Single-factor step | Lower successor-boundary and large-index cases, higher normalized-name case, and old-truth persistence agree with Lean. | **EDIT §1.1.** |
| 23 | Ascending finite-pattern induction | Base and skip/reuse cases are correct; nontrivial step presses \(N\), preserves all false coordinates (including future ones), and now composes extensions by general iteration. | **EDIT §1.4(8).** |

## 3. Optional high-value mathematical expansion (not a defect fix)

At the six-formula example, replace the generic sentence “their explicit
models” by the following fully checkable three-model description:

> A one-world reflexive frame with \(p\) true satisfies \(\Gamma\). A two-world frame with total accessibility and \(p\) true at exactly one world satisfies \(\Delta\) at that world: \(p\) holds there, but \(\Box p\) fails at the other world. A one-world reflexive frame with \(p\) false satisfies \(\Lambda\). Soundness therefore proves consistency of all three sets. Inside \(C\), every omitted formula is either \(\bot\) or the negation of a formula already present, so adjoining any omitted formula gives inconsistency; this proves relative extension-maximality.

This matches `HamkinsLoweFiniteCanonicalCounterexample.lean:90–197` and adds
real mathematical content rather than release narration.

## 4. Corrections verified in the externally revised working source

These earlier audit findings have already been addressed and should not be
reverted:

* the rooted main proof now restricts a finite pointed countermodel to its
  generated rooted subframe (`S42Unraveling.lean:867–936`);
* the baled-cover join case now requires an upper bound **outside** the bale
  cluster (`S42Unraveling.lean:262–281`);
* the false “nested elementary structure” wording was removed from canonical
  level absoluteness;
* uniform coded satisfaction, pointwise condensation, Hessenberg recursion,
  Bernoulli ergodicity, and the symbolic switch now have mathematical proofs
  with separate formalization remarks;
* the pivotal recursion now says that the candidate contradicts the default
  clause, while minimality is used only for earlier values
  (`HamkinsLoweFinal.lean:43570–43595`);
* ascending FSS2 realization now invokes general two-step iteration explicitly
  (`HamkinsLoweFinal.lean:51801–51804`);
* the padding Lean listing was moved out of compatibility reflection and
  replaced by the correct equation \(V=U\cup((E\setminus D)\times\{\varnothing\})\);
* all 23 proof bodies are now free of Lean markup, listings, and layout-only
  `raggedright` wrappers.

## 5. Lean-source cross-checks that constrain editing

The following exact scopes should be preserved when applying the report:

* Final rooted theorem: `HamkinsLoweFinal.lean:51928–51934`, with only the root
  realization premise `hr`; no residual constructor premise.
* Finite completeness: `HamkinsLoweModal.lean:1217–1250`; bare finite
  completeness gives a pointed finite countermodel, while rootedness comes from
  `S42Unraveling.lean:918–936`.
* Cover: `S42Unraveling.lean:813–834`; it is a noncomputable definition using
  choice (`:815–828`), not a constructive decision algorithm.
* Sentence \(.2\): `HamkinsLoweUnconditional.lean:601–685`; frame directedness is
  not assumed, and the two original branches are not amalgamated.
* Canonical \(\Delta\)-systems: `HamkinsLoweFinal.lean:24379–24385` retains
  `omegaAddGCH` at each node and stage.
* FSS2 pattern extension: `HamkinsLoweFinal.lean:51821–51855` extends the
  currently pressed buttons by assigning `true` outside the finite domain; it
  does not realize a contradictory pattern or one arbitrary infinite product.

## 6. Acceptance checklist for the coordinator

- [ ] Apply §1.1–§1.3 so every English statement has the hypotheses used by its proof and by Lean.
- [ ] Insert all eight mathematical statement environments in §1.4; do not leave a `proof` attached only to a listing.
- [ ] Use the complete soundness-induction paragraph in §1.5 and the fuller `.2` artifact mapping in §1.6.
- [ ] Define \(\kappa_n\) and the two condition binders in §1.7.
- [ ] Re-run the lexical proof scan: zero `\lean{...}`, `lstlisting`, `raggedright`, file/module history, kernel comments, and development-phase narration inside all 23 proofs.
- [ ] Confirm that scope qualifications remain outside proofs where they are not deduction steps, while every mathematical lemma invocation remains present.
- [ ] Recheck the final rooted statement verbatim; do not introduce “decidability is formalized” or “unraveling without the axiom of choice.”
- [ ] Recompute `Standalone/HL/HamkinsLoweFinal.lean`’s hash and the seventeen-source manifest after documentation edits; no verified `.lean` file should change.
- [ ] The coordinator, not this auditor, should run the final LaTeX/build checks and inspect errors and overfull boxes \(>2\) pt. I intentionally ran no build.

## 7. Final audit snapshot

The final line-anchor pass used paper SHA-256
`119627f3b456d95bb2e6646d6beaf4d1d941871ed080e57b35439cd7897a58a8`
(2,348 lines). It found 23 proofs and zero forbidden software/layout constructs
inside them. The exact proof spans are:

| # | Proof | Span | # | Proof | Span |
|---|---|---|---|---|---|
| 1 | Rooted equivalence | 215–235 | 13 | Canonical-level absoluteness | 1391–1398 |
| 2 | Finite completeness | 643–662 | 14 | Hessenberg recursion | 1419–1435 |
| 3 | Six-formula obstruction | 707–715 | 15 | Pointwise condensation | 1477–1487 |
| 4 | Six-world joins | 742–750 | 16 | Condensation to GCH | 1514–1523 |
| 5 | Rooted cover | 800–822 | 17 | Fixed-index obstruction | 1565–1576 |
| 6 | Bernoulli ergodicity | 1040–1046 | 18 | Popular fibres | 1667–1678 |
| 7 | Symbolic switch | 1079–1086 | 19 | Internal \(\Delta\)-systems | 1708–1731 |
| 8 | Woodin non-amalgamation | 1127–1142 | 20 | Flattened codes | 1845–1857 |
| 9 | Literal frame fails S4.2 | 1159–1165 | 21 | Compatibility reflection | 1904–1922 |
| 10 | Sentence-modal \(.2\) | 1231–1252 | 22 | Single-factor step | 1959–1969 |
| 11 | Two-step iteration | 1277–1287 | 23 | Ascending induction | 1993–2004 |
| 12 | Coded satisfaction | 1334–1347 |  |  |  |

Other exact anchors for the remaining edits are: six-world subsection at 730;
the two central `.2` lemmas at 1255; general iteration at 1263; canonical-level
absoluteness at 1376; condensation/GCH at 1502; fixed-index obstruction at
1545; popular fibres at 1653; canonical \(\Delta\)-systems at 1696;
flattened-code proposition at 1840; compatibility lemma at 1898; single-factor
theorem at 1943; and ascending realization at 1980. If subsequent coordinator
edits shift these lines, use the subsection titles and quoted text above.
