# Source audit for monograph Sections 1–4

**Scope.** Read-only scientific preparation for the proposed nine-section monograph. This report covers Sections 1–4: the rooted main theorem and its evolution; the 17-module architecture and TikZ DAG; pure S4.2, finite completeness, the two six-object counterexamples, and baled-pre-tree unraveling; ZFC models, forcing semantics, rooted versus external validity, and Bernoulli/asymptotic trajectory results. It does not attempt the detailed audits of Sections 5–9.

**Source convention.** Anchors have the form `file:line–line` and refer to the working-tree sources inspected during this audit. Lean code is copied from those sources unless explicitly described as a schema.

## 0. Provenance, checks, and release qualifications

### 0.1 Pinning and working-tree state

* `Standalone/HL/HamkinsLoweFinal.lean` has the requested SHA-256, independently recomputed here with `sha256sum`: `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`. The declaration is at `Standalone/HL/HamkinsLoweFinal.lean:51928–51934`.
* **TeX-anchor refresh.** Every citation to the requested paper, `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex`, was re-read and validated against the current monograph after reviewer feedback. The paper advanced during the initial audit, so no unstable paper hash or line count is used as a pin here; the Lean target remains pinned by the hash above.
* Live line counts of all 17 modules and their hashes agree with `Standalone/HL/README.md:9–222` and `results/HL_Integration/MODULES.md:9–222`. The total is 114,632 Lean lines.
* Repository HEAD reported by Git was `8263a5b0b62d0e47ac823be0f7d3229876c3cb47`, but `Standalone/HL/` was untracked and the paper and roadmap already had modifications. Thus the reliable pin for this audit is the **file hash and line-anchored working-tree contents**, not HEAD alone. No pre-existing change was reverted or altered.
* No Lean, paper, roadmap, release, or other existing file was edited. No release script was run. The only new file is this audit in the assigned member directory.

### 0.2 Checks performed here versus release records

Checks performed here were source searches and reads, line counts, import comparisons, and SHA-256 recomputation. I did **not** rerun Lean or LaTeX in this read-only audit.

The existing release records, not fresh runs by this auditor, say:

* `results/HL_Integration/build.log` ends with `Build completed successfully (3090 jobs). EXIT STATUS: 0`;
* `results/HL_Integration/build-standalone.log` ends with `Build completed successfully (8730 jobs). EXIT STATUS: 0`;
* `results/HL_Integration/axioms.log:97` reports exactly `[propext, Classical.choice, Quot.sound]` for the final rooted target; the same three axioms are reported for finite completeness, both six-object counterexamples, unraveling, the forcing theorem, and the packaged symbolic switch theorem;
* `results/HL_Integration/README.md:44–71` records the wider verification protocol and logs.

Accordingly, write “the pinned release records a successful build and standard-axiom audit,” not “this preparation rebuilt the project.” The recorded ledger status is `PROVED #272` (`Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md:1–27`).

### 0.3 Bibliographic boundary for the opening section

The current paper states the Hamkins–Löwe provenance at `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex:144–147` and gives the full bibliography entry under the stable key `\bibitem{HamkinsLowe2008}` in the paper’s bibliography. The [official arXiv abstract](https://arxiv.org/abs/math/0509616) states that, if ZFC is consistent, the ZFC-provable principles of forcing are exactly S4.2. The local roadmap identifies this as Main Theorem 6 (`Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md:296–299`); the theorem-numbered passage itself was not independently re-read for this audit.

That provenance statement must not be confused with the exact Lean export. The formal theorem below is a **rooted CTM, first-order-sentence-valuation** equivalence under a closed `V=L` premise. It is not a formalization of every conceivable metatheoretic reading of “ZFC-provable principles.”

---

# Section 1 — Introduction: the rooted equivalence and evolution of the proof

Suggested academic title: **“Introduction: the rooted Hamkins–Löwe equivalence”**. Keep theorem/proof/scope organization; no informal “Discovery N” heading is needed or proposed.

## 1.1 Exact final declaration and its immediate mechanism

Source: `Standalone/HL/HamkinsLoweFinal.lean:51911–51939`.

```lean
namespace Phase19.RootedAssembly

noncomputable def concreteSmallSectionNameBoundConstructor :
    SmallSectionNameBoundConstructor.{u} := by
  intro w ℙ G E n D hPcode hcc
  exact SwarmM1.Phase19NameCount.currentSmallSectionPowerSetNameBound
    E n D hPcode hcc

theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : ModalFormula α) :
    S42Derivable φ ↔ CTMForcingValidAt r φ := by
  exact hamkins_lowe_unconditional_rooted_of_smallSectionNameBound r hr
    concreteSmallSectionNameBoundConstructor
```

The fully qualified target is `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`. Its explicit mathematical input beyond `r` and `φ` is only `hr`. The final two-line proof supplies a **concrete constructor**, not a selected generic, seed, product-complement, shared-low-prefix, normalized-name-bound, or control-constructor hypothesis.

The immediately preceding wrapper makes the evolution auditable (`HamkinsLoweFinal.lean:51857–51877`):

```lean
theorem hamkins_lowe_unconditional_rooted_of_smallSectionNameBound
    (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (C : SmallSectionNameBoundConstructor.{u})
    {α : Type (u + 1)} {φ : ModalFormula α} :
    S42Derivable φ ↔ CTMForcingValidAt r φ :=
  hamkins_lowe_unconditional_rooted_of_singleFactorLowNameBound r hr
    (singleFactorLowNameBound_of_smallSection C)
```

One stage earlier, the finite-pattern interface is explicit (`HamkinsLoweFinal.lean:46122–46131`):

```lean
theorem hamkins_lowe_unconditional_of_fss2ButtonPattern
    (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (Q : RootedFiniteLocalSentenceButtonPattern r
      SwarmM3.Phase16FSS2.fss2Sentence.{u})
    {α : Type (u + 1)} {φ : ModalFormula α} :
    S42Derivable φ ↔ CTMForcingValidAt r φ := by
  exact hamkins_lowe_unconditional_of_fss2RawPush r hr Q.toRawPush
```

These declarations support a precise evolution narrative:

1. a conditional rooted equivalence retains semantic/syntactic interfaces;
2. finite FSS2 button patterns discharge rooted finite-local controls;
3. a uniform single-factor low-name bound produces finite patterns;
4. normalized small-section names produce that bound;
5. `concreteSmallSectionNameBoundConstructor` instantiates the last constructor, leaving the displayed final theorem.

Do not call earlier wrappers failures or axioms: they are proved reductions with explicit inputs. Do not carry their inputs into the final statement.

## 1.2 Environment-ready main theorem and scope paragraph

**Theorem 1.1 (Rooted Hamkins–Löwe equivalence; environment-ready).** Let `r` be a countable transitive `ZFCTransModel`, and suppose `CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence`. For every modal formula `φ` in the indicated universe,

$$
\operatorname{S42Derivable}(\varphi)
\iff
\operatorname{CTMForcingValidAt}(r,\varphi).
$$

The right side quantifies over valuations of atoms by genuine first-order set sentences and evaluates at `r`; boxed subformulas quantify over forcing extensions in the cone above the current model. This is the exact content of the Lean signature above.

**Scope remark to print beside Theorem 1.1.** The theorem does not assert S4.2 completeness for arbitrary external predicate valuations, controls on the full CTM frame outside the root cone, independence of the original `ω_n^L`-noncardinality buttons, or universal complement preservation for every generic of the full FSS2 product. The current paper states these exclusions at `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex:301–313`, with the corresponding rows `Original \(\omega_n^L\) buttons`, `Universal full-product preservation`, `Full-frame controls outside the cone`, and `External-valuation S4.2` in the verification matrix under the stable label `\label{sec:verification}`.

## 1.3 Evolution from the general rooted interface

The earlier fixed-root theorem exposes all obligations (`Standalone/HL/HamkinsLoweMain.lean:356–400`):

```lean
def CTMForcingValidAt {α : Type (u + 1)} (r : CTM.{u})
    (φ : ModalFormula α) : Prop :=
  ∀ σ : α → SetSentence, Satisfies (sentenceForcingFrame σ) r φ

theorem hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls
    (B : CTMForcingBoxSyntax.{u}) (r : CTM.{u})
    (htrans : IsTransitive (sentenceForcingFrame baseSentenceValuation.{u}))
    (htwo : CTMFirstOrderForcingTwoLaw.{u})
    (hlarge : ctm_arbitrarilyLargeControlsAt r)
    {α : Type (u + 1)} {φ : ModalFormula α} :
    S42Derivable φ ↔ CTMForcingValidAt r φ
```

Its proof has two directions (`HamkinsLoweMain.lean:387–400`):

* **Soundness.** For each sentence valuation `σ`, build `S42AxiomSemantics` from forcing reflexivity, `htrans`, and `htwo`, then apply `s42_soundness_of_axiomSemantics`.
* **Completeness.** If `φ` is not derivable, use `B`, `htrans`, and `hlarge` in `not_s42Derivable_sentence_falsifiable_at_root_of_controls` to obtain a sentence valuation falsifying `φ` at `r`, contradicting `CTMForcingValidAt`.

The finite pre-lattice reduction used by this completeness direction is proved, not assumed; see Section 3.7. Semantic construction of large rooted controls is discharged later by FSS2 finite-pattern work, outside this report’s detailed scope.

For a concise academic evolution subsection, follow the current paper’s staged account at `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex:235–299` and the roadmap’s mathematical milestones: pure modal core (`Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md:68–113`); forcing syntax/products/iteration (`:115–162`); constructibility/internal arithmetic (`:164–187`); switches/Delta-systems/FSS2 (`:189–240`); and the independent symbolic ergodic module (`:242–259`). State explicitly that the fifth milestone is not a dependency of the rooted theorem.

---

# Section 2 — Canonical module architecture and dependency DAG

Suggested academic title: **“The seventeen-module formalization architecture”**.

## 2.1 Exact inventory and five dependency-respecting layers

The current architecture section is `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex:314–494`, with the five layers at `:317–352` and exact module census at `:439–482`; lake registration is `lakefile.toml:28–44`. The partition below agrees with the current paper and is also checked against the actual imports. It is not an additional Lean declaration or a claim that the partition is unique.

| Layer | Modules | Role |
|---|---|---|
| I. Pure modal core | 1 `HamkinsLoweModal`; 2 `HamkinsLoweFiniteCanonicalCounterexample`; 3 `HamkinsLoweIndependentControls`; 4 `HamkinsLoweIntegrationAudit`; 16 `S42Unraveling` | Syntax/semantics, canonical model and filtration, control simulation and its two obstructions, regression audits, rooted pre-lattice cover. |
| II. First-order syntax and symbolic dynamics | 5 `ForcingModalHL`; 6 `ForcingErgodicHL` | Legacy first-order translation interfaces and independent Bernoulli/i.i.d. development. |
| III. Relativized ZFC forcing | 7 `ZFCForcingHL`; 8 `ZFCForcingTheorem`; 9 `ZFCCohenLevy` | Internal ZFC carriers, names, genericity, uniform truth/definability, Cohen–Lévy and Woodin constructions. |
| IV. Iteration and constructibility | 10 `HamkinsLoweComplete`; 11 `ZFCForcingIteration`; 12 `HamkinsLoweMain`; 13 `HamkinsLoweUnconditional`; 14 `ZFCConstructibility`; 15 `ZFCSatisfactionAndSquares` | CTM sentence semantics, external boundaries, products/two-step iteration, concrete box/control interfaces, constructibility, satisfaction and square arithmetic. |
| V. Final assembly | 17 `HamkinsLoweFinal` | Pointwise condensation, shifted switches, internal Delta-systems, FSS2 syntax/normalized names, and the rooted theorem. |

This is exactly the current paper’s Layer IV/V split (`Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex:341–351`). Module 16 belongs to Layer I both by its pure modal content and by its import position. The layers organize concerns while preserving one acyclic import graph; they are not a claim that every declaration in a layer is used by the final theorem.

## 2.2 Direct-import audit

Only HL imports are listed; Mathlib and DeltaLog imports are omitted for readability. Anchors are the import blocks.

| # | Module (current lines) | Direct HL imports and anchors |
|---:|---|---|
| 1 | `HamkinsLoweModal` (1389) | none; Mathlib at `HamkinsLoweModal.lean:12–13` |
| 2 | `HamkinsLoweFiniteCanonicalCounterexample` (286) | `HamkinsLoweModal`, line 1 |
| 3 | `HamkinsLoweIndependentControls` (909) | `HamkinsLoweModal`, line 8 |
| 4 | `HamkinsLoweIntegrationAudit` (314) | `HamkinsLoweModal`, line 2; DeltaLog at line 1 |
| 5 | `ForcingModalHL` (507) | `HamkinsLoweModal`, lines 10–13 |
| 6 | `ForcingErgodicHL` (818) | none; `Mathlib`, line 9 |
| 7 | `ZFCForcingHL` (3656) | none; Mathlib at lines 21–27 |
| 8 | `ZFCForcingTheorem` (14652) | `ZFCForcingHL`, line 1 |
| 9 | `ZFCCohenLevy` (20460) | `ZFCForcingHL`, `ZFCForcingTheorem`, lines 8–9 |
| 10 | `HamkinsLoweComplete` (751) | 1, 16, 5, 7, 8, 9, lines 1–6 |
| 11 | `ZFCForcingIteration` (1323) | 7, 8, 9, 10, lines 1–4 |
| 12 | `HamkinsLoweMain` (2199) | 1, 16, 7, 8, 9, 10, 11, lines 1–7 |
| 13 | `HamkinsLoweUnconditional` (2662) | 1, 16, 7, 8, 9, 10, 11, 12, lines 1–8 |
| 14 | `ZFCConstructibility` (2904) | 7, 8, 9, 13, lines 1–4 |
| 15 | `ZFCSatisfactionAndSquares` (8678) | 14, 7, 8, 9, 13, lines 1–5 |
| 16 | `S42Unraveling` (1185) | 3, line 1; further Mathlib imports at lines 2–5 |
| 17 | `HamkinsLoweFinal` (51939) | 1, 16, 7, 8, 9, 13, 14, 15, lines 1–8 |

**Dependency qualification.** “Seventeen canonical release modules” does not mean “seventeen modules in the final theorem’s import closure.” Following imports from module 17 reaches 14 modules. Modules 2, 4, and 6—the six-formula counterexample, legacy integration audit, and ergodic dynamics—are verified release components but not ancestors of `HamkinsLoweFinal`. The six-world obstruction in module 3 *is* an ancestor through module 16, although the negative theorem itself is explanatory rather than a premise of the final proof.

## 2.3 TikZ DAG: transitive reduction of the exact import graph

The figure retains every node and a minimal set of edges giving the same reachability. Redundant direct imports are intentionally elided; Section 2.2 is the exact direct-import record. `ForcingErgodicHL` is isolated by design.

```latex
% Requires: \usetikzlibrary{positioning,arrows.meta}
\begin{tikzpicture}[
  font=\scriptsize,
  mod/.style={draw, rounded corners, align=center, inner sep=3pt,
              minimum width=36mm, minimum height=8mm},
  standalone/.style={mod, dashed},
  dep/.style={-{Latex[length=2mm]}, thick},
  node distance=7mm and 12mm]
\node[mod] (M)  {HamkinsLoweModal};
\node[mod, below left=of M]  (FC) {FiniteCanonical\\Counterexample};
\node[mod, below=of M]       (IC) {IndependentControls};
\node[mod, below right=of M] (IA) {IntegrationAudit};
\node[mod, right=24mm of M]  (FM) {ForcingModalHL};
\node[standalone, right=10mm of FM] (EG)
  {ForcingErgodicHL\\(independent)};
\node[mod, below=of IC]      (SU) {S42Unraveling};

\node[mod, below=18mm of FM] (ZF) {ZFCForcingHL};
\node[mod, below=of ZF]      (ZT) {ZFCForcingTheorem};
\node[mod, below=of ZT]      (CL) {ZFCCohenLevy};
\node[mod, below=of CL]      (HC) {HamkinsLoweComplete};
\node[mod, below=of HC]      (ZI) {ZFCForcingIteration};
\node[mod, below=of ZI]      (HM) {HamkinsLoweMain};
\node[mod, below=of HM]      (HU) {HamkinsLoweUnconditional};
\node[mod, below=of HU]      (ZC) {ZFCConstructibility};
\node[mod, below=of ZC]      (SS) {ZFCSatisfactionAndSquares};
\node[mod, below=of SS]      (HF) {HamkinsLoweFinal};

\draw[dep] (M)  -- (FC);
\draw[dep] (M)  -- (IC);
\draw[dep] (M)  -- (IA);
\draw[dep] (M)  -- (FM);
\draw[dep] (IC) -- (SU);
\draw[dep] (ZF) -- (ZT);
\draw[dep] (ZT) -- (CL);
\draw[dep] (SU.south) |- (HC.west);
\draw[dep] (FM.east) to[out=0,in=0,looseness=1.4] (HC.east);
\draw[dep] (CL) -- (HC);
\draw[dep] (HC) -- (ZI);
\draw[dep] (ZI) -- (HM);
\draw[dep] (HM) -- (HU);
\draw[dep] (HU) -- (ZC);
\draw[dep] (ZC) -- (SS);
\draw[dep] (SS) -- (HF);
\end{tikzpicture}
```

The three branches into `HamkinsLoweComplete` are `S42Unraveling`, `ForcingModalHL`, and `ZFCCohenLevy`. There is deliberately no edge between `ForcingModalHL` and `ZFCForcingHL`: neither imports the other. No figure was compiled in this read-only audit.

---

# Section 3 — Pure S4.2, filtration, and baled-pre-tree unraveling

Suggested academic title: **“Finite S4.2 semantics and pre-lattice unraveling”**.

## 3.1 Syntax, valued frames, and Hilbert derivability

Sources: `Standalone/HL/HamkinsLoweModal.lean:39–45`, `:95–138`, `:156–185`, `:316–351`.

```lean
public inductive ModalFormula (α : Type u) : Type u where
  | var : α → ModalFormula α
  | bot : ModalFormula α
  | imp : ModalFormula α → ModalFormula α → ModalFormula α
  | box : ModalFormula α → ModalFormula α

public structure ModalFrame (W : Type u) (α : Type u) : Type (u + 1) where
  R : W → W → Prop
  V : α → W → Prop

public def Satisfies {W α : Type u} (F : ModalFrame W α) (w : W) :
    ModalFormula α → Prop
  | .var a => F.V a w
  | .bot => False
  | .imp φ ψ => Satisfies F w φ → Satisfies F w ψ
  | .box φ => ∀ v : W, F.R w v → Satisfies F v φ

public structure IsS42Frame {W α : Type u} (F : ModalFrame W α) : Prop where
  refl : IsReflexive F
  trans : IsTransitive F
  directed : IsDirected F
```

`ModalFrame` already contains a valuation. Thus “frame” here means a **valued Kripke frame**, not merely `(W,R)`. Directedness is `∀ w u v, R w u → R w v → ∃ z, R u z ∧ R v z` (`:131–132`). The Hilbert calculus has classical tautologies, modus ponens, K, necessitation, T, 4, and `.2` as `◇□φ ⇒ □◇φ` (`:159–174`).

**Theorem 3.1 (Soundness; environment-ready).** For every valued frame `F` satisfying `IsS42Frame F`, every `S42Derivable φ` holds at every world of `F`:

```lean
public theorem s42_soundness {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {φ : ModalFormula α} (h : S42Derivable φ) :
    ∀ w : W, Satisfies F w φ
```

Proof mechanism (`HamkinsLoweModal.lean:319–342`): induction on the derivation; tautologies treat atoms and boxed formulas as propositional atoms; T uses reflexivity, 4 uses transitivity, and `.2` uses a common successor supplied by directedness.

## 3.2 Global maximal consistency and the canonical model

The key definition is not relative maximality (`HamkinsLoweModal.lean:561–568`):

```lean
public def MaximalConsistentIn {α : Type u} (C : Finset (ModalFormula α))
    (Γ : Set (ModalFormula α)) : Prop :=
  SyntacticallyConsistent Γ ∧
    (∀ φ : ModalFormula α, φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ) ∧
    (∀ φ : ModalFormula α, φ ∈ C → φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ)
```

The second conjunct decides **every formula in the language**. Consequently the third, closure-specific conjunct is automatic; the source comment calls the completeness clause global. `finite_mcs_extension` (`:627–705`) uses finite derivation support and Zorn to extend any consistent set to such a global MCS.

The canonical relation and model are (`:836–851`):

```lean
public def R_can {α : Type u} (Γ Δ : Set (ModalFormula α)) : Prop :=
  ∀ ψ : ModalFormula α, ModalFormula.box ψ ∈ Γ → ψ ∈ Δ

public noncomputable def canonicalModel {α : Type u} (C : Finset (ModalFormula α)) :
    ModalFrame {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ} α where
  R := fun Γ Δ => R_can Γ.1 Δ.1
  V := fun a Γ => ModalFormula.var a ∈ Γ.1
```

**Canonical truth lemma (environment-ready lemma).** For every global-MCS world `Γ` and every formula `φ`,

```lean
Satisfies (canonicalModel C) Γ φ ↔ φ ∈ Γ.1
```

The proof (`:848–893`) is structural induction. In the nontrivial box direction, if `□φ ∉ Γ`, form the unboxed formulas of `Γ` together with `¬φ`, prove consistency, extend to a global MCS `Δ`, and use `R_can Γ Δ`. Global maximality is essential: it allows axiom 4 to produce `□□ψ`, even when `□□ψ` is absent from a finite closure.

The canonical frame laws are proved separately: reflexivity `canonical_R_refl` (`:901–906`), transitivity `canonical_R_trans` (`:908–917`), directedness `canonical_R_directed` (`:919–1011`), packaged as `canonicalModel_isS42` (`:1205–1215`). Transitivity explicitly derives `□□ψ ∈ Γ` from `□ψ ∈ Γ` using axiom 4.

## 3.3 Rooted finite filtration and exact finite completeness

Source: `HamkinsLoweModal.lean:1013–1203` and `:1217–1250`.

For a finite closure `Φ` and root `r`, worlds are realized Boolean truth codes:

```lean
public abbrev FiltWorld (F : ModalFrame W α) (Φ : Finset (ModalFormula α)) (r : W) :=
  {f : ClosureFormula Φ → Bool // ∃ w : W, F.R r w ∧ f = truthCode F Φ w}
```

The filtration relation is not raw accessibility of representatives. It transports truth of boxed closure formulas (`:1075–1086`):

```lean
public def Rel (F : ModalFrame W α) (Φ : Finset (ModalFormula α)) (r : W)
    (A B : FiltWorld F Φ r) : Prop :=
  ∀ ψ : ModalFormula α, ModalFormula.box ψ ∈ Φ →
    Satisfies F (rep A) (ModalFormula.box ψ) →
    Satisfies F (rep B) (ModalFormula.box ψ)
```

The proof mechanism is:

1. **Finite carrier.** Codes range over a finite function type and are realized by `r`-reachable worlds (`:1029–1036`).
2. **Frame laws.** Reflexivity and transitivity of `Rel` are immediate (`:1088–1096`). For directedness, take a common original successor of the two representatives and then its code; reachability from `r` follows by transitivity (`:1120–1135`).
3. **Truth preservation.** Induct on formulas in a subformula-closed `Φ` (`:1137–1175`). The reverse box case uses the definition of `Rel` and reflexivity at the representative; the forward case uses original accessibility to obtain a filtered edge.
4. **Countermodel.** Apply this to `Φ = subformulaClosure φ` (`:1177–1191`).
5. **Finite-to-global validity.** Contrapositively, any countermodel in an arbitrary S4.2 frame yields a finite S4.2 countermodel (`:1193–1201`).

The requested theorem is exactly (`:1219–1250`):

```lean
public theorem s42_finite_completeness {α : Type u} {φ : ModalFormula α}
    (hfinite : ∀ {W : Type u} (G : ModalFrame W α), Finite W → IsS42Frame G →
      ∀ w : W, Satisfies G w φ) : S42Derivable φ
```

Expanded proof outline suitable for a proof environment:

* If `φ` is not derivable, `{¬φ}` is consistent; otherwise double-negation elimination derives `φ` (`:1223–1234`).
* Extend it to a global MCS `Γ` with `C = subformulaClosure φ` (`:1235–1242`). The canonical truth lemma gives a canonical world falsifying `φ` (`:1243–1245`).
* The canonical model is S4.2, so rooted filtration produces a finite S4.2 countermodel (`:1246–1249`), contradicting `hfinite` (`:1250`).

**Qualifications.** This proves one direction of finite-model completeness; soundness is Theorem 3.1. It does not assert a finite canonical model, a computable filtration, an explicit bound on the number of worlds, or anything about forcing. The canonical model is generally infinite; finiteness arises only after filtration.

The equivalence form used later is `S42Integration.not_s42Derivable_iff_finite_countermodel` (`S42Unraveling.lean:845–860`). Its rooted strengthening (`:918–938`) restricts to the generated subframe of worlds accessible from a falsifying world:

```lean
theorem not_s42Derivable_iff_rooted_finite_countermodel {α : Type u}
    {φ : ModalFormula α} :
    ¬ S42Derivable φ ↔
      ∃ (W : Type u) (F : ModalFrame W α), Finite W ∧ IsS42Frame F ∧
        ∃ r : W, IsRootedAt F r ∧ ¬ Satisfies F r φ
```

This second theorem, not the bare existential output of `RootedFiltration.finite_countermodel`, supplies the rooted input needed by unraveling.

## 3.4 Six formulas: raw finite closures do not inherit canonical transitivity

Source: `Standalone/HL/HamkinsLoweFiniteCanonicalCounterexample.lean`, especially `:23–35`, `:65–88`, `:199–278`.

A relative MCS is extension-maximal **inside** `C`:

```lean
def IsRelativeMCS {α : Type u} (C : Finset (ModalFormula α))
    (Γ : Set (ModalFormula α)) : Prop :=
  SyntacticallyConsistent Γ ∧ Γ ⊆ (C : Set (ModalFormula α)) ∧
    ∀ Δ : Set (ModalFormula α), Γ ⊆ Δ → Δ ⊆ (C : Set (ModalFormula α)) →
      SyntacticallyConsistent Δ → Δ ⊆ Γ
```

For `p = .var ()`, the concrete closure and worlds are (`:65–75`):

```lean
def sixClosure : Finset (ModalFormula Unit) :=
  {p, .box p, .neg p, .neg (.box p), .bot, .top}
def Gamma  : Set (ModalFormula Unit) := {p, .box p, .top}
def Delta  : Set (ModalFormula Unit) := {p, .neg (.box p), .top}
def Lambda : Set (ModalFormula Unit) := {.neg p, .neg (.box p), .top}
```

The proof is semantic and genuinely extension-maximal:

* `sixClosure_card` computes cardinality six; `sixClosure_subformulaClosed` proves subformula closure (`:77–88`).
* `Gamma` and `Lambda` are modeled by one-point frames with constant true/false valuation; `Delta` is modeled at `w_CH` in `CHSwitchFrame` (`:90–134`). Soundness converts these models to syntactic consistency (`:57–63`).
* Relative maximality uses `isRelativeMCS_of_inconsistent_insert`: every omitted formula from the six-element closure gives an inconsistent one-point extension (`:154–197`).
* `R_can Gamma Delta` holds because the only positive boxed member of `Gamma` is `□p`; `R_can Delta Lambda` holds vacuously because `Delta` has no positive boxed member; the composite fails since `p ∉ Lambda` (`:199–218`).

The requested packaged theorem is exactly (`:222–228`):

```lean
theorem six_formula_counterexample :
    ∃ (C : Finset (ModalFormula Unit)) (Γ Δ Λ : Set (ModalFormula Unit)),
      C.card = 6 ∧ IsRelativeMCS C Γ ∧ IsRelativeMCS C Δ ∧ IsRelativeMCS C Λ ∧
        R_can Γ Δ ∧ R_can Δ Λ ∧ ¬ R_can Γ Λ
```

The frame-level version uses the subtype of relative MCSs and membership valuation (`:241–253`):

```lean
def rawSixClosureFrame :
    ModalFrame {Γ : Set (ModalFormula Unit) // IsRelativeMCS sixClosure Γ} Unit where
  R := fun Γ Δ => R_can Γ.1 Δ.1
  V := fun a Γ => ModalFormula.var a ∈ Γ.1

theorem rawSixClosureFrame_not_transitive : ¬ IsTransitive rawSixClosureFrame
```

**Why the global proof cannot be localized naively.** `Gamma_derives_boxbox` derives `□□p` from `□p` by axiom 4, while `boxbox_not_mem_Gamma` and `boxbox_not_mem_sixClosure` show that the intermediate formula is absent (`:255–265`). `sixClosure` is subformula-closed but not closed under new boxed formulas needed by the derivation.

**Statement-scope pitfalls.**

* The existential package does not itself include `sixClosure_subformulaClosed`, `Gamma_derives_boxbox`, or the missing-formula lemmas; those are separate declarations about the chosen witnesses.
* Relative MCSs are not worlds of `canonicalModel`, whose maximality is global (`FiniteCanonicalCounterexample.lean:3–12`).
* The result refutes transitivity of one raw finite-closure relation. It does not refute S4.2, the global canonical relation, or the filtration relation; transitivity witnesses for the latter two are at `:267–278`.

## 3.5 Six worlds: directedness does not supply finite joins

Source: `Standalone/HL/HamkinsLoweIndependentControls.lean:440–466` and `:857–892`.

```lean
public structure FiniteJoinPreOrder {W α : Type u} (F : ModalFrame W α) : Type u where
  join : Finset W → W
  le_join : ∀ (A : Finset W) {a : W}, a ∈ A → F.R a (join A)
  join_le : ∀ (A : Finset W) {z : W}, (∀ a ∈ A, F.R a z) → F.R (join A) z

@[expose] public def sixFrame : ModalFrame (Fin 6) Unit where
  R := fun w z => w = 0 ∨ w = z ∨ z = 5 ∨
    ((w = 1 ∨ w = 2) ∧ (z = 3 ∨ z = 4))
  V := fun _ _ => False

public theorem sixFrame_isS42 : IsS42Frame sixFrame

public theorem sixFrame_no_finiteJoinPreOrder :
    IsEmpty (FiniteJoinPreOrder sixFrame)
```

The relation has bottom `0`, incomparable lower worlds `1,2`, incomparable upper worlds `3,4`, and top `5`; every lower world accesses both upper worlds. Directedness is witnessed by `5` (`:865–872`). If a join structure existed, `J.join {1,2}` would lie above `1,2` and below `3,4`; exhaustive `fin_cases` shows no such world (`:877–892`).

This is a different counterexample from Section 3.4: **six formulas versus six worlds; raw canonical transitivity versus existence of finite joins.** It shows that finite S4.2 completeness alone cannot discharge the pre-lattice premise of control simulation.

## 3.6 The intrinsic baled pre-tree and its p-morphic cover

Sources: `Standalone/HL/S42Unraveling.lean:49–150`, `:154–296`, `:300–457`, `:482–585`, `:589–828`.

### Output interfaces

A surjective bounded morphism records atomic agreement, forth, an equality-strengthened back condition, and surjectivity (`:58–65`). Pointwise truth invariance is then proved by induction in `ModalPMorphism.satisfies_iff` (`:765–781`).

The cover structure is (`:114–123`):

```lean
structure FinitePreLatticeCover {W α : Type u}
    (F : ModalFrame W α) : Type (u + 1) where
  World : Type u
  frame : ModalFrame World α
  finite : Finite World
  isS42 : IsS42Frame frame
  joins : FiniteJoinPreOrder frame
  pmorphism : ModalPMorphism frame F
```

The intrinsic tree notion is (`:187–203`):

```lean
structure RootedBaledPreTree (F : ModalFrame W α) : Type u where
  root : W
  bale : W
  refl : IsReflexive F
  trans : IsTransitive F
  root_le : ∀ w, F.R root w
  le_bale : ∀ w, F.R w bale
  predecessors_linear : ∀ {z : W}, ¬ SameCluster F bale z →
    ∀ {x y : W}, F.R x z → F.R y z → F.R x y ∨ F.R y x
```

The bale supplies directedness. Finite joins are constructed in `RootedBaledPreTree.exists_join` (`:255–281`):

* the empty join is the root;
* if a nonempty finite set has an upper bound below the bale cluster, predecessor linearity makes the set pairwise comparable, and its largest member is the join;
* otherwise the bale is the join, because every upper bound lies in the bale cluster.

`RootedBaledPreTree.finiteJoinPreOrder` packages this using choice (`:283–292`).

### Simple-path construction

For a finite S4.2 frame `F`, first choose a bale representative `b` above every world using rootedness, directedness, and finiteness (`Structural.exists_largest`, `:179–185`). Then:

1. Quotient worlds to clusters and give clusters the induced partial order (`:309–351`).
2. A `ClusterPath` is a nodup chain beginning at the root cluster (`:353–372`). Finiteness follows from finite lists over the finite cluster type.
3. A non-top copy pairs a world `w` outside the bale cluster with a path ending at `cl w`; the carrier also contains one copy of each member of the original bale cluster (`:409–426`).
4. Order non-top copies by path prefix; put every non-top copy below every bale copy; inside the bale use `SameCluster` (`:440–457`).
5. Projection sends a copy to its underlying world. Forth uses endpoint comparison for prefixes (`:482–494`). Back either chooses a bale copy, reuses a path when the successor is in the same cluster, or appends the successor cluster while proving nodup and chain (`:528–585`).
6. Rootedness makes projection surjective (`:623–632`). Prefixes give predecessor linearity below the bale (`:731–747`). Truth is preserved and reflected by induction (`:597–613`).

The requested constructor is exactly (`:800–809`, with contextual variables from `:785–788`):

```lean
noncomputable def baledPreTree {r b : W}
    (hb : ∀ w : W, F.R w b) (hr : IsRootedAt F r) :
    Structural.RootedBaledPreTree (SimplePaths.frame F hF r b) where
  root := rootCopy F hF r b
  bale := baleCopy F hF r b
  refl := frame_isS42.refl
  trans := frame_isS42.trans
  root_le := rootCopy_le hb hr
  le_bale := le_baleCopy
  predecessors_linear := predecessors_linear
```

The associated `SimplePaths.pmorphism` has `project_forth`, `project_back`, and `project_surjective` as its fields (`:789–798`).

### Finite cover

The requested definition is (`:813–828`):

```lean
noncomputable def finitePreLatticeCover {W α : Type u} (F : ModalFrame W α)
    [Finite W] (hF : IsS42Frame F) {r : W} (hr : IsRootedAt F r) :
    FinitePreLatticeCover F
```

It chooses `b`, constructs `SimplePaths.baledPreTree hb hr`, and returns the simple-path world and frame, inferred finiteness, `B.isS42Frame`, `B.finiteJoinPreOrder`, and `SimplePaths.pmorphism hb hr`.

**Rootedness is not decorative.** Surjectivity uses accessibility from the chosen root. Moreover, `FinitePreLatticeCover.isRootedAt_image_join_empty` shows that the image of the empty join is a root of any frame admitting such a cover (`:136–148`). Do not state the construction for an arbitrary unrooted finite S4.2 frame; first restrict to a generated subframe as in Section 3.3.

## 3.7 Exact reduction consumed by control completeness

There are two similarly named declarations in different namespaces. The **interface** is a `def` (`S42Unraveling.lean:1041–1051`):

```lean
def FinitePreLatticeUnravelingReduction : Prop :=
  ∀ {W α : Type u} (F : ModalFrame W α) [Finite W], IsS42Frame F →
    ∀ (r : W), IsRootedAt F r → ∃ (T : Type u) (S : ModalFrame T α),
      Finite T ∧ IsS42Frame S ∧ Nonempty (FiniteJoinPreOrder S) ∧
        ∃ π : T → W, Function.Surjective π ∧
          ∀ (t : T) (φ : ModalFormula α),
            Satisfies S t φ ↔ Satisfies F (π t) φ
```

The **construction theorem** is (`:1144–1152`):

```lean
theorem finitePreLatticeUnravelingReduction :
    S42Integration.FinitePreLatticeUnravelingReduction.{u} := by
  intro W α F hW hF r hr
  let C := finitePreLatticeCover F hF hr
  exact ⟨C.World, C.frame, C.finite, C.isS42, ⟨C.joins⟩,
    C.pmorphism.toFun, C.pmorphism.surjective,
    fun t φ => C.pmorphism.satisfies_iff φ t⟩
```

Its consumer first obtains a rooted finite countermodel, lifts the falsifying world along the surjection, and then instantiates controls with one button and one switch **per world of the unraveled model** (`S42Unraveling.lean:1061–1093`). The control sizes cannot in general be fixed before unraveling.

The underlying simulation theorem has the exact scope (`HamkinsLoweIndependentControls.lean:786–828`): a finite source pre-lattice `F`, a `ClusterSwitchCode`, an independent family at a base world of `G`, and only **transitivity** of the target `G`. It produces an accessible `v` at which the Jankov–Fine substitution has exactly the source world’s truth values. Later `HamkinsLoweComplete.not_s42Derivable_falsifiable_by_controls_of_transitive` uses precisely this weaker target hypothesis (`HamkinsLoweComplete.lean:620–649`). Do not strengthen the mechanism by claiming that the full forcing frame is S4.2.

---

# Section 4 — ZFC models, forcing semantics, and symbolic trajectories

Suggested academic title: **“First-order forcing models and symbolic trajectory semantics”**.

## 4.1 Relativized ZFC carriers and CTMs

Source: `Standalone/HL/ZFCForcingHL.lean:55–175`.

`ZFCTransModel` is not the legacy `TransZFModel`. Its full structure is:

```lean
structure ZFCTransModel : Type (u + 1) where
  carrier : Set ZFSet.{u}
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier
  omega_mem : ZFSet.omega ∈ carrier
  pair_mem : ∀ {a b : ZFSet.{u}}, a ∈ carrier → b ∈ carrier →
    ({a, b} : ZFSet.{u}) ∈ carrier
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → a.sUnion ∈ carrier
  sep_mem : InternalSeparation carrier
  powerset_mem : ∀ {x : ZFSet.{u}}, x ∈ carrier → ∃ p ∈ carrier,
    ∀ z : ZFSet.{u}, z ∈ p ↔ z ∈ carrier ∧ z ⊆ x
  replacement : InternalReplacement carrier
  choice : InternalChoice carrier
  foundation : InternalFoundation carrier
```

The meaning-carrying clauses matter:

* `InternalSeparation` quantifies over genuine bounded `{∈}` formulas and internal parameters, not arbitrary metatheoretic predicates (`:66–81`).
* `InternalReplacement` likewise uses binary bounded formulas and an internal unique-output condition (`:84–99`).
* `powerset_mem` is genuinely relativized to the carrier (`:171–172`); the chosen `internalPowerset` satisfies `z ∈ p ↔ z ∈ carrier ∧ z ⊆ x` (`:212–235`).
* Choice supplies an internal well-order for every internal set (`:102–120`).

A CTM adds external countability separately (`HamkinsLoweComplete.lean:289–301`):

```lean
abbrev CTM : Type (u + 1) :=
  {M : ZFCTransModel.{u} // M.carrier.Countable}

def CTMRealizeIn (M : CTM.{u}) (φ : SetSentence) : Prop :=
  let _ : ForcingModalHL.setLanguage.Structure M.1.carrier :=
    { funMap := fun f => Empty.elim f
      RelMap | .mem => fun x => (x 0).1 ∈ (x 1).1 }
  M.1.carrier ⊨ φ
```

Thus `ZFCTransModel` does not itself impose countability; that premise is added by the `CTM` subtype. `CTMRealizeIn` uses ambient membership restricted to the carrier. Do not silently substitute the older model type or treat external countability as an internal injection.

## 4.2 Internal posets, generic filters, and forcing extensions

`ForcingPoset` stores both condition set and order graph internally (`ZFCForcingHL.lean:858–882`). `IsMGenericFilter G` is an external filter meeting every dense set that belongs to the ground model (`:913–927`). The generated carrier is exactly the collection of values of internal names (`:1160–1168`):

```lean
def mgCarrier {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {x | ∃ τ : ZFSet.{u}, τ ∈ M.carrier ∧ IsPName ℙ τ ∧ valG G τ = x}
```

`PNameGenericExtension` contains genericity, name closure, and residual union/separation/power-set/replacement/choice fields (`:1849–1862`). `toZFCTransModel` packages these into a model (`:1867–1878`). Only then is the requested relation defined (`:3599–3608`):

```lean
def ForcingExtends (M N : ZFCTransModel.{u}) : Prop :=
  ∃ (ℙ : ForcingPoset M) (G : Set ZFSet.{u})
    (E : PNameGenericExtension ℙ G), N = E.toZFCTransModel

theorem ForcingExtends.carrier_subset {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) : M.carrier ⊆ N.carrier
```

On CTMs this is wrapped definitionally by `CTMForcingExtends M N := ForcingExtends M.1 N.1` (`HamkinsLoweComplete.lean:292–293`).

**Namespace warning.** `ForcingModalHL.ForcingExtends` at `ForcingModalHL.lean:71–83` is a different relation on legacy `TransZFModel`, using `DeltaForcing.PNameGenericExtension`. The relation used by the rooted final theorem is `ZFCForcingHL.ForcingExtends`. Fully qualify both in the monograph.

**Existence warning.** `ForcingExtends` is an existential package over an already supplied generic extension. Neither the relation definition nor the forcing-theorem bundle creates a generic filter, adds a real, or proves strictness. Those require separate constructions.

## 4.3 The exact forcing-theorem interface and proof mechanism

The first-order relation `Forces` is defined recursively over falsum, equality, membership, implication, and universal quantification (`ZFCForcingHL.lean:1542–1557`). Atomic equality uses Kunen’s bidirectional rank recursion (`:1387–1435`); universal quantification ranges over internal names. `RealizeVal` evaluates in name values, with quantification over exactly the names generating `mgCarrier` (`:1519–1540`).

The requested **structure** is (`:1612–1625`):

```lean
structure ForcingTheoremHolds {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) : Prop where
  truth : ∀ {G : Set ZFSet.{u}}, IsMGenericFilter ℙ G →
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs) ↔
        RealizeVal ℙ G φ π xs)
  definability : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
    InternalNames ℙ π → InternalNames ℙ xs →
    ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier
```

The requested **theorem** has the same terminal name in another namespace (`ZFCForcingTheorem.lean:12393–12402`):

```lean
noncomputable def canonicalUniformRepresentation
    (ℙ : ForcingPoset M) : UniformRepresentation ℙ :=
  ZFCForcingTruth.ForcesInduction.uniformRepresentation ℙ

theorem forcingTheoremHolds
    (ℙ : ForcingPoset M) : ForcingTheoremHolds ℙ :=
  (canonicalUniformRepresentation ℙ).forcingTheoremHolds
```

Proof architecture:

1. `canonicalUniformRepresentation` is constructed by `ForcesInduction.uniformRepresentation`; it is not an assumed structure (`ZFCForcingTheorem.lean:12393–12397`).
2. For a uniform representation `R`, `R.truth` performs formula induction. Atomic cases are `R.atomic_truth_eq` and `R.atomic_truth_mem`; implication uses `R.definability`; the universal case also uses `R.badNameConditions_mem` (`:6620–6673`).
3. `R.forcingTheoremHolds` bundles `R.truth` and `R.definability` (`:6675–6682`).
4. The top-level theorem instantiates this at the canonical representation (`:12399–12402`).

**Exact qualification.** `forcingTheoremHolds ℙ` needs no generic-filter argument to produce the bundle, but its `truth` field remains conditional on each supplied `IsMGenericFilter`. The source explicitly proves that Truth/Definability can coexist with nonexistence of generics (`ZFCForcingHL.lean:1647–1660` and `:1820–1832`). Never paraphrase this as “every poset has a generic extension.” Construction of a `PNameGenericExtension` has additional model-closure obligations, separate from the forcing theorem (`ZFCForcingTheorem.lean:12404–12455`).

## 4.4 Sentence-valued forcing semantics

Sources: `Standalone/HL/HamkinsLoweComplete.lean:289–354` and `Standalone/HL/HamkinsLoweMain.lean:320–360`.

A correct abstract box is a sentence endomap with a correctness field:

```lean
structure CTMForcingBoxSyntax where
  box : SetSentence → SetSentence
  box_correct : ∀ (M : CTM.{u}) (φ : SetSentence),
    CTMRealizeIn M (box φ) ↔ ∀ N : CTM.{u},
      CTMForcingExtends M N → CTMRealizeIn N φ
```

`ForceTranslationZFC` recursively sends atoms through a sentence valuation and boxes through `B.box`. `realize_forceTranslationZFC` proves, by formula induction, that its realization agrees with modal satisfaction in `sentenceForcingFrame σ` (`HamkinsLoweComplete.lean:310–354`). The frame itself is:

```lean
def sentenceForcingFrame {α : Type (u + 1)} (σ : α → SetSentence) :
    ModalFrame CTM.{u} α :=
  ctmForcingFrame (fun a M => CTMRealizeIn M (σ a))
```

Therefore `CTMForcingValidAt r φ` is not an inductive proof calculus and not an arbitrary external valuation: it is `∀ σ : α → SetSentence, Satisfies (sentenceForcingFrame σ) r φ` (`HamkinsLoweMain.lean:356–360`). The final theorem uses the actual closed sentence `SatisfactionExtraction.V_eq_L_sentence`, not a propositional assertion postulated outside the first-order language.

The legacy `ZFCProvableForcingValid` is different again: it quantifies over sentence valuations and older `TransZFModel`s (`HamkinsLoweComplete.lean:480–487`). Its own source warns that this model class is not definitionally `ZFCTransModel` and that the name alone does not prove exact capture of ZFC consequence. Keep it out of the final theorem’s informal expansion.

## 4.5 Rooted sentence validity versus arbitrary external validity

The two definitions should appear side by side (`HamkinsLoweMain.lean:358–360`; `HamkinsLoweComplete.lean:391–393`):

```lean
def CTMForcingValidAt {α : Type (u + 1)} (r : CTM.{u})
    (φ : ModalFormula α) : Prop :=
  ∀ σ : α → SetSentence, Satisfies (sentenceForcingFrame σ) r φ

def ExternalForcingValid {α : Type (u + 1)} (φ : ModalFormula α) : Prop :=
  ∀ (V : α → CTM.{u} → Prop) (M : CTM.{u}),
    Satisfies (ctmForcingFrame V) M φ
```

They differ in both quantifiers:

| Aspect | Rooted final semantics | External mismatch semantics |
|---|---|---|
| Atom meanings | genuine first-order `SetSentence`s | arbitrary metatheoretic predicates on CTMs |
| Evaluation root | one fixed `r` | all `M : CTM` |
| Box successors | forcing cone above the current model | same literal relation, but arbitrary valuations make full-frame S4.2 soundness fail |
| Main status | equivalent to S4.2 under the stated root `V=L` premise | some S4.2 theorem is not externally valid |

The mismatch theorem is (`HamkinsLoweComplete.lean:729–734`):

```lean
theorem hamkins_lowe_external_validity_mismatch (M : CTM.{u}) :
    ∃ φ : ModalFormula (ULift.{u + 1} Unit),
      S42Derivable φ ∧ ¬ ExternalForcingValid φ
```

The witness is the `.2` axiom at one lifted atom (`:386–427`). Given a non-amalgamating pair `N,K` above `M`, choose the external valuation

```lean
V _ L := ForcingExtends N L.1
```

The source proof is sequenced precisely as follows (`HamkinsLoweComplete.lean:407–419`). First, `hdia` establishes `◇□p` **at `M`**, using `N'` and `hMN`; the valuation holds at every further extension of `N'`. Next, `hvalid V M hdia` yields `□◇p` **at `M`**. Applying that box to `K'` with `hMK` gives `◇p` **at `K'`**. Only now does `satisfies_dia_iff ... K'` extract `L`, with `hKL : CTMForcingExtends K' L` and `hNL : ForcingExtends N L.1`. Thus `hNo ⟨L.1, hNL, hKL⟩` supplies the contradiction. The intermediate `hbox` is exactly `hvalid V M hdia K' hMK` at line 415. This also explains why `sentenceForcingFrame_notS42` (`:370–373`) does not refute the rooted equivalence: sentence validity uses separately proved reflexivity/transitivity and the first-order `.2` law, not arbitrary-valuation soundness on the whole literal frame.

**Required wording.** Say “S4.2 is not sound for arbitrary external valuations on the full literal CTM forcing frame.” Do not say “S4.2 fails for first-order sentence valuations on the rooted cone,” which would contradict the final theorem.

## 4.6 Symbolic trajectories, cylinders, and Bernoulli shifts

Source: `Standalone/HL/ForcingErgodicHL.lean:1–287`.

The basic definitions are:

```lean
abbrev Trajectory (A : Type u) := ℕ → A

def shift {A : Type u}
    (x : Trajectory A) : Trajectory A := fun n => x (n + 1)

def cylinder {A : Type u}
    (s : Finset ℕ) (x : Trajectory A) : Set (Trajectory A) :=
  (s : Set ℕ).pi (fun i => {x i})

noncomputable def bernoulliMeasure {A : Type u}
    [MeasurableSpace A] (p : PMF A) : Measure (Trajectory A) :=
  Measure.infinitePi (fun _ => p.toMeasure)
```

`bernoulliMeasure` is the i.i.d. product, not a generic forcing measure. Its cylinder formula is (`:115–123`):

$$
\mu_p(C_s(x))=\prod_{i\in s}p(x_i).
$$

Full support on all nonempty basic cylinders follows if every one-point PMF weight is positive (`:125–138`). A measurable coordinatewise observation pushes `bernoulliMeasure p` forward to `bernoulliMeasure (PMF.map π p)` (`:151–160`). Shift preservation follows from injectivity of `n ↦ n+1` on coordinate indices (`:162–166`).

**Theorem 4.6a (Ergodic Bernoulli shift; environment-ready).** For every measurable alphabet `A` and `p : PMF A`,

```lean
theorem ergodic_shift_bernoulliMeasure :
    Ergodic shift (bernoulliMeasure p)
```

The proof uses no nondegeneracy hypothesis (`:215–224`). Strictly invariant measurable sets lie in the tail σ-algebra (`:183–205`); independence of coordinate σ-algebras and Kolmogorov’s zero–one law give measure zero or one (`:178–181`, `:207–213`); together with shift preservation this yields ergodicity.

For Boolean trajectories, `boolPMF p hp` assigns weight `p` to true and `1-p` to false (`:226–245`). Full support needs `0<p<1` (`:265–272`), while shift invariance and ergodicity hold for every `p≤1` (`:253–263`).

## 4.7 Frequencies: asymptotic buttons versus quantitative switches

Source: `ForcingErgodicHL.lean:290–818`.

### Cesàro frequency and asymptotic buttons

```lean
noncomputable def prefixFreq {α : Type u}
    (φ : α → Prop) (ω : ℕ → α) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, truthIndicator φ (ω k)

def HasFrequency {α : Type u}
    (φ : α → Prop) (ω : ℕ → α) (ℓ : ℝ) : Prop :=
  Tendsto (fun n => prefixFreq φ ω n) atTop (𝓝 ℓ)

def IsAsymptoticButton {α : Type u} (φ : α → Prop) : Prop :=
  ∀ ω : ℕ → α, ∃ N : ℕ, ∀ n ≥ N, φ (ω n)
```

An asymptotic button here is an **eventually true predicate along every symbolic trajectory**, not the modal `IsButton` from `HamkinsLoweModal`. Its frequency theorem is (`:390–404`):

```lean
theorem asymptotic_button_frequency {α : Type u} {φ : α → Prop}
    (hBtn : IsAsymptoticButton φ) (ω : ℕ → α) : HasFrequency φ ω 1

theorem asymptotic_button_frequency_independent {α : Type u} {φ : α → Prop}
    (hBtn : IsAsymptoticButton φ) {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) (read₁ read₂ : Ω → ℕ → α) :
    (∀ᵐ x ∂μ₁, HasFrequency φ (read₁ x) 1) ∧
      (∀ᵐ x ∂μ₂, HasFrequency φ (read₂ x) 1)
```

For trajectories selected by an arbitrary `read`, the exact generalizations are (`:406–426`):

```lean
def IsAsymptoticButtonOn {α : Type u} {Ω : Type*}
    (read : Ω → ℕ → α) (φ : α → Prop) : Prop :=
  ∀ x, ∃ N : ℕ, ∀ n ≥ N, φ (read x n)

theorem asymptotic_button_frequency_independent_on {α : Type u} {Ω : Type*}
    [MeasurableSpace Ω] (read : Ω → ℕ → α) {φ : α → Prop}
    (hBtn : IsAsymptoticButtonOn read φ) (μ₁ μ₂ : Measure Ω) :
    (∀ᵐ x ∂μ₁, HasFrequency φ (read x) 1) ∧
      (∀ᵐ x ∂μ₂, HasFrequency φ (read x) 1)
```

The proof is elementary Cesàro convergence of an eventually constant sequence (`:364–395`). The measure-independence conclusion is actually pointwise for every `x`, hence a fortiori almost everywhere; it needs no probability, support, stationarity, or ergodicity assumption (`:397–426`).

### IID frequencies from the strong law

Under `[MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]`, coordinate truth indicators are bounded, pairwise independent, and identically distributed (`:491–575`). Etemadi’s `strong_law_ae_real` proves (`:576–603`):

```lean
theorem iid_frequency_integral (ν : Measure α) [IsProbabilityMeasure ν]
    (φ : α → Prop) :
    ∀ᵐ ω ∂iidTrajectories ν,
      HasFrequency φ ω (∫ a, truthIndicator φ a ∂ν)

theorem ae_limit_frequency_exists_iid (ν : Measure α) [IsProbabilityMeasure ν]
    (φ : α → Prop) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧
      ∀ᵐ ω ∂iidTrajectories ν, HasFrequency φ ω ℓ
```

For the explicit Bernoulli product, `bernoulli_true_frequency` gives a.s. frequency `p` of true (`:685–717`; here `I` is the unit interval):

```lean
theorem bernoulli_true_frequency (p : I) :
    ∀ᵐ ω ∂bernoulliTrajectories p,
      HasFrequency (fun b : Bool => b = true) ω (p : ℝ)
```

The adapter identifies `boolTrajectoryMeasure p hp` with `iidTrajectories (boolPMF p hp).toMeasure` definitionally and obtains the same result for the first symbolic layer (`:749–769`).

### Packaged nondegenerate symbolic switch

The requested button-versus-switch contrast culminates in (`:791–811`):

```lean
theorem pure_switch_weight_dependence_bool
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      ForcingErgodicHL.FullSupport μ ∧
      MeasurePreserving ForcingErgodicHL.shift μ μ ∧
      Ergodic ForcingErgodicHL.shift μ ∧
      ∀ᵐ ω ∂μ, HasFrequency (fun b : Bool => b = true) ω p
```

The witness is `boolTrajectoryMeasure q hq`, with `q : NNReal` obtained from `p`. The five conjuncts come respectively from the probability instance, full support for `0<q<1`, shift preservation, tail-zero–one ergodicity, and the strong-law adapter (`:800–811`).

**Interpretation discipline.** This is a theorem about an explicitly constructed symbolic Bernoulli measure. It is not modal `switch_not_button`, not a CH switch, and not a proof that arbitrary forcing trajectories have frequency `p`. Even “weight dependence” should not be expanded into a separate theorem that two measures are unequal unless that is proved separately; the stated content is exact a.s. frequency `p` together with four structural properties.

### Conditional Birkhoff interface and out-of-scope lift

`prefixFreq_eq_birkhoffAverage` identifies prefix frequency with the Birkhoff average of the coordinate-zero observable (`:460–474`). But `ae_limit_frequency_exists_of_birkhoff` takes the desired almost-everywhere Birkhoff convergence as hypothesis `hB` (`:476–489`). It is a conditional interface, not a general pointwise ergodic theorem.

Likewise `ae_frequency_of_map_projectTrajectory` requires the exact pushforward identity (`:771–789`):

```lean
(hmap : μ.map (projectTrajectory π) = boolTrajectoryMeasure p hp)
```

No forcing/CH construction of `μ`, `π`, or `hmap` is supplied. The source header disclaims a general pointwise ergodic theorem and CH/forcing lift (`:1–8`); the roadmap places stationary Markov measures, general Birkhoff convergence, and the forcing/CH lift out of scope (`Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md:242–259`). Most importantly for the monograph architecture, `ForcingErgodicHL` is not imported by `HamkinsLoweFinal` and is not a dependency of `PROVED #272`.

---

# Consolidated environment plan and pitfalls

## A. Recommended definitions, lemmas, and theorems for Sections 1–4

1. **Definition 1.1:** CTM and `CTMRealizeIn` (Section 4.1, introduced early only as notation).
2. **Theorem 1.2:** `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`, verbatim signature from Section 1.1.
3. **Remark 1.3:** rooted sentence semantics and the four “not claimed” boundaries.
4. **Figure 2.1:** 17-node transitive-reduction DAG with the cleaned edge block; Table 2.2 gives exact direct imports.
5. **Definition 3.1:** `ModalFormula`, valued `ModalFrame`, `Satisfies`, `IsS42Frame`, and `S42Derivable`.
6. **Theorem 3.2:** `s42_soundness`.
7. **Definition 3.3:** global `MaximalConsistentIn`, `R_can`, and `canonicalModel`.
8. **Lemma 3.4:** `canonical_truth_lemma`; **Lemma 3.5:** `canonicalModel_isS42`.
9. **Definition 3.6:** rooted truth-code filtration and `RootedFiltration.Rel`.
10. **Theorem 3.7:** `s42_finite_completeness`, followed by the rooted-countermodel corollary.
11. **Definition 3.8:** `IsRelativeMCS`; **Theorem 3.9:** `six_formula_counterexample`; **Corollary 3.10:** `rawSixClosureFrame_not_transitive`.
12. **Definition 3.11:** `FiniteJoinPreOrder`; **Example 3.12:** `sixFrame` and `sixFrame_no_finiteJoinPreOrder`.
13. **Definition 3.13:** `RootedBaledPreTree`; **Lemma 3.14:** `RootedBaledPreTree.exists_join`.
14. **Construction 3.15:** simple-path worlds, `SimplePaths.baledPreTree`, and `SimplePaths.pmorphism`.
15. **Theorem 3.16:** `finitePreLatticeCover`; **Corollary 3.17:** `finitePreLatticeUnravelingReduction`.
16. **Definition 4.1:** `ZFCTransModel`, `CTM`, `ForcingPoset`, and `IsMGenericFilter`.
17. **Definition 4.2:** `PNameGenericExtension` and `ZFCForcingHL.ForcingExtends`.
18. **Theorem 4.3:** `ZFCForcingIntegration.forcingTheoremHolds`, with Truth and Definability displayed separately.
19. **Definition 4.4:** `CTMForcingBoxSyntax`, `sentenceForcingFrame`, and `CTMForcingValidAt`.
20. **Counterexample 4.5:** `hamkins_lowe_external_validity_mismatch`, with its `.2` valuation proof.
21. **Definition 4.6:** `Trajectory`, `cylinder`, `bernoulliMeasure`, `HasFrequency`, and `IsAsymptoticButton`.
22. **Theorem 4.7:** `ergodic_shift_bernoulliMeasure`.
23. **Theorem 4.8:** `asymptotic_button_frequency` and its measure-independent form.
24. **Theorem 4.9:** `iid_frequency_integral` and `bernoulli_true_frequency` using the strong law.
25. **Theorem 4.10:** `pure_switch_weight_dependence_bool`; **Remark 4.11:** conditional Birkhoff and no forcing/CH lift.

## B. High-risk paraphrases to avoid

* **“The finite canonical model proves completeness.”** Incorrect: the global canonical model is followed by rooted finite filtration.
* **“The six-formula sets are maximal consistent sets in the canonical model.”** Incorrect: they are relative extension-maximal subsets of a six-element closure.
* **“The six-formula example refutes transitivity of canonical S4.2 semantics.”** Incorrect: it refutes only the raw finite-closure restriction; global canonical transitivity is proved separately.
* **“Every finite S4.2 frame has finite joins.”** Refuted by `sixFrame_no_finiteJoinPreOrder`; use the rooted simple-path cover.
* **“Unraveling applies to every finite S4.2 frame without further hypothesis.”** Missing rootedness; use generated-subframe restriction first.
* **“The pre-lattice reduction assumes independent controls.”** The cover is independent of controls; controls are instantiated afterward, with sizes determined by the cover.
* **“The literal forcing relation is an S4.2 frame.”** Refuted even on CTMs by non-amalgamation. The final rooted sentence theorem uses more specific semantic laws.
* **“External and sentence valuations are interchangeable.”** They have different atom types and root quantification; the external `.2` counterexample makes the distinction substantive.
* **“`ForcingTheoremHolds` gives a generic filter or a nontrivial extension.”** It gives Truth conditional on a supplied generic and Definability; model/generic construction is separate.
* **“`ZFCTransModel` carries a countability field and is definitionally the old `TransZFModel`.”** Neither is part of its definition; `CTM` adds countability, and the legacy types/relations are distinct.
* **“The ergodic module proves a general Birkhoff or forcing-frequency theorem.”** It proves Bernoulli/i.i.d. results, elementary eventual-frequency results, and a conditional Birkhoff reduction only.
* **“All 17 modules are dependencies of the final theorem.”** The final import closure has 14; modules 2, 4, and 6 are outside it.
* **“The final theorem still takes a name-bound constructor.”** It does not; the concrete constructor is supplied inside the proof at lines 51922–51934.

## C. Requested-name coverage checklist

| Requested item | Exact declaration and source |
|---|---|
| `s42_finite_completeness` | `HamkinsLoweModal.s42_finite_completeness`, `HamkinsLoweModal.lean:1219–1250` |
| `six_formula_counterexample` | `HamkinsLoweModal.FiniteCanonicalCounterexample.six_formula_counterexample`, `HamkinsLoweFiniteCanonicalCounterexample.lean:222–228` |
| `rawSixClosureFrame_not_transitive` | same namespace, `HamkinsLoweFiniteCanonicalCounterexample.lean:249–253` |
| `sixFrame_no_finiteJoinPreOrder` | `HamkinsLoweModal.IndependentControls.sixFrame_no_finiteJoinPreOrder`, `HamkinsLoweIndependentControls.lean:877–892` |
| `SimplePaths.baledPreTree` | `HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree`, `S42Unraveling.lean:801–809` |
| `finitePreLatticeCover` | `HamkinsLoweModal.S42Unraveling.finitePreLatticeCover`, `S42Unraveling.lean:815–828` |
| `finitePreLatticeUnravelingReduction` | construction theorem at `S42Unraveling.lean:1146–1152`; distinct interface `def` at `:1045–1051` |
| rooted versus external validity | `CTMForcingValidAt`, `HamkinsLoweMain.lean:358–360`; `ExternalForcingValid`, `HamkinsLoweComplete.lean:392–393`; mismatch at `:731–734` |
| architectural evolution and five layers | current paper `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex:235–352` and exact census `:439–482`; roadmap `Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md:41–66`, `:68–259`; exact imports audited in Section 2.2 here |
| `ZFCTransModel` | `ZFCForcingHL.ZFCTransModel`, `ZFCForcingHL.lean:160–175` |
| `ForcingExtends` | `ZFCForcingHL.ForcingExtends`, `ZFCForcingHL.lean:3600–3608`; legacy namesake at `ForcingModalHL.lean:74–83` |
| `forcingTheoremHolds` | structure `ZFCForcingHL.ForcingTheoremHolds`, `ZFCForcingHL.lean:1616–1625`; theorem `ZFCForcingIntegration.forcingTheoremHolds`, `ZFCForcingTheorem.lean:12401–12402` |
| Bernoulli trajectories/ergodicity | `ForcingErgodicHL.bernoulliMeasure`, `ForcingErgodicHL.lean:106–108`; `ergodic_shift_bernoulliMeasure`, `:216–224` |
| asymptotic buttons | `ForcingErgodicFrequency.IsAsymptoticButton`, `:325–326`; frequency and measure independence at `:391–426` |
| quantitative symbolic switch | `ForcingErgodicFrequency.Integration.pure_switch_weight_dependence_bool`, `:794–811` |

This completes the Sections 1–4 source audit. No declaration outside the inspected sources has been invented, and all conditional or out-of-scope qualifications needed for an honest presentation are retained.
