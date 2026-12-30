# Source audit for monograph Sections 5–7

## 0. Audit basis and status conventions

This is a read-only scientific source audit for the requested nine-section monograph. It covers **Section 5 (box soundness, iteration, and Woodin non-amalgamation), Section 6 (satisfaction, Hessenberg codes, and pointwise condensation), and Section 7 (positive de dicto GCH switches and internal Delta systems)**. No Lean, TeX, roadmap, or release file was edited, and no release script was run. This audit is the only file created.

The supplied final-module hash was recomputed successfully:

```text
9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1  Standalone/HL/HamkinsLoweFinal.lean
```

The final declaration is indeed at `Standalone/HL/HamkinsLoweFinal.lean:51928–51934`, in namespace `Phase19.RootedAssembly`. The supplied ledger status is independently visible at `results/HL_Integration/ledger-gate.log:1` (`PROVED #272`). Existing logs record successful 3,090-job and 8,730-job builds, but **those builds were not rerun for this audit**. The existing `results/HL_Integration/axioms.log` reports only `[propext, Classical.choice, Quot.sound]` for the principal declarations cited below; this is a log inspection, not a new axiom-check claim. A text scan of the audited source modules found no `sorry`, `admit`, or explicit `axiom` declaration.

Line references below have the form `file:line–line`. They refer to the current pinned sources, not to generated documentation. Fully qualified names are used when namespace confusion is possible.

The paper map is given by stable academic labels, not by line numbers from an obsolete draft: Section 5 is `\label{sec:woodin}`; Section 6 is `\label{sec:arithmetic}`; Section 7 is `\label{sec:switches-delta}`; and Section 9 is `\label{sec:verification}`, containing `\subsection{Verification matrix}` with separate positive `[P]` and conditional/excluded/out-of-scope tables. These labels identify the exact academic blocks audited below without relying on a shifting pre-release TeX line count. All numeric declaration anchors in this audit are Lean anchors checked against the pinned sources; no pre-restructure “Discovery N” map is used.

For the proposed verification matrix:

- **[P]** means a completed Lean declaration with the displayed scope.
- **[C]** means a correct conditional constructor/wrapper whose premises must remain visible; it does not mean `sorry`.
- **Not claimed** marks a stronger assertion not established by the artifact.
- **Out of scope** marks a different theorem, such as external cardinal arithmetic or Gödel incompleteness.

## 1. Section 5 — Box soundness, two-step iteration, and Woodin non-amalgamation

### 1.1 Semantic objects that must not be conflated

The fundamental relation is a genuine packaged generic extension, not carrier inclusion (`ZFCForcingHL.lean:3599–3608`):

```lean
def ZFCForcingHL.ForcingExtends (M N : ZFCTransModel.{u}) : Prop :=
  ∃ (ℙ : ForcingPoset M) (G : Set ZFSet.{u})
    (E : PNameGenericExtension ℙ G), N = E.toZFCTransModel
```

Countable models and their first-order semantics are defined at `HamkinsLoweComplete.lean:289–328`:

```lean
abbrev HamkinsLoweComplete.CTM : Type (u + 1) :=
  {M : ZFCTransModel.{u} // M.carrier.Countable}

def HamkinsLoweComplete.CTMForcingExtends (M N : CTM.{u}) : Prop :=
  ForcingExtends M.1 N.1

structure HamkinsLoweComplete.CTMForcingBoxSyntax where
  box : SetSentence → SetSentence
  box_correct : ∀ (M : CTM.{u}) (φ : SetSentence),
    CTMRealizeIn M (box φ) ↔ ∀ N : CTM.{u},
      CTMForcingExtends M N → CTMRealizeIn N φ
```

The sentence-valued frame is `ctmForcingFrame (fun a M => CTMRealizeIn M (σ a))`; it is not the arbitrary-external-valuation semantics. The exact `.2` interface is at `ZFCForcingIteration.lean:150–157`:

```lean
def ZFCForcingIteration.CTMFirstOrderForcingTwoLaw : Prop :=
  ∀ {α : Type (u + 1)} (σ : α → SetSentence) (φ : ModalFormula α)
    (M : CTM.{u}),
    Satisfies (sentenceForcingFrame σ) M
      (ModalFormula.dia (ModalFormula.box φ) ⇒
        ModalFormula.box (ModalFormula.dia φ))
```

**Qualification for the monograph.** `IsS42Frame` includes literal directedness of the accessibility relation. The negative frame theorems below refute that package. They do **not** say that `.2` fails under every first-order sentence valuation: the positive theorem in §1.5 proves precisely that scheme. Soundness for S4.2 derivability uses reflexivity, transitivity, and the `.2` scheme at the chosen sentence valuation, not a false global directedness assertion.

### 1.2 Woodin’s genuine non-amalgamating pair

The exact relational definitions are at `ZFCCohenLevy.lean:3761–3782`:

```lean
def ZFCCohenLevyAudit.ForcingAmalgamation (N K : ZFCTransModel.{u}) : Prop :=
  ∃ L : ZFCTransModel.{u}, ForcingExtends N L ∧ ForcingExtends K L

def ZFCCohenLevyAudit.NonAmalgamatingPair
    (M N K : ZFCTransModel.{u}) : Prop :=
  ForcingExtends M N ∧ ForcingExtends M K ∧ ¬ ForcingAmalgamation N K
```

The main negative theorem is at `ZFCCohenLevy.lean:20416–20449`:

```lean
theorem Woodin.OrderType.exists_nonAmalgamatingPair
    (M : ZFCTransModel.{u}) (hM : M.carrier.Countable) :
    ∃ N K : ZFCTransModel.{u},
      ZFCCohenLevyAudit.NonAmalgamatingPair M N K
```

Its mechanism is substantial and should be presented in the following order.

1. **A forbidden order code.** For a countable `M`, `forbiddenRelation hM` codes a well-order on `ω` whose order type is `Ord^M` (`ZFCCohenLevy.lean:20325–20335`). An internal pairing injection `F : ω × ω ↪ ω` turns its characteristic function into `forbiddenReal hM F`.
2. **Why that real is forbidden.** `forbiddenReal_not_mem` (`:20361–20395`) assumes a model `N` with the same ordinals as `M`, the same internal pairing injection, and the forbidden real. It decodes the relation, reconstructs its order type internally, and obtains `ordinalCarrier M hM ∈ N.carrier`, contradicting `ordinalCarrier_not_mem_of_sameOrdinals`. Sameness of ordinals along forcing is supplied by `OrdinalPreservation.forcingExtends_sameOrdinals`.
3. **Two alternating Cohen generics.** `Woodin.C` and `Woodin.Dc` recursively pad finite binary conditions and place marker/bit pairs (`:16901–16960`, `:17008–17076`). The streams `realC` and `realD` satisfy marker, bit, and padding equations (`:17132–17252`). `decodedZero`, `decodedOdd`, and `decodedEven` recover `z 0`, `z (2*n+1)`, and `z (2*n+2)` (`:17360–17382`).
4. **Actual generic filters and extensions.** Countability enumerates the dense sets. `exists_woodin_cohen_generic_pair` (`:17710–17728`) constructs two `M`-generic filters with the required Cohen reals; `exists_woodin_cohen_extensions` (`:17852–17868`) packages two genuine forcing extensions `N,K` containing those reals.
5. **Internal decoding in any common forcing extension.** `decodedReal_filters` proves that the pair recovers all of `z` (`:17930–17934`). `Woodin.Internal.boolReal_decodedReal_mem_common` (`:19090–19097`) places the decoded real in a common overmodel containing the two reals.
6. **Final contradiction.** Choose `z` to be the characteristic stream of the forbidden real. If `L` were a common further forcing extension of `N` and `K`, internal decoding would put the forbidden real in `L`. The pairing injection and ordinals persist from `M` to `L`, contradicting step 2 (`:20427–20449`).

The immediate directedness refutation is `Woodin.OrderType.not_genericExtensionDirected` (`:20451–20455`), using `GenericExtensionDirected` from `:3764–3766`. Do not replace this with `CarrierAmalgamation`: `carrierAmalgamation_to_full` (`:3800–3805`) shows that mere containment in the full ambient model is trivial and is not a common forcing extension.

### 1.3 Literal-frame and arbitrary-external-valuation failures

At `HamkinsLoweComplete.lean:36–48`:

```lean
theorem ZFCCohenLevy.FrameS42Audit.forcingFrame_notS42
    {α : Type (u + 1)}
    (V : α → ZFCTransModel.{u} → Prop) (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) : ¬ IsS42Frame (forcingFrame V)
```

The proof is three lines: obtain Woodin’s pair and apply the non-amalgamation clause to `hframe.directed`. The CTM restriction does not restore the frame package: `ctmForcingFrame_notS42` (`:356–368`) and `sentenceForcingFrame_notS42` (`:370–373`) prove the corresponding statements for every valuation, given `[Nonempty CTM.{u}]`.

For arbitrary external valuations, the explicit counterexample is more informative. `axiomTwo a` is `◇□a → □◇a` (`:386–389`). At `:395–419`, `ax2_not_externalForcingValid` chooses, at a Woodin pair `N,K` over `M`, the valuation

```lean
fun _ L => ForcingExtends N L.1
```

Then `◇□a` holds at `M` via `N`, while `□◇a` fails along `K`, since a diamond witness would amalgamate the pair. The export `hamkins_lowe_external_validity_mismatch` (`:729–734`) has exact form:

```lean
theorem HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch
    (M : CTM.{u}) :
    ∃ φ : ModalFormula (ULift.{u + 1} Unit),
      S42Derivable φ ∧ ¬ ExternalForcingValid φ
```

Here `ExternalForcingValid φ` universally quantifies over **all** external valuations and all CTMs (`:391–393`). This theorem is not about `CTMForcingValidAt` or about the first-order sentence valuations used by the final rooted theorem.

**Monograph pitfall.** Distinguish three assertions: (i) the literal relation is not directed; (ii) an S4.2 axiom can fail under a specially chosen external valuation; (iii) the `.2` scheme nevertheless holds for every first-order sentence valuation by the product argument below. None of these repairs or contradicts another.

### 1.4 Concrete first-order box syntax and the ground–ground product

The concrete box is built in `HamkinsLoweUnconditional.lean:1080–1176`. `newBox` universally formalizes “every poset forces the input at its top condition” (`realize_newBox`, `:1081–1106`). The old-language sentence is

```lean
noncomputable def HamkinsLoweUnconditional.BoxSyntax.forcingBoxSentence
    (φ : ForcingModalHL.SetSentence) : ForcingModalHL.SetSentence :=
  toOldSentence (newBox.{u} (toNewSentence φ))
```

`ctm_forcingBoxSentence_correct` (`:1129–1171`) proves its exact semantic correctness:

```lean
CTMRealizeIn M (forcingBoxSentence φ) ↔
  ∀ N : CTM.{u}, CTMForcingExtends M N → CTMRealizeIn N φ
```

The forward direction evaluates the forcing theorem in each given generic extension. Conversely, if the top condition does not force `φ`, `forcesStable` gives a condition forcing its negation; countability supplies a generic containing it, and the forcing theorem yields a CTM counterexample. Finally (`:1173–1176`):

```lean
noncomputable def HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax :
    CTMForcingBoxSyntax.{u} where
  box := forcingBoxSentence.{u}
  box_correct := ctm_forcingBoxSentence_correct
```

`realize_forceTranslationZFC` (`HamkinsLoweComplete.lean:330–354`) then proves by induction on modal formulas that this translation is faithful, with `B.box_correct` handling the box case.

Two product facts must be distinguished.

**Ground–ground carrier equality** (`ZFCForcingIteration.lean:1264–1299`):

```lean
theorem ZFCForcingIteration.product_extension_eq_twoStep
    {M : ZFCTransModel.{u}} {P Q : ForcingPoset M}
    {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    (productGenericExtension E F).toZFCTransModel = F.toZFCTransModel
```

The proof computes the product-filter object and its two projections (`filterObject_product`, `firstProjection_productFilter`, `secondProjection_productFilter`). It shows that each side contains the other’s filter objects and applies `mgCarrier_subset_of_filterObject_mem` in both directions, followed by `zfcTransModel_ext`. This is literal model equality, not an isomorphism or a mere amalgamation.

Its corollary `ground_two_step_iteration_trans` (`:1301–1311`) exhibits the ground product as a one-step forcing extension and rewrites it to the two-step model. It applies only when the second poset is the lift of a ground-model poset.

### 1.5 The `.2` law without an amalgamation premise

The projection interface and its completed construction are at `HamkinsLoweUnconditional.lean:491–520`:

```lean
def HamkinsLoweUnconditional.GroundGroundProductProjection : Prop :=
  ∀ {M : ZFCTransModel.{u}} (_hM : M.carrier.Countable)
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G), IsMGenericFilter Q H →
    IsMGenericFilter (productPoset P Q) (productFilter G H) →
    IsMGenericFilter (liftPoset E.ext_toModel Q) H
```

`ProductProjection.groundGroundProductProjection` (`:504–520` and continuing through `:593`) proves this. It chooses a condition forcing dense data, constructs an internal dense-below set from `checkName` and membership-forcing graphs, and applies the product generic to recover a condition in the second filter.

The final theorem is short but its proof dependency matters (`:681–685`):

```lean
theorem HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax
    (B : CTMForcingBoxSyntax.{u}) :
    CTMFirstOrderForcingTwoLaw.{u} :=
  ctmForcingTwoLaw_of_productProjection B
    ProductProjection.groundGroundProductProjection
```

The substantive proof is `ctmForcingTwoLaw_of_productProjection` (`:597–679`). A monograph proof should retain these steps:

1. From `◇□φ` at `M`, choose `N` over `M` satisfying `□φ`; let `K` be the arbitrary second branch over `M`.
2. Rewrite `N` and `K` as generic extensions by `(P,G)` and `(Q,H)`. Use the forcing theorem to choose `p ∈ G` forcing the translated box sentence.
3. Over the second branch `K`, choose a **fresh** `P`-generic `J` containing `p`, with genericity both over the ground and over the appropriate lift (`ProductTruth.exists_ground_and_lift_generic_containing`, `:625–634`). No genericity of the original `G` or `H` over the other branch is assumed.
4. First obtain `hQP : IsMGenericFilter (productPoset Q P) (productFilter H J)` from `productFilter_generic F Jext.generic`. Only then swap to `hPQ : IsMGenericFilter (productPoset P Q) (productFilter J H)` using `ProductSwap.productFilter_generic_swap hJground F.generic hQP`. The projection call is exactly `hproj M.2 E₀ F.generic hPQ`, yielding `hHlift : IsMGenericFilter (liftPoset E₀.ext_toModel Q) H`; thus `H`, not `J`, is generic over `E₀[J]` (`:635–645`).
5. Package the product model `L` using `E₀` and `Hext`. The initial-stage product theorem gives `N₀[J] ≤ L`. Separately, `productExtension_swap_eq hJground F.generic (productFilter_generic E₀ Hext.generic) hQP` identifies this model with the corresponding product over `K`, yielding `K ≤ L` (`:646–665`).
6. Since `p ∈ J`, `N₀[J]` satisfies the translated `□φ`; correctness of `B` turns this back into modal box truth, and `N₀[J] ≤ L` gives `φ` at `L` (`:666–679`).

This explains precisely why Woodin non-amalgamation is not an obstruction: the construction does **not** amalgamate the two originally given branches. It replaces the first branch by a fresh generic over the second and uses a ground–ground product.

### 1.6 General two-step iteration

The general theorem is in `HamkinsLoweMain.lean`, not in `ZFCForcingIteration.lean` (`:2160–2171`):

```lean
theorem ZFCForcingIteration.General.two_step_iteration_trans
    {M N K : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hMN : ForcingExtends M N)
    (hNK : ForcingExtends N K) : ForcingExtends M K
```

Unlike the ground–ground special case, the second poset `Q` is arbitrary over `N`. The proof unpacks the two extensions, constructs `twoStepData E Q`, and uses:

- `TwoStepData.twoStepPoset` and `twoStepFilter` to encode pairs of a first-stage condition and a second-stage name;
- `twoStepFilter_generic` for genericity of the composite filter;
- `firstFilterObject_mem_of_composite` and `secondFilterObject_mem_of_composite` to recover both filters;
- `genericExtension_eq_final` (`:2131–2156`) to prove that the one-step composite carrier equals the final two-step carrier, again by two inclusions and `mgCarrier_subset_of_filterObject_mem`.

Consequently `sentenceForcingFrame_isTransitive` (`:2173–2177`) is proved, and `ctm_sentence_s42_soundness_of_twoLaw` (`:2179–2190`) combines reflexivity, this transitivity, and a supplied `.2` law. This is the iteration theorem used throughout the final ascending constructions.

### 1.7 Section 5 environment specification

Suitable monograph environments are:

- **Definition 5.1 (Forcing extension and amalgamation).** Expand `ForcingExtends` and `NonAmalgamatingPair` exactly as above; explicitly distinguish `ForcingAmalgamation` from carrier containment.
- **Theorem 5.2 (Woodin non-amalgamation).** For every countable transitive ZFC model `M`, there are forcing extensions `N,K` of `M` with no common further forcing extension. Give the six-step proof in §1.2.
- **Corollary 5.3 (External-valuation mismatch).** The particular `.2` instance is S4.2-derivable but not externally valid; do not generalize this to sentence semantics.
- **Definition 5.4 (Uniform forcing box).** Define `CTMForcingBoxSyntax` and its concrete instance `forcingBoxSentence`.
- **Theorem 5.5 (Box correctness and `.2`).** State `ctm_forcingBoxSentence_correct` and `ctmForcingTwoLaw_of_boxSyntax`; prove the latter via the fresh-generic product argument, not directedness.
- **Theorem 5.6 (Product/two-step equality).** State `product_extension_eq_twoStep` with the lifted-second-poset hypothesis.
- **Theorem 5.7 (General iteration).** State `General.two_step_iteration_trans` and derive sentence-frame transitivity.

## 2. Section 6 — Gödel–Tarski satisfaction, Hessenberg codes, and pointwise condensation

### 2.1 The exact uniform-satisfaction interface

The semantic definitions are in `ZFCConstructibility.lean:1493–1537`. A `CodedAssignment W` consists of a finite parameter arity, a unary bounded formula, and a parameter tuple over `W`. Formula and tuple codes determine such an assignment uniquely (`codedAssignment_eq_of_code_eq`, `:1499–1516`). Then:

```lean
def HamkinsLoweUnconditional.Constructibility.CodedSatisfaction
    (W c t x : ZFSet.{u}) : Prop :=
  CodedTuple W c t ∧
    ∀ (a : CodedAssignment W), c = formulaCode a.formula →
      t = tupleCode a.params → ∀ hx : x ∈ W,
        UnaryRealize (W : Set ZFSet.{u}) a.formula a.params ⟨x, hx⟩

def HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula : Prop :=
  ∃ ψ : FreeFormula 0 4, ∀ (M : ZFCTransModel.{u})
    (W c t x : M.carrier),
      FreeRealize ψ (fun i => Fin.elim0 i) ![W, c, t, x] ↔
        CodedSatisfaction W.1 c.1 t.1 x.1
```

The quantifier order matters: one fixed parameterless formula `ψ` works at every `ZFCTransModel`, every internal `W,c,t,x`, and exactly for `CodedSatisfaction`. This is not a model-dependent satisfaction axiom.

`ExistsCodedRawRealize` gives a one-witness equivalent (`ZFCSatisfactionAndSquares.lean:2210–2268`):

```lean
∃ a : CodedAssignment W,
  c = formulaCode a.formula ∧ t = tupleCode a.params ∧
    ∀ hx : x ∈ W, rawRealize (rawCode a.formula) a.params ![⟨x, hx⟩]
```

`rawRealize_rawCode` proves the Tarski recursion for falsum, equality, membership, implication, and universal quantification (`:2175–2208`). `uniformSatisfactionFormula_of_root` (`:2270–2278`) converts any genuine four-variable formula realizing that relation into `UniformSatisfactionFormula`.

### 2.2 Finite Tarski certificates and the completed formula

The finite canonical construction is in namespace `HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate`.

* `subformulaSections` records each subformula with its bounded arity (`ZFCSatisfactionAndSquares.lean:4472–4483`).
* `sectionKey` pairs the encoded formula with its arity; `sectionEntry` pairs that key with the semantically computed `satisfactionSet` (`:4485–4498`).
* `sectionCertificate` is the finite graph over a list; `tarskiCertificate M W φ v` uses `subformulaSections φ` (`:4704–4713`). Membership in the model is proved by induction on the list (`:4500–4524`).
* Injectivity of `sectionKey` makes a root value unique (`:4721–4733`). Implication children and quantifier bodies occur in the certificate (`:4735–4766`).
* The local clauses for falsum, equality, membership, implication, and `∀` are proved at `:4768–4816`; the universal clause uses exactly `tupleCode (Fin.snoc xs a)`.
* `codedSatisfaction_iff_tarskiCertificate_root` (`:4818–4843`) converts coded satisfaction to membership in the unary root section and back.

The semantic certificate interface is deliberately first-order. `SectionEntry`, `SectionsTotal`, `SectionArities`, `RootTupleTotal`, `GoodSection`, `GoodCertificate`, and the non-internal `ExistsSectionCertificate` are defined at `:5204–5265`. The separate carrier-internal relation `ExistsInternalSectionCertificate` is defined at `:5522–5529`:

```lean
def SatisfactionExtraction.SemanticCertificate.GoodCertificate
    (W c t F : ZFSet.{u}) : Prop :=
  RootTupleTotal W c t ∧ SectionArities F ∧ SectionsTotal W F ∧
    ∀ C N S : ZFSet.{u}, SectionEntry F C N S → GoodSection W t F C N S

def SatisfactionExtraction.SemanticCertificate.ExistsInternalSectionCertificate
    (M : ZFCTransModel.{u}) (W c t x : M.carrier) : Prop :=
  ∃ F S : M.carrier, GoodCertificate W.1 c.1 t.1 F.1 ∧
    SectionEntry F.1 c.1 (natZ 1) S.1 ∧
      ∀ hx : x.1 ∈ W.1, tupleCode ![⟨x.1, hx⟩] ∈ S.1
```

`GoodSection` includes local numerical formula shapes, term scope and evaluation, child sections for implication and quantification, and the appropriate Tarski biconditionals (`:5225–5250`). `SectionArities` and `SectionsTotal` prevent unscoped or nonfunctional assignment graphs. The root demand is guarded by `x ∈ W`; no satisfaction demand is made outside `W`.

Both directions are proved:

1. **Raw realization to certificate.** `goodCertificate_tarskiCertificate` proves that the canonical finite graph is good (`:5487–5497`), using `goodSection_tarskiCertificate` by cases on formula constructors (`:5409–5485`). `existsInternalSectionCertificate_of_existsCodedRawRealize` then supplies the internal root section and value (`:5531–5557`).
2. **Certificate to raw realization.** `existsCodedRawRealize_of_existsSectionCertificate` (`:6311–6353`) decodes a well-scoped formula and its static assignment from `RootTupleTotal`, then applies backward Tarski correctness to the root entry. The internal form and final equivalence are at `:6355–6372`:

```lean
theorem existsInternalSectionCertificate_iff_existsCodedRawRealize
    (M : ZFCTransModel.{u}) (W c t x : M.carrier) :
    ExistsInternalSectionCertificate M W c t x ↔
      ExistsCodedRawRealize W.1 c.1 t.1 x.1
```

The root formula is genuine syntax, not a predicate packaged as an axiom. `goodCertificateFormula` is assembled from formulas for tuple totality, arities, section totality, and good sections (`:8302–8331`). `tarskiCertificateRootFormula` existentially quantifies `F,S,O` and requires `O = natZ 1`, a root entry, and the guarded root value (`:8485–8537`). Its exact realization theorem yields `ExistsInternalSectionCertificate` by `uniformSatisfactionFormula_of_internalCertificateRoot` (`:8345–8356`). The completed export is (`:8560–8565`):

```lean
theorem SatisfactionExtraction.uniformSatisfactionFormula :
    UniformSatisfactionFormula.{u}
```

**Scope warning.** These results justify “arithmetized formula codes, finite Tarski certificates, and uniform first-order coded satisfaction.” They do not prove Gödel incompleteness or Tarski undefinability of truth; those are out of scope.

### 2.3 A genuine closed `V = L` sentence

At `ZFCSatisfactionAndSquares.lean:8567–8576`:

```lean
noncomputable def SatisfactionExtraction.V_eq_L_sentence :
    ForcingModalHL.SetSentence :=
  ZFCConstructibility.V_eq_L_of_satisfaction uniformSatisfactionFormula.{u}

theorem SatisfactionExtraction.ctmRealize_V_eq_L_sentence
    (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M V_eq_L_sentence.{u} ↔
      VEqualsL M.1
```

The intermediate constructor `ZFCConstructibility.V_eq_L_of_satisfaction` still takes `UniformSatisfactionFormula` explicitly (`ZFCConstructibility.lean:1732–1743`). It converts that formula to `UniformDefinableOverFormula`, then to `V_eq_L_of_uniform`. The completed `SatisfactionExtraction` declarations discharge the satisfaction input and should be the names used in the monograph.

`VEqualsL M` means every member of `M.carrier` is constructible in the internal hierarchy (`HamkinsLoweUnconditional.lean:1709–1716`). It is not ambient countability. `ctmRealize_V_eq_L_sentence_iff_levels` (`ZFCSatisfactionAndSquares.lean:8634–8638`) restates realization as: every internal `x` belongs to `canonicalLLevel α hαord` for some internal ordinal `α`.

Useful downstream exact facts are:

* `lHierarchyApprox_exists_unique` (`:8595–8600`): a canonical finite approximant exists uniquely at each internal ordinal;
* `canonicalLLevel_mem` and `eq_canonicalLLevel` (`:8608–8619`): internality and uniqueness of canonical levels;
* `canonicalLLevel_eq_of_subset` and `canonicalLLevel_forcingExtends_eq` (`:8640–8658`): absoluteness under nested models and forcing.

Older module headers saying that satisfaction or `V = L` remains missing describe only that earlier module, not the pinned release.

### 2.4 Hessenberg square codes are internal injections

The base result is at `ZFCSatisfactionAndSquares.lean:812–825`:

```lean
theorem ZFCConstructibility.HessenbergRecursion.internalInj_internalHartogsBase_square
    (M : ZFCTransModel.{u}) :
    ∀ n : ℕ, InternalInj M
      (ZFSet.prod (internalHartogsBase M n).1 (internalHartogsBase M n).1)
      (internalHartogsBase M n).1
```

At zero it is the internal `ω × ω ↪ ω` pairing. The successor lift is `internalInj_successorSquare` (`:800–810`):

```lean
theorem internalInj_successorSquare (M : ZFCTransModel.{u}) {a w : ZFSet.{u}}
    (hs : CHGraphs.IsInternalSuccessorCardinal M.carrier a w)
    (hω : ZFSet.omega ⊆ a) (hcode : InternalInj M (ZFSet.prod a a) a) :
    InternalInj M (ZFSet.prod w w) w
```

The proof uses least-fresh max-lexicographic recursion. `internalInj_square_of_predecessor_bound` (`:428–470`) obtains a recursive internal function and proves injectivity; `internalInj_predecessorSet_successor` (`:717–798`) bounds a max-lex predecessor by `(max(c,d)+1)^2`, maps that product into `a × a`, and composes with the base square code. This is a model-internal graph argument, not a Hessenberg theorem in the ambient cardinal universe.

For the current-cardinality representative used by FSS2, the exact export named in the paper is `SwarmM1.Phase17NormalizedNames.internalInj_square_currentLAlephCardinal` (`HamkinsLoweFinal.lean:46980–46995`):

```lean
theorem internalInj_square_currentLAlephCardinal
    (M : ZFCTransModel.{u}) (n : ℕ) :
    InternalInj M
      (ZFSet.prod (currentLAlephCardinal M n).1
        (currentLAlephCardinal M n).1)
      (currentLAlephCardinal M n).1
```

Here `currentLAlephCardinal M n` is the chosen initial-ordinal representative internally bijective with `canonicalLAleph M n` (`:44785–44810`). The proof maps `κ × κ` into `a × a` using the inverse bijection and then composes the canonical square with the forward bijection. There is also a same-named theorem in `SwarmM2.Phase17HighFactor` at `:47505–47530`; cite the `SwarmM1.Phase17NormalizedNames` one for Section 6 and do not silently merge their namespaces.

Above `aleph_omega`, `HamkinsLoweFinal.BoundedAdd.ChainCondition.internalInj_square_internalAlephOmegaAdd` (`:9433–9448`) handles `m = 0` by **Hartogs cofinality** and successors by the square/regularity package. The source explicitly makes no regularity assertion at the singular base. This is the correct `m = 0` qualification; it is not a theorem that stage-zero syntax or operations are impossible.

### 2.5 Pointwise condensation: exact statement and hypotheses

The central theorem is `SwarmM1.PointwiseCondensation.collapse_canonicalLLevel` (`HamkinsLoweFinal.lean:41088–41107`). Its full signature must not be reduced to a free-standing `c(L_β) = L_{cβ}`:

```lean
theorem collapse_canonicalLLevel
    {M : ZFCTransModel.{u}} {V X δ f : ZFSet.{u}} {hV : V ∈ M.carrier}
    (S : ElementaryHullWitness M hV X) (hVtrans : V.IsTransitive)
    (hVpair : ∀ {x y : ZFSet.{u}}, x ∈ V → y ∈ V → ({x, y} : ZFSet.{u}) ∈ V)
    (hVclosed : DefinableClosed V) (hδ : δ ∈ hull S) (hfH : f ∈ hull S)
    (hf : IsLHierarchyApprox M ⟨δ, M.transitive hV (hull_subset S hδ)⟩
      ⟨f, M.transitive hV (hull_subset S hfH)⟩)
    (βc : M.carrier) (hβord : ZFSet.IsOrdinal βc.1)
    (hβH : βc.1 ∈ hull S) (hlevelH : canonicalLLevel βc hβord ∈ hull S)
    (hβδ : βc.1 ∈ δ)
    (hβlevel : ZFSet.pair βc.1 (canonicalLLevel βc hβord) ∈ f) :
    funcVal (collapseGraph M ⟨hull S, hull_mem S⟩).1 (canonicalLLevel βc hβord) =
      canonicalLLevel (collapseValueCarrier M ⟨hull S, hull_mem S⟩ hβH)
        (SwarmM1.CondensationFiniteFragment.isOrdinal_collapse M
          ⟨hull S, hull_mem S⟩ βc.1 hβord hβH)
```

`funcVal (collapseGraph ...)` is the Mostowski-collapse value. The conclusion is literally `c(L_β) = L_{cβ}` **for a level and approximant represented in the hull**. It is not an assertion that the entire `collapseRange` is a canonical level.

The proof mechanism is:

1. `isLHierarchyApprox_collapse` (`:40941–41057`) transfers a finite hierarchy approximant to the collapse. It reconstructs ordered pairs in the hull, proves functionality and exact domain, and transfers each recursive `LLevelStep` by bounded-formula collapse and definable-over preimages.
2. `collapse_level_of_entry` (`:41059–41086`) uses collapse of membership and ordered pairs plus `eq_canonicalLLevel_of_entry` to identify the collapsed entry with the canonical level at the collapsed ordinal.
3. `collapse_canonicalLLevel` is the specialization to the canonical entry `(β,L_β)`.

The theorem `definableClosed_canonicalLLevel` (`:41130–41146`) supplies the region-closure premise at successor-closed canonical levels. `smallCanonicalLevel_of_collapsed_hierarchy` (`:41148–41175`) then combines pointwise condensation with the small-collapse injection.

### 2.6 From genuine `V = L` to finite canonical condensation and GCH

The two input predicates are defined at `HamkinsLoweFinal.lean:22248–22263`:

```lean
def SwarmM1.RootGCH.CanonicalCondensation (M : ZFCTransModel.{u}) : Prop :=
  ∀ n : ℕ, ∀ A : ZFSet.{u},
    A ∈ internalPowerset M (canonicalLAleph M n).1 (canonicalLAleph M n).2 →
    A ∈ canonicalLLevel (canonicalLAleph M (n + 1))
      (isInternalOrdinal_canonicalLAleph M (n + 1)).2

def SwarmM1.RootGCH.CanonicalLevelCardinal (M : ZFCTransModel.{u}) : Prop :=
  ∀ n : ℕ, InternalInj M
    (canonicalLLevel (canonicalLAleph M (n + 1))
      (isInternalOrdinal_canonicalLAleph M (n + 1)).2)
    (canonicalLAleph M (n + 1)).1
```

The GCH family itself is internal, not an ambient cardinality assertion (`SwarmM8.RootSize.FiniteCanonicalGCH`, `:20137–20140`):

```lean
def FiniteCanonicalGCH (M : ZFCTransModel.{u}) : Prop :=
  ∀ n : ℕ, GCHAt M (canonicalLAleph M n).2 (canonicalLAleph M (n + 1)).1
```

`finiteCanonicalGCH_of_condensation_of_levelCardinal` (`:22265–22294`) proves the forward injection `P^M(κ_n) ↪ L_{κ_{n+1}} ↪ κ_{n+1}`, the reverse Hartogs injection `κ_{n+1} ↪ P^M(κ_n)`, and applies internal Cantor–Bernstein. `SwarmM5.CanonicalLevelCardinal.canonicalLevelCardinal` discharges the level estimate from genuine `V = L` (`:25392–25404`), and `finiteCanonicalGCH_of_condensation` packages this at `:25406–25412`.

The final unconditional-on-`VEqualsL` results are at `:41262–41276`:

```lean
theorem SwarmM1.PointwiseCondensation.canonicalCondensation_of_VEqualsL
    {M : ZFCTransModel.{u}} (hML : VEqualsL M) :
    SwarmM1.RootGCH.CanonicalCondensation M

theorem SwarmM1.PointwiseCondensation.finiteCanonicalGCH_of_VEqualsL
    {M : ZFCTransModel.{u}} (hML : VEqualsL M) :
    SwarmM8.RootSize.FiniteCanonicalGCH M
```

The common substantive theorem is `exists_smallCanonicalLevel_of_VEqualsL` (`:41177–41260`). Its proof:

1. Put a given `A ⊆ κ_n` into some canonical level `L_β` using `VEqualsL`.
2. Set `δ = β + 1`, let `f` be the unique canonical hierarchy approximant through `δ`, and form a finite parameter set `X` containing `δ,f,β,L_β,A`, with `κ_n` included as a subset.
3. Enlarge to a successor-closed canonical region `V = L_θ`; prove transitivity, pairing, and `DefinableClosed V` (`:41229–41244`).
4. Apply `exists_small_elementary_collapse_of_VEqualsL`, with the square code and an injection of `X` into `κ_n`, obtaining an elementary hull and `collapseRange ↪ κ_n` (`:41245–41252`).
5. Identify the approximant’s value at `β` with `L_β` by uniqueness and invoke `smallCanonicalLevel_of_collapsed_hierarchy` (`:41253–41260`).

`canonicalCondensation_of_VEqualsL` uses `canonicalCondensation_iff_smallCanonicalLevel`; `finiteCanonicalGCH_of_VEqualsL` applies `finiteCanonicalGCH_of_smallCanonicalLevel` to the same witness. The GCH proof is not an ambient-countability shortcut.

Two negative guards belong in the monograph:

* `SwarmM1.CondensationFiniteFragment.exists_largerLevelHull_collapse_not_level` (`:37233–37265`) constructs a small elementary collapse that is not any canonical `L_β`. This directly justifies “pointwise, not whole-collapse, condensation.”
* `SwarmM1.RootGCH.CondensationObstruction.external_embedding_canonicalLAleph_succ_to_base` (`:24961–24983`) gives an external embedding `κ_{n+1} ↪ κ_n` while explicitly refuting an internal one. Also, `LargerLevelHull` keeps the region `V` and a well-order in a larger level `W`, because a well-order of `V` need not belong to `V` (`:34408–34417`).

### 2.7 Section 6 environment specification

- **Definition 6.1 (Coded satisfaction).** State `CodedAssignment`, `CodedSatisfaction`, and `UniformSatisfactionFormula` with their exact quantifier order.
- **Definition 6.2 (Finite Tarski certificate).** Define section keys, `GoodCertificate`, and the guarded unary root entry.
- **Theorem 6.3 (Certificate correctness).** State the equivalence `ExistsInternalSectionCertificate ↔ ExistsCodedRawRealize`, then `uniformSatisfactionFormula`.
- **Theorem 6.4 (Closed `V = L`).** Define `V_eq_L_sentence` and state exact CTM realization; mention the older constructors only as conditional intermediates.
- **Theorem 6.5 (Internal Hessenberg codes).** State `internalInj_internalHartogsBase_square` and the current-cardinal version. Use “internal injection,” never ambient cardinality.
- **Theorem 6.6 (Pointwise condensation).** Reproduce the full hull/approximant hypotheses of `collapse_canonicalLLevel` and give the approximant-transfer/uniqueness proof.
- **Theorem 6.7 (Finite canonical GCH from `V = L`).** State `canonicalCondensation_of_VEqualsL` and `finiteCanonicalGCH_of_VEqualsL`; explain the small-hull proof and Cantor–Bernstein route.
- **Remark 6.8 (Two obstructions).** Include the non-canonical whole-collapse example and the external/internal injection mismatch.

## 3. Section 7 — Positive de dicto GCH switches and pivotal internal Delta systems

### 3.1 The actual de dicto sentences and the shift

The base is quantified **inside each current model**. At `HamkinsLoweFinal.lean:4786–4798`:

```lean
def HamkinsLoweFinal.FOSyntax.ControlSyntax.currentSwitchBody
    (aleph : FreeFormula 0 1) : FreeFormula 0 2 :=
  freeAnd (reindexFree ![0] aleph) gchAtFormula

def currentSwitchCore (aleph : FreeFormula 0 1) : FreeFormula 0 0 :=
  freeExistsLast (freeExistsLast (currentSwitchBody aleph))

def currentSwitchSentence (aleph : FreeFormula 0 1) :
    ForcingModalHL.SetSentence :=
  ZFCForcingIteration.SyntaxBridge.toOldSentence
    (closeFree (currentSwitchCore aleph))
```

`ctmRealize_currentSwitchSentence` (`:4846–4858`) proves realization by existence of an internal base satisfying the aleph predicate and an internal successor with `GCHAt`. This is the content of **de dicto**, rather than substituting a fixed ground ordinal into the sentence.

The unshifted family is at `:8577–8599`:

```lean
noncomputable def HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddSwitch
    (m : ℕ) : ForcingModalHL.SetSentence :=
  currentSwitchSentence (internalAlephOmegaAddFormula m)

noncomputable def omegaAddGCH (M : ZFCTransModel.{u}) (m : ℕ) : Prop :=
  GCHAt M (internalAlephOmegaAdd M m).2
    (internalAlephOmegaAdd M (m + 1)).1
```

Here `GCHAt` is itself the conjunction of an internal successor-cardinal certificate and an internal power-set bijection (`HamkinsLoweUnconditional.lean:1194–1200`):

```lean
def HamkinsLoweUnconditional.SwitchBoundary.GCHAt
    (M : ZFCTransModel.{u}) {κ : ZFSet.{u}} (hκ : κ ∈ M.carrier)
    (κnext : ZFSet.{u}) : Prop :=
  ZFCForcingHL.CHGraphs.IsInternalSuccessorCardinal M.carrier κ κnext ∧
    ZFCForcingHL.InternalBij M (internalPowerset M κ hκ) κnext
```

`ctmRealize_omegaAddSwitch` proves exact realization at every CTM and every `m`, using uniqueness of the current successor cardinal. The final family shifts by one (`:13147–13177`):

```lean
noncomputable def HamkinsLoweFinal.ShiftedPositiveControlAssembly.shiftedSwitch
    (n : ℕ) : ForcingModalHL.SetSentence :=
  currentSwitchSentence (internalAlephOmegaAddFormula (n + 1))

noncomputable def shiftedGCH (M : ZFCTransModel.{u}) (n : ℕ) : Prop :=
  GCHAt M (internalAlephOmegaAdd M (n + 1)).2
    (internalAlephOmegaAdd M (n + 1 + 1)).1

theorem shiftedSwitch_eq_shift (n : ℕ) :
    shiftedSwitch n = OmegaAddControlAssembly.omegaAddSwitch (n + 1) := rfl

theorem shiftedGCH_eq_shift (M : ZFCTransModel.{u}) (n : ℕ) :
    shiftedGCH M n = OmegaAddControlAssembly.omegaAddGCH M (n + 1) := rfl
```

`ctmRealize_shiftedSwitch` proves `CTMRealizeIn M (shiftedSwitch n) ↔ shiftedGCH M.1 n`. The current base and successor are recomputed at every node; `internalAlephOmegaAdd M 0` is the limit of the finite Hartogs tower and its successor stages are defined recursively by Hartogs (`:3446–3480`).

### 3.2 Fixed-index obstruction: exactly two independent fixed GCH switches

The negative theorem is `HamkinsLoweFinal.FixedLSwitchRefutation.no_oneStep_two_fixed_GCH_switches` (`:2108–2138`):

```lean
theorem no_oneStep_two_fixed_GCH_switches
    {r : CTM.{u}} {ι : Type} [Fintype ι]
    (C : OneStepControlFamilyModal Frame r ι Bool)
    (κ : Bool → ZFSet.{u})
    (hκord : ∀ b, IsInternalOrdinal r.1 (κ b))
    (hinf : ∀ b, ZFSet.omega ⊆ κ b)
    (hswitch : ∀ (N : CTM.{u}) (hRN : CTMForcingExtends r N) (b : Bool),
      Satisfies Frame N (C.switch b) ↔
        ∃ κnext : ZFSet.{u},
          GCHAt N.1 (hRN.carrier_subset (hκord b).1) κnext) :
    False
```

The proof uses a common countable Lévy extension `w` with `InternalBij w.1 (κ b) ZFSet.omega` for both Booleans. `gchAt_exists_countable_iff_CH` (`:2024–2081`) then makes both displayed existential GCH predicates equivalent to `CH_internal` throughout the cone above `w`. On the other hand, `no_oneStep_controls_of_cone_CH_equivalent` (`:2087–2106`) sets switch `false` to `false`, then switch `true` to `true`, while preserving the first switch as false. Both cannot be CH-equivalent in that final model. `not_ctm_arbitrarilyLargeControlsAt_of_fixed_GCH_family` (`:2140–2161`) packages the consequence for the older arbitrarily-large control interface.

**Scope.** This refutes two independent one-step switches at fixed infinite ground ordinals. It does not refute a single GCH switch, the shifted de dicto family, or the final rooted theorem.

### 3.3 The `m = 0` and chain-condition qualifications

There is no sound monograph statement “the `m = 0` switch is impossible.” `omegaAddSwitch` and its realization theorem exist for every `m`, and GCH–Lévy operations also exist at arbitrary `m`. The precise cautions are:

* The unshifted base at zero is the singular limit `aleph_omega`; the final independent control family uses only `n + 1`.
* `internalInj_square_internalAlephOmegaAdd` handles zero by Hartogs cofinality, not regularity (`:9433–9448`). `cohenAdd_not_internalNoncardinal_internalAlephOmega` likewise uses Hartogs-cofinal CCC rather than regularity (`:3501–3512`).
* Reindexing is genuinely necessary. `CurrentAlephReindexingObstruction.internalAlephOmegaAdd_two_ne_of_gchLevy_of_large_powerset` (`:8986–9015`) proves old and new second-successor stages differ when the old power set contains the second-successor counterexample to GCH. The stronger `internalAlephOmegaAdd_two_lt_of_gchLevy_of_large_powerset` (`:12041–12087`) gives strict upward reindexing when the intervening successor is preserved.
* The old all-node premise `ShiftedAddChainConditions` is not adequate for arbitrary patterns. `omegaAddGCH_of_shiftedAddChainCondition` (`:18071–18107`) proves that base `SetAt` at stage `j+1` implies GCH at `j`; therefore `shiftedGCH_of_chainConditions` (`:18109–18113`) forces **every** shifted switch true. `not_next_add_chainCondition_of_not_shiftedGCH` (`:18115–18126`) shows that after a false switch, the next simple Add premise fails.

The replacement is `SwarmM2.LocalGCHOff.LocalGCHAddChainCondition` (`:18958–18963`):

```lean
def LocalGCHAddChainCondition : Prop :=
  ∀ (w : CTM.{u}) (j : ℕ), omegaAddGCH w.1 j →
    SetAt (positiveAddPoset w.1 j)
      (internalAlephOmegaAdd w.1 (j + 1)).1
```

It assumes the chain condition only when predecessor GCH holds. The rooted form used by the release is `SwarmM2.Phase5Audit.RootedLocalGCHAddChainCondition r` (`:21039–21045`), which restricts `w` to `CTMForcingExtends r w`.

### 3.4 Positive Add and GCH–Lévy flips with lower preservation

For `m : ℕ`, `SwarmM5.PositiveAddStage.positiveAddPoset M m` is bounded Add at the positive stage `m+1`, adding `κ⁺⁺` subsets of `κ` with `<κ`-sized conditions (`:17025–17032`). The main arithmetic exports are:

* `noNewShortFunctions_positiveAdd` (`:17046–17058`): dense value decisions give closure below the support bound, using the square code at the predecessor and the fixed padding column.
* `not_omegaAddGCH_positiveAdd` (`:17142–17157`): assuming `SetAt` at the support bound, the actual current GCH predicate is false at `m+1`.
* `omegaAddGCH_iff_positiveAdd_of_lt` (`:17236–17249`): all switches strictly below `m+1` keep their truth values. The predecessor case uses power-set equality in one direction and `SetAt` reflection in the other; strictly lower cases use no-new-short-functions.
* `positiveAdd_stage_eq` (`:17291–17301`): with the same chain condition, all current stages are literally preserved.

For GCH-on, `SwarmM6.RootedFlipIntegration.omegaAddGCH_gchLevy` (`:17552–17569`) realizes `omegaAddGCH` at arbitrary `m`. `omegaAddGCH_iff_gchLevy_of_lt` (`:17683–17708`) preserves exactly every `k < m`. The packaged theorem is (`:17710–17733`):

```lean
theorem SwarmM6.RootedFlipIntegration.exists_ctm_omegaAddGCH_gchLevy_lower_preserving
    (M : CTM.{u}) (m : ℕ) :
    ∃ N : CTM.{u}, CTMForcingExtends M N ∧ omegaAddGCH N.1 m ∧
      (∀ i : ℕ, CTMRealizeIn N (lButtonSentence.{u} i) →
        CTMRealizeIn M (lButtonSentence.{u} i)) ∧
      ∀ k : ℕ, k < m →
        (omegaAddGCH M.1 k ↔ omegaAddGCH N.1 k)
```

No claim about higher switches is made. `SwarmM6.FinitePatternIntegration.setTrue_shifted_lowerPreserving` (`:17869–17880`) applies this at `j+1` and shifts the lower indices, yielding `shiftedGCH v.1 j`, reflection of original fixed-`L` buttons, and preservation of shifted switches `k < j`.

For GCH-off, `SwarmM2.LocalGCHOff.exists_ctm_positiveAdd_false_flip_higherFalse` (`:18929–18956`) gives the false target, lower preservation, button reflection, stage preservation, and persistence of **false** higher switches. The interval preparation and descending false-block recursion are at `:18965–19149`; `setFalse_shifted_lowerPreserving_local` (`:19177–19205`) finds the maximal false run below `j`, prepares that interval, and restores it top-to-bottom. `lowerPreservingShiftedFlips_local` and `exists_initialPattern_local` (`:19207–19225`) package the resulting ascending finite-pattern construction.

### 3.5 Release-path FSS2 reflection and name audit

The final release does not merely preserve the original fixed-`L` buttons. It reflects FSS2 sentence buttons while changing shifted switches. The true operation is `SwarmM1.Phase16FSS2SwitchPreservation.exists_ctm_setTrue_shiftedSwitch_fss2_reflect` (`:45652–45685`):

```lean
theorem exists_ctm_setTrue_shiftedSwitch_fss2_reflect
    (button : ℕ → ForcingModalHL.SetSentence)
    (hreal : ∀ (M : CTM.{u}) (n : ℕ),
      CTMRealizeIn M (button n) ↔ FSS2Button M n)
    (w : CTM.{u}) (j : ℕ) :
    ∃ v : CTM.{u}, CTMForcingExtends w v ∧
      CTMRealizeIn v (shiftedSwitch j) ∧
      (∀ i : ℕ, CTMRealizeIn v (button i) → CTMRealizeIn w (button i)) ∧
      ∀ k : ℕ, k < j →
        (CTMRealizeIn w (shiftedSwitch k) ↔
          CTMRealizeIn v (shiftedSwitch k))
```

Its proof applies GCH–Lévy at `j+1`, uses `fss2Button_ground_gchLevy`, and transports lower switch semantics. That reflection theorem itself uses no name count: the whole injection graph is a short function into an unchanged ground power set (`:45605–45637`).

The false analogue `exists_ctm_setFalse_shiftedSwitch_fss2_reflect` (`:45999–46018`) takes a rooted local chain condition, the same `hreal`, and `hrw : CTMForcingExtends r w`; it returns `¬ CTMRealizeIn v (shiftedSwitch j)`, FSS2-button reflection, and lower preservation. Its proof is the FSS2-reflecting false-block recursion at `:45758–45997`.

The final constructor is `SwarmM1.Phase16FSS2ControlAssembly.rootedFSS2Flips` (`:46061–46088`):

```lean
theorem rootedFSS2Flips {r : CTM.{u}}
    (button : ℕ → ForcingModalHL.SetSentence)
    (hreal : ∀ (M : CTM.{u}) (n : ℕ),
      CTMRealizeIn M (button n) ↔ FSS2Button M n) :
    RootedFiniteLocalLowerPreservingSentenceFlips r button shiftedSwitch
```

The target structure (`:45198–45215`) has `setTrue` and `setFalse` only on the active `Fin n` family. Each reflects active buttons and preserves only `k < j`; higher switches are deliberately unrestricted. `rootedFSS2Flips` proves `setTrue` by the theorem above and `setFalse` by:

```lean
SwarmM7.InternalDeltaSetAt.localGCHAddChainCondition_of_canonicalInternalDeltaSystems
  SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion
```

followed by `rootedLocalChainCondition_of_global` and the FSS2-reflecting false operation.

**Requested name check.** `SwarmM2.LocalGCHOff` exists as a **namespace** (`:18864–19258`), and `LocalGCHAddChainCondition` exists inside it. A source-wide search finds **no declaration or namespace named `GCHOnLowerPreservation`**. Do not introduce that name. For GCH-on lower preservation, use `SwarmM6.RootedFlipIntegration.exists_ctm_omegaAddGCH_gchLevy_lower_preserving`; for the completed release package, use `rootedFSS2Flips` or the exact `*_fss2_reflect` theorem. Also distinguish global `LowerPreservingFlips` (`:17765–17777`) from rooted `RootedLowerPreservingFlips` (`:21210–21224`) and the finite sentence structure used by `rootedFSS2Flips`.

### 3.6 The popular-fibre route is refuted internally

`SwarmM5.PopularFibreDelta.PopularFibreBound` is defined at `:35774–35780`:

```lean
def PopularFibreBound (M : ZFCTransModel.{u}) (κ a : ZFSet.{u})
    (ha : a ∈ M.carrier) : Prop :=
  ∀ U : ZFSet.{u}, U ∈ M.carrier →
    U ⊆ internalPowerset M a ha →
    (∀ D ∈ U, SmallBelow M κ D) → ¬ InternalInj M U κ →
    ∃ B : ZFSet.{u}, B ∈ M.carrier ∧ InternalInj M B κ ∧
      ∀ y : ZFSet.{u}, y ∉ B → InternalInj M (fibre U y) κ
```

`popularFibreBound_iff_popularPoints` (`:35968–35982`) reduces this to smallness of the canonical set of points with large fibre.

The exact counterexample is `SwarmM3.PopularFibreObstruction.not_popularFibreBound_canonical` (`:36396–36436`):

```lean
theorem not_popularFibreBound_canonical (w : CTM.{u}) (j : ℕ) :
    ¬ PopularFibreBound w.1 (internalAlephOmegaAdd w.1 (j + 1)).1
      (ZFSet.prod (internalAlephOmegaAdd w.1 (j + 1)).1
        (internalAlephOmegaAdd w.1 (j + 1 + 1 + 1)).1)
      (CohenAdd.prod_mem w.1 (internalAlephOmegaAdd w.1 (j + 1)).2
        (internalAlephOmegaAdd w.1 (j + 1 + 1 + 1)).2)
```

No GCH premise occurs. The proof at `:36118–36316` uses the complete family of unordered pairs (including diagonal pairs):

1. Every pair is `SmallBelow` when `ω ∈ κ`.
2. A star `q ↦ {q,p₀}` internally injects the point set `a` into the family, so the family is large when `κ⁺ ↪ a`.
3. For every `p`, the star `q ↦ {q,p}` injects `a` into the fibre at `p`; since `κ⁺ ↪ a`, every point is popular.
4. Hence the popular-point set contains all of `a` and cannot inject into `κ`.

The canonical instance embeds the second successor into `κ_{j+1} × κ_{j+3}` by a fixed first-coordinate graph (`:36404–36436`). Consequently `canonicalPopularFibreBounds_iff_no_omegaAddGCH` says the universal popular-fibre premise holds only vacuously when no predecessor-GCH stage exists (`:36438–36447`), and one genuine predecessor-GCH stage refutes it (`:36449–36454`). This route is not a dependency of the completed proof.

### 3.7 The exact internal Delta-system target

`SmallBelow M κ D` means there is `d : M.carrier` with `d.1 ∈ κ` and `InternalInj M D d.1` (`:23576–23578`). In the canonical applications `κ` is an internal ordinal, so this is an ordinal predecessor bound. The target at `:23580–23589` is:

```lean
def SwarmM7.InternalDeltaSetAt.HasInternalDeltaSystem
    (M : ZFCTransModel.{u}) (κ a : ZFSet.{u})
    (ha : a ∈ M.carrier) : Prop :=
  ∀ U : ZFSet.{u}, U ∈ M.carrier →
    U ⊆ internalPowerset M a ha →
    (∀ D ∈ U, SmallBelow M κ D) → ¬ InternalInj M U κ →
    ∃ V R : ZFSet.{u}, V ∈ M.carrier ∧ R ∈ M.carrier ∧ V ⊆ U ∧
      ¬ InternalInj M V κ ∧ SmallBelow M κ R ∧
      (∀ D ∈ V, R ⊆ D) ∧
      ∀ D ∈ V, ∀ E ∈ V, D ≠ E → D ∩ E = R
```

Every input/output set, largeness assertion, and smallness assertion is model-internal. `¬ InternalInj M V κ` is not an external `#V > #κ` statement.

The canonical interface is **guarded by predecessor GCH** (`:24377–24385`):

```lean
def SwarmM7.InternalDeltaSetAt.CanonicalInternalDeltaSystems : Prop :=
  ∀ (w : CTM.{u}) (j : ℕ), omegaAddGCH w.1 j →
    HasInternalDeltaSystem w.1 (internalAlephOmegaAdd w.1 (j + 1)).1
      (ZFSet.prod (internalAlephOmegaAdd w.1 (j + 1)).1
        (internalAlephOmegaAdd w.1 (j + 1 + 1 + 1)).1)
      (CohenAdd.prod_mem w.1 (internalAlephOmegaAdd w.1 (j + 1)).2
        (internalAlephOmegaAdd w.1 (j + 1 + 1 + 1)).2)
```

Thus the theorem below is unconditional as an implication into this interface, but expanding it always produces an `omegaAddGCH w.1 j` premise. It does not assert a Delta system for every family at every node without that premise.

### 3.8 Pivotal recursion and the completed theorem

The final theorem is `SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion` (`:43824–43829`):

```lean
theorem canonicalInternalDeltaSystems_of_pivotalRecursion :
    CanonicalInternalDeltaSystems.{u} :=
  canonicalInternalDeltaSystems_of_boundedIntersection
    canonicalBoundedIntersectionSubfamilies_of_pivotalRecursion
```

The intermediate `HasLargeBoundedIntersectionSubfamily` (`SwarmM8.InternalDeltaCombinatorics`, `:28260–28268`) replaces the exact root by one internal `B ↪ κ` such that distinct pairwise intersections are subsets of `B`. `hasInternalDeltaSystem_of_boundedIntersection` (`:28270–28323`) uses predecessor GCH and trace coding to make all traces `D ∩ B` equal to one `R`, then proves `D ∩ E = R`. `canonicalInternalDeltaSystems_of_boundedIntersection` is the canonical specialization (`:28325–28351`).

The GCH instantiation is `hasLargeBoundedIntersectionSubfamily_of_gch` (`:43744–43800`). Its inputs are two successor steps, `P^M(δ) ≃ κ`, `ω ⊆ δ`, and square codes at `δ,κ,θ`. The proof mechanism suitable for the monograph is:

1. **Code and synchronize.** `exists_exact_coded_family` produces `W,C,e` with `e : C ↪ θ`; `exists_large_synchronized_type` produces a large `V ⊆ W` and common synchronized order type `ρ`. `exists_syncedValueGraph` internally represents synchronized values (`:43756–43778`).
2. **Find a least unbounded coordinate.** `exists_least_unboundedCoordinate_of_large` uses the bounded-coordinate contradiction; `exists_lowerCoordinate_bound` uses internal regularity of `θ` to bound all earlier coordinates by one `α < θ` (`:41924–41988`, invoked at `:43779–43783`).
3. **Run the least-pivotal recursion.** `pivotalStep` chooses the well-order-least `PivotalGood`, or `∅` if none (`:42222–42232`). `PivotalGood` means freshness, a value above `α`, and `PreviousBelow` for every earlier value (`:42004–42025`). Step extensionality, uniqueness, and totality are proved at `:42256–42369`; `internal_recursion_exists` produces `f : θ → insert ∅ W` (`:43557–43568`).
4. **Rule out the first default.** At a minimal `x` with `NoPivotalGood`, all earlier values are in `W`. `exists_pivotalGood_of_previous_mem` (`:43384–43485`) bounds codes for each earlier set, takes a regular range bound, and uses the unbounded pivotal coordinate to produce a good fresh candidate. This contradicts the default, so there is no default (`:43570–43595`).
5. **Freshness gives size and largeness.** With no defaults, every recursive output is least-good. Freshness makes `f` injective (`:43596–43619`). Its range `V` is internal, lies in `W`, and is internally bijective with `θ`; since `θ = κ⁺`, `V` cannot inject into `κ` (`:43620–43648`).
6. **Bound pairwise intersections.** Set `B = valueBelow M e C α`; `internalInj_valueBelow` gives `B ↪ κ` (`:43137–43184`). For sets selected at stages `x < y`, `PreviousBelow` places every shared value below the later pivotal code. The synchronized order-code argument (`coordinate_mem_of_code_mem_of_enumeration`, `:43215–43268`) moves the relevant coordinate below the least unbounded coordinate, whose lower bound is `α`; hence the shared value belongs to `B` (`:43649–43724`).
7. **Return to the original family.** The coded construction uses `insert ∅ U`, so the final subfamily is intersected with `U`; removing the possible empty default preserves largeness (`:43787–43800`).
8. **Canonical instantiation.** Predecessor `omegaAddGCH` supplies the two successor steps and the power-set bijection. Square codes come from `internalInj_square_internalAlephOmegaAdd`; `canonicalBoundedIntersectionSubfamilies_of_pivotalRecursion` is proved at `:43802–43822`, followed by the trace/root reduction.

For the forcing connection, `setAt_of_hasInternalDeltaSystem_succ` (`:24350–24375`) has explicit successor, square-code, zero, `ω`, padding-column, small-power, and Delta-system hypotheses. It turns a hypothetical large antichain into two conditions with graph agreement and then a common extension, contradicting pairwise incompatibility. `localGCHAddChainCondition_of_canonicalInternalDeltaSystems` (`:24387–24414`) specializes this to `LocalGCHAddChainCondition`. This, not popular fibres or external cardinal arithmetic, feeds `rootedFSS2Flips`.

### 3.9 Section 7 environment specification

- **Definition 7.1 (Current-GCH switch).** Define `currentSwitchSentence`, `omegaAddGCH`, `shiftedSwitch`, and `shiftedGCH`; include exact realization theorems and the `n+1` shift.
- **Theorem 7.2 (No two fixed-index switches).** State `no_oneStep_two_fixed_GCH_switches` and the common-collapse/CH-equivalence proof, retaining the two-switch and one-step qualifications.
- **Remark 7.3 (Singular and reindexing boundaries).** State the no-regularity-at-zero qualification, upward reindexing obstruction, and inadequacy of the all-node chain-condition premise. Do not claim nonexistence of stage-zero syntax.
- **Theorem 7.4 (Lower-preserving flips).** State the GCH–Lévy true operation and the local false-block operation; emphasize `k < j`, FSS2 reflection, and no unrestricted higher-switch claim.
- **Theorem 7.5 (Popular-fibre counterexample).** State `not_popularFibreBound_canonical` and the complete-pair/star proof.
- **Definition 7.6 (Internal Delta-system interface).** Expand `HasInternalDeltaSystem` and the predecessor-GCH guard in `CanonicalInternalDeltaSystems`.
- **Theorem 7.7 (Pivotal recursion).** State `canonicalInternalDeltaSystems_of_pivotalRecursion`; give the eight-step proof above and finish with `setAt_of_hasInternalDeltaSystem_succ` and the local chain condition.
- **Theorem 7.8 (Release switch constructor).** State `rootedFSS2Flips`, showing how the true FSS2-reflecting operation and the pivotal-Delta-system false operation fill its two fields.

## 4. Sections 5–7 verification matrix and release pitfalls

| Claim | Proposed status | Exact scope and declaration anchor |
|---|---|---|
| Genuine non-amalgamating Cohen pair | [P], negative | `Woodin.OrderType.exists_nonAmalgamatingPair`, `ZFCCohenLevy.lean:20417`; countable ground CTM, no common **further forcing** extension. |
| Literal generic-extension frame is S4.2 | **False**, not merely unproved | `forcingFrame_notS42`, `ctmForcingFrame_notS42`, `sentenceForcingFrame_notS42`; directedness fails. |
| S4.2 soundness under all external valuations | **False** | `hamkins_lowe_external_validity_mismatch`; special valuation falsifies `.2`. |
| Concrete first-order box and its correctness | [P] | `BoxSyntax.ctmForcingBoxSyntax`, `ctm_forcingBoxSentence_correct`; exact CTM forcing semantics. |
| `.2` for every first-order sentence valuation | [P] | `ctmForcingTwoLaw_of_boxSyntax`; fresh generic over second branch plus ground–ground product, not frame directedness. |
| Generic `B : CTMForcingBoxSyntax` wrapper | [C] | Valid wrapper taking `B`; instantiate with the concrete box for the completed result. |
| Ground–ground product equals two-step carrier | [P] | `product_extension_eq_twoStep`; second poset is a lift of a ground poset. |
| Arbitrary two-step forcing composition | [P] | `General.two_step_iteration_trans`; countable ground and arbitrary second-stage poset. |
| Uniform coded satisfaction | [P] | `SatisfactionExtraction.uniformSatisfactionFormula`; one formula at every ZFC carrier and coded tuple. |
| Exact closed `V = L` sentence | [P] | `V_eq_L_sentence`, `ctmRealize_V_eq_L_sentence`; semantic `VEqualsL`, not external countability. |
| Internal Hessenberg square codes | [P] | `internalInj_internalHartogsBase_square`; current representative `SwarmM1.Phase17NormalizedNames.internalInj_square_currentLAlephCardinal`; internal injections only. |
| Pointwise condensation | [P] | `collapse_canonicalLLevel`; all hull, finite-approximant, and entry premises retained. |
| Whole collapse equals a canonical level | **Not claimed; counterexample exists** | `exists_largerLevelHull_collapse_not_level`. |
| Finite canonical condensation/GCH from `V = L` | [P] | `canonicalCondensation_of_VEqualsL`, `finiteCanonicalGCH_of_VEqualsL`; internal finite canonical stages. |
| Two independent fixed-ground GCH switches | **False** | `no_oneStep_two_fixed_GCH_switches`; does not refute one switch or shifted controls. |
| Independent all-`m` unshifted family / regularity at `m = 0` | **Not claimed** | Final uses `shiftedSwitch n = omegaAddSwitch (n+1)`; zero square uses Hartogs cofinality. |
| All-node `ShiftedAddChainConditions` as pattern premise | **Inadequate** | `shiftedGCH_of_chainConditions` forces every shifted switch true; local predecessor-GCH premise is used instead. |
| FSS2-reflecting lower-preserving shifted flips | [P] | `exists_ctm_setTrue_shiftedSwitch_fss2_reflect`, `exists_ctm_setFalse_shiftedSwitch_fss2_reflect`, `rootedFSS2Flips`; active finite family and `k < j`, not higher-switch preservation. |
| Popular-fibre proof of canonical Delta systems | **False route** | `not_popularFibreBound_canonical`; complete unordered pairs make every point popular. |
| Canonical internal Delta systems | [P] | `canonicalInternalDeltaSystems_of_pivotalRecursion`; expansion retains `omegaAddGCH w.1 j`. |
| External cardinal Delta theorem implies internal interface | **Not claimed / out of scope** | Internal proof uses synchronized codes, no-default recursion, `PreviousBelow`, and trace/root reduction. |
| Gödel incompleteness or Tarski undefinability | **Out of scope** | Proved results are code injectivity, finite Tarski certificates, and uniform coded satisfaction. |

### Final release wording checks

1. Say “the literal generic-extension relation is not directed, but the `.2` scheme holds for first-order sentence valuations by a fresh-generic product argument.” Do not call the relation directed.
2. Attribute `product_extension_eq_twoStep` and `ground_two_step_iteration_trans` to `ZFCForcingIteration.lean`, and the general `two_step_iteration_trans` to `HamkinsLoweMain.lean`.
3. Keep `V_eq_L_sentence` and `VEqualsL` distinct: one is syntax, the other its exact internal semantics.
4. Keep `collapse_canonicalLLevel` pointwise and retain its finite hierarchy approximant; never infer `collapseRange = L_β`.
5. Say “positive-stage shifted de dicto GCH switches,” not fixed-index switches or an independent unshifted family.
6. Do not cite `LocalGCHOff` as a theorem: it is a namespace. Do not invent `GCHOnLowerPreservation`.
7. Expand `CanonicalInternalDeltaSystems` before calling it unconditional: each application has predecessor GCH. All largeness and smallness are internal injections/non-injections, not ambient cardinal comparisons.
8. The bare final theorem is `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`; older `_of_selectedGeneric`, `_of_seed_delta`, `_of_productComplementPreservation`, `_of_sharedLowPrefix`, and constructor-taking wrappers remain [C] and are not substitutes for it.
