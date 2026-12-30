# Source audit for monograph Sections 8–9

**Scope.** Read-only scientific preparation for Section 8 (normalized FSS2 names, compatibility reflection, ascending finite patterns) and Section 9 (verification matrix, audit, and release). This is not a replacement for the monograph prose: it supplies exact declaration interfaces, proof mechanisms, proposed theorem environments, and qualifications needed to avoid overclaiming.

**Primary sources inspected.**

- `Standalone/HL/HamkinsLoweFinal.lean`, 51,939 lines, SHA-256 `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1` (recomputed and matched).
- `Standalone/HL/ZFCCohenLevy.lean` for `levyPadGraph`.
- `Standalone/HL/HamkinsLoweComplete.lean` and `Standalone/HL/HamkinsLoweMain.lean` for rooted CTM semantics.
- `Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex`, especially lines 341–540.
- `research/hamkins-lowe-current-aleph/ledger.md` entries 239–274 and the Phase 19 check/audit files.
- `results/HL_Integration/{README.md,SHA256SUMS,DOCUMENTATION_SHA256SUMS,axiom-commands.txt,axioms.log,build.log,build-standalone.log,verify.sh}`.
- [Hamkins–Leibman–Löwe, *Structural connections between a forcing class and its modal logic*, §4](https://arxiv.org/html/1207.5841#S4).
- [Friedman–Fuchino–Sakai, *On the set-generic multiverse*, Proposition 5.1](https://arxiv.org/html/1607.01625v1#S5.ThmThm1).

No Lean, paper, roadmap, ledger, inventory, or release file was edited. No build or release script was run. The two checksum manifests above were checked read-only and all entries passed. The builds and axiom runs discussed below are **recorded release evidence**, not fresh builds performed for this audit.

---

## A. Release-critical conclusions for Section 8

### A.1 The actual final declaration and its dependency chain

The final declaration is `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted` at `HamkinsLoweFinal.lean:51928–51934`:

```lean
theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : ModalFormula α) :
    S42Derivable φ ↔ CTMForcingValidAt r φ := by
  exact hamkins_lowe_unconditional_rooted_of_smallSectionNameBound r hr
    concreteSmallSectionNameBoundConstructor
```

The proof is not a selected-generic assumption, a universal full-product preservation theorem, or a raw `candidateSubsets` bound. Its concrete dependency chain is:

1. `Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor` (`51922–51926`) applies `SwarmM1.Phase19NameCount.currentSmallSectionPowerSetNameBound` (`50912–50932`).
2. `Phase19.SharedLowPrefix.singleFactorLowNameBound_of_smallSection` (`51743–51751`) supplies the two condition certificates:
   - `setAt_fss2AddPoset_of_lt` (`51493–51508`), using inactivity at the factor index `m`;
   - `internalInj_fss2AddPoset_powerset_of_lt` (`51513–51599`), using inactivity at the target coordinate `n`.
3. `fss2AddPoset_step` (`51457–51489`) presses coordinate `m` and preserves every other coordinate that was false.
4. `exists_fss2PatternSequence` (`51755–51816`) iterates recomputed single factors in ascending order and preserves every requested false coordinate globally, including future coordinates.
5. `fss2ButtonPatternOfSingleFactorLowNameBound` (`51821–51855`) packages this as the rooted finite-local sentence-pattern interface.
6. `SwarmM1.Phase16FSS2ControlAssembly.hamkins_lowe_unconditional_of_fss2ButtonPattern` (`46124–46131`) supplies the rooted control-completeness half; S4.2 soundness uses the concrete first-order `.2` law.
7. The final theorem instantiates the remaining `SmallSectionNameBoundConstructor`; no semantic constructor premise remains in its displayed type.

**Recommended dependency wording.** “The final theorem is obtained by constructing the normalized-name bound and ascending finitely many current-node factors.” Do not say merely “Proposition 5.1 of Friedman–Fuchino–Sakai is formalized,” because the final argument is a finite-local, ascending-single-factor analogue, not the source’s arbitrary-subset, full-support-product proof.

### A.2 Exact semantic scope of the final theorem

`HamkinsLoweMain.lean:356–360` defines:

```lean
def CTMForcingValidAt {α : Type (u + 1)} (r : CTM.{u})
    (φ : ModalFormula α) : Prop :=
  ∀ σ : α → SetSentence, Satisfies (sentenceForcingFrame σ) r φ
```

Thus validity ranges over **first-order set-sentence valuations**, not arbitrary external predicate valuations. `HamkinsLoweComplete.lean:289–301` defines a CTM as a countable transitive `ZFCTransModel` and `CTMRealizeIn` using membership restricted to the carrier.

For the control construction, `HamkinsLoweFinal.lean:13618–13630` restricts worlds to the generated cone:

```lean
abbrev Extension (r : CTM.{u}) : Type (u + 1) :=
  {w : CTM.{u} // CTMForcingExtends r w}

def generatedFrame (r : CTM.{u}) {α : Type (u + 1)}
    (σ : α → ForcingModalHL.SetSentence) : ModalFrame (Extension r) α where
  R w v := CTMForcingExtends w.1 v.1
  V a w := CTMRealizeIn w.1 (σ a)
```

`satisfies_generatedFrame_iff` (`13646–13671`) identifies truth on that cone with truth in the full sentence frame at a world of the cone. It does not add controls at CTMs unrelated to the root.

The two directions of the final equivalence should be described separately:

- **Soundness:** the final finite-local path uses `SwarmM1.Phase16RootedFiniteLocal.hamkins_lowe_unconditional_of_rootedFiniteLocalSentenceControlSequence` (`45446–45461`), which applies `ZFCForcingIteration.General.ctm_sentence_s42_soundness_of_twoLaw` to `HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax`. The earlier persistent-sequence wrapper has the same soundness mechanism at `44309–44324`.
- **Completeness at the root:** a non-S4.2 formula is falsified using rooted independent controls and `not_s42Derivable_sentence_falsifiable_at_root_of_generated_controls` (`13675–13691`), followed by the modal-to-sentence valuation bridge.

**Qualification for the monograph.** The theorem is universally quantified over CTMs `r` with the stated `V=L` hypothesis; it does not prove that such a CTM exists, nor does it assert a clean full-frame/external-valuation theorem.

---

## B. Proposed Section 8 declarations and proof mechanisms

Suggested academic title: **“Normalized FSS2 Names and Ascending Finite Patterns.”** Suggested subsections: 8.1 FSS2 sentences and current cardinals; 8.2 internal antichain normalization; 8.3 small-section codes and the current name bound; 8.4 literal inclusions and condition certificates; 8.5 inactivity data and high-factor preservation; 8.6 single-factor preservation and ascending finite iteration; 8.7 concrete rooted assembly.

### 8.1 FSS2 sentences and current-cardinal factors

#### Proposed Definition 8.1 (FSS2 button)

`SwarmM2.DirectRawPushAudit.FSS2Button`, lines `44370–44377`:

```lean
def FSS2Button (w : CTM.{u}) (n : ℕ) : Prop :=
  InternalInj w.1 (canonicalLAleph w.1 (n + 2)).1
    (internalPowerset w.1 (canonicalLAleph w.1 n).1
      (canonicalLAleph w.1 n).2)
```

This is an **internal injection-graph existence statement**, not an external cardinal inequality. The monograph may abbreviate it mathematically as

$$B_n(w)\quad\Longleftrightarrow\quad
  (\aleph_{n+2}^L)\hookrightarrow_w
  \mathcal P^w(\aleph_n^L),$$

provided that “$\hookrightarrow_w$” is explicitly said to mean `InternalInj w.1`, with the graph and power set taken internally.

#### Proposed Definition 8.2 (genuine FSS2 sentence)

`SwarmM3.Phase16FSS2.fss2Sentence`, lines `44568–44574`:

```lean
noncomputable def fss2Free (n : ℕ) : FreeFormula 0 0 :=
  freeExistsLast (freeExistsLast (fss2AtFormula.{u} n))

noncomputable def fss2Sentence (n : ℕ) : ForcingModalHL.SetSentence :=
  ZFCForcingIteration.SyntaxBridge.toOldSentence (closeFree (fss2Free.{u} n))
```

`fss2AtFormula` (`44537–44540`) combines the two `lAlephFormula` specifications with `fss2InjectionBody`; the latter says that a displayed set is the current internal power set and receives the injection. This is not the old collapse-button syntax.

#### Proposed Theorem 8.3 (realization, persistence, initial falsity)

The exact interfaces are:

```lean
theorem ctmRealize_fss2Sentence (M : CTM.{u}) (n : ℕ) :
    CTMRealizeIn M (fss2Sentence.{u} n) ↔ FSS2Button M n

theorem ctmRealize_fss2Sentence_persistent {M N : CTM.{u}}
    (h : CTMForcingExtends M N) (n : ℕ)
    (hM : CTMRealizeIn M (fss2Sentence.{u} n)) :
    CTMRealizeIn N (fss2Sentence.{u} n)

theorem not_ctmRealize_fss2Sentence_of_VEqualsL {M : CTM.{u}}
    (hM : VEqualsL M.1) (n : ℕ) : ¬ CTMRealizeIn M (fss2Sentence.{u} n)
```

All three are in namespace `SwarmM3.Phase16FSS2`; source anchors: `44612–44653`. Semantic button persistence and initial falsity are at `44381–44425`.

**Proof mechanism.**

1. Realization translates the old-language sentence back to the new-language core, closes the two existential witnesses, and uses `lAlephSpec_unique` to identify them with `canonicalLAleph` (`44614–44632`).
2. Persistence lifts the old internal injection by `internalInj_mono`, includes the old internal power set in the new one via `internalPowerset_subset`, composes the two internal injections, and rewrites canonical `L`-alephs with `canonicalLAleph_val_eq_of_forcingExtends` (`44384–44401`).
3. At a genuine `V=L` model, `finiteCanonicalGCH_of_VEqualsL` supplies the relevant GCH bijections and successor structure. An FSS2 injection composed with GCH would inject the second successor into the first, contradicting successor minimality (`44405–44417`).
4. The sentence premise in the final theorem is converted to `VEqualsL` by `SatisfactionExtraction.ctmRealize_V_eq_L_sentence`.

**Pitfall.** Initial falsity is at a genuine `V=L` node, not at every node of the cone. Arbitrary-node inactivity is handled later without assuming `V=L` again.

#### Proposed Definition 8.4 (current representative and normalized factor)

`SwarmM3.Phase16FSS2Product.currentLAlephCardinal`, lines `44800–44810`, chooses the least internal initial ordinal bijective with the displayed canonical `L`-aleph:

```lean
noncomputable def currentLAlephCardinal
    (M : ZFCTransModel.{u}) (n : ℕ) : M.carrier :=
  currentCardinalRep M (canonicalLAleph M n)
    (isInternalOrdinal_canonicalLAleph M n)
```

The factor is `fss2AddPoset` (`44834–44840`):

```lean
noncomputable def fss2AddPoset
    (M : ZFCTransModel.{u}) (n : ℕ) : ForcingPoset M :=
  HamkinsLoweFinal.BoundedAdd.forcingPoset M
    (currentLAlephCardinal M n).2
    (omega_subset_currentLAlephCardinal M n ZFSet.omega_zero)
    (CohenAdd.prod_mem M (currentLAlephCardinal M n).2
      (currentLAlephCardinal M (n + 2)).2)
```

Write $\kappa_n(w)$ for the underlying set of `currentLAlephCardinal w.1 n`, always with the node $w$ visible. The factor is the normalized $\operatorname{Fn}(\kappa_{n+2},2,\kappa_n)$, whose conditions are partial Boolean graphs on $(\kappa_n\times\kappa_{n+2})\times2$, with strict support witness $d\in\kappa_n$.

`currentCardinalRep` is obtained by leastness in the internal bijection class (`44760–44798`), not by an external cardinality calculation. Its bijection and initiality are `currentLAlephCardinal_bij` and `currentLAlephCardinal_initial` (`44804–44810`).

#### Proposed Theorem 8.5 (an active factor presses its coordinate)

`fss2Button_of_fss2AddPoset_generic` (`44862–44899`) has the exact interface:

```lean
theorem fss2Button_of_fss2AddPoset_generic
    (M : CTM.{u}) (n : ℕ) {G : Set ZFSet.{u}}
    (E : PNameGenericExtension (fss2AddPoset M.1 n) G) :
    FSS2Button ⟨E.toZFCTransModel,
      CHSwitchAudit.mgCarrier_countable M.2 (fss2AddPoset M.1 n) G⟩ n
```

The generic bounded-Add injection is composed with the bijection from the canonical second `L`-successor to its current representative. A reverse representative bijection transports the power set back to the canonical base. Generic existence is separately given by `exists_fss2AddPoset_genericExtension` (`45085–45093`) using countability of the CTM.

**Pitfall.** The finite full-support product theorem `exists_finiteFSS2Product_with_buttons` (`45066–45072`) concludes buttons only at active coordinates. Its own comment at `45062–45065` says it is not yet an independence theorem. It must not be cited for preservation of inactive coordinates.

### 8.2 Internal maximal antichains and normalized evaluation

#### Proposed Definition 8.6 (normalized nice name)

`SwarmM1.Phase18NormalizedNames.normalizedNiceName`, lines `49559–49565`:

```lean
noncomputable def normalizedNiceName {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) {k : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) 1)
    (π : Fin k → ZFSet.{u}) (S D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun σ p => ∃ A : ZFSet.{u}, ZFSet.pair σ A ∈ S ∧
    p ∈ A ∧ ZFSet.pair σ p ∈ forcingPairs ℙ φ π D) D ℙ.P
```

Here $S$ is a ground internal function assigning a maximal antichain of deciding conditions to every first-coordinate name in $D$. Only positive conditions in the selected antichain are retained.

#### Proposed Theorem 8.7 (internal uniform antichain selection)

The size premise and conclusion of `exists_maximal_antichain_of_ordinal_injection` (`48944–48949`) are:

```lean
theorem exists_maximal_antichain_of_ordinal_injection
    {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) {K δ e : ZFSet.{u}}
    (hKM : K ∈ M.carrier) (hKsub : K ⊆ ℙ.P) (hKdense : IsDenseIn ℙ K)
    (hδord : IsInternalOrdinal M δ) (he : IsInternalInj M e ℙ.P δ) :
    ∃ A : ZFSet.{u}, A ∈ M.carrier ∧ A ⊆ K ∧ IsSetAntichain ℙ A ∧
      ∀ p ∈ ℙ.P, ∃ a ∈ A, ∃ s : ZFSet.{u},
        s ∈ ℙ.P ∧ ℙ.le s p ∧ ℙ.le s a
```

The proof pulls the ordinal order back along `e`, runs `InternalRecursion.internal_recursion_exists` on the strict relation, and takes the union of singleton/empty greedy stages (`48950–49030`). It is **not external Zorn**.

`exists_uniform_decisionAntichainGraph` (`49425–49540`) applies this to the dense decision set for `SetFormula.memBoundParam 0`, then uses an internal well-order and a least-preimage graph to choose antichains uniformly. Its output $S$ satisfies:

```lean
ZFSet.IsFunc D (internalPowerset M ℙ.P ℙ.P_mem) S
```

and every pair in $S$ is a `MaximalAntichainOnSection` of the corresponding `decisionForcingGraph`.

#### Proposed Theorem 8.8 (antichain fibres and exact generic value)

`antichainFibres_normalizedNiceName` (`49676–49696`) proves `AntichainFibres ℙ (normalizedNiceName ...)`: functionality of $S$ makes the two selected antichains equal, and incompatibility is inherited from that antichain.

The evaluation theorem `valG_normalizedNiceName` (`49698–49776`) is deliberately hypothesis-rich. Its conclusion is:

```lean
valG G (normalizedNiceName ℙ
  (SetFormula.memBoundParam (0 : Fin 1)) ![η] S D) = valG G η
```

under `ForcingTheoremHolds ℙ`, genericity of $G$, the two name hypotheses for $\tau$ and $\eta$, $D=\mathrm{pNameDomain}(\tau)$, the uniform antichain properties of $S$, and:

```lean
(hsub : valG G η ⊆ valG G τ)
(hcover : ∀ z ∈ valG G τ, ∃ σ ∈ D, z = valG G σ)
```

Forward inclusion uses the truth lemma. For the reverse direction, a positive deciding condition is found in $G$ using density below the selected maximal antichain. A negative decision is ruled out by compatibility with a condition forcing the positive membership statement (`49733–49776`).

**Pitfalls.**

- The equality is with `valG G η`, the subset name being normalized; it is not an unconditional equality with an arbitrary ambient $\tau$.
- Every normalization uses its own parameter vector `![η]`. Reusing a graph made for another $\eta$ would invalidate both the decision graph and the evaluation theorem.
- The uniform antichain construction requires an **internal injection of the poset into an internal ordinal**. External well-ordering alone is not the stated interface.

### 8.3 Small-section names, flattened codes, and the current bound

#### Proposed Definition 8.9 (small-section universe and code)

`SwarmM1.Phase19NameCount.smallSectionNames`, lines `50308–50314`:

```lean
noncomputable def smallSectionNames {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) {τ S : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) : ZFSet.{u} :=
  ZFSet.sep (fun N => ∀ σ ∈ pNameDomain τ hτ hτN,
    countableSection N ℙ.P σ ∈ S) (candidateSubsets hτ hτN)
```

`smallNameCode`, lines `50460–50472`:

```lean
def CodedSection (P Q S e N σ α : ZFSet.{u}) : Prop :=
  ∃ A B : ZFSet.{u}, A ∈ S ∧ B ∈ Q ∧ ZFSet.pair A B ∈ e ∧
    (∀ p, p ∈ A ↔ p ∈ P ∧ ZFSet.pair σ p ∈ N) ∧ α ∈ B

noncomputable def smallNameCode
    (D P κ Q S e N : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (CodedSection P Q S e N) D κ
```

The formula-level predicates (`sectionMemAt`, `smallSectionNameAt`, `codedValueAt`, `nameCodeAt`) and their realization theorems make these definitions internal separation/graph constructions, not external collections.

#### Proposed Theorem 8.10 (antichain-fibre names have small sections)

`mem_smallSectionNames_of_antichainFibres` (`50363–50389`) assumes

```lean
(hN : N ∈ candidateSubsets hτ hτN)
(hAnti : AntichainFibres ℙ N)
(hcc : HamkinsLoweFinal.BoundedAdd.ChainCondition.SetAt ℙ κ)
```

and concludes membership in `smallSectionNames` with $S=\mathrm{smallSubsetUniverse}(M,\kappa,\mathbb P.P)$. Each `countableSection` is an internal set antichain, so `SetAt` places it in the small-subset universe.

For reference, `SetAt` is exactly (`9040–9042`):

```lean
def SetAt {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (θ : ZFSet.{u}) : Prop :=
  ∀ A : ZFSet.{u}, A ∈ M.carrier →
    IsSetAntichain ℙ A → InternalInj M A θ
```

#### Proposed Theorem 8.11 (flattened-code injection)

`internalInj_smallSectionNames_powerset_prod` (`50653–50790`) states:

```lean
theorem internalInj_smallSectionNames_powerset_prod
    {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {τ S κ e : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hτN : IsPName ℙ τ) (hκ : κ ∈ M.carrier) (hS : S ∈ M.carrier)
    (he : IsInternalInj M e S (internalPowerset M κ hκ)) :
    InternalInj M (smallSectionNames ℙ hτ hτN (S := S))
      (internalPowerset M
        (ZFSet.prod (pNameDomain τ hτ hτN) κ)
        (CohenAdd.prod_mem M (pNameDomain_mem hτ hτN) hκ))
```

**Proof mechanism.** A binary internal graph sends $N$ to its `smallNameCode`. Totality follows by separation into $\mathcal P(D\times\kappa)$. If two names receive the same code, then for every $\sigma$ their coded values agree. Functionality of `e` identifies the coded subsets, and injectivity of `e` then identifies the original condition fibres (`50731–50773`). Extensionality over $\mathrm{pNameDomain}(\tau)\times\mathbb P.P$ identifies the names (`50774–50790`). The final extensionality argument also covers empty fibres; no claim that every coded fibre is inhabited is needed.

`internalInj_smallSectionNames_of_gch` (`50793–50842`) composes

$$\mathrm{Names}\hookrightarrow\mathcal P(D\times\kappa)
 \hookrightarrow\mathcal P(\kappa\times\kappa)
 \hookrightarrow\mathcal P(\kappa)\simeq\theta.$$

Its exact data include $D\hookrightarrow\kappa$, $\omega\subseteq\kappa$, a square code $\kappa\times\kappa\hookrightarrow\kappa$, a condition-set code $\mathbb P.P\hookrightarrow\mathcal P(\kappa)$, and an **internal bijection** $\mathcal P(\kappa)\simeq\theta$. The last premise is not merely an external GCH inequality.

#### Proposed Definition 8.12 (`PowerSetNameBound`)

`SwarmM2.Phase16FSS2Preservation.PowerSetNameBound`, lines `46430–46439`:

```lean
structure PowerSetNameBound (M N : ZFCTransModel.{u})
    (κ θ : ZFSet.{u}) (hκ : κ ∈ N.carrier) : Type (u + 1) where
  names : ZFSet.{u}
  names_mem : names ∈ M.carrier
  eval : InternalInj N (internalPowerset N κ hκ) names
  bound : InternalInj M names θ
```

The direction matters: `eval` goes from the extension power set to the ground name set, and `bound` goes from that ground name set to $\theta$.

`normalizedPowerSetNameBound_of_mem_bound` (`49932–49977`) constructs `eval` by normalizing every subset name $\eta$, covering the extension power set, forming an extension-internal local-evaluation graph, and selecting least fibres (`exists_powerSetNameEval_of_nameCover`, `49895–49926`). The ground `bound` remains a separate explicit input.

#### Proposed Theorem 8.13 (current small-section bound)

`currentSmallSectionPowerSetNameBound` is a **noncomputable definition**, not a theorem with an unspoken existence assumption (`50912–50932`):

```lean
noncomputable def currentSmallSectionPowerSetNameBound
    {w : HamkinsLoweComplete.CTM.{u}}
    {ℙ : ForcingPoset w.1} {G : Set ZFSet.{u}}
    (E : PNameGenericExtension ℙ G) (n : ℕ)
    (D : FSS2InactiveData w n)
    (hPcode : InternalInj w.1 ℙ.P
      (internalPowerset w.1 (currentLAlephCardinal w.1 n).1
        (currentLAlephCardinal w.1 n).2))
    (hcc : HamkinsLoweFinal.BoundedAdd.ChainCondition.SetAt ℙ
      (currentLAlephCardinal w.1 n).1) :
    PowerSetNameBound w.1 E.toZFCTransModel
      (currentLAlephCardinal w.1 n).1
      (currentLAlephCardinal w.1 (n + 1)).1
      (E.ext_toModel (currentLAlephCardinal w.1 n).2)
```

The proof specializes `normalizedSmallSectionPowerSetNameBound` (`50852–50909`) using:

- the explicit internal bijection between the domain of `checkName ℙ κ` and $\kappa$ (`49824–49859`);
- infinitude and the square code of the current representative;
- `internalBij_currentPowerSet_succ_of_inactive D` (`47918–47944`) for current GCH;
- the supplied `hPcode` and `hcc`.

`not_fss2Button_of_currentSmallSectionPowerSetNameBound` (`50936–50950`) then uses the two successor structures derived from inactivity and the current name bound to rule out a new FSS2 injection.

**Pitfall.** Raw `candidateSubsets` is only the ambient candidate universe. `SetAt` alone does not give the claimed sharp bound for it; antichain normalization and the small-section code are essential.

### 8.4 Compatibility reflection, `levyPadGraph`, and the two certificates

#### Proposed Definition 8.14 (compatibility-reflecting map)

`Phase19.SharedLowPrefix.CompatibilityReflectingMap`, lines `50983–50994`:

```lean
structure CompatibilityReflectingMap {M : ZFCTransModel.{u}}
    (P Q : ForcingPoset M) where
  graph : ZFSet.{u}
  isMap : IsInternalMap M graph P.P Q.P
  injective : CHGraphs.GraphInjective graph P.P
  reflect : ∀ {p q fp fq t : ZFSet.{u}}, p ∈ P.P → q ∈ P.P →
    ZFSet.pair p fp ∈ graph → ZFSet.pair q fq ∈ graph →
    t ∈ Q.P → Q.le t fp → Q.le t fq →
    ∃ r : ZFSet.{u}, r ∈ P.P ∧ P.le r p ∧ P.le r q
```

Order preservation is not required. `isSetAntichain_conditionRange` (`50998–51043`) maps a set antichain to an internal set antichain with $A\hookrightarrow B$, and `setAt_of_compatibilityReflectingMap` (`51048–51053`) pulls `SetAt` backwards.

#### Proposed Theorem 8.15 (literal factor inclusion)

`fss2FactorInclusionMap`, lines `51345–51415`:

```lean
noncomputable def fss2FactorInclusionMap
    (M : ZFCTransModel.{u}) (k : ℕ) :
    CompatibilityReflectingMap
      (SwarmM3.Phase16FSS2Product.fss2AddPoset M k)
      (SwarmM3.Phase16FSS2Product.fss2AddPoset M (k + 1))
```

The graph is literally `Hartogs.inclusionGraph P.P Q.P`, not an artificially re-coded embedding.

**Forward inclusion.** Use $\kappa_k\subseteq\kappa_{k+1}$ and $\kappa_{k+2}\subseteq\kappa_{k+3}$. Functionality is unchanged, and the same strict support witness $d\in\kappa_k$ works because $d\in\kappa_{k+1}$ (`51354–51377`).

**Reflection.** A common extension $t$ in the larger poset contains the original $p,q$; functionality of $t$ yields `GraphAgree p q` (`51382–51393`). There are two cases:

1. **Finite support $\kappa_k=\omega$.** Convert internal finiteness to external finiteness, take $p\cup q$, and apply `union_common_extension` (`51165–51197`).
2. **Successor support $\kappa_k=\delta^+$.** Start with $U=p\cup q$. Each condition injects into $\delta$, and the square code gives $U\hookrightarrow\delta$. Let $D=\operatorname{dom}(U)$, $C=\delta\times\{\emptyset\}$, and $E=D\cup C$. Pad with
   ```lean
   noncomputable def ZFCCohenLevy.levyPadGraph
       (p δ ε : ZFSet.{u}) : ZFSet.{u} :=
     p ∪ ZFSet.prod (ε \ δ) ({∅} : ZFSet.{u})
   ```
   (`ZFCCohenLevy.lean:5179–5181`). Set $V=\mathrm{levyPadGraph}(U,D,E)$. Totality gives $V\simeq E$, while $E\hookrightarrow\delta$ and $\delta\hookrightarrow C\subseteq E\hookrightarrow V$. Internal Cantor–Bernstein yields $V\simeq\delta$, exactly the strict support bound needed for $V$ to be a condition. Finally $p,q\subseteq V$ (`51220–51343`).

No compatibility with the original larger condition $t$ is claimed or needed.

#### Proposed Theorem 8.16 (chain-condition certificate)

`setAt_fss2AddPoset_of_lt`, lines `51491–51508`:

```lean
theorem setAt_fss2AddPoset_of_lt
    (w : CTM.{u}) {m n : ℕ} (hmn : m < n)
    (D : SwarmM2.Phase17HighFactor.FSS2InactiveData w m) :
    SetAt (SwarmM3.Phase16FSS2Product.fss2AddPoset w.1 m)
      (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).1
```

Inactivity at $m$ gives $\mathrm{SetAt}(P_{m+1},\kappa_{m+1})$ through the internal Delta-system theorem. Since $m<n$, $m+1\le n$, so `SetAt.mono` weakens the bound to $\kappa_n$. Compatibility reflection pulls it back from $P_{m+1}$ to $P_m$.

#### Proposed Theorem 8.17 (condition-set code certificate)

`internalInj_fss2AddPoset_powerset_of_lt`, lines `51510–51599`:

```lean
theorem internalInj_fss2AddPoset_powerset_of_lt
    (w : CTM.{u}) {m n : ℕ} (hmn : m < n)
    (D : SwarmM2.Phase17HighFactor.FSS2InactiveData w n) :
    InternalInj w.1 (SwarmM3.Phase16FSS2Product.fss2AddPoset w.1 m).P
      (internalPowerset w.1
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).1
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).2)
```

Let $a=\kappa_m\times\kappa_{m+2}$ and $A=a\times2$. The proof obtains $a\hookrightarrow\kappa_{m+2}\hookrightarrow\kappa_{n+1}$ and $A\hookrightarrow\kappa_{n+1}$. The required index inequality is $m+2\le n+1$, which follows from $m<n$ and is an equality at $n=m+1$ (`51526–51559`).

For a condition $p$, its support witness gives $p\simeq d$ with $d\in\kappa_m$. The proof correctly derives $d\subseteq\kappa_m\subseteq\kappa_n$ and hence $p\hookrightarrow\kappa_n$; it does **not** assert $d\in\kappa_n$ (`51574–51591`). Thus $p$ belongs to `smallSubsetUniverse` over $A$ at $\kappa_n$. Successor GCH at $n$, supplied by inactivity at $n$, gives $\mathcal P(\kappa_n)\simeq\kappa_{n+1}$. The small-subset-universe bound and inverse GCH map yield $P_m.P\hookrightarrow\mathcal P(\kappa_n)$ (`51560–51599`).

**Certificate discipline.** The `SetAt` certificate uses $D_m$; the poset-code certificate uses $D_n$. They must not be interchanged. `singleFactorLowNameBound_of_smallSection` supplies them in exactly this order (`51743–51751`). Neither certificate assumes GCH at $m+1$.

### 8.5 Inactivity data and high-factor preservation

`SwarmM2.Phase17HighFactor.FSS2InactiveData` (`47773–47780`) packages:

```lean
structure FSS2InactiveData (w : CTM.{u}) (n : ℕ) : Prop where
  not_button : ¬ FSS2Button w n
  enum : ∃ δ : ZFSet.{u}, IsInternalOrdinal w.1 δ ∧
    InternalBij w.1 (internalPowerset w.1 (canonicalLAleph w.1 n).1
      (canonicalLAleph w.1 n).2) δ
```

It yields the two ground successor structures (`FSS2InactiveData.successors`) and two strict current-cardinal steps (`FSS2InactiveData.strict`).

Crucially, the enumeration is not a residual premise in the final proof. `SwarmM3.Phase18ArbitraryNodeEnumeration.fss2InactiveData_of_not_fss2Button` (`48593–48611`) constructs it at any inactive node, and `fss2InactiveData_iff_not_fss2Button` (`48615–48619`) gives the equivalence. The enumeration proof (`48449–48588`) uses least-fresh recursion on the genuinely well-founded membership relation of a Hartogs ordinal, with $\emptyset$ as the default after exhaustion; it does not assume external well-foundedness of an arbitrary internal well-order.

For a factor at index $k$ and an inactive coordinate $n<k$:

- **Boundary $k=n+1$:** `inactiveData_fss2AddPoset_at_succ_of_delta` (`47988–48002`) constructs the required ground cover from `setAt_fss2AddPoset_at_succ` and then applies the closure-plus-cover theorem.
- **Large index $n+2\le k$:** `inactiveData_fss2AddPoset_of_large_index` (`47820–47867`) uses `noNewShortFunctionsToGround_fss2AddPoset` (`47587–47602`) to preserve the base power set and both successor structures.

At $\omega$, finite-domain graphs are automatically ground; at successor support, dense value decisions supply the no-new-short-functions result. These are the “high closure” mechanisms in the iteration figure.

### 8.6 Single-factor preservation and ascending finite patterns

#### Proposed Theorem 8.18 (one recomputed factor)

The exact uniform interface `SingleFactorLowNameBound` (`51438–51452`) is:

```lean
def SingleFactorLowNameBound : Type (u + 1) :=
  ∀ (w : CTM.{u}) (m n : ℕ), m < n →
    ¬ SwarmM2.DirectRawPushAudit.FSS2Button w m →
    ¬ SwarmM2.DirectRawPushAudit.FSS2Button w n →
    ∀ {G : Set ZFSet.{u}}
      (E : PNameGenericExtension
        (SwarmM3.Phase16FSS2Product.fss2AddPoset w.1 m) G),
      SwarmM2.Phase16FSS2Preservation.PowerSetNameBound
        w.1 E.toZFCTransModel
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).1
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 (n + 1)).1
        (E.ext_toModel
          (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).2)
```

It asks for a normalized bound only for one low factor and a later inactive coordinate, not for an uncounted nested product or a raw candidate-name universe.

`fss2AddPoset_step`, lines `51454–51489`, takes `H : SingleFactorLowNameBound` and an actual generic extension $E$ of `fss2AddPoset w m` with `hm : ¬FSS2Button w m`. It concludes, in the packaged extension $v$:

```lean
FSS2Button v m ∧
  ∀ n : ℕ, n ≠ m → ¬ FSS2Button w n → ¬ FSS2Button v n
```

The proof splits into three cases (`51474–51489`):

1. $n<m$ and $m=n+1$: use `inactiveData_fss2AddPoset_at_succ_of_delta`.
2. $n<m$ and $n+2\le m$: use `inactiveData_fss2AddPoset_of_large_index`.
3. $m<n$: construct $D_m,D_n$, apply the two condition certificates, and invoke the normalized current name bound supplied by $H$.

The self-coordinate is pressed by `fss2Button_of_fss2AddPoset_generic`.

#### Proposed Theorem 8.19 (ascending finite pattern sequence)

The exact statement at `51755–51763` is:

```lean
theorem exists_fss2PatternSequence (H : SingleFactorLowNameBound.{u})
    (w : CTM.{u}) (ε : ℕ → Bool)
    (hfalse₀ : ∀ k : ℕ, ε k = false →
      ¬ SwarmM2.DirectRawPushAudit.FSS2Button w k) : ∀ N : ℕ,
      ∃ v : CTM.{u}, CTMForcingExtends w v ∧
        (∀ k : ℕ, k < N → ε k = true →
          SwarmM2.DirectRawPushAudit.FSS2Button v k) ∧
        (∀ k : ℕ, ε k = false →
          ¬ SwarmM2.DirectRawPushAudit.FSS2Button v k)
```

Induction on $N$ (`51764–51816`):

- At $\varepsilon_N=\mathsf{false}$, do nothing.
- At $\varepsilon_N=\mathsf{true}$ but $B_N$ already true, do nothing.
- Otherwise choose a generic for the **current** `fss2AddPoset x N`, press $B_N$, persist all earlier true buttons, and preserve every false coordinate, including indices greater than $N$.
- Compose forcing extension relations with `two_step_iteration_trans`.

`fss2ButtonPatternOfSingleFactorLowNameBound` (`51821–51855`) converts a finite pattern $\varepsilon:\mathrm{Fin}\,N\to\mathsf{Bool}$ into

$$\varepsilon'(k)=\begin{cases}\varepsilon(k),&k<N,\\
 \mathsf{true},&k\ge N.\end{cases}$$

Thus the all-coordinate false invariant is required only for coordinates whose requested value is false within the finite pattern. The resulting sentence realization is exactly $\mathsf{CTMRealizeIn}\,v\,(\mathsf{fss2Sentence}\,i)\leftrightarrow\varepsilon_i=\mathsf{true}$.

The enclosing `RootedFiniteLocalSentenceButtonPattern.realize` interface (`45155–45161`) explicitly assumes $\forall i,\ \mathsf{CTMRealizeIn}\,w\,(\mathrm{button}\,i)\to\varepsilon_i=\mathsf{true}$. Accordingly, the concise mathematical claim is “every finite pattern **extending the currently pressed buttons**,” not every pattern contradicting an already persistent truth.

This is a finite sequence of forcing extensions, not an infinite simultaneous product and not a selected generic of the displayed source-style full product.

### 8.7 Concrete constructor and final control assembly

The last definitions are (`51727–51751`, `51911–51934` in substance):

```lean
def SmallSectionNameBoundConstructor : Type (u + 1) :=
  ∀ {w : CTM.{u}} {ℙ : ForcingPoset w.1} {G : Set ZFSet.{u}}
    (E : PNameGenericExtension ℙ G) (n : ℕ)
    (_D : FSS2InactiveData w n)
    (_hPcode : InternalInj w.1 ℙ.P
      (internalPowerset w.1 (currentLAlephCardinal w.1 n).1
        (currentLAlephCardinal w.1 n).2))
    (_hcc : SetAt ℙ (currentLAlephCardinal w.1 n).1),
    PowerSetNameBound w.1 E.toZFCTransModel
      (currentLAlephCardinal w.1 n).1
      (currentLAlephCardinal w.1 (n + 1)).1
      (E.ext_toModel (currentLAlephCardinal w.1 n).2)

noncomputable def concreteSmallSectionNameBoundConstructor :
    SmallSectionNameBoundConstructor.{u} := by
  intro w ℙ G E n D hPcode hcc
  exact SwarmM1.Phase19NameCount.currentSmallSectionPowerSetNameBound
    E n D hPcode hcc
```

The first definition is in `Phase19.SharedLowPrefix`; the second is in `Phase19.RootedAssembly`.

`rootedFSS2ControlSequenceOfRawPush` (`46092–46106`) combines the constructed buttons with `shiftedSwitch`; persistence and initial falsity use the exact FSS2 sentence theorems, and switch flips use `rootedFSS2Flips` (`46064–46088`). The false-switch route instantiates the local chain condition from `canonicalInternalDeltaSystems_of_pivotalRecursion`.

For the monograph’s final proof environment, a faithful sequence is:

1. Instantiate the concrete small-section constructor.
2. Obtain `SingleFactorLowNameBound` from the two condition certificates.
3. Obtain every finite FSS2 sentence pattern extending the currently pressed buttons by ascending iteration; specialize it to a raw independent push via `RootedFiniteLocalSentenceButtonPattern.toRawPush` (`45175–45196`).
4. Combine this push with FSS2-reflecting shifted-switch flips to obtain rooted finite-local controls (`RootedFiniteLocalSentenceControlSequence.ofRawAndFlips`, `45326` onward).
5. Convert controls to arbitrarily large independent controls on the generated frame and invoke rooted sentence falsifiability for completeness.
6. Use the concrete first-order `.2` law for soundness.

---

## C. TikZ schema for the ascending iteration

The figure should not depict a single full-support product. It should depict a finite path of CTMs, with the $i$-th nontrivial step using a factor recomputed at $w_i$. Put $\kappa_n^{(i)}=\kappa_n(w_i)$ and $P_i=P_i(w_i)$ in the caption.

```latex
% Requires \usepackage{tikz} and \usetikzlibrary{arrows.meta,positioning,fit,backgrounds}.
\begin{tikzpicture}[
  font=\small,
  world/.style={circle,draw,minimum size=9mm,inner sep=1pt},
  force/.style={-{Latex[length=2.2mm]},thick},
  mech/.style={draw,rounded corners,align=left,inner sep=5pt},
  high/.style={mech,fill=blue!5},
  press/.style={mech,fill=green!7},
  low/.style={mech,fill=orange!8}
]
  \node[world] (w0) {$w_0$};
  \node[world,right=18mm of w0] (w1) {$w_1$};
  \node[right=15mm of w1] (dots) {$\cdots$};
  \node[world,right=15mm of dots] (wi) {$w_i$};
  \node[world,right=25mm of wi] (wj) {$w_{i+1}$};
  \node[right=15mm of wj] (dots2) {$\cdots$};
  \node[world,right=15mm of dots2] (wN) {$w_N$};
  \draw[force] (w0) -- (w1);
  \draw[force] (w1) -- (dots);
  \draw[force] (dots) -- (wi);
  \draw[force] (wi) -- node[above]{$P_i(w_i)$} (wj);
  \draw[force] (wj) -- (dots2);
  \draw[force] (dots2) -- (wN);
  \node[below=4mm of wi,align=center] (skip)
    {skip if $\varepsilon_i=\mathsf{false}$ or $B_i(w_i)$ already holds};
  \node[below=11mm of wj,align=center] (persist)
    {old true buttons persist; all requested false coordinates remain false};

  \node[high,below right=20mm and -12mm of w0,text width=56mm] (high)
    {$j<i$ (higher forcing factor)\\
     $i=j+1$: boundary $\Delta$-system $\Rightarrow\mathrm{SetAt}$ and cover\\
     $i\ge j+2$: no new short functions/high closure\\
     $\Rightarrow\ \neg B_j(w_{i+1})$};
  \node[press,below=20mm of wi,text width=42mm] (press)
    {$j=i$ and $\varepsilon_i=\mathsf{true}$\\
     generic bounded-Add injection\\
     $\Rightarrow\ B_i(w_{i+1})$};
  \node[low,below right=20mm and -12mm of wj,text width=70mm] (low)
    {$i<j$ (lower forcing factor)\\
     $D_i,D_j$; literal $P_i\hookrightarrow P_{i+1}$\\
     $\mathrm{SetAt}(P_i,\kappa_j^{(i)})$ from $D_i$\\
     $P_i.P\hookrightarrow\mathcal P(\kappa_j^{(i)})$ from $D_j$ and GCH at $j$\\
     normalized small-section names $\Rightarrow\neg B_j(w_{i+1})$};
  \draw[force,dashed] (wi.south) to[out=-105,in=95] (high.north);
  \draw[force,dashed] (wi.south) -- (press.north);
  \draw[force,dashed] (wi.south) to[out=-75,in=95] (low.north);
\end{tikzpicture}
```

**Caption wording.** “At step $i$, only a requested and currently unpressed coordinate is forced. For $j<i$, the cases $i=j+1$ and $i\ge j+2$ exhaust the high-factor argument. For $i<j$, inactivity at $i$ supplies the chain-condition certificate while inactivity and GCH at $j$ supply the condition-set code; normalized names then prevent a new $B_j$. The case $j=i+1$ is included, since the condition-code proof uses $i+2\le j+1$ with equality. True buttons from earlier steps persist.”

Avoid labelling $i<j$ “high closure”: that is the normalized-name/low-factor branch. Also avoid drawing $\kappa_n$ as a constant across all $w_i$; current representatives are recomputed.

---

## D. Section 9 verification matrix

### D.1 Status conventions

Use the following non-overlapping conventions explicitly in the monograph:

- **[P] Proved:** a kernel-checked declaration establishes the claim **at exactly the displayed hypotheses and semantics**. Hypotheses such as `hPcode`, `hcc`, or `D` must remain visible when the claim is stated in isolation.
- **[C] Conditional reduction:** a compiled top-level wrapper reduces a desired conclusion to an additional semantic construction/interface. It is not by itself evidence for the unconditional conclusion. A [C] wrapper may later be instantiated by a [P] constructor; say whether that happens in the final dependency chain.
- **Not claimed:** a stronger assertion that the artifact deliberately does not make. This includes false universal readings of a proved finite/local result.
- **Out of scope:** a bibliographic, metatheoretic, or mathematical extension not addressed by this release.

### D.2 Claims matrix for Sections 8–9

| Claim | Status | Exact evidence and required scope | In bare final chain? |
|---|---|---|---|
| Rooted S4.2 equivalence at a CTM realizing `V_eq_L_sentence` | **[P]** | `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`, lines 51928–51934; first-order sentence valuations on the root cone | Yes |
| Genuine FSS2 sentence realizes the internal injection button | **[P]** | `ctmRealize_fss2Sentence`, 44612–44632; canonical `L`-aleph uniqueness | Yes |
| FSS2 persistence and initial falsity | **[P]** | `fss2Button_persistent`, 44381–44401; initial falsity only under genuine `V=L`, 44405–44425 and 44650–44653 | Yes |
| An active normalized factor presses its coordinate | **[P]** | `fss2Button_of_fss2AddPoset_generic`, 44862–44899; actual generic extension required | Yes |
| Finite full-support product realizes active buttons | **[P], scoped** | `exists_finiteFSS2Product_with_buttons`, 45066–45072; no inactive-coordinate conclusion | Not the final preservation argument |
| Internal maximal antichain in a dense decision set | **[P]** | `exists_maximal_antichain_of_ordinal_injection`, 48944–49030; needs internal ordinal injection of the poset | Indirectly |
| Normalized name has antichain fibres and original $\eta$-value | **[P]** | 49676–49776; all forcing, cover, subset, and uniform-antichain hypotheses retained | Yes |
| Small-section flattened code is injective | **[P]** | 50653–50790; uses an internal injection `e : S ↪ P(κ)` | Yes |
| Current small-section `PowerSetNameBound` | **[P]** | `currentSmallSectionPowerSetNameBound`, 50912–50932; requires `D`, `hPcode`, and `hcc` | Yes |
| Literal $P_k\to P_{k+1}$ reflects compatibility | **[P]** | 51348–51415; omega union and successor `levyPadGraph`/Cantor–Bernstein cases | Yes |
| Two condition certificates for $m<n$ | **[P]** | 51493–51599; `SetAt` uses $D_m$, poset code uses $D_n$; includes $n=m+1$ | Yes |
| One factor preserves every other initially false coordinate | **[P] at its interface** | `fss2AddPoset_step`, 51457–51489; takes `H : SingleFactorLowNameBound`, later constructed concretely | Yes |
| Every finite FSS2 pattern extending the currently pressed buttons on every current node | **[P]** | `exists_fss2PatternSequence`, 51755–51816, plus `fss2ButtonPatternOfSingleFactorLowNameBound`, 51821–51855; takes `H : SingleFactorLowNameBound` and the old-true subset/false-premises, with concrete `H` supplied by the normalized constructor; finite ascending sequence, true values outside the finite support | Yes |
| Rooted theorem from raw FSS2 push | **[C]** | `hamkins_lowe_unconditional_of_fss2RawPush`, 46112–46120; raw push is an input | Not directly; pattern is used instead |
| Rooted theorem from finite FSS2 pattern | **[C]** | `hamkins_lowe_unconditional_of_fss2ButtonPattern`, 46124–46131; pattern is an input | Yes, after the pattern is constructed |
| Rooted theorem from `SmallSectionNameBoundConstructor` | **[C]** | 51870–51877; constructor is an input | Yes, after `concreteSmallSectionNameBoundConstructor` discharges it |
| Product-complement preservation wrapper | **[C]** | 46732–46803; `RootedFSS2ProductComplementPreservation` remains explicit | No |
| Selected-product pattern wrapper | **[C]** | 48309–48372; one selected source-product generic remains explicit | No |
| Shared-low-prefix wrapper | **[C]** | 50088–50211; shared-prefix semantic premise remains explicit | No |
| Independence of original “$\omega_n^L$ is not a cardinal” buttons | **Not claimed** | arXiv:1207.5841 §4 aside says their independence over arbitrary extensions of $L$ is not known; Lean also separates FSS2 zero from all original buttons at 44430–44457 | No |
| Universal complement preservation for the complete FSS2 full-support product | **Not claimed** | Active-product theorem has no inactive-coordinate conclusion; final proof uses ascending factors | No |
| Arbitrary $B\subseteq\omega$ pattern in one full-support generic | **Out of scope** | This is the generality of arXiv:1607.01625 Prop. 5.1; the artifact proves the finite-local patterns required for controls | No |
| Sharp bound for raw `candidateSubsets` from `SetAt` alone | **Not claimed** | Normalized small-section names are used instead; see 46430–46439 and 50308–50389 | No |
| Independent controls on all CTMs outside the root cone | **Not claimed** | Controls are on `generatedFrame r`; final validity is `CTMForcingValidAt r` | No |
| S4.2 completeness for arbitrary external predicate valuations | **Not claimed** | Final quantification is over `α → SetSentence`; Woodin/external-valuation separation belongs to Section 5 | No |
| Existence of a CTM satisfying $V=L$, or a consistency proof for ZFC | **Out of scope** | The theorem takes `r` and `hr` as inputs | No |
| Literal reproduction of the source’s full-support Prop. 5.1 proof | **Out of scope** | Source uses $\mathbb P(>n)$ closure and $\mathbb P(<n)$ chain condition; Lean uses finite ascending recomputed factors | No |
| Markov-chain or general Birkhoff extensions of the ergodic layer | **Out of scope** | Unrelated to the final FSS2/control dependency chain | No |

The matrix should retain the core [P] rows for finite S4.2 completeness, unraveling, concrete `.2`, non-amalgamation, pointwise condensation, and internal Delta systems from the other section audits. Do not drop their semantic qualifications when merging matrices.

---

## E. Release and audit matrix

| Evidence item | Recorded result and source anchor | Qualification for an honest release |
|---|---|---|
| Final source identity | `HamkinsLoweFinal.lean` SHA `9bcb…7ee`; `results/HL_Integration/SHA256SUMS:17`; final declaration 51928–51934 | Recomputed in this audit and matched. Hash identity is not a claim about Git trackedness or a clean worktree. |
| Source checksums | 17 HL modules plus `lakefile.toml`, all OK | `sha256sum -c results/HL_Integration/SHA256SUMS` was rerun read-only here and passed 18/18. |
| Documentation checksums | Paper source/PDF, roadmap, release docs and scripts | `sha256sum -c results/HL_Integration/DOCUMENTATION_SHA256SUMS` was rerun read-only here and passed every entry. No PDF rebuild was done. |
| Target build | Recorded `lake --wfail build Standalone.HL.HamkinsLoweFinal`: 3,090 jobs, success; `build.log` tail and `phase19-final-verification.log:7` | Historical release log; not rerun in this read-only audit. |
| Full Standalone build | Recorded `lake --wfail build Standalone`: 8,730 jobs, success; `build-standalone.log` tail and verification log line 9 | Historical release log; not rerun here. |
| Final theorem axioms | `[propext, Classical.choice, Quot.sound]`; `axioms.log:94–97`, verification log line 27 | Standard logical axioms are used. Do not write “axiom-free.” |
| Representative axiom audit | 108 commands in `axiom-commands.txt`; `audit-summary.log:1` reports 108/108 standard or subset | Representative documentary set, not a claim that only 108 declarations exist. |
| Build-wide axiom reports | Verification log lines 8–11: 2,176 target reports and 2,238 full-build reports standard after resolving seven scoped `choice` renderings | Counts are axiom reports, not counts of independent mathematical theorems. The seven renderings were separately reprinted as `Classical.choice`. |
| Forbidden-construct scan | `forbidden-constructs.log:1–5`: 17 files, zero raw/code hits; 11 informational words in comments | A lexical/source audit complements, but does not replace, kernel checking. Do not describe comment occurrences as forbidden declarations. |
| Ledger gate | `phase19-final-ledger-gate.log:1–3`: `PROVED #272`, Lean and model checks | This is a release ledger result, not an additional Lean theorem or independent consistency proof. |
| Independent semantic audits | `phase19-final-independent-audits.md:12–41`: normalized-name, factor-certificate, and final-assembly reports accepted; no concrete gap found | These reports concern a **pre-integration candidate**. The manifest names candidate SHA `ff50…6231` at lines 3–4; the factor audit names a different imported final-module SHA at lines 9–10. Do not imply that all three reports were run on the current `9bcb…7ee` file. Current-hash integration/build evidence is supplied separately by `phase19-final-verification.log`. |
| Factor certificate audit | `phase19-final-factor-audit.md:53–84` checks the two certificates and boundary $n=m+1$ | Useful semantic corroboration, but not a substitute for the current-source declaration audit above. |
| Release reproducibility script | `results/HL_Integration/verify.sh` | Not run here. It overwrites logs (`6–19`, `40–61`), invokes LaTeX (`21–27`), and deletes generated auxiliaries (`29–35`), so it is unsuitable for a read-only source audit. |

**Recommended release sentence.** “At source SHA `9bcb…7ee`, the recorded warning-as-error target and full Standalone builds succeeded, the final theorem reports only the three standard logical axioms, and both checksum manifests pass. The independent semantic audits reviewed pre-integration candidates; the final verification log separately records integration and compilation of the released source.” This is more precise than attributing every check directly to the current hash.

---

## F. Bibliographic role audit

### F.1 arXiv:1207.5841 §4

The §4 aside (HTML paragraph family `S4.p19`) says that the proposed buttons “$\omega_n^L$ is not a cardinal” can be pushed in finite patterns over $L$, but genuine independence requires control in **all** forcing extensions of $L$. It gives a collapse obstruction and concludes that independence of the original family is not known. Subsequent paragraphs in §4 present alternative families, including the simpler FSS2 injection statements.

Therefore its role in the monograph is:

- historical correction and warning against claiming the original family;
- motivation for alternative independent button families;
- **not** the location of Proposition 5.1.

Citation: [Hamkins–Leibman–Löwe, §4](https://arxiv.org/html/1207.5841#S4).

### F.2 arXiv:1607.01625v1 Proposition 5.1

Section 5 introduces

$$\varphi_n\;:=\;\text{“there is an injection from $\aleph_{n+2}^L$ to $\mathcal P(\aleph_n^L)$”}$$

(HTML items `S5.I3.ix1`). The surrounding text states the ground-model setting: ZFC + GCH below $\aleph_\omega$ + $\aleph_n=\aleph_n^L$ for finite $n$, with $V=L$ as the principal example. It also notes that $\varphi_n$ is pushed exactly when it holds, and is a button when initially false.

Proposition 5.1 concerns an arbitrary $B\subseteq\omega$ extending the set $A$ of already pushed buttons. Its proof sets $\kappa_n=|\aleph_n^L|$, uses $\mathbb P_n=\operatorname{Fn}(\kappa_{n+2},2,\kappa_n)$ on newly requested coordinates and the trivial poset otherwise, and takes a **full-support product**. It separates $\mathbb P(>n)$, using closure and the possible $\mathbb P_{n+1}$ boundary, from $\mathbb P(<n)$, using chain-condition and name-count arguments.

Therefore its role is:

- provenance of the FSS2 injection family and the above/below proof strategy;
- a mathematical analogue for the finite pattern theorem;
- **not** evidence that the Lean artifact proves arbitrary-subset patterns or universal preservation for the full product.

Citation: [Friedman–Fuchino–Sakai, Proposition 5.1](https://arxiv.org/html/1607.01625v1#S5.ThmThm1).

---

## G. Final pitfalls checklist for the writer/reviewer

1. **Original buttons:** never infer their independence from the FSS2 formalization. `exists_fss2_zero_with_all_original_buttons_unpressed` (`44430–44457`) explicitly separates the families at a concrete extension.
2. **Source proposition scope:** do not promote finite Lean patterns to the arbitrary $B\subseteq\omega$ statement of Proposition 5.1.
3. **Product scope:** do not cite `exists_finiteFSS2Product_with_buttons` as an independence theorem; it says nothing about inactive coordinates.
4. **Final route:** the final proof uses ascending recomputed single factors, not a selected full-product generic or universal complement preservation.
5. **Current versus canonical:** FSS2 syntax uses canonical `L`-alephs; forcing factors use current-cardinality representatives recomputed at each node.
6. **Internal mathematics:** injections, bijections, antichains, power sets, name graphs, and recursions are internal. No external Zorn or ambient cardinal transport should be inserted into the proof sketch.
7. **Normalization hypotheses:** `valG_normalizedNiceName` evaluates the particular $\eta$ with parameter vector `![η]`; retain its subset, domain-cover, genericity, and forcing-theorem premises.
8. **Name universe:** `candidateSubsets` is not the sharp normalized bound. Small sections and antichain fibres are indispensable.
9. **Evaluation direction:** `PowerSetNameBound.eval` maps $\mathcal P^N(\kappa)$ to the ground name set; `bound` maps that name set to $\theta$.
10. **Compatibility:** reflection produces a common extension in the smaller factor, not necessarily one compatible with the original larger witness $t$.
11. **Support strictness:** $d\in\kappa_m$ is the strict condition bound. In the condition-code proof, only $d\subseteq\kappa_n$ and $p\hookrightarrow\kappa_n$ are derived; do not substitute $d\in\kappa_n$.
12. **Boundary:** $n=m+1$ is valid throughout; the poset-code index inequality becomes $m+2=n+1$. Do not strengthen $m<n$ to $m+1<n$.
13. **Certificate indices:** `SetAt` uses inactivity at $m$; condition coding uses inactivity and GCH at $n$.
14. **No extra GCH premise:** the condition-code argument uses GCH at $n$, not an unproved GCH at $m+1$.
15. **Inactivity enumeration:** `FSS2InactiveData` contains `enum`, but `fss2InactiveData_of_not_fss2Button` discharges it at every inactive node. Do not list enumeration as a residual final premise.
16. **False invariant:** `exists_fss2PatternSequence` preserves all requested false coordinates, including future indices. Extending a finite pattern by `true` outside its finite domain avoids demanding false preservation outside the pattern.
17. **Root semantics:** controls live on the generated cone; validity quantifies over first-order sentence valuations. No full-frame or arbitrary-external-valuation claim follows.
18. **Root existence:** `hr` is a premise, not a construction of a $V=L$ CTM or a consistency theorem.
19. **Axioms:** “standard-only axioms” means exactly `propext`, `Classical.choice`, and `Quot.sound`, possibly in subset for some declarations—not “no axioms.”
20. **Evidence provenance:** distinguish current-source checksum/build logs from pre-integration independent semantic audits and from this read-only audit, which did not rerun Lean builds or `verify.sh`.

---

## H. Concise proposed paragraph budgets

For an 18–22 page nine-section monograph, Section 8 can fit in approximately 3–3.5 pages if declarations are displayed selectively: 0.5 page for FSS2/current factors, 0.75 for normalized evaluation, 0.75 for small-section coding, 0.75 for compatibility and certificates, and 0.5–0.75 for the TikZ iteration/final assembly. Section 9 can fit in 1.25–1.75 pages using the claims matrix, a compact release-evidence table, and a short bibliographic/scope paragraph. Full Lean signatures should be reserved for the final theorem, the FSS2 button/factor, normalized evaluation, the current name bound, and `exists_fss2PatternSequence`; other declarations can be named with exact line anchors and mathematical statements.
