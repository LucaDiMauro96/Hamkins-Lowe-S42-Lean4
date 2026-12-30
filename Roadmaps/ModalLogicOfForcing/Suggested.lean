import Standalone.HL.HamkinsLoweFinal
import Standalone.HL.HamkinsLoweFiniteCanonicalCounterexample
import Standalone.HL.ForcingErgodicHL

/-!
# The modal logic of forcing: suggested target signatures

**This file is not the roadmap.** The roadmap is `README.md`. These are suggested forms,
never an exhaustive checklist. They state the principal interfaces of the six layers against
the verified supplier modules, with every new proof body discharged by `exact` against the verified supplier declarations. The declarations do not
replace or modify any verified module.

The main facade is `Standalone.HL.HamkinsLoweFinal`. The six-formula counterexample and the
symbolic ergodic layer are independent of that facade's import closure and are imported
explicitly. Every statement retains the original root, semantic and internal hypotheses.
-/

noncomputable section

open FirstOrder MeasureTheory Filter Topology

universe u v

namespace TauCetiRoadmap.ModalLogicOfForcing

/-! ## Layer 1: Pure S4.2, finite filtration, and baled pre-tree unraveling -/

/-- 1.1 Soundness of the Hilbert calculus for S4.2 on a valued S4.2 frame. -/
theorem s42_soundness {W α : Type u} (F : HamkinsLoweModal.ModalFrame W α)
    (hF : HamkinsLoweModal.IsS42Frame F) {φ : HamkinsLoweModal.ModalFormula α}
    (h : HamkinsLoweModal.S42Derivable φ) (w : W) :
    HamkinsLoweModal.Satisfies F w φ := by
  exact HamkinsLoweModal.s42_soundness F hF h w

/-- 1.2 Finite-model completeness through global canonicalization and rooted filtration. -/
theorem s42_finite_completeness {α : Type u} {φ : HamkinsLoweModal.ModalFormula α}
    (hfinite : ∀ {W : Type u} (G : HamkinsLoweModal.ModalFrame W α),
      Finite W → HamkinsLoweModal.IsS42Frame G →
      ∀ w : W, HamkinsLoweModal.Satisfies G w φ) :
    HamkinsLoweModal.S42Derivable φ := by
  exact HamkinsLoweModal.s42_finite_completeness hfinite

/-- 1.3 Every finite rooted S4.2 frame has a finite pre-lattice cover. -/
noncomputable def finitePreLatticeCover {W α : Type u}
    (F : HamkinsLoweModal.ModalFrame W α) [Finite W]
    (hF : HamkinsLoweModal.IsS42Frame F) {r : W}
    (hr : HamkinsLoweModal.S42Unraveling.IsRootedAt F r) :
    HamkinsLoweModal.S42Unraveling.FinitePreLatticeCover F := by
  exact HamkinsLoweModal.S42Unraveling.finitePreLatticeCover F hF hr

/-- 1.4 Finite pre-lattice control simulation by Jankov–Fine substitution. -/
theorem finite_s42_frame_simulation_by_controls
    {W α X β κ : Type u} [Fintype W] [Fintype κ]
    (F : HamkinsLoweModal.ModalFrame W α) (G : HamkinsLoweModal.ModalFrame X β)
    (r : X) (w₀ : W) (hF : HamkinsLoweModal.IsS42Frame F)
    (J : HamkinsLoweModal.IndependentControls.FiniteJoinPreOrder F)
    (code : HamkinsLoweModal.IndependentControls.ClusterSwitchCode F κ)
    (C : HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal G r W κ)
    (hGtrans : HamkinsLoweModal.IsTransitive G) :
    ∃ v : X, G.R r v ∧
      ∀ φ : HamkinsLoweModal.ModalFormula α,
        HamkinsLoweModal.Satisfies G v
          (HamkinsLoweModal.IndependentControls.substitute
            (HamkinsLoweModal.IndependentControls.atomSubstitution F
              (HamkinsLoweModal.IndependentControls.preLatticeLabel F J code C.button C.switch)) φ) ↔
          HamkinsLoweModal.Satisfies F w₀ φ := by
  exact HamkinsLoweModal.IndependentControls.finite_s42_frame_simulation_by_controls F G r w₀ hF J code C hGtrans

/-- 1.4 The six-world frame has no finite-join preorder. -/
theorem sixFrame_no_finiteJoinPreOrder :
    IsEmpty (HamkinsLoweModal.IndependentControls.FiniteJoinPreOrder
      HamkinsLoweModal.IndependentControls.sixFrame) := by
  exact HamkinsLoweModal.IndependentControls.sixFrame_no_finiteJoinPreOrder

/-! ## Layer 2: Transitive ZFC models, forcing semantics, and two-step iterations -/

/-- 2.1 Rasiowa–Sikorski genericity over a countable transitive ZFC model. -/
theorem exists_mGenericFilter_of_countable_carrier
    {M : ZFCForcingHL.ZFCTransModel.{u}} (hM : M.carrier.Countable)
    (ℙ : ZFCForcingHL.ForcingPoset M) :
    ∃ G : Set ZFSet.{u}, ZFCForcingHL.IsMGenericFilter ℙ G := by
  exact ZFCForcingHL.exists_mGenericFilter_of_countable_carrier hM ℙ

/-- 2.2 Uniform Truth and Definability for an internal poset. -/
theorem forcingTheoremHolds {M : ZFCForcingHL.ZFCTransModel.{u}}
    (ℙ : ZFCForcingHL.ForcingPoset M) :
    ZFCForcingHL.ForcingTheoremHolds ℙ := by
  exact ZFCForcingIntegration.forcingTheoremHolds ℙ

/-- 2.2 A name-closed generic extension is again a transitive ZFC model. -/
theorem pNameGenericExtension
    {M : ZFCForcingHL.ZFCTransModel.{u}} {ℙ : ZFCForcingHL.ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : ZFCForcingHL.NameClosed ℙ)
    (hG : ZFCForcingHL.IsMGenericFilter ℙ G) :
    ZFCForcingHL.PNameGenericExtension ℙ G := by
  exact ChoiceAssembly.pNameGenericExtension hN hG

/-- 2.3 General two-step iteration, with an arbitrary second-stage poset. -/
theorem two_step_iteration_trans
    {M N K : ZFCForcingHL.ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hMN : ZFCForcingHL.ForcingExtends M N)
    (hNK : ZFCForcingHL.ForcingExtends N K) :
    ZFCForcingHL.ForcingExtends M K := by
  exact ZFCForcingIteration.General.two_step_iteration_trans hM hMN hNK

/-- 2.4 The Bernoulli shift is ergodic, with no nondegeneracy premise. -/
theorem ergodic_shift_bernoulliMeasure {A : Type u} [MeasurableSpace A]
    (p : PMF A) :
    Ergodic ForcingErgodicHL.shift (ForcingErgodicHL.bernoulliMeasure p) := by
  exact ForcingErgodicHL.ergodic_shift_bernoulliMeasure p

/-- 2.4 An eventual symbolic button has frequency one along every trajectory. -/
theorem asymptotic_button_frequency {α : Type u} {φ : α → Prop}
    (hBtn : ForcingErgodicFrequency.IsAsymptoticButton φ) (ω : ℕ → α) :
    ForcingErgodicFrequency.HasFrequency φ ω 1 := by
  exact ForcingErgodicFrequency.asymptotic_button_frequency hBtn ω

/-- 2.4 A nondegenerate Boolean switch has full support, ergodicity and frequency `p`. -/
theorem pure_switch_weight_dependence_bool {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      ForcingErgodicHL.FullSupport μ ∧
      MeasurePreserving ForcingErgodicHL.shift μ μ ∧
      Ergodic ForcingErgodicHL.shift μ ∧
      ∀ᵐ ω ∂μ, ForcingErgodicFrequency.HasFrequency (fun b : Bool => b = true) ω p := by
  exact ForcingErgodicFrequency.Integration.pure_switch_weight_dependence_bool hp0 hp1

/-! ## Layer 3: Syntactic box soundness versus semantic non-amalgamation -/

/-- 3.1 Woodin's two forcing extensions with no common further forcing extension. -/
theorem exists_nonAmalgamatingPair (M : ZFCForcingHL.ZFCTransModel.{u})
    (hM : M.carrier.Countable) :
    ∃ N K : ZFCForcingHL.ZFCTransModel.{u},
      ZFCCohenLevyAudit.NonAmalgamatingPair M N K := by
  exact Woodin.OrderType.exists_nonAmalgamatingPair M hM

/-- 3.1 An S4.2 theorem can fail under unrestricted external validity. -/
theorem hamkins_lowe_external_validity_mismatch (M : HamkinsLoweComplete.CTM.{u}) :
    ∃ φ : HamkinsLoweModal.ModalFormula (ULift.{u + 1} Unit),
      HamkinsLoweModal.S42Derivable φ ∧ ¬ HamkinsLoweComplete.ExternalForcingValid φ := by
  exact HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch M

/-- 3.2 The concrete first-order forcing box. -/
noncomputable def ctmForcingBoxSyntax : HamkinsLoweComplete.CTMForcingBoxSyntax.{u} := by
  exact HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax

/-- 3.2 Sentence-modal `.2` from a correct CTM box syntax. -/
theorem ctmForcingTwoLaw_of_boxSyntax
    (B : HamkinsLoweComplete.CTMForcingBoxSyntax.{u}) :
    ZFCForcingIteration.CTMFirstOrderForcingTwoLaw.{u} := by
  exact HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax B

/-! ## Layer 4: Internal satisfaction, Hessenberg codes, and condensation -/

/-- 4.1 Uniform first-order coded satisfaction from finite Tarski certificates. -/
theorem uniformSatisfactionFormula :
    HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula.{u} := by
  exact SatisfactionExtraction.uniformSatisfactionFormula

/-- 4.2 Exact realization of the genuine closed `V = L` sentence. -/
theorem ctmRealize_V_eq_L_sentence (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M SatisfactionExtraction.V_eq_L_sentence.{u} ↔
      HamkinsLoweUnconditional.Constructibility.VEqualsL M.1 := by
  exact SatisfactionExtraction.ctmRealize_V_eq_L_sentence M

/-- 4.2 Canonical constructible levels are absolute along forcing extensions. -/
theorem canonicalLLevel_forcingExtends_eq
    {M N : ZFCForcingHL.ZFCTransModel.{u}}
    (h : ZFCForcingHL.ForcingExtends M N) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    SatisfactionExtraction.canonicalLLevel (M := M) α hαord =
      SatisfactionExtraction.canonicalLLevel (M := N)
        ⟨α.1, h.carrier_subset α.2⟩ hαord := by
  exact SatisfactionExtraction.canonicalLLevel_forcingExtends_eq h α hαord

/-- 4.3 Internal Hessenberg square codes at current-cardinality representatives. -/
theorem internalInj_square_currentLAlephCardinal
    (M : ZFCForcingHL.ZFCTransModel.{u}) (n : ℕ) :
    ZFCForcingHL.InternalInj M
      (ZFSet.prod
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal M n).1
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal M n).1)
      (SwarmM3.Phase16FSS2Product.currentLAlephCardinal M n).1 := by
  exact SwarmM1.Phase17NormalizedNames.internalInj_square_currentLAlephCardinal M n

/-- 4.4 Pointwise condensation of a canonical level in an elementary hull. -/
theorem collapse_canonicalLLevel
    {M : ZFCForcingHL.ZFCTransModel.{u}} {V X δ f : ZFSet.{u}}
    {hV : V ∈ M.carrier}
    (S : SwarmM1.LargerLevelHull.ElementaryHullWitness M hV X)
    (hVtrans : V.IsTransitive)
    (hVpair : ∀ {x y : ZFSet.{u}}, x ∈ V → y ∈ V →
      ({x, y} : ZFSet.{u}) ∈ V)
    (hVclosed : SwarmM1.PointwiseCondensation.DefinableClosed V)
    (hδ : δ ∈ SwarmM1.LargerLevelHull.hull S)
    (hfH : f ∈ SwarmM1.LargerLevelHull.hull S)
    (hf : HamkinsLoweUnconditional.Constructibility.IsLHierarchyApprox M
      ⟨δ, M.transitive hV (SwarmM1.LargerLevelHull.hull_subset S hδ)⟩
      ⟨f, M.transitive hV (SwarmM1.LargerLevelHull.hull_subset S hfH)⟩)
    (βc : M.carrier) (hβord : ZFSet.IsOrdinal βc.1)
    (hβH : βc.1 ∈ SwarmM1.LargerLevelHull.hull S)
    (hlevelH : SatisfactionExtraction.canonicalLLevel βc hβord ∈
      SwarmM1.LargerLevelHull.hull S)
    (hβδ : βc.1 ∈ δ)
    (hβlevel : ZFSet.pair βc.1 (SatisfactionExtraction.canonicalLLevel βc hβord) ∈ f) :
    ZFCForcingHL.funcVal
      (SwarmM3.MostowskiCollapse.collapseGraph M
        ⟨SwarmM1.LargerLevelHull.hull S, SwarmM1.LargerLevelHull.hull_mem S⟩).1
      (SatisfactionExtraction.canonicalLLevel βc hβord) =
      SatisfactionExtraction.canonicalLLevel
        (SwarmM1.PointwiseCondensation.collapseValueCarrier M
          ⟨SwarmM1.LargerLevelHull.hull S, SwarmM1.LargerLevelHull.hull_mem S⟩ hβH)
        (SwarmM1.CondensationFiniteFragment.isOrdinal_collapse M
          ⟨SwarmM1.LargerLevelHull.hull S, SwarmM1.LargerLevelHull.hull_mem S⟩
          βc.1 hβord hβH) := by
  exact SwarmM1.PointwiseCondensation.collapse_canonicalLLevel S hVtrans hVpair hVclosed hδ hfH hf βc hβord hβH hlevelH hβδ hβlevel

/-- 4.4 Genuine `V = L` gives canonical condensation and finite canonical GCH. -/
theorem finiteCanonicalGCH_of_VEqualsL {M : ZFCForcingHL.ZFCTransModel.{u}}
    (hML : HamkinsLoweUnconditional.Constructibility.VEqualsL M) :
    SwarmM8.RootSize.FiniteCanonicalGCH M := by
  exact SwarmM1.PointwiseCondensation.finiteCanonicalGCH_of_VEqualsL hML

/-! ## Layer 5: Positive de dicto GCH switches and internal pivotal Delta-systems -/

/-- 5.1 Exact current-node semantics of a shifted positive GCH switch. -/
theorem ctmRealize_shiftedSwitch (M : HamkinsLoweComplete.CTM.{u}) (n : ℕ) :
    HamkinsLoweComplete.CTMRealizeIn M
      (HamkinsLoweFinal.ShiftedPositiveControlAssembly.shiftedSwitch n) ↔
      HamkinsLoweFinal.ShiftedPositiveControlAssembly.shiftedGCH M.1 n := by
  exact HamkinsLoweFinal.ShiftedPositiveControlAssembly.ctmRealize_shiftedSwitch M n

/-- 5.2 Canonical internal generalized Delta-systems by no-default pivotal recursion. -/
theorem canonicalInternalDeltaSystems_of_pivotalRecursion :
    SwarmM7.InternalDeltaSetAt.CanonicalInternalDeltaSystems.{u} := by
  exact SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion

/-- 5.3 GCH–Lévy realizes a current-GCH switch while preserving lower coordinates. -/
theorem exists_ctm_omegaAddGCH_gchLevy_lower_preserving
    (M : HamkinsLoweComplete.CTM.{u}) (m : ℕ) :
    ∃ N : HamkinsLoweComplete.CTM.{u},
      HamkinsLoweComplete.CTMForcingExtends M N ∧
      HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddGCH N.1 m ∧
      (∀ i : ℕ,
        HamkinsLoweComplete.CTMRealizeIn N
          (HamkinsLoweFinal.FOSyntax.ControlSyntax.lButtonSentence.{u} i) →
        HamkinsLoweComplete.CTMRealizeIn M
          (HamkinsLoweFinal.FOSyntax.ControlSyntax.lButtonSentence.{u} i)) ∧
      ∀ k : ℕ, k < m →
        (HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddGCH M.1 k ↔
          HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddGCH N.1 k) := by
  exact SwarmM6.RootedFlipIntegration.exists_ctm_omegaAddGCH_gchLevy_lower_preserving M m

/-! ## Layer 6: Normalized FSS2 buttons and rooted Hamkins–Löwe completeness -/

/-- 6.1 The closed FSS2 sentence realizes the internal injection button. -/
theorem ctmRealize_fss2Sentence (M : HamkinsLoweComplete.CTM.{u}) (n : ℕ) :
    HamkinsLoweComplete.CTMRealizeIn M (SwarmM3.Phase16FSS2.fss2Sentence.{u} n) ↔
      SwarmM2.DirectRawPushAudit.FSS2Button M n := by
  exact SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence M n

/-- 6.1 FSS2 buttons persist along every forcing extension. -/
theorem ctmRealize_fss2Sentence_persistent
    {M N : HamkinsLoweComplete.CTM.{u}}
    (h : HamkinsLoweComplete.CTMForcingExtends M N) (n : ℕ)
    (hM : HamkinsLoweComplete.CTMRealizeIn M (SwarmM3.Phase16FSS2.fss2Sentence.{u} n)) :
    HamkinsLoweComplete.CTMRealizeIn N (SwarmM3.Phase16FSS2.fss2Sentence.{u} n) := by
  exact SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence_persistent h n hM

/-- 6.1 Every FSS2 button is initially false at a genuine `V = L` root. -/
theorem not_ctmRealize_fss2Sentence_of_VEqualsL
    {M : HamkinsLoweComplete.CTM.{u}}
    (hM : HamkinsLoweUnconditional.Constructibility.VEqualsL M.1) (n : ℕ) :
    ¬ HamkinsLoweComplete.CTMRealizeIn M (SwarmM3.Phase16FSS2.fss2Sentence.{u} n) := by
  exact SwarmM3.Phase16FSS2.not_ctmRealize_fss2Sentence_of_VEqualsL hM n

/-- 6.2 The normalized small-section power-set name bound. -/
noncomputable def currentSmallSectionPowerSetNameBound
    {w : HamkinsLoweComplete.CTM.{u}}
    {ℙ : ZFCForcingHL.ForcingPoset w.1} {G : Set ZFSet.{u}}
    (E : ZFCForcingHL.PNameGenericExtension ℙ G) (n : ℕ)
    (D : SwarmM2.Phase17HighFactor.FSS2InactiveData w n)
    (hPcode : ZFCForcingHL.InternalInj w.1 ℙ.P
      (ZFCForcingHL.internalPowerset w.1
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).1
        (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).2))
    (hcc : HamkinsLoweFinal.BoundedAdd.ChainCondition.SetAt ℙ
      (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).1) :
    SwarmM2.Phase16FSS2Preservation.PowerSetNameBound w.1 E.toZFCTransModel
      (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).1
      (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 (n + 1)).1
      (E.ext_toModel (SwarmM3.Phase16FSS2Product.currentLAlephCardinal w.1 n).2) := by
  exact SwarmM1.Phase19NameCount.currentSmallSectionPowerSetNameBound E n D hPcode hcc

/-- 6.3 The literal factor inclusion reflects compatibility. -/
noncomputable def fss2FactorInclusionMap (M : ZFCForcingHL.ZFCTransModel.{u})
    (k : ℕ) :
    Phase19.SharedLowPrefix.CompatibilityReflectingMap
      (SwarmM3.Phase16FSS2Product.fss2AddPoset M k)
      (SwarmM3.Phase16FSS2Product.fss2AddPoset M (k + 1)) := by
  exact Phase19.SharedLowPrefix.fss2FactorInclusionMap M k

/-- 6.3 Ascending single-factor realization of every finite FSS2 pattern. -/
theorem exists_fss2PatternSequence
    (H : Phase19.SharedLowPrefix.SingleFactorLowNameBound.{u})
    (w : HamkinsLoweComplete.CTM.{u}) (ε : ℕ → Bool)
    (hfalse₀ : ∀ k : ℕ, ε k = false →
      ¬ SwarmM2.DirectRawPushAudit.FSS2Button w k) : ∀ N : ℕ,
      ∃ v : HamkinsLoweComplete.CTM.{u},
        HamkinsLoweComplete.CTMForcingExtends w v ∧
        (∀ k : ℕ, k < N → ε k = true →
          SwarmM2.DirectRawPushAudit.FSS2Button v k) ∧
        (∀ k : ℕ, ε k = false →
          ¬ SwarmM2.DirectRawPushAudit.FSS2Button v k) := by
  exact Phase19.SharedLowPrefix.exists_fss2PatternSequence H w ε hfalse₀

/-- 6.4 The rooted Hamkins–Löwe equivalence at a CTM realizing closed `V = L`. -/
theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : HamkinsLoweComplete.CTM.{u})
    (hr : HamkinsLoweComplete.CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : HamkinsLoweModal.ModalFormula α) :
    HamkinsLoweModal.S42Derivable φ ↔ HamkinsLoweMain.CTMForcingValidAt r φ := by
  exact Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted r hr φ

/-! ## Interface checks and constructor details -/

/-- 1.2 Raw finite-closure canonical accessibility need not be transitive. -/
theorem six_formula_counterexample_target :
    ∃ (C : Finset (HamkinsLoweModal.ModalFormula Unit))
      (Γ Δ Λ : Set (HamkinsLoweModal.ModalFormula Unit)),
      C.card = 6 ∧
        HamkinsLoweModal.FiniteCanonicalCounterexample.IsRelativeMCS C Γ ∧
        HamkinsLoweModal.FiniteCanonicalCounterexample.IsRelativeMCS C Δ ∧
        HamkinsLoweModal.FiniteCanonicalCounterexample.IsRelativeMCS C Λ ∧
        HamkinsLoweModal.R_can Γ Δ ∧ HamkinsLoweModal.R_can Δ Λ ∧
        ¬ HamkinsLoweModal.R_can Γ Λ := by
  exact HamkinsLoweModal.FiniteCanonicalCounterexample.six_formula_counterexample

/-- 1.3 The finite pre-lattice unraveling reduction used by independent controls. -/
theorem finitePreLatticeUnravelingReduction_target :
    HamkinsLoweModal.S42Integration.FinitePreLatticeUnravelingReduction.{u} := by
  exact HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction

/-- 1.4 Arbitrarily large finite controls falsify every nonderivable formula. -/
theorem not_s42Derivable_falsifiable_by_controls_target
    {α β X : Type u} (G : HamkinsLoweModal.ModalFrame X β) (r : X)
    (hG : HamkinsLoweModal.IsS42Frame G)
    (hlarge : HamkinsLoweModal.S42Integration.ArbitrarilyLargeIndependentControlsAt G r)
    {φ : HamkinsLoweModal.ModalFormula α} (hφ : ¬ HamkinsLoweModal.S42Derivable φ) :
    ∃ (v : X) (σ : α → HamkinsLoweModal.ModalFormula β),
      G.R r v ∧ ¬ HamkinsLoweModal.Satisfies G v
        (HamkinsLoweModal.IndependentControls.substitute σ φ) := by
  exact HamkinsLoweModal.S42Unraveling.not_s42Derivable_falsifiable_by_controls G r hG hlarge hφ

/-- 2.2 A name-closed generic carrier has internal Choice. -/
theorem internalChoice_target {M : ZFCForcingHL.ZFCTransModel.{u}}
    {ℙ : ZFCForcingHL.ForcingPoset M} {G : Set ZFSet.{u}}
    (hN : ZFCForcingHL.NameClosed ℙ) (hG : ZFCForcingHL.IsMGenericFilter ℙ G) :
    ZFCForcingHL.InternalChoice (ZFCForcingHL.mgCarrier ℙ G) := by
  exact ChoiceAssembly.internalChoice hN hG

/-- 2.3 A ground–ground product has exactly the lifted two-step carrier. -/
theorem product_extension_eq_twoStep_target {M : ZFCForcingHL.ZFCTransModel.{u}}
    {P Q : ZFCForcingHL.ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : ZFCForcingHL.PNameGenericExtension P G)
    (F : ZFCForcingHL.PNameGenericExtension
      (ZFCCohenLevy.GroundProduct.liftPoset E.ext_toModel Q) H) :
    (ZFCForcingIteration.productGenericExtension E F).toZFCTransModel =
      F.toZFCTransModel := by
  exact ZFCForcingIteration.product_extension_eq_twoStep E F

/-- 3.2 The concrete first-order box sentence has exact forcing semantics. -/
theorem forcingBoxSentence_correct_target (M : HamkinsLoweComplete.CTM.{u})
    (φ : ForcingModalHL.SetSentence) :
    HamkinsLoweComplete.CTMRealizeIn M
      (HamkinsLoweUnconditional.BoxSyntax.forcingBoxSentence.{u} φ) ↔
      ∀ N : HamkinsLoweComplete.CTM.{u},
        HamkinsLoweComplete.CTMForcingExtends M N →
        HamkinsLoweComplete.CTMRealizeIn N φ := by
  exact HamkinsLoweUnconditional.BoxSyntax.ctm_forcingBoxSentence_correct M φ

/-- 3.2 Sentence frames are transitive by general two-step iteration. -/
theorem sentenceForcingFrame_isTransitive_target {α : Type (u + 1)}
    (σ : α → ForcingModalHL.SetSentence) :
    HamkinsLoweModal.IsTransitive (HamkinsLoweComplete.sentenceForcingFrame σ) := by
  exact ZFCForcingIteration.General.sentenceForcingFrame_isTransitive σ

/-- 4.2 Genuine `V = L` gives canonical condensation at each finite stage. -/
theorem canonicalCondensation_of_VEqualsL_target {M : ZFCForcingHL.ZFCTransModel.{u}}
    (hML : HamkinsLoweUnconditional.Constructibility.VEqualsL M) :
    SwarmM1.RootGCH.CanonicalCondensation M := by
  exact SwarmM1.PointwiseCondensation.canonicalCondensation_of_VEqualsL hML

/-- 5.1 The unary current-stage formula denotes exactly the recomputed current aleph. -/
theorem freeRealize_internalAlephOmegaAddFormula_target
    {M : ZFCForcingHL.ZFCTransModel.{u}} (m : ℕ) (κ : M.carrier) :
    ZFCForcingTruth.FreeRealize
      (HamkinsLoweFinal.FOSyntax.CurrentAleph.internalAlephOmegaAddFormula m)
      (fun i => Fin.elim0 i) ![κ] ↔
        κ = HamkinsLoweFinal.InternalAleph.internalAlephOmegaAdd M m := by
  exact HamkinsLoweFinal.FOSyntax.CurrentAleph.freeRealize_internalAlephOmegaAddFormula m κ

/-- 5.2 The canonical Delta-system interface gives the local positive-Add chain condition. -/
theorem localGCHAddChainCondition_target
    (H : SwarmM7.InternalDeltaSetAt.CanonicalInternalDeltaSystems.{u}) :
    SwarmM2.LocalGCHOff.LocalGCHAddChainCondition.{u} := by
  exact SwarmM7.InternalDeltaSetAt.localGCHAddChainCondition_of_canonicalInternalDeltaSystems H

/-- 5.3 Positive Add turns off its target while preserving lower switches and stages. -/
theorem exists_ctm_positiveAdd_false_flip_complete_target
    (r : HamkinsLoweComplete.CTM.{u}) (m : ℕ)
    (hcc : HamkinsLoweFinal.BoundedAdd.ChainCondition.SetAt
      (SwarmM5.PositiveAddStage.positiveAddPoset r.1 m)
      (HamkinsLoweFinal.InternalAleph.internalAlephOmegaAdd r.1 (m + 1)).1) :
    ∃ N : HamkinsLoweComplete.CTM.{u},
      HamkinsLoweComplete.CTMForcingExtends r N ∧
      ¬ HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddGCH N.1 (m + 1) ∧
      (∀ k : ℕ, k ≤ m →
        (HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddGCH r.1 k ↔
          HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddGCH N.1 k)) ∧
      (∀ i : ℕ,
        HamkinsLoweComplete.CTMRealizeIn N
          (HamkinsLoweFinal.FOSyntax.ControlSyntax.lButtonSentence.{u} i) →
        HamkinsLoweComplete.CTMRealizeIn r
          (HamkinsLoweFinal.FOSyntax.ControlSyntax.lButtonSentence.{u} i)) ∧
      ∀ k : ℕ,
        (HamkinsLoweFinal.InternalAleph.internalAlephOmegaAdd r.1 k).1 =
          (HamkinsLoweFinal.InternalAleph.internalAlephOmegaAdd N.1 k).1 := by
  exact SwarmM5.PositiveAddStage.exists_ctm_positiveAdd_false_flip_complete r m hcc

/-- 5.3 FSS2-reflecting shifted flips preserve lower switches on each active finite family. -/
theorem rootedFSS2Flips_target {r : HamkinsLoweComplete.CTM.{u}}
    (button : ℕ → ForcingModalHL.SetSentence)
    (hreal : ∀ (M : HamkinsLoweComplete.CTM.{u}) (n : ℕ),
      HamkinsLoweComplete.CTMRealizeIn M (button n) ↔
        SwarmM2.DirectRawPushAudit.FSS2Button M n) :
    SwarmM1.Phase16RootedFiniteLocal.RootedFiniteLocalLowerPreservingSentenceFlips
      r button HamkinsLoweFinal.ShiftedPositiveControlAssembly.shiftedSwitch := by
  exact SwarmM1.Phase16FSS2ControlAssembly.rootedFSS2Flips (r := r) button hreal

/-- 6.1 A generic of the normalized factor presses its own FSS2 coordinate. -/
theorem fss2Button_of_fss2AddPoset_generic_target
    (M : HamkinsLoweComplete.CTM.{u}) (n : ℕ) {G : Set ZFSet.{u}}
    (E : ZFCForcingHL.PNameGenericExtension
      (SwarmM3.Phase16FSS2Product.fss2AddPoset M.1 n) G) :
    SwarmM2.DirectRawPushAudit.FSS2Button
      ⟨E.toZFCTransModel,
        ZFCCohenLevy.CHSwitchAudit.mgCarrier_countable M.2
          (SwarmM3.Phase16FSS2Product.fss2AddPoset M.1 n) G⟩ n := by
  exact SwarmM3.Phase16FSS2Product.fss2Button_of_fss2AddPoset_generic M n E

/-- 6.2 Uniform decision antichains normalize a name without changing its generic value. -/
theorem valG_normalizedNiceName_target {M : ZFCForcingHL.ZFCTransModel.{u}}
    {ℙ : ZFCForcingHL.ForcingPoset M} {G : Set ZFSet.{u}}
    (H : ZFCForcingHL.ForcingTheoremHolds ℙ) (hG : ZFCForcingHL.IsMGenericFilter ℙ G)
    {τ η D S : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hτN : ZFCForcingHL.IsPName ℙ τ)
    (hη : η ∈ M.carrier) (hηN : ZFCForcingHL.IsPName ℙ η)
    (hD : D = ZFCForcingHL.pNameDomain τ hτ hτN)
    (hS : ZFSet.IsFunc D (ZFCForcingHL.internalPowerset M ℙ.P ℙ.P_mem) S)
    (hSprop : ∀ {σ A : ZFSet.{u}}, ZFSet.pair σ A ∈ S →
      SwarmM1.Phase18NormalizedNames.MaximalAntichainOnSection M.carrier ℙ.P ℙ.leGraph
        (SwarmM1.Phase18NormalizedNames.decisionForcingGraph ℙ
          (ZFCForcingHL.SetFormula.memBoundParam (0 : Fin 1)) ![η] D) σ A)
    (hsub : ZFCForcingHL.valG G η ⊆ ZFCForcingHL.valG G τ)
    (hcover : ∀ z ∈ ZFCForcingHL.valG G τ,
      ∃ σ ∈ D, z = ZFCForcingHL.valG G σ) :
    ZFCForcingHL.valG G (SwarmM1.Phase18NormalizedNames.normalizedNiceName ℙ
      (ZFCForcingHL.SetFormula.memBoundParam (0 : Fin 1)) ![η] S D) = ZFCForcingHL.valG G η := by
  exact SwarmM1.Phase18NormalizedNames.valG_normalizedNiceName H hG hτ hτN hη hηN hD hS hSprop hsub hcover

/-- 6.2 Flattened small-section codes inject into the power set of `D × κ`. -/
theorem internalInj_smallSectionNames_powerset_prod_target
    {M : ZFCForcingHL.ZFCTransModel.{u}}
    (ℙ : ZFCForcingHL.ForcingPoset M) {τ S κ e : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) (hτN : ZFCForcingHL.IsPName ℙ τ)
    (hκ : κ ∈ M.carrier) (hS : S ∈ M.carrier)
    (he : ZFCForcingHL.IsInternalInj M e S (ZFCForcingHL.internalPowerset M κ hκ)) :
    ZFCForcingHL.InternalInj M
      (SwarmM1.Phase19NameCount.smallSectionNames ℙ hτ hτN (S := S))
      (ZFCForcingHL.internalPowerset M
        (ZFSet.prod (ZFCForcingHL.pNameDomain τ hτ hτN) κ)
        (ZFCForcingHL.CohenAdd.prod_mem M
          (ZFCForcingHL.pNameDomain_mem hτ hτN) hκ)) := by
  exact SwarmM1.Phase19NameCount.internalInj_smallSectionNames_powerset_prod ℙ hτ hτN hκ hS he

/-- 6.3 The small-section constructor supplies the single-factor bound. -/
noncomputable def singleFactorLowNameBound_target
    (C : Phase19.SharedLowPrefix.SmallSectionNameBoundConstructor.{u}) :
    Phase19.SharedLowPrefix.SingleFactorLowNameBound.{u} := by
  exact Phase19.SharedLowPrefix.singleFactorLowNameBound_of_smallSection C

/-- 6.4 The concrete constructor closes the small-section interface. -/
noncomputable def concreteSmallSectionNameBoundConstructor_target :
    Phase19.SharedLowPrefix.SmallSectionNameBoundConstructor.{u} := by
  exact Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor

end TauCetiRoadmap.ModalLogicOfForcing
