import Standalone.HL.HamkinsLoweModal
import Standalone.HL.S42Unraveling
import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem
import Standalone.HL.ZFCCohenLevy
import Standalone.HL.HamkinsLoweComplete
import Standalone.HL.ZFCForcingIteration

set_option warningAsError true

/-!
# Hamkins–Löwe fixed-root interfaces and forcing constructions

The module proves general two-step iteration and CTM sentence-frame
transitivity, ground–ground product symmetry, rooted control-completeness at
the base world, and semantic/conditional switch-transfer results.  The
fixed-root equivalence is proved with explicit box-syntax, transitivity, CTM
`.2`, and rooted-control premises.

It does not prove `ctmForcingTwoLaw`, construct independent controls in `L`,
supply a `CTMForcingBoxSyntax` instance, or assert the unconditional
`hamkins_lowe_main_theorem`.  In particular, product genericity alone is not
used as mutual genericity, `CH_internal` is not silently identified with a
first-order sentence, and no conclusion is hidden in a wrapper.
-/

namespace HamkinsLoweMain.Controls

open FirstOrder
open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open HamkinsLoweModal.S42Integration
open ForcingModalHL
open ZFCForcingHL
open HamkinsLoweComplete

universe u v

/-- A predicate on countable CTMs is a strong switch when, after every
accessible extension, both values remain attainable by a further forcing
extension.  This is the semantic content of `CH_is_switch`. -/
def CTMStrongSwitch (S : CTM.{u} → Prop) : Prop :=
  ∀ {M N : CTM.{u}}, CTMForcingExtends M N →
    (∃ K : CTM.{u}, CTMForcingExtends N K ∧ S K) ∧
    (∃ K : CTM.{u}, CTMForcingExtends N K ∧ ¬ S K)

/-- A first-order sentence represents a predicate when its realization on every
countable CTM agrees with that predicate. -/
def RepresentsOnCTM (S : CTM.{u} → Prop) (φ : SetSentence) : Prop :=
  ∀ M : CTM.{u}, CTMRealizeIn M φ ↔ S M

/-- The semantic CH predicate is a strong switch.  Countability of the second
extension is obtained in two steps; no transitivity of forcing extension is
used. -/
theorem ctmStrongSwitch_CH : CTMStrongSwitch.{u} (fun M => CH_internal M.1) := by
  intro M N hMN
  have hN : N.1.carrier.Countable :=
    ZFCCohenLevy.CHSwitch.forcingExtends_countable M.2 hMN
  have hs := ZFCCohenLevy.CHSwitch.CH_is_switch N.2
  constructor
  · obtain ⟨K, hNK, hK⟩ := hs.1 N.1
      (ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1)
    exact ⟨⟨K, ZFCCohenLevy.CHSwitch.forcingExtends_countable N.2 hNK⟩, hNK, hK⟩
  · obtain ⟨K, hNK, hK⟩ := hs.2 N.1
      (ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1)
    exact ⟨⟨K, ZFCCohenLevy.CHSwitch.forcingExtends_countable N.2 hNK⟩, hNK, hK⟩

/-- A represented strong switch is a switch on the first-order sentence frame.
This is the exact semantic-to-syntactic bridge; the representation premise is
not asserted for CH here. -/
theorem isSwitch_sentence_of_ctmStrongSwitch
    (S : CTM.{u} → Prop) (φ : SetSentence)
    (hS : CTMStrongSwitch S) (hφ : RepresentsOnCTM S φ) :
    IsSwitch (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
      (ModalFormula.var (ULift.up φ)) := by
  intro M
  constructor
  · intro N hMN
    apply (satisfies_dia_iff _ N _).mpr
    obtain ⟨K, hNK, hK⟩ := (hS hMN).1
    exact ⟨K, hNK, (hφ K).mpr hK⟩
  · intro N hMN
    apply (satisfies_dia_iff _ N _).mpr
    obtain ⟨K, hNK, hK⟩ := (hS hMN).2
    refine ⟨K, hNK, ?_⟩
    intro hreal
    exact hK ((hφ K).mp hreal)

/-- Consequently, a single first-order CH sentence with the expected
realization theorem would make CH a switch on the CTM sentence frame. -/
theorem isSwitch_sentenceCH_of_representation (φ : SetSentence)
    (hφ : RepresentsOnCTM.{u} (fun M => CH_internal M.1) φ) :
    IsSwitch (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
      (ModalFormula.var (ULift.up φ)) :=
  isSwitch_sentence_of_ctmStrongSwitch _ _ ctmStrongSwitch_CH hφ

/-- The same represented CH formula is not a button, and neither is its
negation.  In particular CH cannot be used as one of the persistent `ω_n^L`
buttons in Lemma 6.1. -/
theorem sentenceCH_not_button_of_representation (r : CTM.{u}) (φ : SetSentence)
    (hφ : RepresentsOnCTM.{u} (fun M => CH_internal M.1) φ) :
    ¬ IsButton (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
        (ModalFormula.var (ULift.up φ)) ∧
      ¬ IsButton (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
        (ModalFormula.neg (ModalFormula.var (ULift.up φ))) := by
  let _ : Nonempty CTM.{u} := ⟨r⟩
  exact switch_not_button_clean _ (isSwitch_sentenceCH_of_representation φ hφ)

/-- Independent controls give an injection from switch assignments into worlds:
at a fixed world, realize every assignment and decode the realized world by
its current switch values. -/
theorem card_switchAssignments_le_card_worlds
    {W α ι κ : Type u} [Fintype W] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ModalFrame W α) (r w : W)
    (C : IndependentControlFamilyModal F r ι κ) :
    Fintype.card (κ → Bool) ≤ Fintype.card W := by
  classical
  let f : (κ → Bool) → W := fun ε => Classical.choose (C.realize_current w ε)
  apply Fintype.card_le_of_injective f
  intro ε δ heq
  have hεspec := (Classical.choose_spec (C.realize_current w ε)).2
  have hδspec := (Classical.choose_spec (C.realize_current w δ)).2
  have hε : ε = currentSwitches F C.switch (f ε) :=
    eq_currentSwitches_of_pattern F C.switch (f ε)
      ((satisfies_switchPattern F (f ε) C.switch ε).mpr
        ((satisfies_controlPattern F (f ε) C.button C.switch _ ε).mp hεspec).2)
  have hδ : δ = currentSwitches F C.switch (f δ) :=
    eq_currentSwitches_of_pattern F C.switch (f δ)
      ((satisfies_switchPattern F (f δ) C.switch δ).mpr
        ((satisfies_controlPattern F (f δ) C.button C.switch _ δ).mp hδspec).2)
  calc
    ε = currentSwitches F C.switch (f ε) := hε
    _ = currentSwitches F C.switch (f δ) := by rw [heq]
    _ = δ := hδ.symm

/-- Kernel-checked cardinality counterexample: the explicit two-world CH switch
frame has no independent family containing two switches, regardless of its
button index type.  Thus switchhood of one CH assertion is not a construction
of independent controls. -/
theorem chSwitchFrame_no_two_independent_switches
    {ι : Type} [Fintype ι] (r : CHState) :
    ¬ Nonempty (IndependentControlFamilyModal CHSwitchFrame r ι Bool) := by
  rintro ⟨C⟩
  have hcard := card_switchAssignments_le_card_worlds CHSwitchFrame r w_CH C
  have hassignment : Fintype.card (Bool → Bool) = 4 := by decide
  rw [hassignment, CHState_card] at hcard
  omega

#print axioms HamkinsLoweMain.Controls.ctmStrongSwitch_CH
#print axioms HamkinsLoweMain.Controls.isSwitch_sentence_of_ctmStrongSwitch
#print axioms HamkinsLoweMain.Controls.isSwitch_sentenceCH_of_representation
#print axioms HamkinsLoweMain.Controls.sentenceCH_not_button_of_representation
#print axioms HamkinsLoweMain.Controls.card_switchAssignments_le_card_worlds
#print axioms HamkinsLoweMain.Controls.chSwitchFrame_no_two_independent_switches

end HamkinsLoweMain.Controls


namespace HamkinsLoweMain

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open HamkinsLoweModal.S42Integration
open HamkinsLoweModal.S42Unraveling

universe u

namespace IndependentControlFamilyModal

variable {W X β ι κ : Type u} [Fintype ι] [Fintype κ]
variable {G : ModalFrame X β} {r : X}

/-- Negate exactly the switches whose current value differs from `ε`. -/
noncomputable def switchCorrection (C : IndependentControlFamilyModal G r ι κ)
    (ε : κ → Bool) (j : κ) : ModalFormula β :=
  if currentSwitches G C.switch r j = ε j then C.switch j
  else ModalFormula.neg (C.switch j)

/-- The original switch value which becomes `ζ` after `switchCorrection`. -/
noncomputable def correctedInput (C : IndependentControlFamilyModal G r ι κ)
    (ε ζ : κ → Bool) (j : κ) : Bool :=
  if currentSwitches G C.switch r j = ε j then ζ j else !ζ j

@[simp] theorem satisfies_switchCorrection_at_root
    (C : IndependentControlFamilyModal G r ι κ) (ε : κ → Bool) (j : κ) :
    Satisfies G r (switchCorrection C ε j) ↔ ε j = true := by
  have hold : Satisfies G r (C.switch j) ↔ currentSwitches G C.switch r j = true :=
    (currentSwitches_eq_true G C.switch r j).symm
  by_cases h : currentSwitches G C.switch r j = ε j
  · simp only [switchCorrection, h, ↓reduceIte]
    rw [hold]
    exact iff_of_eq (congrArg (· = true) h)
  · simp only [switchCorrection, h, ↓reduceIte, satisfies_neg_iff]
    rw [hold]
    cases hcur : currentSwitches G C.switch r j <;> cases hε : ε j <;>
      simp_all

theorem satisfies_switchCorrection
    (C : IndependentControlFamilyModal G r ι κ) (ε ζ : κ → Bool)
    {v : X} (hv : ∀ j, Satisfies G v (C.switch j) ↔ correctedInput C ε ζ j = true)
    (j : κ) :
    Satisfies G v (switchCorrection C ε j) ↔ ζ j = true := by
  by_cases h : currentSwitches G C.switch r j = ε j
  · simp only [switchCorrection, h, ↓reduceIte]
    simpa [correctedInput, h] using hv j
  · simp only [switchCorrection, h, ↓reduceIte, satisfies_neg_iff]
    rw [hv]
    simp [correctedInput, h]

/-- Change the initial switch configuration to any prescribed `ε`, preserving
independence and leaving every button unchanged. -/
noncomputable def normalizeSwitches (C : IndependentControlFamilyModal G r ι κ)
    (ε : κ → Bool) : IndependentControlFamilyModal G r ι κ where
  button := C.button
  switch := switchCorrection C ε
  initially_unpressed := C.initially_unpressed
  realize := by
    intro w A hA ζ
    obtain ⟨v, hwv, hv⟩ := C.realize w A hA (correctedInput C ε ζ)
    have hv' := (satisfies_controlPattern G v C.button C.switch A
      (correctedInput C ε ζ)).mp hv
    refine ⟨v, hwv, (satisfies_controlPattern G v C.button
      (switchCorrection C ε) A ζ).mpr ⟨hv'.1, ?_⟩⟩
    exact satisfies_switchCorrection C ε ζ hv'.2

@[simp] theorem currentSwitches_normalizeSwitches
    (C : IndependentControlFamilyModal G r ι κ) (ε : κ → Bool) :
    currentSwitches G (normalizeSwitches C ε).switch r = ε := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [currentSwitches_eq_true]
  exact satisfies_switchCorrection_at_root C ε j

end IndependentControlFamilyModal

open IndependentControlFamilyModal

/-- A finite pre-lattice root can be labelled at the base world itself. -/
theorem exists_preLatticeLabel_at_root
    {W α X β κ : Type u} [Fintype W] [Fintype κ]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X) (w₀ : W)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F) (code : ClusterSwitchCode F κ)
    (C : IndependentControlFamilyModal G r W κ) (hGtrans : IsTransitive G)
    (hw₀ : ∀ z : W, F.R w₀ z) :
    ∃ p : W → ModalFormula β, JankovFineAt F G p r ∧ Satisfies G r (p w₀) := by
  classical
  obtain ⟨ε, hε⟩ := code.surj w₀
  let D := normalizeSwitches C ε
  let p : W → ModalFormula β := preLatticeLabel F J code D.button D.switch
  have hJF : JankovFineAt F G p r := jankovFineAt_preLattice F G r hF J code D hGtrans
  have hpressed : pressedButtons G D.button r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact D.initially_unpressed i ((mem_pressedButtons G D.button r i).mp hi)
  have hcluster : SameCluster F w₀ (J.join ∅) := by
    constructor
    · exact hw₀ _
    · apply J.join_le
      intro a ha
      simp at ha
  have hp : Satisfies G r (p w₀) := by
    apply (satisfies_preLatticeLabel_current F J code D.button D.switch G r w₀).mpr
    constructor
    · rwa [hpressed]
    · rw [currentSwitches_normalizeSwitches]
      exact hε
  exact ⟨p, hJF, hp⟩

/-- Rooted pre-lattice falsifiability, with no passage to an extension. -/
theorem rooted_prelattice_falsifiability_by_controls
    {W α X β κ : Type u} [Fintype W] [Fintype κ]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X) (w₀ : W)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F) (code : ClusterSwitchCode F κ)
    (C : IndependentControlFamilyModal G r W κ) (hGtrans : IsTransitive G)
    (hGrefl : IsReflexive G) (hw₀ : ∀ z : W, F.R w₀ z)
    {φ : ModalFormula α} (hφ : ¬ Satisfies F w₀ φ) :
    ∃ τ : α → ModalFormula β, ¬ Satisfies G r (substitute τ φ) := by
  obtain ⟨p, hJF, hp⟩ := exists_preLatticeLabel_at_root F G r w₀ hF J code C hGtrans hw₀
  refine ⟨atomSubstitution F p, ?_⟩
  exact jankovFine_falsifiability F G p r w₀ hGtrans hGrefl hJF hp hφ

/-- Rooted falsifiability for every non-theorem of S4.2, using the explicit
simple-path cover and its canonical root copy. -/
theorem not_s42Derivable_falsifiable_at_root_of_controls
    {α X β : Type u} (G : ModalFrame X β) (r : X)
    (hGtrans : IsTransitive G) (hGrefl : IsReflexive G)
    (hlarge : ArbitrarilyLargeIndependentControlsAt G r)
    {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ τ : α → ModalFormula β, ¬ Satisfies G r (substitute τ φ) := by
  classical
  obtain ⟨W, F, hWfin, hF, w, hwroot, hw⟩ :=
    (not_s42Derivable_iff_rooted_finite_countermodel (φ := φ)).mp hφ
  let _ : Finite W := hWfin
  let b : W := Classical.choose (Structural.exists_largest hF hwroot)
  have hb : ∀ z : W, F.R z b := Classical.choose_spec (Structural.exists_largest hF hwroot)
  let B := SimplePaths.baledPreTree (F := F) (hF := hF) (r := w) hb hwroot
  let S : ModalFrame (SimplePaths.World F hF w b) α := SimplePaths.frame F hF w b
  let t : SimplePaths.World F hF w b := SimplePaths.rootCopy F hF w b
  let _ : Fintype (SimplePaths.World F hF w b) := Fintype.ofFinite _
  let _ : Nonempty (SimplePaths.World F hF w b) := ⟨t⟩
  obtain ⟨C⟩ := hlarge (SimplePaths.World F hF w b) (SimplePaths.World F hF w b)
  have ht : ¬ Satisfies S t φ := by
    intro hs
    apply hw
    have hproject := (SimplePaths.pmorphism (F := F) (hF := hF) hb hwroot).satisfies_iff φ t
    have hp := hproject.mp hs
    change Satisfies F (SimplePaths.project F hF w b t) φ at hp
    simpa only [t, SimplePaths.project_rootCopy] using hp
  exact rooted_prelattice_falsifiability_by_controls S G r t B.isS42Frame
    B.finiteJoinPreOrder (canonicalClusterSwitchCode S B.isS42Frame) C
    hGtrans hGrefl B.root_le ht

/-! ## From modal substitutions to genuine sentence valuations -/

open HamkinsLoweComplete
open ForcingModalHL
open ZFCForcingIteration

/-- The canonical sentence atoms used by the CTM frame. -/
noncomputable def baseSentenceValuation : SentenceAtom.{u} → SetSentence :=
  fun a => a.down

/-- Translate every modal formula supplied by the control construction into a
genuine first-order sentence.  This is exactly where a correct forcing-box
syntax is indispensable. -/
noncomputable def modalToSentenceValuation {α : Type (u + 1)}
    (B : CTMForcingBoxSyntax.{u}) (τ : α → ModalFormula SentenceAtom.{u}) :
    α → SetSentence :=
  fun a => ForceTranslationZFC B baseSentenceValuation.{u} (τ a)

theorem satisfies_modalToSentenceValuation {α : Type (u + 1)}
    (B : CTMForcingBoxSyntax.{u}) (τ : α → ModalFormula SentenceAtom.{u})
    (φ : ModalFormula α) (M : CTM.{u}) :
    Satisfies (sentenceForcingFrame (modalToSentenceValuation B τ)) M φ ↔
      Satisfies (sentenceForcingFrame baseSentenceValuation.{u}) M (substitute τ φ) := by
  induction φ generalizing M with
  | var a => exact realize_forceTranslationZFC B baseSentenceValuation.{u} (τ a) M
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      change (Satisfies (sentenceForcingFrame (modalToSentenceValuation B τ)) M φ →
        Satisfies (sentenceForcingFrame (modalToSentenceValuation B τ)) M ψ) ↔
        (Satisfies (sentenceForcingFrame baseSentenceValuation.{u}) M (substitute τ φ) →
          Satisfies (sentenceForcingFrame baseSentenceValuation.{u}) M (substitute τ ψ))
      rw [ihφ, ihψ]
  | box φ ih =>
      change (∀ N : CTM.{u}, CTMForcingExtends M N →
        Satisfies (sentenceForcingFrame (modalToSentenceValuation B τ)) N φ) ↔
        ∀ N : CTM.{u}, CTMForcingExtends M N →
          Satisfies (sentenceForcingFrame baseSentenceValuation.{u}) N (substitute τ φ)
      apply forall_congr'
      intro N
      apply imp_congr_right
      intro _hMN
      exact ih N

/-- Validity of a modal formula at one CTM under every first-order sentence
valuation. -/
def CTMForcingValidAt {α : Type (u + 1)} (r : CTM.{u})
    (φ : ModalFormula α) : Prop :=
  ∀ σ : α → SetSentence, Satisfies (sentenceForcingFrame σ) r φ

/-- Rooted control-completeness for genuine sentence valuations. -/
theorem not_s42Derivable_sentence_falsifiable_at_root_of_controls
    (B : CTMForcingBoxSyntax.{u}) (r : CTM.{u})
    (htrans : IsTransitive (sentenceForcingFrame baseSentenceValuation.{u}))
    (hlarge : ctm_arbitrarilyLargeControlsAt r)
    {α : Type (u + 1)} {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ σ : α → SetSentence, ¬ Satisfies (sentenceForcingFrame σ) r φ := by
  have hrefl : IsReflexive (sentenceForcingFrame baseSentenceValuation.{u}) :=
    fun N => ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1
  obtain ⟨τ, hτ⟩ := not_s42Derivable_falsifiable_at_root_of_controls
    (sentenceForcingFrame baseSentenceValuation.{u}) r htrans hrefl hlarge hφ
  refine ⟨modalToSentenceValuation B τ, ?_⟩
  intro hsat
  exact hτ ((satisfies_modalToSentenceValuation B τ φ r).mp hsat)

/-- The fixed-root Hamkins--Löwe equivalence, with every remaining semantic
and syntactic obligation kept explicit.  Unlike the class-of-models assembly,
the completeness direction falsifies the formula at `r` itself. -/
theorem hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls
    (B : CTMForcingBoxSyntax.{u}) (r : CTM.{u})
    (htrans : IsTransitive (sentenceForcingFrame baseSentenceValuation.{u}))
    (htwo : CTMFirstOrderForcingTwoLaw.{u})
    (hlarge : ctm_arbitrarilyLargeControlsAt r)
    {α : Type (u + 1)} {φ : ModalFormula α} :
    S42Derivable φ ↔ CTMForcingValidAt r φ := by
  constructor
  · intro hφ σ
    apply s42_soundness_of_axiomSemantics (sentenceForcingFrame σ) ?_ hφ r
    exact {
      refl := fun N => ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1
      trans := by
        intro M N K hMN hNK
        exact htrans M N K hMN hNK
      two := fun ψ N => htwo σ ψ N }
  · intro hvalid
    by_contra hφ
    obtain ⟨σ, hσ⟩ := not_s42Derivable_sentence_falsifiable_at_root_of_controls
      B r htrans hlarge hφ
    exact hσ (hvalid σ)

#print axioms HamkinsLoweMain.not_s42Derivable_falsifiable_at_root_of_controls
#print axioms HamkinsLoweMain.satisfies_modalToSentenceValuation
#print axioms HamkinsLoweMain.not_s42Derivable_sentence_falsifiable_at_root_of_controls
#print axioms HamkinsLoweMain.hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls

end HamkinsLoweMain


namespace ZFCForcingIteration.ProductCarrier

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy
open ZFCCohenLevy.GroundProduct

universe u

/-- The initial stage is a forcing extension of the ground--ground product. -/
theorem forcingExtends_initialStage_product {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    ForcingExtends E.toZFCTransModel
      (productGenericExtension E F).toZFCTransModel := by
  exact ⟨liftPoset E.ext_toModel Q, H, F, product_extension_eq_twoStep E F⟩

/-- The second stage is (up to the product carrier equality) a forcing
extension of the ground--ground product. -/
theorem forcingExtends_secondStage_product {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    ForcingExtends F.toZFCTransModel
      (productGenericExtension E F).toZFCTransModel := by
  rw [product_extension_eq_twoStep E F]
  exact ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl F.toZFCTransModel

/-- Both stages of a ground--ground iteration are below the same literal
product extension. -/
theorem forcingExtends_stages_product {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    ForcingExtends E.toZFCTransModel
        (productGenericExtension E F).toZFCTransModel ∧
      ForcingExtends F.toZFCTransModel
        (productGenericExtension E F).toZFCTransModel :=
  ⟨forcingExtends_initialStage_product E F,
    forcingExtends_secondStage_product E F⟩

#print axioms forcingExtends_initialStage_product
#print axioms forcingExtends_secondStage_product
#print axioms forcingExtends_stages_product

end ZFCForcingIteration.ProductCarrier

-- ProductTruth packaging was intentionally omitted: the remaining ground
-- factor relation is precisely where the proof needs further input.

namespace ZFCForcingIteration.ProductSwap

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open ZFCCohenLevy
open ZFCCohenLevy.GroundProduct

universe u

variable {M : ZFCTransModel.{u}}

/-- Swap of the two coordinates in the product order relation. -/
theorem productLe_swap {P Q : ForcingPoset M} {z w : ZFSet.{u}}
    (h : ProductLe P Q z w) :
    ∃ p q r s : ZFSet.{u},
      z = ZFSet.pair p q ∧ w = ZFSet.pair r s ∧
        ProductLe Q P (ZFSet.pair q p) (ZFSet.pair s r) := by
  obtain ⟨p, q, r, s, rfl, rfl, hp, hq⟩ := h
  exact ⟨p, q, r, s, rfl, rfl, q, p, s, r, rfl, rfl, hq, hp⟩

/-- The swapped form of `ProductLe`, with the coordinates of both ordered
pairs exchanged. -/
theorem productLe_swap_pair {P Q : ForcingPoset M} {p q r s : ZFSet.{u}}
    (h : ProductLe P Q (ZFSet.pair p q) (ZFSet.pair r s)) :
    ProductLe Q P (ZFSet.pair q p) (ZFSet.pair s r) := by
  obtain ⟨p', q', r', s', hz, hw, hp, hq⟩ := h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hz
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hw
  exact ⟨q, p, s, r, rfl, rfl, hq, hp⟩

/-- The image of a set of product conditions under coordinate swap. -/
noncomputable def swapSet (P Q : ForcingPoset M) (D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ p q : ZFSet.{u},
    z = ZFSet.pair q p ∧ ZFSet.pair p q ∈ D) (ZFSet.prod Q.P P.P)

@[simp] theorem mem_swapSet {P Q : ForcingPoset M} {D z : ZFSet.{u}} :
    z ∈ swapSet P Q D ↔ z ∈ ZFSet.prod Q.P P.P ∧ ∃ p q : ZFSet.{u},
      z = ZFSet.pair q p ∧ ZFSet.pair p q ∈ D := by
  simp [swapSet]

namespace SetFormula

/-- At the body, `bvar 0 = z`, `bvar 1 = p`, and `bvar 2 = q`.
The sole parameter is `D`. -/
def swapBody : setLanguage.BoundedFormula (Fin 1) 3 :=
  SetFormula.isKPair (bvar 0) (bvar 2) (bvar 1) ⊓
    Architecture.pairMem (bvar 1) (bvar 2) (param 0)

def swapPredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  swapBody.ex.ex

end SetFormula

/-- The formula for coordinate swap has the intended external meaning. -/
theorem unaryRealize_swapPredicate {D : ZFSet.{u}}
    (hD : D ∈ M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier SetFormula.swapPredicate ![⟨D, hD⟩] z ↔
      ∃ p q : ZFSet.{u}, z.1 = ZFSet.pair q p ∧ ZFSet.pair p q ∈ D := by
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.swapPredicate, SetFormula.swapBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    Architecture.realize_pairMem M.transitive M.pair_mem]
  constructor
  · rintro ⟨p, _hpM, q, hzeq, _hqM, hpq⟩
    exact ⟨p, q, hzeq, hpq⟩
  · rintro ⟨p, q, hzeq, hpq⟩
    have hpqM : ZFSet.pair p q ∈ M.carrier := M.transitive hD hpq
    have hcomp := GroundProduct.pair_components_mem M hpqM rfl
    exact ⟨p, hcomp.1, q, hzeq, hcomp.2, hpq⟩

/-- Coordinate swap is internal to the ground model. -/
theorem swapSet_mem (P Q : ForcingPoset M) {D : ZFSet.{u}}
    (hD : D ∈ M.carrier) : swapSet P Q D ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (ZFCCohenLevyAudit.prod_mem_internal M Q.P_mem P.P_mem) _
    SetFormula.swapPredicate ![⟨D, hD⟩]
  intro z _hz
  exact unaryRealize_swapPredicate hD z

/-- Membership of an explicit ordered pair in the swapped set. -/
@[simp] theorem pair_mem_swapSet {P Q : ForcingPoset M} {D p q : ZFSet.{u}} :
    ZFSet.pair q p ∈ swapSet P Q D ↔
      q ∈ Q.P ∧ p ∈ P.P ∧ ZFSet.pair p q ∈ D := by
  rw [mem_swapSet]
  constructor
  · rintro ⟨hz, p', q', he, hpq⟩
    obtain ⟨q₀, hq, p₀, hp, he'⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hq, hp, hpq⟩
  · rintro ⟨hq, hp, hpq⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩, p, q, rfl, hpq⟩

/-- Density is preserved by coordinate swap. -/
theorem isDenseIn_swapSet {P Q : ForcingPoset M} {D : ZFSet.{u}}
    (hD : IsDenseIn (productPoset P Q) D) :
    IsDenseIn (productPoset Q P) (swapSet P Q D) := by
  intro z hz
  obtain ⟨q, hq, p, hp, rfl⟩ := ZFSet.mem_prod.mp hz
  obtain ⟨w, hwP, hwD, hwle⟩ := hD (ZFSet.pair p q)
    (ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩)
  obtain ⟨p', hp', q', hq', rfl⟩ := ZFSet.mem_prod.mp hwP
  refine ⟨ZFSet.pair q' p', ZFSet.pair_mem_prod.mpr ⟨hq', hp'⟩,
    pair_mem_swapSet.mpr ⟨hq', hp', hwD⟩, ?_⟩
  apply pair_mem_productLeGraph.mpr
  refine ⟨ZFSet.pair_mem_prod.mpr ⟨hq', hp'⟩,
    ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩, ?_⟩
  exact productLe_swap_pair (pair_mem_productLeGraph.mp hwle).2.2

/-- Genericity of a literal ground--ground product filter is invariant under
swapping the two factors. -/
theorem productFilter_generic_swap {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hH : IsMGenericFilter Q H)
    (hprod : IsMGenericFilter (productPoset Q P) (productFilter H G)) :
    IsMGenericFilter (productPoset P Q) (productFilter G H) := by
  refine {
    one_mem := ⟨P.one, Q.one, hG.one_mem, hH.one_mem, rfl⟩
    subset := ?_
    upward := ?_
    compatible := ?_
    dense := ?_ }
  · intro z hz
    obtain ⟨p, q, hpG, hqH, rfl⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hG.subset hpG, hH.subset hqH⟩
  · intro z w hz hwP hzw
    obtain ⟨p, q, hpG, hqH, rfl⟩ := hz
    obtain ⟨p', hp', q', hq', rfl⟩ := ZFSet.mem_prod.mp hwP
    obtain ⟨-, -, p₀, q₀, r₀, s₀, he₁, he₂, hple, hqle⟩ :=
      pair_mem_productLeGraph.mp hzw
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    exact ⟨p', q', hG.upward hpG hp' hple, hH.upward hqH hq' hqle, rfl⟩
  · intro z w hz hw
    obtain ⟨p, q, hpG, hqH, rfl⟩ := hz
    obtain ⟨r, s, hrG, hsH, rfl⟩ := hw
    obtain ⟨a, haG, hap, har⟩ := hG.compatible hpG hrG
    obtain ⟨b, hbH, hbq, hbs⟩ := hH.compatible hqH hsH
    refine ⟨ZFSet.pair a b, ⟨a, b, haG, hbH, rfl⟩, ?_, ?_⟩
    · apply pair_mem_productLeGraph.mpr
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hG.subset haG, hH.subset hbH⟩,
        ZFSet.pair_mem_prod.mpr ⟨hG.subset hpG, hH.subset hqH⟩,
        a, b, p, q, rfl, rfl, hap, hbq⟩
    · apply pair_mem_productLeGraph.mpr
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hG.subset haG, hH.subset hbH⟩,
        ZFSet.pair_mem_prod.mpr ⟨hG.subset hrG, hH.subset hsH⟩,
        a, b, r, s, rfl, rfl, har, hbs⟩
  · intro D hDM hD
    obtain ⟨z, hzD, hzF⟩ := hprod.dense (swapSet P Q D)
      (swapSet_mem P Q hDM) (isDenseIn_swapSet hD)
    obtain ⟨q, p, hqH, hpG, rfl⟩ := hzF
    have hpqD : ZFSet.pair p q ∈ D := (pair_mem_swapSet.mp hzD).2.2
    exact ⟨ZFSet.pair p q, hpqD, ⟨p, q, hpG, hqH, rfl⟩⟩

#print axioms productLe_swap
#print axioms productLe_swap_pair
#print axioms unaryRealize_swapPredicate
#print axioms swapSet_mem
#print axioms isDenseIn_swapSet
#print axioms productFilter_generic_swap

end ZFCForcingIteration.ProductSwap

namespace ZFCForcingIteration.ProductSwap

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy
open ZFCCohenLevy.GroundProduct
open ZFCCohenLevy.Coordinates

universe u

/-- The canonical generic extensions of the two orientations of a ground
product have exactly the same carrier. -/
theorem productExtension_swap_eq {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hH : IsMGenericFilter Q H)
    (hPQ : IsMGenericFilter (productPoset P Q) (productFilter G H))
    (hQP : IsMGenericFilter (productPoset Q P) (productFilter H G)) :
    (ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset P Q))
      hPQ).toZFCTransModel =
    (ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset Q P))
      hQP).toZFCTransModel := by
  let L := ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset P Q)) hPQ
  let R := ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset Q P)) hQP
  have hML : M.carrier ⊆ L.toZFCTransModel.carrier := L.ext_toModel
  have hMR : M.carrier ⊆ R.toZFCTransModel.carrier := R.ext_toModel
  have hjL : filterObject (productPoset P Q) (productFilter G H) ∈
      L.toZFCTransModel.carrier := ZFCForcingIteration.filterObject_mem_model (E := L)
  have hjR : filterObject (productPoset Q P) (productFilter H G) ∈
      R.toZFCTransModel.carrier := ZFCForcingIteration.filterObject_mem_model (E := R)
  have hgL : filterObject P G ∈ L.toZFCTransModel.carrier := by
    have h := ZFCForcingIteration.firstProjection_mem (N := L.toZFCTransModel)
      (hML P.P_mem) (hML Q.P_mem) hjL
    rwa [ZFCForcingIteration.firstProjection_productFilter hG hH hPQ] at h
  have hhL : filterObject Q H ∈ L.toZFCTransModel.carrier := by
    have h := ZFCForcingIteration.secondProjection_mem (N := L.toZFCTransModel)
      (hML P.P_mem) (hML Q.P_mem) hjL
    rwa [ZFCForcingIteration.secondProjection_productFilter hG hH hPQ] at h
  have hhR : filterObject Q H ∈ R.toZFCTransModel.carrier := by
    have h := ZFCForcingIteration.firstProjection_mem (N := R.toZFCTransModel)
      (hMR Q.P_mem) (hMR P.P_mem) hjR
    rwa [ZFCForcingIteration.firstProjection_productFilter hH hG hQP] at h
  have hgR : filterObject P G ∈ R.toZFCTransModel.carrier := by
    have h := ZFCForcingIteration.secondProjection_mem (N := R.toZFCTransModel)
      (hMR Q.P_mem) (hMR P.P_mem) hjR
    rwa [ZFCForcingIteration.secondProjection_productFilter hH hG hQP] at h
  apply zfcTransModel_ext
  apply Set.Subset.antisymm
  · apply ZFCForcingIteration.mgCarrier_subset_of_filterObject_mem hMR hPQ
    rw [ZFCForcingIteration.filterObject_product hG hH hPQ]
    exact ZFCCohenLevyAudit.prod_mem_internal R.toZFCTransModel hgR hhR
  · apply ZFCForcingIteration.mgCarrier_subset_of_filterObject_mem hML hQP
    rw [ZFCForcingIteration.filterObject_product hH hG hQP]
    exact ZFCCohenLevyAudit.prod_mem_internal L.toZFCTransModel hhL hgL

#print axioms productExtension_swap_eq

end ZFCForcingIteration.ProductSwap

namespace ZFCForcingIteration.ProductSwap

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy
open ZFCCohenLevy.GroundProduct

universe u

/-- In the exact hypotheses of the existing ground--ground product theorem,
the swapped product is generic and its canonical model is the same two-step
model. -/
theorem exists_productExtension_swap_eq_twoStep {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension Q H)
    (F : PNameGenericExtension (liftPoset E.ext_toModel P) G) :
    ∃ hPQ : IsMGenericFilter (productPoset P Q) (productFilter G H),
      (ChoiceAssembly.pNameGenericExtension
        (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset P Q))
        hPQ).toZFCTransModel = F.toZFCTransModel := by
  have hG : IsMGenericFilter P G := ZFCForcingIteration.groundGenericOfLift F.generic
  have hQP : IsMGenericFilter (productPoset Q P) (productFilter H G) :=
    productFilter_generic E F.generic
  have hPQ : IsMGenericFilter (productPoset P Q) (productFilter G H) :=
    productFilter_generic_swap hG E.generic hQP
  refine ⟨hPQ, ?_⟩
  exact (productExtension_swap_eq hG E.generic hPQ hQP).trans
    (ZFCForcingIteration.product_extension_eq_twoStep E F)

/-- Sentence realization is invariant between the two orientations of the
canonical product models. -/
theorem realizeSentence_productExtension_swap_iff {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hH : IsMGenericFilter Q H)
    (hPQ : IsMGenericFilter (productPoset P Q) (productFilter G H))
    (hQP : IsMGenericFilter (productPoset Q P) (productFilter H G))
    (φ : setLanguage.Sentence) :
    RealizeSentence (ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset P Q))
      hPQ).toZFCTransModel.carrier φ ↔
    RealizeSentence (ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed M (productPoset Q P))
      hQP).toZFCTransModel.carrier φ := by
  rw [productExtension_swap_eq hG hH hPQ hQP]

#print axioms exists_productExtension_swap_eq_twoStep
#print axioms realizeSentence_productExtension_swap_iff

end ZFCForcingIteration.ProductSwap


namespace ZFCForcingIteration.General

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open ZFCForcingTheorem
open ZFCCohenLevy.Coordinates
open HamkinsLoweModal
open HamkinsLoweModal.S42Integration
open HamkinsLoweComplete

universe u

/-- The non-internality part of the `ForcingPoset` fields. -/
def RawPosetData (A L o : ZFSet.{u}) : Prop :=
  o ∈ A ∧
  (∀ {p q : ZFSet.{u}}, ZFSet.pair p q ∈ L → p ∈ A ∧ q ∈ A) ∧
  (∀ {p : ZFSet.{u}}, p ∈ A → ZFSet.pair p p ∈ L) ∧
  (∀ {p q r : ZFSet.{u}}, p ∈ A → q ∈ A → r ∈ A →
    ZFSet.pair p q ∈ L → ZFSet.pair q r ∈ L → ZFSet.pair p r ∈ L) ∧
  (∀ {p : ZFSet.{u}}, p ∈ A → ZFSet.pair p o ∈ L)

namespace PosetFormula

open ZFCForcingHL.SetFormula

/-- Parameters are the underlying set, order graph, and top element. -/
def graphSpec : setLanguage.BoundedFormula (Fin 3) 0 :=
  ((Architecture.pairMem (bvar 0) (bvar 1) (param 1)).imp
    (mem (bvar 0) (param 0) ⊓ mem (bvar 1) (param 0))).all.all

def refl : setLanguage.BoundedFormula (Fin 3) 0 :=
  ((mem (bvar 0) (param 0)).imp
    (Architecture.pairMem (bvar 0) (bvar 0) (param 1))).all

def trans : setLanguage.BoundedFormula (Fin 3) 0 :=
  (((mem (bvar 0) (param 0) ⊓ mem (bvar 1) (param 0) ⊓ mem (bvar 2) (param 0)) ⊓
    (Architecture.pairMem (bvar 0) (bvar 1) (param 1) ⊓
      Architecture.pairMem (bvar 1) (bvar 2) (param 1))).imp
    (Architecture.pairMem (bvar 0) (bvar 2) (param 1))).all.all.all

def oneLe : setLanguage.BoundedFormula (Fin 3) 0 :=
  ((mem (bvar 0) (param 0)).imp
    (Architecture.pairMem (bvar 0) (param 2) (param 1))).all

def all : setLanguage.BoundedFormula (Fin 3) 0 :=
  mem (param 2) (param 0) ⊓ (graphSpec ⊓ (refl ⊓ (trans ⊓ oneLe)))

end PosetFormula

section FormulaSemantics

variable {C : Set ZFSet.{u}}
local instance : setLanguage.Structure C := carrierStructure C

theorem realize_posetFormula (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (A L o : C) :
    (PosetFormula.all.Realize ![A, L, o] ![]) ↔ RawPosetData A.1 L.1 o.1 := by
  simp [PosetFormula.all, PosetFormula.graphSpec, PosetFormula.refl,
    PosetFormula.trans, PosetFormula.oneLe,
    Architecture.realize_pairMem htrans hpair]
  constructor
  · rintro ⟨ho, hspec, hrefl, htrans', hone⟩
    refine ⟨ho, ?_, ?_, ?_, ?_⟩
    · intro p q hpq
      have hpqC : ZFSet.pair p q ∈ C := htrans L.2 hpq
      have hpC : p ∈ C := by
        have hs : ({p} : ZFSet.{u}) ∈ C := htrans hpqC (by simp [ZFSet.pair])
        exact htrans hs (by simp)
      have hqC : q ∈ C := by
        have hs : ({p, q} : ZFSet.{u}) ∈ C := htrans hpqC (by simp [ZFSet.pair])
        exact htrans hs (by simp)
      exact hspec p hpC q hqC hpq
    · intro p hp
      exact hrefl p (htrans A.2 hp) hp
    · intro p q r hp hq hr hpq hqr
      exact htrans' p (htrans A.2 hp) q (htrans A.2 hq) r (htrans A.2 hr)
        hp hq hr hpq hqr
    · intro p hp
      exact hone p (htrans A.2 hp) hp
  · rintro ⟨ho, hspec, hrefl, htrans', hone⟩
    refine ⟨ho, ?_, ?_, ?_, ?_⟩
    · intro p hpC q hqC hpq
      exact hspec hpq
    · intro p hpC hp
      exact hrefl hp
    · intro p hpC q hqC r hrC hp hq hr hpq hqr
      exact htrans' hp hq hr hpq hqr
    · intro p hpC hp
      exact hone hp

end FormulaSemantics

/-- A condition forcing every generic realization of three names to be a poset. -/
def ForcesPosetData {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    (p A L o : ZFSet.{u}) : Prop :=
  ∀ {G : Set ZFSet.{u}}, IsMGenericFilter P G → p ∈ G →
    RawPosetData (valG G A) (valG G L) (valG G o)

/-- Transfer a parameter formula from one generic extension to every generic
filter containing a condition supplied by the truth lemma. -/
theorem exists_condition_transferring_realizeVal {M : ZFCTransModel.{u}}
    {P : ForcingPoset M} {G : Set ZFSet.{u}} (hG : IsMGenericFilter P G)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 0) (π : Fin k → ZFSet.{u})
    (hπ : InternalNames P π) (hφ : RealizeVal P G φ π ![]) :
    ∃ p : ZFSet.{u}, p ∈ G ∧ ∀ {H : Set ZFSet.{u}},
      IsMGenericFilter P H → p ∈ H → RealizeVal P H φ π ![] := by
  have hxs : InternalNames P (![] : Fin 0 → ZFSet.{u}) := fun i => Fin.elim0 i
  obtain ⟨p, hpG, hp⟩ :=
    ((ZFCForcingIntegration.forcingTheoremHolds P).truth hG φ π ![] hπ hxs).mpr hφ
  refine ⟨p, hpG, ?_⟩
  intro H hH hpH
  exact ((ZFCForcingIntegration.forcingTheoremHolds P).truth hH φ π ![] hπ hxs).mp
    ⟨p, hpH, hp⟩

/-- Choose a condition below which three given names denote poset data. -/
theorem exists_forcesPosetData {M : ZFCTransModel.{u}} {P : ForcingPoset M}
    {G : Set ZFSet.{u}} (E : PNameGenericExtension P G) (A L o : ZFSet.{u})
    (hA : A ∈ M.carrier) (hL : L ∈ M.carrier) (ho : o ∈ M.carrier)
    (hAN : IsPName P A) (hLN : IsPName P L) (hoN : IsPName P o)
    (hraw : RawPosetData (valG G A) (valG G L) (valG G o)) :
    ∃ p : ZFSet.{u}, p ∈ G ∧ ForcesPosetData P p A L o := by
  let π : Fin 3 → ZFSet.{u} := ![A, L, o]
  have hπ : InternalNames P π := by
    intro i
    fin_cases i
    · exact ⟨hA, hAN⟩
    · exact ⟨hL, hLN⟩
    · exact ⟨ho, hoN⟩
  have hval : valueAssignment P G hπ =
      ![⟨valG G A, val_mem_mgCarrier hA hAN⟩,
        ⟨valG G L, val_mem_mgCarrier hL hLN⟩,
        ⟨valG G o, val_mem_mgCarrier ho hoN⟩] := by
    funext i
    fin_cases i <;> rfl
  have hxs : InternalNames P (![] : Fin 0 → ZFSet.{u}) := fun i => Fin.elim0 i
  have hr : RealizeVal P G PosetFormula.all π ![] := by
    rw [realizeVal_iff_realize P G PosetFormula.all hπ hxs]
    let _ := carrierStructure (mgCarrier P G)
    change PosetFormula.all.Realize (valueAssignment P G hπ) ![]
    rw [hval]
    exact (realize_posetFormula E.toZFCTransModel.transitive
      E.toZFCTransModel.pair_mem _ _ _).mpr hraw
  obtain ⟨p, hpG, hp⟩ := exists_condition_transferring_realizeVal E.generic
    PosetFormula.all π hπ hr
  refine ⟨p, hpG, ?_⟩
  intro H hH hpH
  have hrH := hp hH hpH
  rw [realizeVal_iff_realize P H PosetFormula.all hπ hxs] at hrH
  let EH := ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M P) hH
  have hv : valueAssignment P H hπ =
      ![⟨valG H A, val_mem_mgCarrier hA hAN⟩,
        ⟨valG H L, val_mem_mgCarrier hL hLN⟩,
        ⟨valG H o, val_mem_mgCarrier ho hoN⟩] := by
    funext i
    fin_cases i <;> rfl
  let _ := carrierStructure (mgCarrier P H)
  change PosetFormula.all.Realize (valueAssignment P H hπ) ![] at hrH
  rw [hv] at hrH
  exact (realize_posetFormula EH.toZFCTransModel.transitive
    EH.toZFCTransModel.pair_mem _ _ _).mp hrH

namespace BinaryForcesMem

open ZFCForcingTruth
open ZFCForcingTruth.UniformRepresentation
open ZFCForcingHL.PositiveTriples.DirectMem

variable {M : ZFCTransModel.{u}} (P : ForcingPoset M) (b : M.carrier)

/-- Variable substitution fixing the second name argument and leaving the
first name and the condition as the two bounded arguments. -/
def vars : Fin (forcesMemFreeRep P).m ⊕ Fin 3 →
    (Fin ((forcesMemFreeRep P).m + 1)) ⊕ Fin 2 :=
  Sum.elim (fun i => Sum.inl (Fin.castAdd 1 i))
    ![Sum.inr 0, Sum.inr 1, Sum.inl (Fin.natAdd (forcesMemFreeRep P).m 0)]

noncomputable def formula : setLanguage.BoundedFormula
    (Fin ((forcesMemFreeRep P).m + 1)) 2 :=
  compile 2 (forcesMemFreeRep P).formula (vars P)

def params : Fin ((forcesMemFreeRep P).m + 1) → M.carrier :=
  Fin.append (forcesMemFreeRep P).params ![b]

theorem binaryRealize (q p : M.carrier) :
    BinaryRealize M.carrier (formula P) (params P b) p q ↔
      forcesMem P p.1 q.1 b.1 := by
  let _ := carrierStructure M.carrier
  change (compile 2 (forcesMemFreeRep P).formula (vars P)).Realize
    (params P b) ![p, q] ↔ _
  rw [compile, FirstOrder.Language.BoundedFormula.realize_relabel]
  simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [Matrix.empty_eq (![p, q] ∘ Fin.natAdd 2)]
  have hv : Sum.elim (params P b) ![p, q] ∘ vars P =
      Sum.elim (forcesMemFreeRep P).params ![p, q, b] := by
    funext i
    cases i with
    | inl j => simp [vars, params, Fin.append_left]
    | inr j => fin_cases j <;> simp [vars, params, Fin.append_right]
  rw [hv]
  exact (forcesMemFreeRep P).spec ![p, q, b]

theorem pairSep_mem {a : ZFSet.{u}} (ha : a ∈ M.carrier) :
    ZFSet.pairSep (fun q p => forcesMem P p q b.1) a P.P ∈ M.carrier :=
  ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    ha P.P_mem _ (formula P) (params P b) (binaryRealize P b)

end BinaryForcesMem

/-- Semantic characterization of membership forcing on a countable ground
model.  This is used only to verify the fields of the iteration poset. -/
theorem forcesMem_of_forall_generic {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (P : ForcingPoset M) {p a b : ZFSet.{u}}
    (hp : p ∈ P.P) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (haN : IsPName P a) (hbN : IsPName P b)
    (h : ∀ {G : Set ZFSet.{u}}, IsMGenericFilter P G → p ∈ G →
      valG G a ∈ valG G b) : forcesMem P p a b := by
  by_contra hn
  have hd : ¬ AtomicTruth.DenseBelow P p (fun q => forcesMem P q a b) := by
    intro hd
    exact hn (AtomicTruth.forcesMem_of_dense P hd)
  unfold AtomicTruth.DenseBelow at hd
  push Not at hd
  obtain ⟨q, hqP, hqp, hd⟩ := hd
  obtain ⟨G, hG, hqG⟩ := ZFCCohenLevy.exists_mGenericFilter_of_countable_carrier_containing
    hM P hqP
  have hpG : p ∈ G := hG.upward hqG hp hqp
  obtain ⟨r, hrG, hrF⟩ :=
    (ZFCForcingTruth.UniformRepresentation.atomic_truth_mem
      (ZFCForcingTruth.ForcesInduction.uniformRepresentation P) hG ha hb haN hbN).mpr
      (h hG hpG)
  obtain ⟨s, hsG, hsr, hsq⟩ := hG.compatible hrG hqG
  have hsF : forcesMem P s a b :=
    forcesMem_mono P (hG.subset hrG) hrF (hG.subset hsG) hsr
  exact hd s (hG.subset hsG) hsq hsF

/-- Names for the complete data of the second poset, together with a condition
below which they are forced to denote poset data. -/
structure TwoStepData {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    {G : Set ZFSet.{u}} (E : PNameGenericExtension P G)
    (Q : ForcingPoset E.toZFCTransModel) : Type (u + 1) where
  posetName : ZFSet.{u}
  orderName : ZFSet.{u}
  topName : ZFSet.{u}
  posetName_mem : posetName ∈ M.carrier
  orderName_mem : orderName ∈ M.carrier
  topName_mem : topName ∈ M.carrier
  posetName_name : IsPName P posetName
  orderName_name : IsPName P orderName
  topName_name : IsPName P topName
  posetName_val : valG G posetName = Q.P
  orderName_val : valG G orderName = Q.leGraph
  topName_val : valG G topName = Q.one
  root : ZFSet.{u}
  root_G : root ∈ G
  root_forces : ForcesPosetData P root posetName orderName topName

/-- Every second-stage poset has such a name package. -/
theorem nonempty_twoStepData {M : ZFCTransModel.{u}} {P : ForcingPoset M}
    {G : Set ZFSet.{u}} (E : PNameGenericExtension P G)
    (Q : ForcingPoset E.toZFCTransModel) : Nonempty (TwoStepData P E Q) := by
  obtain ⟨A, hAM, hAN, hAv⟩ := Q.P_mem
  obtain ⟨L, hLM, hLN, hLv⟩ := Q.leGraph_mem
  obtain ⟨o, hoM, hoN, hov⟩ := Q.one_mem_carrier
  have hraw : RawPosetData (valG G A) (valG G L) (valG G o) := by
    rw [hAv, hLv, hov]
    exact ⟨Q.one_mem, Q.leGraph_spec, Q.le_refl, Q.le_trans, Q.one_le⟩
  obtain ⟨r, hrG, hr⟩ := exists_forcesPosetData E A L o hAM hLM hoM hAN hLN hoN hraw
  exact ⟨{
    posetName := A
    orderName := L
    topName := o
    posetName_mem := hAM
    orderName_mem := hLM
    topName_mem := hoM
    posetName_name := hAN
    orderName_name := hLN
    topName_name := hoN
    posetName_val := hAv
    orderName_val := hLv
    topName_val := hov
    root := r
    root_G := hrG
    root_forces := hr }⟩

/-- A chosen package; all subsequent arguments work for an arbitrary package,
so none of its choice dependencies enters a statement. -/
noncomputable def twoStepData {M : ZFCTransModel.{u}} {P : ForcingPoset M}
    {G : Set ZFSet.{u}} (E : PNameGenericExtension P G)
    (Q : ForcingPoset E.toZFCTransModel) : TwoStepData P E Q :=
  Classical.choice (nonempty_twoStepData E Q)

namespace TwoStepData

open ChoiceCheck

variable {M : ZFCTransModel.{u}} {P : ForcingPoset M} {G : Set ZFSet.{u}}
  {E : PNameGenericExtension P G} {Q : ForcingPoset E.toZFCTransModel}
  (D : TwoStepData P E Q)

/-- Immediate names in the second poset name, plus a name for its top. -/
noncomputable def nameDomain : ZFSet.{u} :=
  insert D.topName (InternalNames.nameChildren M P D.posetName_mem)

theorem nameDomain_mem : nameDomain D ∈ M.carrier := by
  have h := union_pair_mem M (singleton_mem M D.topName_mem)
    (InternalNames.nameChildren_mem M P D.posetName_mem)
  have heq : nameDomain D =
      ({D.topName} : ZFSet.{u}) ∪ InternalNames.nameChildren M P D.posetName_mem := by
    apply ZFSet.ext
    intro z
    simp [nameDomain]
  rw [heq]
  exact h

theorem topName_mem_nameDomain : D.topName ∈ nameDomain D := by
  exact ZFSet.mem_insert _ _

theorem mem_nameDomain_of_pair {q p : ZFSet.{u}}
    (hq : ZFSet.pair q p ∈ D.posetName) : q ∈ nameDomain D := by
  have hqM : q ∈ M.carrier := (mem_carrier_of_pair_mem D.posetName_mem hq).1
  apply ZFSet.mem_insert_of_mem
  exact (InternalNames.mem_nameChildren M P D.posetName_mem ⟨q, hqM⟩).mpr
    ⟨⟨p, (mem_carrier_of_pair_mem D.posetName_mem hq).2⟩,
      isPName_cond_mem D.posetName_name hq, hq⟩

theorem name_of_mem_nameDomain {q : ZFSet.{u}} (hq : q ∈ nameDomain D) :
    q ∈ M.carrier ∧ IsPName P q := by
  have hqM : q ∈ M.carrier := M.transitive (nameDomain_mem D) hq
  rw [nameDomain, ZFSet.mem_insert_iff] at hq
  rcases hq with rfl | hq
  · exact ⟨D.topName_mem, D.topName_name⟩
  · obtain ⟨p, hpP, hpair⟩ :=
      (InternalNames.mem_nameChildren M P D.posetName_mem ⟨q, hqM⟩).mp hq
    exact ⟨hqM, IsPName.of_pair_mem D.posetName_name hpair⟩

/-- All candidate membership-forcing pairs. -/
noncomputable def baseConditions : ZFSet.{u} :=
  ZFSet.pairSep (fun q p => forcesMem P p q D.posetName) (nameDomain D) P.P

theorem baseConditions_mem : baseConditions D ∈ M.carrier :=
  BinaryForcesMem.pairSep_mem P ⟨D.posetName, D.posetName_mem⟩ (nameDomain_mem D)

@[simp] theorem pair_mem_baseConditions {q p : ZFSet.{u}} :
    ZFSet.pair q p ∈ baseConditions D ↔
      q ∈ nameDomain D ∧ p ∈ P.P ∧ forcesMem P p q D.posetName := by
  rw [baseConditions, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, ha, b, hb, he, hf⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb, hf⟩
  · rintro ⟨ha, hb, hf⟩
    exact ⟨q, ha, p, hb, rfl, hf⟩

namespace ConditionFormula

/-- Parameters are `baseConditions`, `P.leGraph`, and the root. -/
def restr : setLanguage.BoundedFormula (Fin 3) 2 :=
  Architecture.pairMem (bvar 1) (bvar 0) (param 0) ⊓
    Architecture.pairMem (bvar 0) (param 2) (param 1)

end ConditionFormula

theorem binaryRealize_restr (A : M.carrier) (q p : M.carrier) :
    BinaryRealize M.carrier ConditionFormula.restr
      ![A, ⟨P.leGraph, P.leGraph_mem⟩, ⟨D.root, P.mem_carrier (E.generic.subset D.root_G)⟩]
      p q ↔ ZFSet.pair q.1 p.1 ∈ A.1 ∧ P.le p.1 D.root := by
  let _ := carrierStructure M.carrier
  simp [ConditionFormula.restr, BinaryRealize,
    Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Conditions are name/condition pairs below the root for which the first
coordinate is forced to be a second-stage condition. -/
noncomputable def conditions : ZFSet.{u} :=
  ZFSet.pairSep (fun q p => ZFSet.pair q p ∈ baseConditions D ∧ P.le p D.root)
    (nameDomain D) P.P

theorem conditions_mem : conditions D ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (nameDomain_mem D) P.P_mem _ ConditionFormula.restr
    ![⟨baseConditions D, baseConditions_mem D⟩, ⟨P.leGraph, P.leGraph_mem⟩,
      ⟨D.root, P.mem_carrier (E.generic.subset D.root_G)⟩]
  exact binaryRealize_restr D ⟨baseConditions D, baseConditions_mem D⟩

@[simp] theorem pair_mem_conditions {q p : ZFSet.{u}} :
    ZFSet.pair q p ∈ conditions D ↔ q ∈ nameDomain D ∧ p ∈ P.P ∧
      P.le p D.root ∧ forcesMem P p q D.posetName := by
  rw [conditions, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, ha, b, hb, he, hcond, hroot⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb, hroot, (pair_mem_baseConditions D).mp hcond |>.2.2⟩
  · rintro ⟨ha, hb, hroot, hf⟩
    exact ⟨q, ha, p, hb, rfl, (pair_mem_baseConditions D).mpr ⟨ha, hb, hf⟩, hroot⟩

@[simp] theorem mem_conditions_iff {z : ZFSet.{u}} : z ∈ conditions D ↔
    ∃ q p : ZFSet.{u}, z = ZFSet.pair q p ∧ q ∈ nameDomain D ∧ p ∈ P.P ∧
      P.le p D.root ∧ forcesMem P p q D.posetName := by
  rw [conditions, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨q, hq, p, hp, rfl, hcond, hroot⟩
    exact ⟨q, p, rfl, hq, hp, hroot, (pair_mem_baseConditions D).mp hcond |>.2.2⟩
  · rintro ⟨q, p, rfl, hq, hp, hroot, hf⟩
    exact ⟨q, hq, p, hp, rfl, (pair_mem_baseConditions D).mpr ⟨hq, hp, hf⟩, hroot⟩

/-- A bound containing every ordered-pair name built from two names in the
domain.  Only bounded products and power sets are needed. -/
noncomputable def pairNameStageZero : ZFSet.{u} :=
  ZFSet.prod (nameDomain D) ({P.one} : ZFSet.{u})

theorem pairNameStageZero_mem : pairNameStageZero D ∈ M.carrier :=
  ZFCCohenLevyAudit.prod_mem_internal M (nameDomain_mem D)
    (singleton_mem M P.one_mem_carrier)

noncomputable def pairNameStageOne : ZFSet.{u} :=
  internalPowerset M (pairNameStageZero D) (pairNameStageZero_mem D)

theorem pairNameStageOne_mem : pairNameStageOne D ∈ M.carrier :=
  internalPowerset_mem M (pairNameStageZero_mem D)

noncomputable def pairNameStageTwo : ZFSet.{u} :=
  ZFSet.prod (pairNameStageOne D) ({P.one} : ZFSet.{u})

theorem pairNameStageTwo_mem : pairNameStageTwo D ∈ M.carrier :=
  ZFCCohenLevyAudit.prod_mem_internal M (pairNameStageOne_mem D)
    (singleton_mem M P.one_mem_carrier)

noncomputable def pairNameBound : ZFSet.{u} :=
  internalPowerset M (pairNameStageTwo D) (pairNameStageTwo_mem D)

theorem pairNameBound_mem : pairNameBound D ∈ M.carrier :=
  internalPowerset_mem M (pairNameStageTwo_mem D)

theorem upName_mem_stage {a b : ZFSet.{u}} (ha : a ∈ nameDomain D)
    (hb : b ∈ nameDomain D) : upName P a b ∈ pairNameStageOne D := by
  apply (mem_internalPowerset M (pairNameStageZero_mem D)).mpr
  have haM : a ∈ M.carrier := M.transitive (nameDomain_mem D) ha
  have hbM : b ∈ M.carrier := M.transitive (nameDomain_mem D) hb
  refine ⟨upName_mem haM hbM, ?_⟩
  intro z hz
  rw [upName, ZFSet.mem_pair] at hz
  rcases hz with rfl | rfl
  · exact ZFSet.mem_prod.mpr ⟨_, ha, _, by simp, rfl⟩
  · exact ZFSet.mem_prod.mpr ⟨_, hb, _, by simp, rfl⟩

theorem kpName_mem_pairNameBound {a b : ZFSet.{u}}
    (ha : a ∈ nameDomain D) (hb : b ∈ nameDomain D) :
    kpName P a b ∈ pairNameBound D := by
  apply (mem_internalPowerset M (pairNameStageTwo_mem D)).mpr
  have haM : a ∈ M.carrier := M.transitive (nameDomain_mem D) ha
  have hbM : b ∈ M.carrier := M.transitive (nameDomain_mem D) hb
  refine ⟨kpName_mem haM hbM, ?_⟩
  intro z hz
  rw [kpName, upName, ZFSet.mem_pair] at hz
  rcases hz with rfl | rfl
  · exact ZFSet.mem_prod.mpr ⟨_, upName_mem_stage D ha ha, _, by simp, rfl⟩
  · exact ZFSet.mem_prod.mpr ⟨_, upName_mem_stage D ha hb, _, by simp, rfl⟩

/-- All order-forcing pairs for ordered-pair names in the explicit bound. -/
noncomputable def orderForcing : ZFSet.{u} :=
  ZFSet.pairSep (fun a p => forcesMem P p a D.orderName) (pairNameBound D) P.P

theorem orderForcing_mem : orderForcing D ∈ M.carrier :=
  BinaryForcesMem.pairSep_mem P ⟨D.orderName, D.orderName_mem⟩ (pairNameBound_mem D)

@[simp] theorem pair_mem_orderForcing {a p : ZFSet.{u}} :
    ZFSet.pair a p ∈ orderForcing D ↔
      a ∈ pairNameBound D ∧ p ∈ P.P ∧ forcesMem P p a D.orderName := by
  rw [orderForcing, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a', ha, b, hb, he, hf⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb, hf⟩
  · rintro ⟨ha, hb, hf⟩
    exact ⟨a, ha, p, hb, rfl, hf⟩

namespace KpFormula

open ZFCForcingHL.SetFormula

/-- Equality with the hereditary name for a Kuratowski pair. -/
def isKpNameWith {α : Type} {n : ℕ} (z a b o : Term α n) :
    setLanguage.BoundedFormula α n :=
  (ChoiceCheck.SetFormula.isUpNameWith (lift (newVar n))
      (lift (lift a)) (lift (lift a)) (lift (lift o)) ⊓
    ChoiceCheck.SetFormula.isUpNameWith (newVar (n + 1))
      (lift (lift a)) (lift (lift b)) (lift (lift o)) ⊓
    ChoiceCheck.SetFormula.isUpNameWith (lift (lift z))
      (lift (newVar n)) (newVar (n + 1)) (lift (lift o))).ex.ex

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}
local instance : setLanguage.Structure C := carrierStructure C

theorem realize_isKpNameWith
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (z a b o : Term α n) :
    (isKpNameWith z a b o).Realize v xs ↔
      (z.realize (Sum.elim v xs)).1 = kpNameWith (o.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 := by
  have hp (x y : C) : ZFSet.pair x.1 y.1 ∈ C := by
    have hs : ({x.1} : ZFSet.{u}) ∈ C := by simpa using hpair x.2 x.2
    simpa [ZFSet.pair] using hpair hs (hpair x.2 y.2)
  let oc : C := o.realize (Sum.elim v xs)
  let ac : C := a.realize (Sum.elim v xs)
  let bc : C := b.realize (Sum.elim v xs)
  have hu (x y : C) : upNameWith oc.1 x.1 y.1 ∈ C := by
    simpa [upNameWith] using hpair (hp x oc) (hp y oc)
  have hab : upNameWith (o.realize (Sum.elim v xs)).1
      (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 ∈ C := by
    simpa [oc, ac, bc] using hu ac bc
  have haa : upNameWith (o.realize (Sum.elim v xs)).1
      (a.realize (Sum.elim v xs)).1 (a.realize (Sum.elim v xs)).1 ∈ C := by
    simpa [oc, ac] using hu ac ac
  simp [isKpNameWith, ChoiceCheck.SetFormula.realize_isUpNameWith htrans hpair,
    kpNameWith, hab, haa]

end Semantics
end KpFormula

namespace OrderFormula

/-- At arity seven the free entries are `c₂,c₁,q₁,p₁,q₂,p₂,a`. -/
def body : setLanguage.BoundedFormula (Fin 3) 7 :=
  isKPair (bvar 1) (bvar 2) (bvar 3) ⊓
    isKPair (bvar 0) (bvar 4) (bvar 5) ⊓
    Architecture.pairMem (bvar 3) (bvar 5) (param 1) ⊓
    KpFormula.isKpNameWith (bvar 6) (bvar 2) (bvar 4) (param 2) ⊓
    Architecture.pairMem (bvar 6) (bvar 3) (param 0)

def relation : setLanguage.BoundedFormula (Fin 3) 2 :=
  body.ex.ex.ex.ex.ex

end OrderFormula

theorem binaryRealize_orderRelation (c₁ c₂ : M.carrier) :
    BinaryRealize M.carrier OrderFormula.relation
      ![⟨orderForcing D, orderForcing_mem D⟩, ⟨P.leGraph, P.leGraph_mem⟩,
        ⟨P.one, P.one_mem_carrier⟩] c₂ c₁ ↔
      ∃ q₁ p₁ q₂ p₂ : ZFSet.{u}, c₁.1 = ZFSet.pair q₁ p₁ ∧
        c₂.1 = ZFSet.pair q₂ p₂ ∧ P.le p₁ p₂ ∧
        ZFSet.pair (kpName P q₁ q₂) p₁ ∈ orderForcing D := by
  let _ := carrierStructure M.carrier
  simp [OrderFormula.relation, OrderFormula.body, BinaryRealize,
    Architecture.realize_pairMem M.transitive M.pair_mem,
    KpFormula.realize_isKpNameWith M.transitive M.pair_mem,
    SetFormula.realize_isKPair_carrier (C := M.carrier) _ _ _ M.transitive M.pair_mem]
  constructor
  · rintro ⟨a, ha, a₁, ha₁, a₂, ⟨⟨a₃, ⟨he₁, he₂⟩, ha₃, hle⟩,
      hb, hp, hkM, ha₂, hf⟩⟩
    exact ⟨a, a₁, he₁, a₂, a₃, he₂, hle, hb, hp, hf⟩
  · rintro ⟨a, a₁, he₁, a₂, a₃, he₂, hle, hb, hp, hf⟩
    have ha₁ : a₁ ∈ M.carrier := P.mem_carrier hp
    have ha₃ : a₃ ∈ M.carrier := P.mem_carrier (P.le_right hle)
    have hc₁ : ZFSet.pair a a₁ ∈ M.carrier := he₁ ▸ c₁.2
    have hc₂ : ZFSet.pair a₂ a₃ ∈ M.carrier := he₂ ▸ c₂.2
    have ha : a ∈ M.carrier :=
      (ZFCForcingHL.PositiveTriples.carrier_components_of_pair he₁ c₁.2).1
    have ha₂ : a₂ ∈ M.carrier :=
      (ZFCForcingHL.PositiveTriples.carrier_components_of_pair he₂ c₂.2).1
    have hkM : kpNameWith P.one a a₂ ∈ M.carrier := kpName_mem ha ha₂
    exact ⟨a, ha, a₁, ha₁, a₂, ⟨⟨a₃, ⟨he₁, he₂⟩, ha₃, hle⟩,
      hb, hp, hkM, ha₂, hf⟩⟩

/-- The graph of the two-step iteration order. -/
noncomputable def leGraph : ZFSet.{u} :=
  ZFSet.pairSep (fun c₁ c₂ => ∃ q₁ p₁ q₂ p₂ : ZFSet.{u},
    c₁ = ZFSet.pair q₁ p₁ ∧ c₂ = ZFSet.pair q₂ p₂ ∧ P.le p₁ p₂ ∧
      ZFSet.pair (kpName P q₁ q₂) p₁ ∈ orderForcing D)
    (conditions D) (conditions D)

theorem leGraph_mem : leGraph D ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (conditions_mem D) (conditions_mem D) _ OrderFormula.relation
    ![⟨orderForcing D, orderForcing_mem D⟩, ⟨P.leGraph, P.leGraph_mem⟩,
      ⟨P.one, P.one_mem_carrier⟩]
  exact binaryRealize_orderRelation D

@[simp] theorem pair_mem_leGraph {q₁ p₁ q₂ p₂ : ZFSet.{u}} :
    ZFSet.pair (ZFSet.pair q₁ p₁) (ZFSet.pair q₂ p₂) ∈ leGraph D ↔
      ZFSet.pair q₁ p₁ ∈ conditions D ∧ ZFSet.pair q₂ p₂ ∈ conditions D ∧
      P.le p₁ p₂ ∧ forcesMem P p₁ (kpName P q₁ q₂) D.orderName := by
  rw [leGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, he, a₁, b₁, a₂, b₂, he₁, he₂, hle, hf⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    exact ⟨hc₁, hc₂, hle, (pair_mem_orderForcing D).mp hf |>.2.2⟩
  · rintro ⟨hc₁, hc₂, hle, hf⟩
    have hq₁ := (pair_mem_conditions D).mp hc₁
    have hq₂ := (pair_mem_conditions D).mp hc₂
    refine ⟨ZFSet.pair q₁ p₁, hc₁, ZFSet.pair q₂ p₂, hc₂, rfl,
      q₁, p₁, q₂, p₂, rfl, rfl, hle, ?_⟩
    exact (pair_mem_orderForcing D).mpr
      ⟨kpName_mem_pairNameBound D hq₁.1 hq₂.1, hq₁.2.1, hf⟩

theorem root_P : D.root ∈ P.P := E.generic.subset D.root_G

theorem rawPosetData_at {H : Set ZFSet.{u}} (hH : IsMGenericFilter P H)
    {p : ZFSet.{u}} (hp : p ∈ H) (hproot : P.le p D.root) :
    RawPosetData (valG H D.posetName) (valG H D.orderName) (valG H D.topName) :=
  D.root_forces hH (hH.upward hp (root_P D) hproot)

theorem val_mem_of_forcesMem {H : Set ZFSet.{u}} (hH : IsMGenericFilter P H)
    {p a b : ZFSet.{u}} (hp : p ∈ H) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (haN : IsPName P a) (hbN : IsPName P b) (hf : forcesMem P p a b) :
    valG H a ∈ valG H b :=
  (ZFCForcingTruth.UniformRepresentation.atomic_truth_mem
    (ZFCForcingTruth.ForcesInduction.uniformRepresentation P) hH ha hb haN hbN).mp
    ⟨p, hp, hf⟩

theorem exists_forcesMem_of_val_mem {H : Set ZFSet.{u}} (hH : IsMGenericFilter P H)
    {a b : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (haN : IsPName P a) (hbN : IsPName P b) (hv : valG H a ∈ valG H b) :
    ∃ p : ZFSet.{u}, p ∈ H ∧ forcesMem P p a b :=
  (ZFCForcingTruth.UniformRepresentation.atomic_truth_mem
    (ZFCForcingTruth.ForcesInduction.uniformRepresentation P) hH ha hb haN hbN).mpr hv

theorem root_forces_topName (hM : M.carrier.Countable) :
    forcesMem P D.root D.topName D.posetName := by
  apply forcesMem_of_forall_generic hM P (root_P D) D.topName_mem D.posetName_mem
    D.topName_name D.posetName_name
  intro H hH hpH
  exact (D.root_forces hH hpH).1

theorem top_mem_conditions (hM : M.carrier.Countable) :
    ZFSet.pair D.topName D.root ∈ conditions D := by
  exact (pair_mem_conditions D).mpr ⟨topName_mem_nameDomain D, root_P D,
    P.le_refl' (root_P D), root_forces_topName D hM⟩

/-- The genuine two-step iteration poset. -/
noncomputable def twoStepPoset (hM : M.carrier.Countable) : ForcingPoset M where
  P := conditions D
  P_mem := conditions_mem D
  leGraph := leGraph D
  leGraph_mem := leGraph_mem D
  leGraph_spec := by
    intro c d h
    rw [leGraph, ZFSet.mem_pairSep] at h
    obtain ⟨a, ha, b, hb, he, _⟩ := h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb⟩
  one := ZFSet.pair D.topName D.root
  one_mem := top_mem_conditions D hM
  le_refl := by
    intro z hz
    obtain ⟨q, p, rfl, hq, hp, hproot, hf⟩ := (mem_conditions_iff D).mp hz
    apply (pair_mem_leGraph D).mpr
    refine ⟨hz, hz, P.le_refl' hp, ?_⟩
    have hqM : q ∈ M.carrier := (name_of_mem_nameDomain D hq).1
    have hqN : IsPName P q := (name_of_mem_nameDomain D hq).2
    apply forcesMem_of_forall_generic hM P hp (kpName_mem hqM hqM) D.orderName_mem
      (isPName_kpName hqN hqN) D.orderName_name
    intro H hH hpH
    have hraw := rawPosetData_at D hH hpH hproot
    have hv := val_mem_of_forcesMem hH hpH hqM D.posetName_mem hqN
      D.posetName_name hf
    rw [ChoiceCheck.valG_kpName (ℙ := P) hH.one_mem q q]
    exact hraw.2.2.1 hv
  le_trans := by
    intro z₁ z₂ z₃ hz₁ hz₂ hz₃ h₁₂ h₂₃
    obtain ⟨q₁, p₁, rfl, hq₁, hp₁, hp₁root, hq₁f⟩ := (mem_conditions_iff D).mp hz₁
    obtain ⟨q₂, p₂, rfl, hq₂, hp₂, hp₂root, hq₂f⟩ := (mem_conditions_iff D).mp hz₂
    obtain ⟨q₃, p₃, rfl, hq₃, hp₃, hp₃root, hq₃f⟩ := (mem_conditions_iff D).mp hz₃
    have h₁₂' := (pair_mem_leGraph D).mp h₁₂
    have h₂₃' := (pair_mem_leGraph D).mp h₂₃
    have hp₁₂ : P.le p₁ p₂ := h₁₂'.2.2.1
    have hp₂₃ : P.le p₂ p₃ := h₂₃'.2.2.1
    have hp₁₃ : P.le p₁ p₃ := P.le_trans' hp₁ hp₂ hp₃ hp₁₂ hp₂₃
    have hf₁₂ : forcesMem P p₁ (kpName P q₁ q₂) D.orderName := h₁₂'.2.2.2
    have hf₂₃ : forcesMem P p₁ (kpName P q₂ q₃) D.orderName :=
      forcesMem_mono P hp₂ h₂₃'.2.2.2 hp₁ hp₁₂
    have hq₂f' : forcesMem P p₁ q₂ D.posetName :=
      forcesMem_mono P hp₂ hq₂f hp₁ hp₁₂
    have hq₃f' : forcesMem P p₁ q₃ D.posetName :=
      forcesMem_mono P hp₃ hq₃f hp₁ hp₁₃
    apply (pair_mem_leGraph D).mpr
    refine ⟨hz₁, hz₃, hp₁₃, ?_⟩
    have hq₁M := (name_of_mem_nameDomain D hq₁).1
    have hq₂M := (name_of_mem_nameDomain D hq₂).1
    have hq₃M := (name_of_mem_nameDomain D hq₃).1
    have hq₁N := (name_of_mem_nameDomain D hq₁).2
    have hq₂N := (name_of_mem_nameDomain D hq₂).2
    have hq₃N := (name_of_mem_nameDomain D hq₃).2
    apply forcesMem_of_forall_generic hM P hp₁ (kpName_mem hq₁M hq₃M) D.orderName_mem
      (isPName_kpName hq₁N hq₃N) D.orderName_name
    intro H hH hpH
    have hraw := rawPosetData_at D hH hpH hp₁root
    have hv₁ := val_mem_of_forcesMem hH hpH hq₁M D.posetName_mem hq₁N
      D.posetName_name hq₁f
    have hv₂ := val_mem_of_forcesMem hH hpH hq₂M D.posetName_mem hq₂N
      D.posetName_name hq₂f'
    have hv₃ := val_mem_of_forcesMem hH hpH hq₃M D.posetName_mem hq₃N
      D.posetName_name hq₃f'
    have hr₁₂ := val_mem_of_forcesMem hH hpH (kpName_mem hq₁M hq₂M)
      D.orderName_mem (isPName_kpName hq₁N hq₂N) D.orderName_name hf₁₂
    have hr₂₃ := val_mem_of_forcesMem hH hpH (kpName_mem hq₂M hq₃M)
      D.orderName_mem (isPName_kpName hq₂N hq₃N) D.orderName_name hf₂₃
    rw [ChoiceCheck.valG_kpName (ℙ := P) hH.one_mem q₁ q₂] at hr₁₂
    rw [ChoiceCheck.valG_kpName (ℙ := P) hH.one_mem q₂ q₃] at hr₂₃
    rw [ChoiceCheck.valG_kpName (ℙ := P) hH.one_mem q₁ q₃]
    exact hraw.2.2.2.1 hv₁ hv₂ hv₃ hr₁₂ hr₂₃
  one_le := by
    intro z hz
    obtain ⟨q, p, rfl, hq, hp, hproot, hf⟩ := (mem_conditions_iff D).mp hz
    apply (pair_mem_leGraph D).mpr
    refine ⟨hz, top_mem_conditions D hM, hproot, ?_⟩
    have hqM := (name_of_mem_nameDomain D hq).1
    have hqN := (name_of_mem_nameDomain D hq).2
    apply forcesMem_of_forall_generic hM P hp (kpName_mem hqM D.topName_mem)
      D.orderName_mem (isPName_kpName hqN D.topName_name) D.orderName_name
    intro H hH hpH
    have hraw := rawPosetData_at D hH hpH hproot
    have hv := val_mem_of_forcesMem hH hpH hqM D.posetName_mem hqN
      D.posetName_name hf
    rw [ChoiceCheck.valG_kpName (ℙ := P) hH.one_mem q D.topName]
    exact hraw.2.2.2.2 hv

/-- Every second-stage condition has a represented condition in the first
filter, below the chosen root. -/
theorem exists_name_condition_of_mem {x : ZFSet.{u}} (hx : x ∈ Q.P) :
    ∃ q p : ZFSet.{u}, q ∈ nameDomain D ∧ p ∈ G ∧ P.le p D.root ∧
      forcesMem P p q D.posetName ∧ valG G q = x := by
  have hx0 : x ∈ Q.P := hx
  rw [← D.posetName_val] at hx
  obtain ⟨q, r, hqr, hrG, hxq⟩ := mem_valG.mp hx
  have hqU : q ∈ nameDomain D := mem_nameDomain_of_pair D hqr
  have hqM := (name_of_mem_nameDomain D hqU).1
  have hqN := (name_of_mem_nameDomain D hqU).2
  have hv : valG G q ∈ valG G D.posetName := by
    rw [D.posetName_val, ← hxq]
    exact hx0
  obtain ⟨r', hr'G, hf⟩ := exists_forcesMem_of_val_mem E.generic hqM D.posetName_mem
    hqN D.posetName_name hv
  obtain ⟨p, hpG, hpr, hpr'⟩ := E.generic.compatible D.root_G hr'G
  have hpP := E.generic.subset hpG
  exact ⟨q, p, hqU, hpG, hpr, forcesMem_mono P (E.generic.subset hr'G) hf hpP hpr',
    hxq.symm⟩

/-- The literal filter composed from the two filters. -/
def twoStepFilter (H : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | ∃ q p : ZFSet.{u}, z = ZFSet.pair q p ∧ ZFSet.pair q p ∈ conditions D ∧
    p ∈ G ∧ valG G q ∈ H}

@[simp] theorem mem_twoStepFilter {H : Set ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ twoStepFilter D H ↔ ∃ q p : ZFSet.{u}, z = ZFSet.pair q p ∧
      ZFSet.pair q p ∈ conditions D ∧ p ∈ G ∧ valG G q ∈ H := Iff.rfl

theorem top_mem_twoStepFilter {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable) :
    ZFSet.pair D.topName D.root ∈ twoStepFilter D H := by
  refine ⟨D.topName, D.root, rfl, top_mem_conditions D hM, D.root_G, ?_⟩
  rw [D.topName_val]
  exact F.generic.one_mem

theorem twoStepFilter_upward {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable)
    {c d : ZFSet.{u}} (hc : c ∈ twoStepFilter D H)
    (hd : d ∈ (twoStepPoset D hM).P) (hcd : (twoStepPoset D hM).le c d) :
    d ∈ twoStepFilter D H := by
  obtain ⟨q, p, rfl, hcP, hpG, hvq⟩ := (mem_twoStepFilter D).mp hc
  obtain ⟨q', p', rfl, hq', hp', hp'root, hq'f⟩ := (mem_conditions_iff D).mp hd
  have hcd' := (pair_mem_leGraph D).mp hcd
  have hp'G : p' ∈ G := E.generic.upward hpG hp' hcd'.2.2.1
  have hvq' : valG G q' ∈ Q.P := by
    rw [← D.posetName_val]
    exact val_mem_of_forcesMem E.generic hp'G (name_of_mem_nameDomain D hq').1
      D.posetName_mem (name_of_mem_nameDomain D hq').2 D.posetName_name hq'f
  have hcq := (pair_mem_conditions D).mp hcP
  have hqM := (name_of_mem_nameDomain D hcq.1).1
  have hqN := (name_of_mem_nameDomain D hcq.1).2
  have hq'M := (name_of_mem_nameDomain D hq').1
  have hq'N := (name_of_mem_nameDomain D hq').2
  have hrel : Q.le (valG G q) (valG G q') := by
    change ZFSet.pair (valG G q) (valG G q') ∈ Q.leGraph
    rw [← D.orderName_val, ← ChoiceCheck.valG_kpName (ℙ := P) E.generic.one_mem q q']
    exact val_mem_of_forcesMem E.generic hpG (kpName_mem hqM hq'M)
      D.orderName_mem (isPName_kpName hqN hq'N) D.orderName_name hcd'.2.2.2
  exact ⟨q', p', rfl, hd, hp'G, F.generic.upward hvq hvq' hrel⟩

theorem twoStepFilter_compatible {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable)
    {c₁ c₂ : ZFSet.{u}} (hc₁ : c₁ ∈ twoStepFilter D H)
    (hc₂ : c₂ ∈ twoStepFilter D H) :
    ∃ d : ZFSet.{u}, d ∈ twoStepFilter D H ∧
      (twoStepPoset D hM).le d c₁ ∧ (twoStepPoset D hM).le d c₂ := by
  obtain ⟨q₁, p₁, rfl, hc₁P, hp₁G, hv₁⟩ := (mem_twoStepFilter D).mp hc₁
  obtain ⟨q₂, p₂, rfl, hc₂P, hp₂G, hv₂⟩ := (mem_twoStepFilter D).mp hc₂
  obtain ⟨x, hxH, hx₁, hx₂⟩ := F.generic.compatible hv₁ hv₂
  obtain ⟨q, p₀, hqU, hp₀G, hp₀root, hqf, hqx⟩ :=
    exists_name_condition_of_mem D (F.generic.subset hxH)
  have hqM := (name_of_mem_nameDomain D hqU).1
  have hqN := (name_of_mem_nameDomain D hqU).2
  have hq₁U := (pair_mem_conditions D).mp hc₁P |>.1
  have hq₂U := (pair_mem_conditions D).mp hc₂P |>.1
  have hq₁M := (name_of_mem_nameDomain D hq₁U).1
  have hq₂M := (name_of_mem_nameDomain D hq₂U).1
  have hq₁N := (name_of_mem_nameDomain D hq₁U).2
  have hq₂N := (name_of_mem_nameDomain D hq₂U).2
  have hr₁ : valG G (kpName P q q₁) ∈ valG G D.orderName := by
    rw [ChoiceCheck.valG_kpName (ℙ := P) E.generic.one_mem q q₁,
      D.orderName_val, hqx]
    exact hx₁
  have hr₂ : valG G (kpName P q q₂) ∈ valG G D.orderName := by
    rw [ChoiceCheck.valG_kpName (ℙ := P) E.generic.one_mem q q₂,
      D.orderName_val, hqx]
    exact hx₂
  obtain ⟨r₁, hr₁G, hf₁⟩ := exists_forcesMem_of_val_mem E.generic
    (kpName_mem hqM hq₁M) D.orderName_mem (isPName_kpName hqN hq₁N)
    D.orderName_name hr₁
  obtain ⟨r₂, hr₂G, hf₂⟩ := exists_forcesMem_of_val_mem E.generic
    (kpName_mem hqM hq₂M) D.orderName_mem (isPName_kpName hqN hq₂N)
    D.orderName_name hr₂
  obtain ⟨a, haG, ha₀, ha₁⟩ := E.generic.compatible hp₀G hp₁G
  obtain ⟨b, hbG, hba, hb₂⟩ := E.generic.compatible haG hp₂G
  obtain ⟨c, hcG, hcb, hcr₁⟩ := E.generic.compatible hbG hr₁G
  obtain ⟨p, hpG, hpc, hpr₂⟩ := E.generic.compatible hcG hr₂G
  have hpP := E.generic.subset hpG
  have hp₁' : P.le p p₁ := P.le_trans' hpP (E.generic.subset hcG)
    (E.generic.subset hp₁G) hpc (P.le_trans' (E.generic.subset hcG)
      (E.generic.subset hbG) (E.generic.subset hp₁G) hcb
      (P.le_trans' (E.generic.subset hbG) (E.generic.subset haG)
        (E.generic.subset hp₁G) hba ha₁))
  have hp₂' : P.le p p₂ := P.le_trans' hpP (E.generic.subset hcG)
    (E.generic.subset hp₂G) hpc (P.le_trans' (E.generic.subset hcG)
      (E.generic.subset hbG) (E.generic.subset hp₂G) hcb hb₂)
  have hpr₁ : P.le p r₁ := P.le_trans' hpP (E.generic.subset hcG)
    (E.generic.subset hr₁G) hpc hcr₁
  have hp₀ : P.le p p₀ := P.le_trans' hpP (E.generic.subset hcG)
    (E.generic.subset hp₀G) hpc (P.le_trans' (E.generic.subset hcG)
      (E.generic.subset hbG) (E.generic.subset hp₀G) hcb
      (P.le_trans' (E.generic.subset hbG) (E.generic.subset haG)
        (E.generic.subset hp₀G) hba ha₀))
  have hpf : forcesMem P p q D.posetName :=
    forcesMem_mono P (E.generic.subset hp₀G) hqf hpP hp₀
  have hcP : ZFSet.pair q p ∈ conditions D :=
    (pair_mem_conditions D).mpr ⟨hqU, hpP,
      P.le_trans' hpP (E.generic.subset hp₀G) (root_P D) hp₀ hp₀root, hpf⟩
  have hf₁' := forcesMem_mono P (E.generic.subset hr₁G) hf₁ hpP hpr₁
  have hf₂' := forcesMem_mono P (E.generic.subset hr₂G) hf₂ hpP hpr₂
  refine ⟨ZFSet.pair q p, ⟨q, p, rfl, hcP, hpG, hqx ▸ hxH⟩, ?_, ?_⟩
  · exact (pair_mem_leGraph D).mpr ⟨hcP, hc₁P, hp₁', hf₁'⟩
  · exact (pair_mem_leGraph D).mpr ⟨hcP, hc₂P, hp₂', hf₂'⟩

end TwoStepData

namespace InternalEvaluation

/-- Internal graph of name evaluation on any internal transitive domain. -/
theorem exists_valG_graph (N : ZFCTransModel.{u}) (A g : N.carrier)
    (hA : A.1.IsTransitive) :
    ∃ B F : N.carrier, ZFSet.IsFunc A.1 B.1 F.1 ∧
      ∀ x : ZFSet.{u}, x ∈ N.carrier → x ∈ A.1 →
        ZFSet.pair x (valG (ZFCForcingIteration.conditionSet g.1) x) ∈ F.1 := by
  obtain ⟨δ, hδord, f, hf, hA_mem⟩ := RankHierarchy.exists_memLevel N A
  let B₀ : N.carrier := ⟨RankHierarchy.levelValue N δ f,
    RankHierarchy.levelValue_mem N δ f⟩
  let δ' : N.carrier := RankHierarchy.succCarrier N δ
  let f' : N.carrier := RankHierarchy.extendHierarchy N δ f
  let B : N.carrier := ⟨RankHierarchy.levelValue N δ' f',
    RankHierarchy.levelValue_mem N δ' f'⟩
  have hclose : ∀ y : N.carrier, y.1 ⊆ B₀.1 → y.1 ∈ B.1 := by
    intro y hysub
    apply (RankHierarchy.mem_levelValue N).mpr
    refine ⟨y.2, δ.1, B₀.1, ?_, ?_, hysub⟩
    · exact ZFSet.mem_insert _ _
    · exact (RankHierarchy.mem_extendHierarchy N).mpr (Or.inl rfl)
  obtain ⟨F, hFfunc, hval⟩ := ZFCForcingIteration.Evaluation.exists_valG_graph_on
    N A B₀ g B δ f hδord hf rfl hA hA_mem hclose
  exact ⟨B, F, hFfunc, hval⟩

namespace ValueFormula

/-- Parameters are the condition set, filter object, and evaluation graph. -/
def body : setLanguage.BoundedFormula (Fin 3) 3 :=
  mem (bvar 2) (param 1) ⊓
    Architecture.pairMem (bvar 1) (bvar 2) (param 0) ⊓
    Architecture.pairMem (bvar 1) (bvar 0) (param 2)

def relation : setLanguage.BoundedFormula (Fin 3) 2 := body.ex

end ValueFormula

variable {N : ZFCTransModel.{u}}

theorem binaryRealize_valueFormula (D g F : N.carrier) (q x : N.carrier) :
    BinaryRealize N.carrier ValueFormula.relation ![D, g, F] x q ↔
      ∃ p : ZFSet.{u}, p ∈ g.1 ∧ ZFSet.pair q.1 p ∈ D.1 ∧
        ZFSet.pair q.1 x.1 ∈ F.1 := by
  let _ := carrierStructure N.carrier
  simp [ValueFormula.relation, ValueFormula.body, BinaryRealize,
    Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨⟨p, hpg, hpN, hpD⟩, hpF⟩
    exact ⟨p, hpg, hpD, hpF⟩
  · rintro ⟨p, hpg, hpD, hpF⟩
    have hpN : p ∈ N.carrier := N.transitive g.2 hpg
    exact ⟨⟨p, hpg, hpN, hpD⟩, hpF⟩

/-- Pairs of a name and its value arising from a set of conditions. -/
noncomputable def valuePairs (U X g D F : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun q x => ∃ p : ZFSet.{u}, p ∈ g ∧
    ZFSet.pair q p ∈ D ∧ ZFSet.pair q x ∈ F) U X

theorem valuePairs_mem {U X g D F : ZFSet.{u}}
    (hU : U ∈ N.carrier) (hX : X ∈ N.carrier) (hg : g ∈ N.carrier)
    (hD : D ∈ N.carrier) (hF : F ∈ N.carrier) : valuePairs U X g D F ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hU hX _ ValueFormula.relation ![⟨D, hD⟩, ⟨g, hg⟩, ⟨F, hF⟩]
  intro q x
  exact binaryRealize_valueFormula ⟨D, hD⟩ ⟨g, hg⟩ ⟨F, hF⟩ q x

@[simp] theorem pair_mem_valuePairs {U X g D F q x : ZFSet.{u}} :
    ZFSet.pair q x ∈ valuePairs U X g D F ↔ q ∈ U ∧ x ∈ X ∧
      ∃ p : ZFSet.{u}, p ∈ g ∧ ZFSet.pair q p ∈ D ∧ ZFSet.pair q x ∈ F := by
  rw [valuePairs, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, ha, b, hb, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨q, ha, x, hb, rfl, h⟩

/-- The image of the second coordinates of conditions under name evaluation. -/
noncomputable def valueImage (U X g D F : ZFSet.{u}) : ZFSet.{u} :=
  ZFCForcingIteration.secondProjection U X (valuePairs U X g D F)

theorem valueImage_mem {U X g D F : ZFSet.{u}}
    (hU : U ∈ N.carrier) (hX : X ∈ N.carrier) (hg : g ∈ N.carrier)
    (hD : D ∈ N.carrier) (hF : F ∈ N.carrier) : valueImage U X g D F ∈ N.carrier :=
  ZFCForcingIteration.secondProjection_mem hU hX (valuePairs_mem hU hX hg hD hF)

@[simp] theorem mem_valueImage {U X g D F x : ZFSet.{u}} :
    x ∈ valueImage U X g D F ↔ x ∈ X ∧ ∃ q p : ZFSet.{u}, q ∈ U ∧ p ∈ g ∧
      ZFSet.pair q p ∈ D ∧ ZFSet.pair q x ∈ F := by
  rw [valueImage, ZFCForcingIteration.mem_secondProjection]
  constructor
  · rintro ⟨hx, q, hq, hp⟩
    obtain ⟨_, _, p, hpg, hpD, hpF⟩ := pair_mem_valuePairs.mp hp
    exact ⟨hx, q, p, hq, hpg, hpD, hpF⟩
  · rintro ⟨hx, q, p, hq, hpg, hpD, hpF⟩
    exact ⟨hx, q, hq, pair_mem_valuePairs.mpr ⟨hq, hx, p, hpg, hpD, hpF⟩⟩

namespace FilterFormula

/-- Parameters are the first filter, second filter, and evaluation graph. -/
def body : setLanguage.BoundedFormula (Fin 3) 3 :=
  mem (bvar 0) (param 0) ⊓ mem (bvar 2) (param 1) ⊓
    Architecture.pairMem (bvar 1) (bvar 2) (param 2)

def relation : setLanguage.BoundedFormula (Fin 3) 2 := body.ex

end FilterFormula

theorem binaryRealize_filterFormula (g h F : N.carrier) (q p : N.carrier) :
    BinaryRealize N.carrier FilterFormula.relation ![g, h, F] p q ↔
      p.1 ∈ g.1 ∧ ∃ x : ZFSet.{u}, x ∈ h.1 ∧ ZFSet.pair q.1 x ∈ F.1 := by
  let _ := carrierStructure N.carrier
  simp [FilterFormula.relation, FilterFormula.body, BinaryRealize,
    Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨x, ⟨hpg, hxh⟩, hxN, hpF⟩
    exact ⟨hpg, x, hxh, hpF⟩
  · rintro ⟨hpg, x, hxh, hpF⟩
    have hxN : x ∈ N.carrier := N.transitive h.2 hxh
    exact ⟨x, ⟨hpg, hxh⟩, hxN, hpF⟩

/-- Name/condition pairs whose first condition is in `g` and whose value is in
`h`, as read off an evaluation graph. -/
noncomputable def filterPairs (U A g h F : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun q p => p ∈ g ∧ ∃ x : ZFSet.{u}, x ∈ h ∧
    ZFSet.pair q x ∈ F) U A

theorem filterPairs_mem {U A g h F : ZFSet.{u}}
    (hU : U ∈ N.carrier) (hA : A ∈ N.carrier) (hg : g ∈ N.carrier)
    (hh : h ∈ N.carrier) (hF : F ∈ N.carrier) : filterPairs U A g h F ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hU hA _ FilterFormula.relation ![⟨g, hg⟩, ⟨h, hh⟩, ⟨F, hF⟩]
  intro q p
  exact binaryRealize_filterFormula ⟨g, hg⟩ ⟨h, hh⟩ ⟨F, hF⟩ q p

@[simp] theorem pair_mem_filterPairs {U A g h F q p : ZFSet.{u}} :
    ZFSet.pair q p ∈ filterPairs U A g h F ↔ q ∈ U ∧ p ∈ A ∧ p ∈ g ∧
      ∃ x : ZFSet.{u}, x ∈ h ∧ ZFSet.pair q x ∈ F := by
  rw [filterPairs, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, ha, b, hb, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨q, ha, p, hb, rfl, h⟩

theorem value_eq_of_pair {N : ZFCTransModel.{u}} {A B ev g : N.carrier}
    {q x : ZFSet.{u}} (hfunc : ZFSet.IsFunc A.1 B.1 ev.1)
    (hev : ∀ z : ZFSet.{u}, z ∈ N.carrier → z ∈ A.1 →
      ZFSet.pair z (valG (ZFCForcingIteration.conditionSet g.1) z) ∈ ev.1)
    (hqN : q ∈ N.carrier) (hqA : q ∈ A.1) (hqev : ZFSet.pair q x ∈ ev.1) :
    x = valG (ZFCForcingIteration.conditionSet g.1) q := by
  obtain ⟨y, hy, huniq⟩ := hfunc.2 q hqA
  have hqcanonical := hev q hqN hqA
  exact (huniq x hqev).trans (huniq _ hqcanonical).symm

/-- Separation by membership in another internal set. -/
theorem memSep_mem {N : ZFCTransModel.{u}} {A T : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hT : T ∈ N.carrier) :
    ZFSet.sep (fun z => z ∈ T) A ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hA _
    (SetFormula.mem (bvar 0) (param 0)) ![⟨T, hT⟩]
  intro z hz
  rfl

end InternalEvaluation

namespace TwoStepData

open ChoiceCheck

variable {M : ZFCTransModel.{u}} {P : ForcingPoset M} {G : Set ZFSet.{u}}
  {E : PNameGenericExtension P G} {Q : ForcingPoset E.toZFCTransModel}
  (D : TwoStepData P E Q)

/-- The composite filter meets every ground-model dense set. -/
theorem twoStepFilter_dense {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable)
    {S : ZFSet.{u}} (hSM : S ∈ M.carrier) (hS : IsDenseIn (twoStepPoset D hM) S) :
    ∃ c : ZFSet.{u}, c ∈ S ∧ c ∈ twoStepFilter D H := by
  let R := twoStepPoset D hM
  let U := nameDomain D
  let g := filterObject P G
  have hUM : U ∈ M.carrier := nameDomain_mem D
  have hUN : U ∈ E.toZFCTransModel.carrier := E.ext_toModel hUM
  have hgN : g ∈ E.toZFCTransModel.carrier := filterObject_mem_model
  let good : ZFSet.{u} := ZFSet.sep (fun d => d ∈ R.P) S
  have hgoodM : good ∈ M.carrier := by
    apply ZFCForcingTheorem.sep_mem_of_unaryRealize hSM _
      (SetFormula.mem (bvar 0) (param 0)) ![⟨R.P, R.P_mem⟩]
    intro z hz
    rfl
  have hgood : IsDenseIn R good := by
    intro c hc
    obtain ⟨d, hdP, hdS, hdc⟩ := hS c hc
    exact ⟨d, hdP, ZFSet.mem_sep.mpr ⟨hdS, hdP⟩, hdc⟩
  let A : E.toZFCTransModel.carrier :=
    ⟨InternalNames.internalTransitiveClosure E.toZFCTransModel U hUN,
      InternalNames.internalTransitiveClosure_carrier E.toZFCTransModel U hUN⟩
  have hA : A.1.IsTransitive :=
    InternalNames.isTransitive_internalTransitiveClosure E.toZFCTransModel U hUN
  have hUA : U ∈ A.1 := InternalNames.mem_internalTransitiveClosure
    E.toZFCTransModel U hUN
  obtain ⟨B, ev, hevfunc, hev⟩ := InternalEvaluation.exists_valG_graph
    E.toZFCTransModel A ⟨g, hgN⟩ hA
  let D₂ : ZFSet.{u} := InternalEvaluation.valueImage U Q.P g good ev.1
  have hD₂M : D₂ ∈ E.toZFCTransModel.carrier :=
    InternalEvaluation.valueImage_mem hUN Q.P_mem hgN (E.ext_toModel hgoodM) ev.2
  have hD₂ : IsDenseIn Q D₂ := by
    intro x₀ hx₀
    obtain ⟨q₀, p₀, hq₀U, hp₀G, hp₀root, hq₀f, hq₀x⟩ :=
      exists_name_condition_of_mem D hx₀
    have hp₀P := E.generic.subset hp₀G
    have hq₀M := (name_of_mem_nameDomain D hq₀U).1
    have hq₀N := (name_of_mem_nameDomain D hq₀U).2
    have hc₀ : ZFSet.pair q₀ p₀ ∈ R.P :=
      (pair_mem_conditions D).mpr ⟨hq₀U, hp₀P, hp₀root, hq₀f⟩
    let below : ZFSet.{u} := ZFSet.sep (fun d => R.le d (ZFSet.pair q₀ p₀)) good
    have hbelowM : below ∈ M.carrier := by
      apply ZFCForcingTheorem.sep_mem_of_unaryRealize hgoodM _
        (Architecture.pairMem (bvar 0) (param 0) (param 1))
        ![⟨ZFSet.pair q₀ p₀, kuratowskiPair_mem M hq₀M (P.mem_carrier hp₀P)⟩,
          ⟨R.leGraph, R.leGraph_mem⟩]
      intro z hz
      simp [UnaryRealize, Architecture.realize_pairMem M.transitive M.pair_mem,
        ForcingPoset.le]
    let firsts : ZFSet.{u} := ZFCForcingIteration.secondProjection U P.P below
    have hfirstsM : firsts ∈ M.carrier :=
      ZFCForcingIteration.secondProjection_mem hUM P.P_mem hbelowM
    have hfirstsDense : ∀ r : ZFSet.{u}, r ∈ P.P → P.le r p₀ →
        ∃ s : ZFSet.{u}, s ∈ P.P ∧ P.le s r ∧ s ∈ firsts := by
      intro r hrP hpr
      have hqr : ZFSet.pair q₀ r ∈ R.P :=
        (pair_mem_conditions D).mpr ⟨hq₀U, hrP,
          P.le_trans' hrP hp₀P (root_P D) hpr hp₀root,
          forcesMem_mono P hp₀P hq₀f hrP hpr⟩
      have hself : R.le (ZFSet.pair q₀ r) (ZFSet.pair q₀ r) := R.le_refl hqr
      have hfr := (pair_mem_leGraph D).mp hself |>.2.2.2
      have hcr : R.le (ZFSet.pair q₀ r) (ZFSet.pair q₀ p₀) :=
        (pair_mem_leGraph D).mpr ⟨hqr, hc₀, hpr, hfr⟩
      obtain ⟨d, hdP, hdGood, hdr⟩ := hgood (ZFSet.pair q₀ r) hqr
      have hd0 : R.le d (ZFSet.pair q₀ p₀) := R.le_trans hdP hqr hc₀ hdr hcr
      have hdBelow : d ∈ below := ZFSet.mem_sep.mpr ⟨hdGood, hd0⟩
      obtain ⟨q₁, p₁, rfl, hq₁U, hp₁P, hp₁root, hq₁f⟩ :=
        (mem_conditions_iff D).mp hdP
      have hp₁r : P.le p₁ r := (pair_mem_leGraph D).mp hdr |>.2.2.1
      refine ⟨p₁, hp₁P, hp₁r, ?_⟩
      exact ZFCForcingIteration.mem_secondProjection.mpr
        ⟨hp₁P, q₁, hq₁U, hdBelow⟩
    obtain ⟨p₁, hp₁G, hp₁First⟩ := Architecture.exists_mem_of_denseBelow_internal
      E.generic hp₀G hfirstsM hfirstsDense
    obtain ⟨hp₁P, q₁, hq₁U, hq₁Below⟩ :=
      ZFCForcingIteration.mem_secondProjection.mp hp₁First
    have hq₁Good := (ZFSet.mem_sep.mp hq₁Below).1
    have hq₁le := (ZFSet.mem_sep.mp hq₁Below).2
    have hq₁P := (ZFSet.mem_sep.mp hq₁Good).2
    obtain ⟨a₁, b₁, he₁, ha₁U, hb₁P, hb₁root, hb₁f⟩ :=
      (mem_conditions_iff D).mp hq₁P
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    have hq₁M := (name_of_mem_nameDomain D hq₁U).1
    have hq₁N := (name_of_mem_nameDomain D hq₁U).2
    have hq₁A : q₁ ∈ A.1 := (hA U hUA) hq₁U
    have hq₁ev : ZFSet.pair q₁ (valG G q₁) ∈ ev.1 := by
      rw [← ZFCForcingIteration.valG_conditionSet_filterObject E.generic hq₁N]
      exact hev q₁ (E.ext_toModel hq₁M) hq₁A
    have hq₁Q : valG G q₁ ∈ Q.P := by
      rw [← D.posetName_val]
      exact val_mem_of_forcesMem E.generic hp₁G hq₁M D.posetName_mem hq₁N
        D.posetName_name hb₁f
    have hq₁D₂ : valG G q₁ ∈ D₂ := by
      apply InternalEvaluation.mem_valueImage.mpr
      refine ⟨hq₁Q, q₁, p₁, hq₁U, ?_, hq₁Good, hq₁ev⟩
      exact (mem_filterObject_iff P E.generic.one_mem).mpr ⟨hp₁P, hp₁G⟩
    have hrel : Q.le (valG G q₁) x₀ := by
      change ZFSet.pair (valG G q₁) x₀ ∈ Q.leGraph
      rw [← D.orderName_val, ← hq₀x,
      ← ChoiceCheck.valG_kpName (ℙ := P) E.generic.one_mem q₁ q₀]
      exact val_mem_of_forcesMem E.generic hp₁G (kpName_mem hq₁M hq₀M)
        D.orderName_mem (isPName_kpName hq₁N hq₀N) D.orderName_name
        ((pair_mem_leGraph D).mp hq₁le).2.2.2
    exact ⟨valG G q₁, hq₁Q, hq₁D₂, hrel⟩
  obtain ⟨x, hxD₂, hxH⟩ := F.generic.dense D₂ hD₂M hD₂
  obtain ⟨hxQ, q, p, hqU, hpg, hpGood, hqev⟩ :=
    InternalEvaluation.mem_valueImage.mp hxD₂
  have hpG : p ∈ G := (mem_filterObject_iff P E.generic.one_mem).mp hpg |>.2
  have hpP : ZFSet.pair q p ∈ R.P := (ZFSet.mem_sep.mp hpGood).2
  have hpS : ZFSet.pair q p ∈ S := (ZFSet.mem_sep.mp hpGood).1
  have hqM := (name_of_mem_nameDomain D hqU).1
  have hqN := (name_of_mem_nameDomain D hqU).2
  have hqA : q ∈ A.1 := (hA U hUA) hqU
  obtain ⟨y, hy, huniq⟩ := hevfunc.2 q hqA
  have hqcanonical : ZFSet.pair q (valG (ZFCForcingIteration.conditionSet g) q) ∈ ev.1 :=
    hev q (E.ext_toModel hqM) hqA
  have hxval : x = valG (ZFCForcingIteration.conditionSet g) q :=
    (huniq x hqev).trans (huniq _ hqcanonical).symm
  rw [ZFCForcingIteration.valG_conditionSet_filterObject E.generic hqN] at hxval
  refine ⟨ZFSet.pair q p, hpS, q, p, rfl, hpP, hpG, ?_⟩
  rw [← hxval]
  exact hxH

/-- Genericity of the literal composite filter. -/
theorem twoStepFilter_generic {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable) :
    IsMGenericFilter (twoStepPoset D hM) (twoStepFilter D H) where
  one_mem := top_mem_twoStepFilter D F hM
  subset := by
    intro c hc
    obtain ⟨q, p, rfl, hcP, hpG, hv⟩ := (mem_twoStepFilter D).mp hc
    exact hcP
  upward := fun hc hd hcd => twoStepFilter_upward D F hM hc hd hcd
  compatible := fun hc₁ hc₂ => twoStepFilter_compatible D F hM hc₁ hc₂
  dense := fun S hSM hS => twoStepFilter_dense D F hM hSM hS

/-- Recover the first filter object internally from the composite filter. -/
theorem firstFilterObject_mem_of_composite {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable)
    (L : ZFCTransModel.{u}) (hML : M.carrier ⊆ L.carrier)
    (hj : filterObject (twoStepPoset D hM) (twoStepFilter D H) ∈ L.carrier) :
    filterObject P G ∈ L.carrier := by
  let R := twoStepPoset D hM
  let J := twoStepFilter D H
  have hJ : IsMGenericFilter R J := twoStepFilter_generic D F hM
  let U := nameDomain D
  let j := filterObject R J
  let g₀ := ZFCForcingIteration.secondProjection U P.P j
  have hg₀ : g₀ ∈ L.carrier :=
    ZFCForcingIteration.secondProjection_mem (hML (nameDomain_mem D))
      (hML P.P_mem) hj
  let up := ZFSet.pairSep (fun r p => P.le r p) g₀ P.P
  have hup : up ∈ L.carrier := by
    apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
      hg₀ (hML P.P_mem) _ (Architecture.pairMem (bvar 1) (bvar 0) (param 0))
      ![⟨P.leGraph, hML P.leGraph_mem⟩]
    intro r p
    let _ := carrierStructure L.carrier
    simp [BinaryRealize, Architecture.realize_pairMem L.transitive L.pair_mem,
      ForcingPoset.le]
  have hup_mem {r p : ZFSet.{u}} : ZFSet.pair r p ∈ up ↔
      r ∈ g₀ ∧ p ∈ P.P ∧ P.le r p := by
    change ZFSet.pair r p ∈ ZFSet.pairSep (fun r p => P.le r p) g₀ P.P ↔ _
    rw [ZFSet.mem_pairSep]
    constructor
    · rintro ⟨a, ha, b, hb, he, h⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨ha, hb, h⟩
    · rintro ⟨ha, hb, h⟩
      exact ⟨r, ha, p, hb, rfl, h⟩
  let recovered := ZFCForcingIteration.secondProjection g₀ P.P up
  have hrecovered : recovered ∈ L.carrier :=
    ZFCForcingIteration.secondProjection_mem hg₀ (hML P.P_mem) hup
  have hrec {p : ZFSet.{u}} : p ∈ recovered ↔
      p ∈ P.P ∧ ∃ r : ZFSet.{u}, r ∈ g₀ ∧ P.le r p := by
    change p ∈ ZFCForcingIteration.secondProjection g₀ P.P up ↔ _
    rw [ZFCForcingIteration.mem_secondProjection]
    constructor
    · rintro ⟨hp, r, hr, hpup⟩
      exact ⟨hp, r, hr, (hup_mem.mp hpup).2.2⟩
    · rintro ⟨hp, r, hr, hle⟩
      exact ⟨hp, r, hr, hup_mem.mpr ⟨hr, hp, hle⟩⟩
  have heq : recovered = filterObject P G := by
    apply ZFSet.ext
    intro p
    rw [hrec, mem_filterObject_iff P E.generic.one_mem]
    constructor
    · rintro ⟨hpP, r, hr₀, hle⟩
      obtain ⟨hrP, q, hqU, hqj⟩ := ZFCForcingIteration.mem_secondProjection.mp hr₀
      have hqJ := (mem_filterObject_iff R hJ.one_mem).mp hqj |>.2
      obtain ⟨q', p', he, hcP, hrG, hv⟩ := (mem_twoStepFilter D).mp hqJ
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨hpP, E.generic.upward hrG hpP hle⟩
    · rintro ⟨hpP, hpG⟩
      obtain ⟨r, hrG, hrp, hrr⟩ := E.generic.compatible hpG D.root_G
      have hrP := E.generic.subset hrG
      have htopf : forcesMem P r D.topName D.posetName :=
        forcesMem_mono P (root_P D) (root_forces_topName D hM) hrP hrr
      have hdP : ZFSet.pair D.topName r ∈ R.P :=
        (pair_mem_conditions D).mpr ⟨topName_mem_nameDomain D, hrP, hrr, htopf⟩
      have hdJ : ZFSet.pair D.topName r ∈ J := by
        refine ⟨D.topName, r, rfl, hdP, hrG, ?_⟩
        rw [D.topName_val]
        exact F.generic.one_mem
      have hdj : ZFSet.pair D.topName r ∈ j :=
        (mem_filterObject_iff R hJ.one_mem).mpr ⟨hdP, hdJ⟩
      have hr₀ : r ∈ g₀ := ZFCForcingIteration.mem_secondProjection.mpr
        ⟨hrP, D.topName, topName_mem_nameDomain D, hdj⟩
      exact ⟨hpP, r, hr₀, hrp⟩
  rw [← heq]
  exact hrecovered

/-- Recover the second filter object internally from the composite filter. -/
theorem secondFilterObject_mem_of_composite {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable)
    (L : ZFCTransModel.{u}) (hML : M.carrier ⊆ L.carrier)
    (hNL : E.toZFCTransModel.carrier ⊆ L.carrier)
    (hg : filterObject P G ∈ L.carrier)
    (hj : filterObject (twoStepPoset D hM) (twoStepFilter D H) ∈ L.carrier) :
    filterObject Q H ∈ L.carrier := by
  let R := twoStepPoset D hM
  let J := twoStepFilter D H
  have hJ : IsMGenericFilter R J := twoStepFilter_generic D F hM
  let U := nameDomain D
  let g := filterObject P G
  let j := filterObject R J
  have hUL : U ∈ L.carrier := hML (nameDomain_mem D)
  let A : L.carrier := ⟨InternalNames.internalTransitiveClosure L U hUL,
    InternalNames.internalTransitiveClosure_carrier L U hUL⟩
  have hA : A.1.IsTransitive :=
    InternalNames.isTransitive_internalTransitiveClosure L U hUL
  have hUA : U ∈ A.1 := InternalNames.mem_internalTransitiveClosure L U hUL
  obtain ⟨B, ev, hevfunc, hev⟩ := InternalEvaluation.exists_valG_graph L A ⟨g, hg⟩ hA
  let recovered := InternalEvaluation.valueImage U Q.P g j ev.1
  have hrecovered : recovered ∈ L.carrier :=
    InternalEvaluation.valueImage_mem hUL (hNL Q.P_mem) hg hj ev.2
  have heq : recovered = filterObject Q H := by
    apply ZFSet.ext
    intro x
    change (x ∈ InternalEvaluation.valueImage U Q.P g j ev.1) ↔
      x ∈ filterObject Q H
    rw [mem_filterObject_iff Q F.generic.one_mem]
    constructor
    · intro hx
      obtain ⟨hxQ, q, p, hqU, hpg, hpj, hqev⟩ :=
        InternalEvaluation.mem_valueImage.mp hx
      have hpG := (mem_filterObject_iff P E.generic.one_mem).mp hpg |>.2
      have hpJ := (mem_filterObject_iff R hJ.one_mem).mp hpj |>.2
      obtain ⟨q', p', he, hcP, hp'G, hvq⟩ := (mem_twoStepFilter D).mp hpJ
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      have hqM := (name_of_mem_nameDomain D hqU).1
      have hqN := (name_of_mem_nameDomain D hqU).2
      have hqA : q ∈ A.1 := (hA U hUA) hqU
      have hxval := InternalEvaluation.value_eq_of_pair hevfunc hev (hML hqM) hqA hqev
      rw [ZFCForcingIteration.valG_conditionSet_filterObject E.generic hqN] at hxval
      refine ⟨hxQ, ?_⟩
      rw [hxval]
      exact hvq
    · rintro ⟨hxQ, hxH⟩
      obtain ⟨q, p, hqU, hpG, hproot, hf, hqx⟩ :=
        exists_name_condition_of_mem D hxQ
      have hpP := E.generic.subset hpG
      have hcP : ZFSet.pair q p ∈ R.P :=
        (pair_mem_conditions D).mpr ⟨hqU, hpP, hproot, hf⟩
      have hcJ : ZFSet.pair q p ∈ J := by
        refine ⟨q, p, rfl, hcP, hpG, ?_⟩
        rw [hqx]
        exact hxH
      have hcj : ZFSet.pair q p ∈ j :=
        (mem_filterObject_iff R hJ.one_mem).mpr ⟨hcP, hcJ⟩
      have hqM := (name_of_mem_nameDomain D hqU).1
      have hqN := (name_of_mem_nameDomain D hqU).2
      have hqA : q ∈ A.1 := (hA U hUA) hqU
      apply InternalEvaluation.mem_valueImage.mpr
      refine ⟨hxQ, q, p, hqU, ?_, hcj, ?_⟩
      · exact (mem_filterObject_iff P E.generic.one_mem).mpr ⟨hpP, hpG⟩
      · rw [← hqx, ← ZFCForcingIteration.valG_conditionSet_filterObject E.generic hqN]
        exact hev q (hML hqM) hqA
  rw [← heq]
  exact hrecovered

/-- Reconstruct the composite filter object inside the second extension. -/
theorem compositeFilterObject_mem_final {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable) :
    filterObject (twoStepPoset D hM) (twoStepFilter D H) ∈
      F.toZFCTransModel.carrier := by
  let K := F.toZFCTransModel
  let R := twoStepPoset D hM
  let J := twoStepFilter D H
  have hJ : IsMGenericFilter R J := twoStepFilter_generic D F hM
  let U := nameDomain D
  let g := filterObject P G
  let h := filterObject Q H
  let j := filterObject R J
  have hMK : M.carrier ⊆ K.carrier := fun _ hx => F.ext_toModel (E.ext_toModel hx)
  have hgK : g ∈ K.carrier := F.ext_toModel (filterObject_mem_model (E := E))
  have hhK : h ∈ K.carrier := filterObject_mem_model (E := F)
  have hUK : U ∈ K.carrier := hMK (nameDomain_mem D)
  let A : K.carrier := ⟨InternalNames.internalTransitiveClosure K U hUK,
    InternalNames.internalTransitiveClosure_carrier K U hUK⟩
  have hA : A.1.IsTransitive :=
    InternalNames.isTransitive_internalTransitiveClosure K U hUK
  have hUA : U ∈ A.1 := InternalNames.mem_internalTransitiveClosure K U hUK
  obtain ⟨B, ev, hevfunc, hev⟩ := InternalEvaluation.exists_valG_graph K A ⟨g, hgK⟩ hA
  let T := InternalEvaluation.filterPairs U P.P g h ev.1
  have hT : T ∈ K.carrier := InternalEvaluation.filterPairs_mem hUK (hMK P.P_mem)
    hgK hhK ev.2
  let recovered := ZFSet.sep (fun c => c ∈ T) R.P
  have hrecovered : recovered ∈ K.carrier :=
    InternalEvaluation.memSep_mem (hMK R.P_mem) hT
  have heq : recovered = j := by
    apply ZFSet.ext
    intro c
    change (c ∈ ZFSet.sep (fun c => c ∈ T) R.P) ↔ c ∈ filterObject R J
    rw [ZFSet.mem_sep, mem_filterObject_iff R hJ.one_mem]
    constructor
    · rintro ⟨hcP, hcT⟩
      obtain ⟨q, p, rfl, hqU, hpP, hproot, hf⟩ := (mem_conditions_iff D).mp hcP
      obtain ⟨hqU', hpP', hpg, x, hxh, hqev⟩ :=
        InternalEvaluation.pair_mem_filterPairs.mp hcT
      have hpG := (mem_filterObject_iff P E.generic.one_mem).mp hpg |>.2
      have hqM := (name_of_mem_nameDomain D hqU).1
      have hqN := (name_of_mem_nameDomain D hqU).2
      have hqA : q ∈ A.1 := (hA U hUA) hqU
      have hxval := InternalEvaluation.value_eq_of_pair hevfunc hev (hMK hqM) hqA hqev
      rw [ZFCForcingIteration.valG_conditionSet_filterObject E.generic hqN] at hxval
      have hxH := (mem_filterObject_iff Q F.generic.one_mem).mp hxh |>.2
      refine ⟨hcP, q, p, rfl, hcP, hpG, ?_⟩
      rw [← hxval]
      exact hxH
    · rintro ⟨hcP, hcJ⟩
      obtain ⟨q, p, rfl, hcP', hpG, hvq⟩ := (mem_twoStepFilter D).mp hcJ
      have hcq := (pair_mem_conditions D).mp hcP
      have hqU := hcq.1
      have hpP := hcq.2.1
      have hf := hcq.2.2.2
      have hqM := (name_of_mem_nameDomain D hqU).1
      have hqN := (name_of_mem_nameDomain D hqU).2
      have hqA : q ∈ A.1 := (hA U hUA) hqU
      refine ⟨hcP, ?_⟩
      apply InternalEvaluation.pair_mem_filterPairs.mpr
      refine ⟨hqU, hpP, (mem_filterObject_iff P E.generic.one_mem).mpr ⟨hpP, hpG⟩,
        valG G q, ?_, ?_⟩
      · apply (mem_filterObject_iff Q F.generic.one_mem).mpr
        refine ⟨?_, hvq⟩
        rw [← D.posetName_val]
        exact val_mem_of_forcesMem E.generic hpG hqM D.posetName_mem hqN
          D.posetName_name hf
      · rw [← ZFCForcingIteration.valG_conditionSet_filterObject E.generic hqN]
        exact hev q (hMK hqM) hqA
  change j ∈ K.carrier
  rw [← heq]
  exact hrecovered

/-- The canonical packaged extension by the composite generic filter. -/
theorem genericExtension {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable) :
    PNameGenericExtension (twoStepPoset D hM) (twoStepFilter D H) :=
  ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M (twoStepPoset D hM))
    (twoStepFilter_generic D F hM)

/-- The one-step carrier of the iteration is exactly the two-step carrier. -/
theorem genericExtension_eq_final {H : Set ZFSet.{u}}
    (F : PNameGenericExtension Q H) (hM : M.carrier.Countable) :
    (genericExtension D F hM).toZFCTransModel = F.toZFCTransModel := by
  let R := twoStepPoset D hM
  let J := twoStepFilter D H
  let L := genericExtension D F hM
  have hJ : IsMGenericFilter R J := twoStepFilter_generic D F hM
  have hML : M.carrier ⊆ L.toZFCTransModel.carrier := L.ext_toModel
  have hjL : filterObject R J ∈ L.toZFCTransModel.carrier := filterObject_mem_model (E := L)
  have hgL : filterObject P G ∈ L.toZFCTransModel.carrier :=
    firstFilterObject_mem_of_composite D F hM L.toZFCTransModel hML hjL
  have hNL : E.toZFCTransModel.carrier ⊆ L.toZFCTransModel.carrier :=
    ZFCForcingIteration.mgCarrier_subset_of_filterObject_mem hML E.generic hgL
  have hhL : filterObject Q H ∈ L.toZFCTransModel.carrier :=
    secondFilterObject_mem_of_composite D F hM L.toZFCTransModel hML hNL hgL hjL
  have hKL : F.toZFCTransModel.carrier ⊆ L.toZFCTransModel.carrier :=
    ZFCForcingIteration.mgCarrier_subset_of_filterObject_mem hNL F.generic hhL
  have hMK : M.carrier ⊆ F.toZFCTransModel.carrier :=
    fun _ hx => F.ext_toModel (E.ext_toModel hx)
  have hjK : filterObject R J ∈ F.toZFCTransModel.carrier :=
    compositeFilterObject_mem_final D F hM
  have hLK : L.toZFCTransModel.carrier ⊆ F.toZFCTransModel.carrier :=
    ZFCForcingIteration.mgCarrier_subset_of_filterObject_mem hMK hJ hjK
  apply zfcTransModel_ext
  exact Set.Subset.antisymm hLK hKL

end TwoStepData

/-- Genuine composition of two arbitrary forcing extensions over a countable
transitive ZFC model. -/
theorem two_step_iteration_trans {M N K : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hMN : ForcingExtends M N)
    (hNK : ForcingExtends N K) : ForcingExtends M K := by
  obtain ⟨P, G, E, rfl⟩ := hMN
  obtain ⟨Q, H, F, rfl⟩ := hNK
  let D := twoStepData E Q
  let L := TwoStepData.genericExtension D F hM
  have hExt : ForcingExtends M L.toZFCTransModel :=
    ⟨TwoStepData.twoStepPoset D hM, TwoStepData.twoStepFilter D H, L, rfl⟩
  rwa [TwoStepData.genericExtension_eq_final D F hM] at hExt

/-- Every first-order sentence frame on countable CTMs is transitive. -/
theorem sentenceForcingFrame_isTransitive {α : Type (u + 1)}
    (σ : α → ForcingModalHL.SetSentence) : IsTransitive (sentenceForcingFrame σ) := by
  intro M N K hMN hNK
  exact two_step_iteration_trans M.2 hMN hNK

/-- S4.2 soundness on the CTM sentence frame needs only the `.2` scheme;
transitivity is now supplied by genuine iteration. -/
theorem ctm_sentence_s42_soundness_of_twoLaw
    (htwo : CTMFirstOrderForcingTwoLaw.{u})
    {α : Type (u + 1)} {φ : ModalFormula α} (hφ : S42Derivable φ)
    (σ : α → ForcingModalHL.SetSentence) (M : CTM.{u}) :
    Satisfies (sentenceForcingFrame σ) M φ := by
  apply s42_soundness_of_axiomSemantics (sentenceForcingFrame σ) ?_ hφ M
  exact {
    refl := fun N => ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1
    trans := sentenceForcingFrame_isTransitive σ
    two := fun ψ N => htwo σ ψ N }

#print axioms TwoStepData.twoStepPoset
#print axioms TwoStepData.twoStepFilter_generic
#print axioms TwoStepData.genericExtension_eq_final
#print axioms two_step_iteration_trans
#print axioms sentenceForcingFrame_isTransitive
#print axioms ctm_sentence_s42_soundness_of_twoLaw

end ZFCForcingIteration.General
