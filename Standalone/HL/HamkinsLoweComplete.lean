import Standalone.HL.HamkinsLoweModal
import Standalone.HL.S42Unraveling
import Standalone.HL.ForcingModalHL
import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem
import Standalone.HL.ZFCCohenLevy

set_option warningAsError true

/-!
# Hamkins–Löwe forcing semantics: verified interfaces and boundaries

This module keeps three assertions separate:

* conditional S4.2 soundness for first-order forcing translations;
* control-completeness on a countable-CTM frame, with its exact semantic
  hypotheses;
* validity under arbitrary external valuations.

The literal generic-extension frame is not S4.2, by Woodin non-amalgamation.
Consequently no theorem below treats `ForcingExtends` as an S4.2 frame.  The
remaining construction of independent controls on countable CTMs is not
asserted.  The abstract pre-Boolean class-of-models construction is proved
separately in `Controls`.  On the larger, non-countable frame of all
`ZFCTransModel`s, an independent switch family is refuted by the terminal full
ambient model.
-/

namespace ZFCCohenLevy.FrameS42Audit

open ZFCForcingHL
open HamkinsLoweModal

universe u

/-- The literal generic-extension frame on genuine forcing extensions. -/
def forcingFrame {α : Type (u + 1)} (V : α → ZFCTransModel.{u} → Prop) :
    ModalFrame ZFCTransModel.{u} α where
  R := ForcingExtends
  V := V

/-- The literal generic-extension frame is not S4.2, for any valuation. -/
theorem forcingFrame_notS42 {α : Type (u + 1)}
    (V : α → ZFCTransModel.{u} → Prop) (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) : ¬ IsS42Frame (forcingFrame V) := by
  obtain ⟨N, K, h⟩ := Woodin.OrderType.exists_nonAmalgamatingPair M hM
  intro hframe
  exact h.2.2 (hframe.directed M N K h.1 h.2.1)

/-- The same refutation applies to every frame whose accessibility relation is
literally `ForcingExtends`. -/
theorem forcingRelation_notS42 {α : Type (u + 1)}
    (F : ModalFrame ZFCTransModel.{u} α) (hR : F.R = ForcingExtends)
    (M : ZFCTransModel.{u}) (hM : M.carrier.Countable) : ¬ IsS42Frame F := by
  obtain ⟨N, K, h⟩ := Woodin.OrderType.exists_nonAmalgamatingPair M hM
  intro hframe
  apply h.2.2
  have hMN : F.R M N := by rw [hR]; exact h.1
  have hMK : F.R M K := by rw [hR]; exact h.2.1
  obtain ⟨L, hNL, hKL⟩ := hframe.directed M N K hMN hMK
  exact ⟨L, by rw [← hR]; exact hNL, by rw [← hR]; exact hKL⟩

end ZFCCohenLevy.FrameS42Audit

namespace HamkinsLoweComplete.Controls

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open HamkinsLoweModal.S42Integration

universe u

/-- A countable atom type, lifted to the universe of the finite index types. -/
abbrev ControlAtom : Type u := ULift.{u} (ℕ ⊕ ℕ)

/-- Codes for button atoms, using a finite enumeration. -/
noncomputable def buttonAtom {ι : Type u} [Fintype ι] (i : ι) : ControlAtom.{u} :=
  ULift.up (Sum.inl (Fintype.equivFin ι i).val)

/-- Codes for switch atoms, disjoint from the button codes. -/
noncomputable def switchAtom {κ : Type u} [Fintype κ] (j : κ) : ControlAtom.{u} :=
  ULift.up (Sum.inr (Fintype.equivFin κ j).val)

theorem buttonAtom_injective {ι : Type u} [Fintype ι] :
    Function.Injective (buttonAtom : ι → ControlAtom.{u}) := by
  intro i j h
  have hsum := congrArg ULift.down h
  have hnat : (Fintype.equivFin ι i).val = (Fintype.equivFin ι j).val :=
    Sum.inl.inj hsum
  exact (Fintype.equivFin ι).injective (Fin.ext hnat)

theorem switchAtom_injective {κ : Type u} [Fintype κ] :
    Function.Injective (switchAtom : κ → ControlAtom.{u}) := by
  intro i j h
  have hsum := congrArg ULift.down h
  have hnat : (Fintype.equivFin κ i).val = (Fintype.equivFin κ j).val :=
    Sum.inr.inj hsum
  exact (Fintype.equivFin κ).injective (Fin.ext hnat)

theorem buttonAtom_ne_switchAtom {ι κ : Type u} [Fintype ι] [Fintype κ]
    (i : ι) (j : κ) : buttonAtom i ≠ (switchAtom j : ControlAtom.{u}) := by
  intro h
  have hsum := congrArg ULift.down h
  simp [buttonAtom, switchAtom] at hsum

/-- The finite pre-Boolean control frame: buttons record the first coordinate,
which grows by inclusion; switches record the freely varying second coordinate. -/
noncomputable def finiteControlFrame (ι κ : Type u) [Fintype ι] [Fintype κ] :
    ModalFrame (Finset ι × (κ → Bool)) ControlAtom.{u} where
  R w v := w.1 ⊆ v.1
  V a w := (∃ i, buttonAtom i = a ∧ i ∈ w.1) ∨
    (∃ j, switchAtom j = a ∧ w.2 j = true)

/-- The root with every button unpushed and every switch off. -/
def controlRoot (ι κ : Type u) [Fintype ι] [Fintype κ] : Finset ι × (κ → Bool) :=
  (∅, fun _ => false)

@[simp] theorem satisfies_controlButton {ι κ : Type u} [Fintype ι] [Fintype κ]
    (w : Finset ι × (κ → Bool)) (i : ι) :
    Satisfies (finiteControlFrame ι κ) w (.var (buttonAtom i)) ↔ i ∈ w.1 := by
  constructor
  · rintro (⟨i', hi', hmem⟩ | ⟨j, hij, _⟩)
    · have hii : i' = i := buttonAtom_injective hi'
      simpa [hii] using hmem
    · exact (buttonAtom_ne_switchAtom i j hij.symm).elim
  · intro hi
    exact Or.inl ⟨i, rfl, hi⟩

@[simp] theorem satisfies_controlSwitch {ι κ : Type u} [Fintype ι] [Fintype κ]
    (w : Finset ι × (κ → Bool)) (j : κ) :
    Satisfies (finiteControlFrame ι κ) w (.var (switchAtom j)) ↔ w.2 j = true := by
  constructor
  · rintro (⟨i, hij, _⟩ | ⟨j', hj', hval⟩)
    · exact (buttonAtom_ne_switchAtom i j hij).elim
    · have hjj : j' = j := switchAtom_injective hj'
      simpa [hjj] using hval
  · intro hj
    exact Or.inr ⟨j, rfl, hj⟩

@[simp] theorem satisfies_controlBoxButton {ι κ : Type u} [Fintype ι] [Fintype κ]
    (w : Finset ι × (κ → Bool)) (i : ι) :
    Satisfies (finiteControlFrame ι κ) w (.box (.var (buttonAtom i))) ↔ i ∈ w.1 := by
  constructor
  · intro h
    exact (satisfies_controlButton w i).mp (h w (Finset.Subset.refl w.1))
  · intro hi v huv
    exact (satisfies_controlButton v i).mpr (huv hi)

/-- The canonical independent control family on the finite pre-Boolean frame. -/
noncomputable def finiteIndependentControlFamily (ι κ : Type u) [Fintype ι] [Fintype κ] :
    IndependentControlFamilyModal (finiteControlFrame ι κ) (controlRoot ι κ) ι κ where
  button i := .var (buttonAtom i)
  switch j := .var (switchAtom j)
  initially_unpressed := by
    intro i h
    have hi := (satisfies_controlBoxButton (controlRoot ι κ) i).mp h
    simp [controlRoot] at hi
  realize := by
    intro w A hA ε
    refine ⟨(A, ε), ?_, ?_⟩
    · intro i hiw
      exact hA i ((satisfies_controlBoxButton w i).mpr hiw)
    · apply (satisfies_controlPattern (finiteControlFrame ι κ) (A, ε)
        (fun i => .var (buttonAtom i)) (fun j => .var (switchAtom j)) A ε).mpr
      constructor
      · intro i
        rw [satisfies_controlBoxButton]
        simp
      · intro j
        exact satisfies_controlSwitch (A, ε) j

/-- Every finite control frame is reflexive, transitive and directed. -/
theorem finiteControlFrame_isS42 (ι κ : Type u) [Fintype ι] [Fintype κ] :
    IsS42Frame (finiteControlFrame ι κ) := by
  classical
  refine { refl := ?_, trans := ?_, directed := ?_ }
  · intro w
    exact Finset.Subset.refl w.1
  · intro w u v huv hvw
    exact huv.trans hvw
  · intro w u v _hwu _hwv
    refine ⟨(u.1 ∪ v.1, u.2), ?_, ?_⟩
    · intro i hi
      exact Finset.mem_union_left v.1 hi
    · intro i hi
      exact Finset.mem_union_right u.1 hi

/-- Hamkins--Löwe Lemma 9, in the exact class-of-models interface used by the
formal development.  This theorem is about finite pre-Boolean Kripke frames;
it does not identify any of them with the forcing-extension frame. -/
theorem arbitrarilyLargeIndependentControls :
    ArbitrarilyLargeIndependentControls ControlAtom.{u} := by
  intro ι κ hι hκ
  exact ⟨Finset ι × (κ → Bool), finiteControlFrame ι κ, controlRoot ι κ,
    finiteControlFrame_isS42 ι κ, ⟨finiteIndependentControlFamily ι κ⟩⟩

/-- Unconditional class-of-models completeness: the abstract controls required
by the existing reduction have now been constructed, rather than assumed. -/
theorem not_s42Derivable_falsifiable_by_finiteControls
    {α : Type u} {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (X : Type u) (G : ModalFrame X ControlAtom.{u}) (r v : X)
      (σ : α → ModalFormula ControlAtom.{u}),
      IsS42Frame G ∧ G.R r v ∧ ¬ Satisfies G v (substitute σ φ) :=
  S42Unraveling.not_s42Derivable_falsifiable_by_controls_some_model
    arbitrarilyLargeIndependentControls hφ

#print axioms HamkinsLoweComplete.Controls.finiteIndependentControlFamily
#print axioms HamkinsLoweComplete.Controls.finiteControlFrame_isS42
#print axioms HamkinsLoweComplete.Controls.arbitrarilyLargeIndependentControls
#print axioms HamkinsLoweComplete.Controls.not_s42Derivable_falsifiable_by_finiteControls

end HamkinsLoweComplete.Controls


namespace HamkinsLoweComplete.Controls

open HamkinsLoweModal
open HamkinsLoweModal.S42Integration
open HamkinsLoweModal.IndependentControls
open ZFCForcingHL

universe u v

/-- A terminal world admits no independent control family with a button:
buttonhood makes that button boxed there, contrary to initial unpressedness. -/
theorem not_independentControlFamilyModal_of_terminal
    {W α : Type u} (F : ModalFrame W α) (t : W)
    (hterminal : ∀ {v : W}, F.R t v → v = t)
    (ι κ : Type v) [Fintype ι] [Fintype κ] [Nonempty ι] :
    ¬ Nonempty (IndependentControlFamilyModal F t ι κ) := by
  rintro ⟨C⟩
  let i : ι := Classical.choice inferInstance
  apply C.initially_unpressed i
  obtain ⟨v, htv, hv⟩ := (satisfies_dia_iff F t
    (ModalFormula.box (C.button i))).mp (C.isButton i t)
  have hvt : v = t := hterminal htv
  simpa [hvt] using hv

/-- A terminal world cannot be the root of arbitrarily large independent
controls, already because a one-button family is impossible. -/
theorem not_arbitrarilyLargeIndependentControlsAt_of_terminal
    {W α : Type u} (F : ModalFrame W α) (t : W)
    (hterminal : ∀ {v : W}, F.R t v → v = t) :
    ¬ ArbitrarilyLargeIndependentControlsAt F t := by
  intro hlarge
  exact not_independentControlFamilyModal_of_terminal F t hterminal
    (ULift.{u} Unit) (ULift.{u} Empty)
    (hlarge (ULift.{u} Unit) (ULift.{u} Empty))

/-- In particular, no uniform all-worlds control theorem can use the full
ambient model as its root on a literal forcing-extension frame. -/
theorem not_arbitrarilyLargeIndependentControlsAt_forcing_full
    {α : Type (u + 1)} (F : ModalFrame ZFCTransModel.{u} α)
    (hR : F.R = ForcingExtends) :
    ¬ ArbitrarilyLargeIndependentControlsAt F fullZFCTransModel := by
  apply not_arbitrarilyLargeIndependentControlsAt_of_terminal
  intro v hv
  apply ZFCCohenLevy.CHSwitchAudit.forcingExtends_full_eq
  rw [← hR]
  exact hv

/-- Equivalently, the literal forcing frame cannot have independent controls
at every root: the full model is a counterexample. -/
theorem not_arbitrarilyLargeIndependentControlsAt_forcing_all_roots
    {α : Type (u + 1)} (F : ModalFrame ZFCTransModel.{u} α)
    (hR : F.R = ForcingExtends) :
    ¬ ∀ r : ZFCTransModel.{u}, ArbitrarilyLargeIndependentControlsAt F r := by
  intro h
  exact not_arbitrarilyLargeIndependentControlsAt_forcing_full F hR (h _)

#print axioms HamkinsLoweComplete.Controls.not_independentControlFamilyModal_of_terminal
#print axioms HamkinsLoweComplete.Controls.not_arbitrarilyLargeIndependentControlsAt_of_terminal
#print axioms HamkinsLoweComplete.Controls.not_arbitrarilyLargeIndependentControlsAt_forcing_full
#print axioms HamkinsLoweComplete.Controls.not_arbitrarilyLargeIndependentControlsAt_forcing_all_roots

end HamkinsLoweComplete.Controls

namespace HamkinsLoweComplete

open FirstOrder
open TransZFStabilizationAndCanon
open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open ForcingModalHL
open ZFCForcingHL

universe u v

/-- Countable transitive set models, with countability carried by the subtype. -/
abbrev CTM : Type (u + 1) := {M : ZFCTransModel.{u} // M.carrier.Countable}

/-- Literal generic extension, restricted to countable transitive models. -/
def CTMForcingExtends (M N : CTM.{u}) : Prop := ForcingExtends M.1 N.1

/-- Satisfaction of a genuine first-order set sentence on a countable CTM.
The membership relation is the ambient one restricted to the carrier. -/
def CTMRealizeIn (M : CTM.{u}) (φ : SetSentence) : Prop :=
  let _ : ForcingModalHL.setLanguage.Structure M.1.carrier :=
    { funMap := fun f => Empty.elim f
      RelMap | .mem => fun x => (x 0).1 ∈ (x 1).1 }
  M.1.carrier ⊨ φ

/-- Correct forcing-box syntax on countable CTMs. -/
structure CTMForcingBoxSyntax where
  box : SetSentence → SetSentence
  box_correct : ∀ (M : CTM.{u}) (φ : SetSentence),
    CTMRealizeIn M (box φ) ↔ ∀ N : CTM.{u},
      CTMForcingExtends M N → CTMRealizeIn N φ

/-- Modal-to-set-theory translation on countable CTMs. -/
def ForceTranslationZFC {α : Type (u + 1)} (B : CTMForcingBoxSyntax.{u})
    (σ : α → SetSentence) (φ : ModalFormula α) : SetSentence :=
  match φ with
  | .var a => σ a
  | .bot => ⊥
  | .imp φ ψ => (ForceTranslationZFC B σ φ).imp (ForceTranslationZFC B σ ψ)
  | .box φ => B.box (ForceTranslationZFC B σ φ)

/-- The literal forcing frame on countable CTMs, with an arbitrary valuation. -/
def ctmForcingFrame {α : Type (u + 1)} (V : α → CTM.{u} → Prop) :
    ModalFrame CTM.{u} α where
  R := CTMForcingExtends
  V := V

/-- The literal forcing frame whose atoms are genuine first-order sentences. -/
def sentenceForcingFrame {α : Type (u + 1)} (σ : α → SetSentence) :
    ModalFrame CTM.{u} α :=
  ctmForcingFrame (fun a M => CTMRealizeIn M (σ a))

/-- Faithfulness of `ForceTranslationZFC`, including the modal box clause. -/
theorem realize_forceTranslationZFC {α : Type (u + 1)}
    (B : CTMForcingBoxSyntax.{u}) (σ : α → SetSentence)
    (φ : ModalFormula α) (M : CTM.{u}) :
    CTMRealizeIn M (ForceTranslationZFC B σ φ) ↔
      Satisfies (sentenceForcingFrame σ) M φ := by
  induction φ generalizing M with
  | var a => rfl
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      change (CTMRealizeIn M (ForceTranslationZFC B σ φ) →
        CTMRealizeIn M (ForceTranslationZFC B σ ψ)) ↔
        (Satisfies (sentenceForcingFrame σ) M φ →
          Satisfies (sentenceForcingFrame σ) M ψ)
      rw [ihφ, ihψ]
  | box φ ih =>
      change CTMRealizeIn M (B.box (ForceTranslationZFC B σ φ)) ↔
        ∀ N : CTM.{u}, CTMForcingExtends M N →
          Satisfies (sentenceForcingFrame σ) N φ
      rw [B.box_correct]
      apply forall_congr'
      intro N
      apply imp_congr_right
      intro _hMN
      exact ih N

/-- Restricting to countable CTMs does not restore S4.2. -/
theorem ctmForcingFrame_notS42 {α : Type (u + 1)} [Nonempty CTM.{u}]
    (V : α → CTM.{u} → Prop) : ¬ IsS42Frame (ctmForcingFrame V) := by
  intro hframe
  obtain ⟨⟨M, hM⟩⟩ := ‹Nonempty CTM.{u}›
  obtain ⟨N, K, h⟩ := Woodin.OrderType.exists_nonAmalgamatingPair M hM
  have hN : N.carrier.Countable :=
    ZFCCohenLevy.CHSwitch.forcingExtends_countable hM h.1
  have hK : K.carrier.Countable :=
    ZFCCohenLevy.CHSwitch.forcingExtends_countable hM h.2.1
  obtain ⟨L, hNL, hKL⟩ := hframe.directed
    ⟨M, hM⟩ ⟨N, hN⟩ ⟨K, hK⟩ h.1 h.2.1
  exact h.2.2 ⟨L.1, hNL, hKL⟩

/-- The first-order sentence specialization is not S4.2 either. -/
theorem sentenceForcingFrame_notS42 {α : Type (u + 1)} [Nonempty CTM.{u}]
    (σ : α → SetSentence) : ¬ IsS42Frame (sentenceForcingFrame σ) :=
  ctmForcingFrame_notS42 _

/-- The two premises of the original control-completeness theorem cannot both
be supplied on a nonempty countable-CTM frame.  This does not refute the
control premise alone; the generalized theorem below removes `IsS42Frame`. -/
theorem ctm_control_completeness_premises_impossible
    {α : Type (u + 1)} [Nonempty CTM.{u}]
    (V : α → CTM.{u} → Prop) (r : CTM.{u}) :
    ¬ (IsS42Frame (ctmForcingFrame V) ∧
      S42Integration.ArbitrarilyLargeIndependentControlsAt (ctmForcingFrame V) r) := by
  intro h
  exact ctmForcingFrame_notS42 V h.1

/-- The characteristic S4.2 axiom `.2` at one chosen atom. -/
def axiomTwo {α : Type v} (a : α) : ModalFormula α :=
  ModalFormula.dia (ModalFormula.box (ModalFormula.var a)) ⇒
    ModalFormula.box (ModalFormula.dia (ModalFormula.var a))

/-- Validity over all external valuations on the literal countable-CTM frame. -/
def ExternalForcingValid {α : Type (u + 1)} (φ : ModalFormula α) : Prop :=
  ∀ (V : α → CTM.{u} → Prop) (M : CTM.{u}), Satisfies (ctmForcingFrame V) M φ

/-- A non-amalgamating pair gives a valuation falsifying axiom `.2`. -/
theorem ax2_not_externalForcingValid (M : CTM.{u}) :
    ¬ ExternalForcingValid (axiomTwo (ULift.up () : ULift.{u + 1} Unit)) := by
  obtain ⟨N, K, hMN, hMK, hNo⟩ :=
    Woodin.OrderType.exists_nonAmalgamatingPair M.1 M.2
  let N' : CTM.{u} :=
    ⟨N, ZFCCohenLevy.CHSwitch.forcingExtends_countable M.2 hMN⟩
  let K' : CTM.{u} :=
    ⟨K, ZFCCohenLevy.CHSwitch.forcingExtends_countable M.2 hMK⟩
  intro hvalid
  let V : ULift.{u + 1} Unit → CTM.{u} → Prop :=
    fun _ L => ForcingExtends N L.1
  have hdia : Satisfies (ctmForcingFrame V) M
      (ModalFormula.dia (ModalFormula.box
        (ModalFormula.var (ULift.up () : ULift.{u + 1} Unit)))) := by
    apply (satisfies_dia_iff (ctmForcingFrame V) M
      (ModalFormula.box (ModalFormula.var (ULift.up () : ULift.{u + 1} Unit)))).mpr
    refine ⟨N', hMN, ?_⟩
    intro L hNL
    exact hNL
  have hbox := hvalid V M hdia K' hMK
  obtain ⟨L, hKL, hNL⟩ :=
    (satisfies_dia_iff (ctmForcingFrame V) K'
      (ModalFormula.var (ULift.up () : ULift.{u + 1} Unit))).mp hbox
  exact hNo ⟨L.1, hNL, hKL⟩

/-- S4.2 derivability does not imply arbitrary-valuation validity on the
literal external countable-CTM frame. -/
theorem exists_s42Derivable_not_externalForcingValid (M : CTM.{u}) :
    ∃ φ : ModalFormula (ULift.{u + 1} Unit),
      S42Derivable φ ∧ ¬ ExternalForcingValid φ := by
  exact ⟨axiomTwo (ULift.up () : ULift.{u + 1} Unit),
    S42Derivable.ax2 _, ax2_not_externalForcingValid M⟩

/-- Unrestricted external CTM frame validity is not a sound semantics for S4.2. -/
theorem not_s42_sound_for_externalValuations (M : CTM.{u}) :
    ¬ ∀ φ : ModalFormula (ULift.{u + 1} Unit),
      S42Derivable φ → ExternalForcingValid φ := by
  intro hsound
  obtain ⟨φ, hderiv, hnot⟩ := exists_s42Derivable_not_externalForcingValid M
  exact hnot (hsound φ hderiv)

/-- The larger frame on all transitive ZFC carriers is included only to show
why the countability restriction cannot be dropped. -/
def allZFCForcingFrame {α : Type (u + 1)} (V : α → ZFCTransModel.{u} → Prop) :
    ModalFrame ZFCTransModel.{u} α where
  R := ForcingExtends
  V := V

/-- No independent family with a switch can live on the frame of all transitive
ZFC carriers: `fullZFCTransModel` is a terminal world with both switch values
still realizable, which is contradictory. -/
theorem no_independent_switch_on_all_zfcTransModels {α : Type (u + 1)}
    {ι κ : Type (u + 1)} [Fintype ι] [Fintype κ]
    (V : α → ZFCTransModel.{u} → Prop) (r : ZFCTransModel.{u})
    (C : IndependentControls.IndependentControlFamilyModal
      (allZFCForcingFrame V) r ι κ) (j : κ) : False := by
  have hs := C.isSwitch j fullZFCTransModel
  obtain ⟨N, hfullN, hNs⟩ := (satisfies_dia_iff (allZFCForcingFrame V)
    fullZFCTransModel (C.switch j)).mp
    (hs.1 fullZFCTransModel
      (ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl fullZFCTransModel))
  obtain ⟨K, hfullK, hKns⟩ := (satisfies_dia_iff (allZFCForcingFrame V)
    fullZFCTransModel (ModalFormula.neg (C.switch j))).mp
    (hs.2 fullZFCTransModel
      (ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl fullZFCTransModel))
  have hNe : N = fullZFCTransModel :=
    ZFCCohenLevy.CHSwitchAudit.forcingExtends_full_eq hfullN
  have hKe : K = fullZFCTransModel :=
    ZFCCohenLevy.CHSwitchAudit.forcingExtends_full_eq hfullK
  subst N
  subst K
  exact hKns hNs

/-- On the unrestricted, non-countable frame, the all-finite-sizes control
premise is impossible.  This theorem makes no claim about countable CTMs. -/
theorem not_arbitrarilyLargeIndependentControlsAt_all_zfcTransModels
    {α : Type (u + 1)} (V : α → ZFCTransModel.{u} → Prop)
    (r : ZFCTransModel.{u}) :
    ¬ S42Integration.ArbitrarilyLargeIndependentControlsAt
      (allZFCForcingFrame V) r := by
  intro hlarge
  obtain ⟨C⟩ := hlarge (ULift.{u + 1} Empty) (ULift.{u + 1} Unit)
  exact no_independent_switch_on_all_zfcTransModels V r C (ULift.up ())

/-- The repository's semantic interface for ZFC forcing validity: truth for
every first-order set-sentence valuation and every older `TransZFModel`.
This is not an inductive ZFC proof calculus.  Nor is `TransZFModel`
definitionally the newer `ZFCTransModel`; the name therefore does not by
itself prove that this model class exactly captures ZFC consequence. -/
def ZFCProvableForcingValid {α : Type (u + 1)} (φ : ModalFormula α) : Prop :=
  ∀ (σ : α → SetSentence) (M : TransZFModel.{u}),
    Satisfies (forcingFrame σ) M φ

/-- A valid formula is realized by every correct syntactic box translation. -/
theorem realize_forceTranslation_of_zfcProvableForcingValid
    {α : Type (u + 1)} {φ : ModalFormula α}
    (hφ : ZFCProvableForcingValid φ) (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) (M : TransZFModel.{u}) :
    RealizeIn M (ForceTranslation B σ φ) :=
  (realize_forceTranslation B σ φ M).mpr (hφ σ M)

/-- The exact semantic `.2` law needed for first-order forcing translations. -/
def FirstOrderForcingTwoLaw : Prop :=
  ∀ {α : Type (u + 1)} (σ : α → SetSentence) (φ : ModalFormula α)
    (M : TransZFModel.{u}),
    Satisfies (forcingFrame σ) M
      (ModalFormula.dia (ModalFormula.box φ) ⇒ ModalFormula.box (ModalFormula.dia φ))

/-- The three semantic schemes actually consumed by S4.2 soundness. -/
structure S42AxiomSemantics {W α : Type u} (F : ModalFrame W α) : Prop where
  refl : IsReflexive F
  trans : IsTransitive F
  two : ∀ (φ : ModalFormula α) (w : W),
    Satisfies F w (ModalFormula.dia (ModalFormula.box φ) ⇒
      ModalFormula.box (ModalFormula.dia φ))

/-- Soundness uses exactly `S42AxiomSemantics`; no directedness is hidden. -/
theorem s42_soundness_of_axiomSemantics {W α : Type u} (F : ModalFrame W α)
    (hF : S42AxiomSemantics F) {φ : ModalFormula α} (h : S42Derivable φ) :
    ∀ w : W, Satisfies F w φ := by
  induction h with
  | propTaut ht => exact propTautology_sound F ht
  | mp _ _ ihImp ihPhi =>
      intro w
      exact ihImp w (ihPhi w)
  | boxK φ ψ =>
      intro w hImp hPhi v hv
      exact hImp v hv (hPhi v hv)
  | nec _ ih =>
      intro w v _hv
      exact ih v
  | axT φ =>
      intro w hbox
      exact hbox w (hF.refl w)
  | ax4 φ =>
      intro w hbox v hv z hz
      exact hbox z (hF.trans w v z hv hz)
  | ax2 φ =>
      exact hF.two φ

/-- Every directed S4.2 frame supplies the weaker semantic schemes. -/
theorem S42AxiomSemantics.ofIsS42Frame {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) : S42AxiomSemantics F where
  refl := hF.refl
  trans := hF.trans
  two := fun φ => s42_soundness F hF (S42Derivable.ax2 φ)

/-- Soundness from reflexivity, transitivity and the semantic `.2` scheme. -/
theorem zfcProvableForcingValid_of_twoLaw
    (hrefl : ∀ M : TransZFModel.{u}, ForcingExtends M M)
    (htrans : ∀ {M N K : TransZFModel.{u}},
      ForcingExtends M N → ForcingExtends N K → ForcingExtends M K)
    (htwo : FirstOrderForcingTwoLaw.{u})
    {α : Type (u + 1)} {φ : ModalFormula α} (h : S42Derivable φ) :
    ZFCProvableForcingValid φ := by
  intro σ
  apply s42_soundness_of_axiomSemantics (forcingFrame σ) ?_ h
  exact {
    refl := hrefl
    trans := by
      intro M N K hMN hNK
      exact htrans hMN hNK
    two := fun ψ M => htwo σ ψ M }

/-- Soundness in the explicitly permitted `ForcingFrameLaws` form. -/
theorem hamkins_lowe_soundness_direction (laws : ForcingFrameLaws.{u})
    {α : Type (u + 1)} {φ : ModalFormula α} (hφ : S42Derivable φ) :
    ZFCProvableForcingValid φ :=
  fun σ M => forcing_s42_soundness σ laws hφ M

/-- Explicitly named form of the conditional soundness direction. -/
theorem s42Derivable_zfcProvableForcingValid_under_forcingFrameLaws
    (laws : ForcingFrameLaws.{u}) {α : Type (u + 1)} {φ : ModalFormula α}
    (h : S42Derivable φ) : ZFCProvableForcingValid φ :=
  hamkins_lowe_soundness_direction laws h

/-- Frame soundness for all valuations on a fixed relation. -/
def S42SoundRelation {W : Type u} (R : W → W → Prop) : Prop :=
  ∀ (V : ULift.{u} Unit → W → Prop) {φ : ModalFormula (ULift.{u} Unit)},
    S42Derivable φ → ∀ w : W, Satisfies ⟨R, V⟩ w φ

/-- Arbitrary-valuation S4.2 soundness forces the relation to be S4.2. -/
theorem isS42Frame_of_s42SoundRelation {W : Type u} {R : W → W → Prop}
    (h : S42SoundRelation R) :
    IsS42Frame (⟨R, fun _ _ => False⟩ : ModalFrame W (ULift.{u} Unit)) where
  refl := by
    intro w
    let V : ULift.{u} Unit → W → Prop := fun _ v => R w v
    have hT := h V (S42Derivable.axT (.var (ULift.up ()))) w
    exact hT (fun _ hwv => hwv)
  trans := by
    intro w v z hwv hvz
    let V : ULift.{u} Unit → W → Prop := fun _ x => R w x
    have h4 := h V (S42Derivable.ax4 (.var (ULift.up ()))) w
    have hbox : Satisfies ⟨R, V⟩ w (ModalFormula.box (.var (ULift.up ()))) :=
      fun _ hwx => hwx
    exact h4 hbox v hwv z hvz
  directed := by
    intro w v z hwv hwz
    let V : ULift.{u} Unit → W → Prop := fun _ x => R v x
    have h2 := h V (S42Derivable.ax2 (.var (ULift.up ()))) w
    have hdiaBox : Satisfies ⟨R, V⟩ w
        (ModalFormula.dia (ModalFormula.box (.var (ULift.up ())))) := by
      apply (satisfies_dia_iff ⟨R, V⟩ w _).mpr
      exact ⟨v, hwv, fun _ hvx => hvx⟩
    have hdia := h2 hdiaBox z hwz
    obtain ⟨x, hzx, hvx⟩ := (satisfies_dia_iff ⟨R, V⟩ z _).mp hdia
    exact ⟨x, hvx, hzx⟩

/-- Ordinary S4.2 frame soundness gives arbitrary-valuation soundness. -/
theorem s42SoundRelation_of_isS42Frame {W : Type u} {R : W → W → Prop}
    (h : IsS42Frame (⟨R, fun _ _ => False⟩ : ModalFrame W (ULift.{u} Unit))) :
    S42SoundRelation R := by
  intro V φ hφ
  have hV : IsS42Frame (⟨R, V⟩ : ModalFrame W (ULift.{u} Unit)) :=
    { refl := h.refl, trans := h.trans, directed := h.directed }
  exact s42_soundness ⟨R, V⟩ hV hφ

/-- Exact equivalence exposing the arbitrary-valuation mismatch. -/
theorem s42SoundRelation_iff_isS42Frame {W : Type u} {R : W → W → Prop} :
    S42SoundRelation R ↔
      IsS42Frame (⟨R, fun _ _ => False⟩ : ModalFrame W (ULift.{u} Unit)) :=
  ⟨isS42Frame_of_s42SoundRelation, s42SoundRelation_of_isS42Frame⟩

/-- The control-completeness proof needs only transitivity of the target
accessibility relation, not reflexivity or directedness. -/
theorem not_s42Derivable_falsifiable_by_controls_of_transitive
    {α β X : Type u} (G : ModalFrame X β) (r : X)
    (hGtrans : IsTransitive G)
    (hlarge : S42Integration.ArbitrarilyLargeIndependentControlsAt G r)
    {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (v : X) (σ : α → ModalFormula β),
      G.R r v ∧ ¬ Satisfies G v (substitute σ φ) := by
  classical
  obtain ⟨W, F, hWfin, hFs42, w, hwroot, hw⟩ :=
    (S42Integration.not_s42Derivable_iff_rooted_finite_countermodel (φ := φ)).mp hφ
  let _ : Finite W := hWfin
  obtain ⟨T, S, hTfin, hSs42, ⟨J⟩, π, hπsurj, htruth⟩ :=
    S42Unraveling.finitePreLatticeUnravelingReduction F hFs42 w hwroot
  let _ : Finite T := hTfin
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨t, htπ⟩ := hπsurj w
  have ht : ¬ Satisfies S t φ := by
    intro hsat
    apply hw
    rw [← htπ]
    exact (htruth t φ).mp hsat
  let _ : Nonempty T := ⟨t⟩
  obtain ⟨C⟩ := hlarge T T
  obtain ⟨v, hrv, hv⟩ := IndependentControls.finite_s42_falsifiability_by_controls
    S G r t hSs42 J (IndependentControls.canonicalClusterSwitchCode S hSs42) C hGtrans ht
  exact ⟨v, atomSubstitution S
    (IndependentControls.preLatticeLabel S J
      (IndependentControls.canonicalClusterSwitchCode S hSs42) C.button C.switch), hrv, hv⟩

/-- Atoms for external forcing semantics are genuine first-order sentences,
lifted to the universe of countable-CTM worlds. -/
abbrev SentenceAtom := ULift.{u + 1} ForcingModalHL.setLanguage.Sentence

/-- Realize a sentence atom in a countable CTM. -/
def sentenceValuation : SentenceAtom.{u} → CTM.{u} → Prop :=
  fun a M => CTMRealizeIn M a.down

/-- External translation of a modal substitution instance. -/
def ForceTranslation {α : Type (u + 1)}
    (σ : α → ModalFormula SentenceAtom.{u}) (φ : ModalFormula α)
    (M : CTM.{u}) : Prop :=
  Satisfies (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
    M (substitute σ φ)

@[simp] theorem forceTranslation_def {α : Type (u + 1)}
    (σ : α → ModalFormula SentenceAtom.{u}) (φ : ModalFormula α)
    (M : CTM.{u}) :
    ForceTranslation σ φ M ↔
      Satisfies (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
        M (substitute σ φ) :=
  Iff.rfl

/-- Exact completeness reduction for sentence-valued forcing semantics.  The
only target-frame law used is transitivity; independent controls remain an
explicit premise rather than an asserted construction. -/
theorem not_s42Derivable_falsifiable_of_sentence_controls
    (r : CTM.{u})
    (htrans : IsTransitive
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)))
    (hlarge : S42Integration.ArbitrarilyLargeIndependentControlsAt
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r)
    {α : Type (u + 1)} {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (M : CTM.{u}) (σ : α → ModalFormula SentenceAtom.{u}),
      ¬ ForceTranslation σ φ M := by
  obtain ⟨M, σ, _hrM, hM⟩ := not_s42Derivable_falsifiable_by_controls_of_transitive
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r htrans hlarge hφ
  exact ⟨M, σ, hM⟩

/-- Nonempty-model packaging keeps the control premise at one chosen root. -/
theorem not_s42Derivable_falsifiable_of_nonempty_ctm_and_sentence_controls
    (hmodels : Nonempty CTM.{u})
    (htrans : IsTransitive
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)))
    (hlarge : S42Integration.ArbitrarilyLargeIndependentControlsAt
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down))
      (Classical.choice hmodels))
    {α : Type (u + 1)} {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (M : CTM.{u}) (σ : α → ModalFormula SentenceAtom.{u}),
      ¬ ForceTranslation σ φ M := by
  exact not_s42Derivable_falsifiable_of_sentence_controls
    (Classical.choice hmodels) htrans hlarge hφ

/-- The conditional Hamkins–Löwe assembly.  The first conjunct is soundness
under `ForcingFrameLaws`; the second is completeness under transitivity and
arbitrarily large independent controls at every countable-CTM root.  No
instance of these unproved premises is constructed here.  The conjuncts use
the two different model interfaces documented above, so this is not a proof
of Hamkins–Löwe Main Theorem 6/7 or of the fixed-model Theorem 14 from the
arXiv preprint (Theorem 15 in the published numbering). -/
theorem hamkins_lowe_completeness
    (laws : ForcingFrameLaws.{u}) (hmodels : Nonempty CTM.{u})
    (htrans : IsTransitive
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)))
    (hlarge : ∀ r : CTM.{u},
      S42Integration.ArbitrarilyLargeIndependentControlsAt
        (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r)
    {α : Type (u + 1)} {φ : ModalFormula α} :
    (S42Derivable φ → ZFCProvableForcingValid φ) ∧
    (¬ S42Derivable φ → ∃ (M : CTM.{u})
      (σ : α → ModalFormula SentenceAtom.{u}), ¬ ForceTranslation σ φ M) := by
  constructor
  · intro hφ
    exact hamkins_lowe_soundness_direction laws hφ
  · intro hφ
    exact not_s42Derivable_falsifiable_of_nonempty_ctm_and_sentence_controls
      hmodels htrans (hlarge (Classical.choice hmodels)) hφ

/-- The external multiverse semantics is strictly different from S4.2
provability: some S4.2 theorem already fails under an external valuation. -/
theorem hamkins_lowe_external_validity_mismatch (M : CTM.{u}) :
    ∃ φ : ModalFormula (ULift.{u + 1} Unit),
      S42Derivable φ ∧ ¬ ExternalForcingValid φ :=
  exists_s42Derivable_not_externalForcingValid M

#print axioms ZFCCohenLevy.FrameS42Audit.forcingFrame_notS42
#print axioms ZFCCohenLevy.FrameS42Audit.forcingRelation_notS42
#print axioms HamkinsLoweComplete.realize_forceTranslationZFC
#print axioms HamkinsLoweComplete.ctmForcingFrame_notS42
#print axioms HamkinsLoweComplete.ctm_control_completeness_premises_impossible
#print axioms HamkinsLoweComplete.exists_s42Derivable_not_externalForcingValid
#print axioms HamkinsLoweComplete.no_independent_switch_on_all_zfcTransModels
#print axioms HamkinsLoweComplete.hamkins_lowe_soundness_direction
#print axioms HamkinsLoweComplete.zfcProvableForcingValid_of_twoLaw
#print axioms HamkinsLoweComplete.s42SoundRelation_iff_isS42Frame
#print axioms HamkinsLoweComplete.not_s42Derivable_falsifiable_by_controls_of_transitive
#print axioms HamkinsLoweComplete.not_s42Derivable_falsifiable_of_nonempty_ctm_and_sentence_controls
#print axioms HamkinsLoweComplete.hamkins_lowe_completeness
#print axioms HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch

end HamkinsLoweComplete
