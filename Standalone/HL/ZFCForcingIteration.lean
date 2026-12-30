import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem
import Standalone.HL.ZFCCohenLevy
import Standalone.HL.HamkinsLoweComplete

set_option warningAsError true

/-!
# Forcing iteration, product truth and exact remaining boundaries

The positive results are internal name-evaluation closure, an exact
ground–ground product/two-step carrier equality, sentence-language and truth
bridges, and a genuinely generic product preserving truth on a fresh factor.
The module also separates the old `TransZFModel` `.2` interface from its CTM
analogue and proves that the Maximality Principle excludes rooted independent
controls.

No general `twoStepPoset`, general two-step transitivity, unconditional `.2`
law, construction of rooted CTM controls, or unconditional Hamkins–Löwe
assembly is asserted.  In particular, product-filter genericity alone is not
used as a substitute for those missing constructions.
-/

namespace ZFCForcingIteration

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open HamkinsLoweModal.S42Integration

universe u

/-- The usual `◇□φ → φ` form of the Maximality Principle at one world. -/
def MaximalityPrincipleAt {W α : Type u} (F : ModalFrame W α) (r : W) : Prop :=
  ∀ φ : ModalFormula α,
    Satisfies F r (ModalFormula.dia (ModalFormula.box φ) ⇒ φ)

/-- The equivalent persistent form `◇□φ → □φ` of the Maximality Principle. -/
def PersistentMaximalityPrincipleAt {W α : Type u}
    (F : ModalFrame W α) (r : W) : Prop :=
  ∀ φ : ModalFormula α,
    Satisfies F r (ModalFormula.dia (ModalFormula.box φ) ⇒ ModalFormula.box φ)

/-- On a transitive frame, the truth form of MP implies its persistent form.
This is the standard substitution of `□φ` into the truth form. -/
theorem persistentMaximalityPrincipleAt_of_maximalityPrincipleAt
    {W α : Type u} (F : ModalFrame W α) (r : W)
    (htrans : IsTransitive F) (hmp : MaximalityPrincipleAt F r) :
    PersistentMaximalityPrincipleAt F r := by
  intro φ hdia
  obtain ⟨v, hrv, hv⟩ := (satisfies_dia_iff F r (ModalFormula.box φ)).mp hdia
  apply hmp (ModalFormula.box φ)
  apply (satisfies_dia_iff F r (ModalFormula.box (ModalFormula.box φ))).mpr
  refine ⟨v, hrv, ?_⟩
  intro w hvw z hwz
  exact hv z (htrans v w z hvw hwz)

/-- A pointed model with persistent MP cannot have arbitrarily large
independent controls: already one button contradicts initial unpressedness. -/
theorem not_arbitrarilyLargeIndependentControlsAt_of_persistentMaximalityPrincipleAt
    {W α : Type u} (F : ModalFrame W α) (r : W)
    (hmp : PersistentMaximalityPrincipleAt F r) :
    ¬ ArbitrarilyLargeIndependentControlsAt F r := by
  intro hlarge
  obtain ⟨C⟩ := hlarge (ULift.{u} Unit) (ULift.{u} Empty)
  let i : ULift.{u} Unit := ULift.up ()
  exact C.initially_unpressed i (hmp (C.button i) (C.isButton i r))

/-- Consequently the usual truth form of MP excludes rooted controls on a
transitive frame. -/
theorem not_arbitrarilyLargeIndependentControlsAt_of_maximalityPrincipleAt
    {W α : Type u} (F : ModalFrame W α) (r : W)
    (htrans : IsTransitive F) (hmp : MaximalityPrincipleAt F r) :
    ¬ ArbitrarilyLargeIndependentControlsAt F r :=
  not_arbitrarilyLargeIndependentControlsAt_of_persistentMaximalityPrincipleAt F r
    (persistentMaximalityPrincipleAt_of_maximalityPrincipleAt F r htrans hmp)

end ZFCForcingIteration

namespace HamkinsLoweComplete

open HamkinsLoweModal
open HamkinsLoweModal.S42Integration

universe u

/-- The control obligation requested on the first-order sentence frame. -/
def ctm_arbitrarilyLargeControlsAt (r : CTM.{u}) : Prop :=
  ArbitrarilyLargeIndependentControlsAt
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r

/-- The truth form `◇□φ → φ` of MP on the first-order sentence frame. -/
def ctm_maximalityPrincipleAt (r : CTM.{u}) : Prop :=
  ZFCForcingIteration.MaximalityPrincipleAt
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r

/-- MP on the first-order sentence frame, in its persistent equivalent form. -/
def ctm_persistentMaximalityPrincipleAt (r : CTM.{u}) : Prop :=
  ZFCForcingIteration.PersistentMaximalityPrincipleAt
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r

/-- On the transitive sentence frame, the truth form of MP is already
incompatible with rooted independent controls. -/
theorem not_ctm_arbitrarilyLargeControlsAt_of_maximalityPrincipleAt
    (htrans : IsTransitive
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)))
    (r : CTM.{u}) (hmp : ctm_maximalityPrincipleAt r) :
    ¬ ctm_arbitrarilyLargeControlsAt r :=
  ZFCForcingIteration.not_arbitrarilyLargeIndependentControlsAt_of_maximalityPrincipleAt
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r htrans hmp

/-- Exact kernel-checked mismatch: persistent MP and the requested rooted
controls cannot both hold.  No forcing iteration or S4.2 frame law is used. -/
theorem not_ctm_arbitrarilyLargeControlsAt_of_persistentMaximalityPrincipleAt
    (r : CTM.{u}) (hmp : ctm_persistentMaximalityPrincipleAt r) :
    ¬ ctm_arbitrarilyLargeControlsAt r :=
  ZFCForcingIteration.not_arbitrarilyLargeIndependentControlsAt_of_persistentMaximalityPrincipleAt
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r hmp

/-- Thus a single CTM satisfying persistent MP refutes the proposed
all-CTM control premise. -/
theorem not_ctm_arbitrarilyLargeControlsAt_all_roots_of_exists_persistentMP
    (hexists : ∃ r : CTM.{u}, ctm_persistentMaximalityPrincipleAt r) :
    ¬ ∀ r : CTM.{u}, ctm_arbitrarilyLargeControlsAt r := by
  obtain ⟨r, hmp⟩ := hexists
  intro hall
  exact not_ctm_arbitrarilyLargeControlsAt_of_persistentMaximalityPrincipleAt
    r hmp (hall r)

#print axioms ZFCForcingIteration.persistentMaximalityPrincipleAt_of_maximalityPrincipleAt
#print axioms ZFCForcingIteration.not_arbitrarilyLargeIndependentControlsAt_of_persistentMaximalityPrincipleAt
#print axioms ZFCForcingIteration.not_arbitrarilyLargeIndependentControlsAt_of_maximalityPrincipleAt
#print axioms HamkinsLoweComplete.not_ctm_arbitrarilyLargeControlsAt_of_maximalityPrincipleAt
#print axioms HamkinsLoweComplete.not_ctm_arbitrarilyLargeControlsAt_of_persistentMaximalityPrincipleAt
#print axioms HamkinsLoweComplete.not_ctm_arbitrarilyLargeControlsAt_all_roots_of_exists_persistentMP

end HamkinsLoweComplete


namespace ZFCForcingIteration

open FirstOrder
open TransZFStabilizationAndCanon
open HamkinsLoweModal
open ForcingModalHL
open ZFCForcingHL
open HamkinsLoweComplete

universe u

/-- The `.2` scheme on the countable `ZFCTransModel` subtype.  This is the
statement naturally supplied by a countable-CTM product argument; it is not
the already-defined `FirstOrderForcingTwoLaw` on `TransZFModel`. -/
def CTMFirstOrderForcingTwoLaw : Prop :=
  ∀ {α : Type (u + 1)} (σ : α → SetSentence) (φ : ModalFormula α)
    (M : CTM.{u}),
    Satisfies (sentenceForcingFrame σ) M
      (ModalFormula.dia (ModalFormula.box φ) ⇒ ModalFormula.box (ModalFormula.dia φ))

/-- The old `.2` statement in its explicit relational form.  In particular,
its diamonds range over generic extensions of older `TransZFModel`s. -/
theorem firstOrderForcingTwoLaw_iff_explicit :
    FirstOrderForcingTwoLaw.{u} ↔
      ∀ {α : Type (u + 1)} (σ : α → SetSentence) (φ : ModalFormula α)
        (M : TransZFModel.{u}),
        (∃ N : TransZFModel.{u}, ForcingModalHL.ForcingExtends M N ∧
          ∀ K : TransZFModel.{u}, ForcingModalHL.ForcingExtends N K →
            Satisfies (forcingFrame σ) K φ) →
        ∀ K : TransZFModel.{u}, ForcingModalHL.ForcingExtends M K →
          ∃ L : TransZFModel.{u}, ForcingModalHL.ForcingExtends K L ∧
            Satisfies (forcingFrame σ) L φ := by
  simp only [FirstOrderForcingTwoLaw, satisfies_dia_iff, Satisfies, forcingFrame]

/-- No older `TransZFModel` has the carrier of a countable CTM.  This is not a
universe-level or namespace inconvenience: it is a mathematical obstruction
to a carrier-preserving conversion between the two interfaces. -/
theorem no_old_model_with_ctm_carrier (M : CTM.{u}) :
    ¬ ∃ N : TransZFModel.{u}, N.carrier = M.1.carrier := by
  rintro ⟨N, hN⟩
  apply ForcingModalHL.Audit.not_countable_carrier N
  rw [hN]
  exact M.2

/-- Consequently `Nonempty CTM` cannot supply a carrier-preserving bridge to
the model class quantified over by `FirstOrderForcingTwoLaw`. -/
theorem no_carrier_preserving_old_bridge (hmodels : Nonempty CTM.{u}) :
    ¬ ∃ f : CTM.{u} → TransZFModel.{u},
      ∀ M : CTM.{u}, (f M).carrier = M.1.carrier := by
  rintro ⟨f, hf⟩
  exact no_old_model_with_ctm_carrier (Classical.choice hmodels)
    ⟨f (Classical.choice hmodels), hf (Classical.choice hmodels)⟩

/-- A genuine two-step theorem on the new models is exactly what is needed for
transitivity of every CTM sentence frame.  This lemma does not discharge the
separate transitivity field on old `TransZFModel`s. -/
theorem sentenceFrame_trans_of_zfc_forcingExtends_trans
    (htrans : ∀ {M N K : ZFCTransModel.{u}},
      ZFCForcingHL.ForcingExtends M N → ZFCForcingHL.ForcingExtends N K →
        ZFCForcingHL.ForcingExtends M K)
    {α : Type (u + 1)} (σ : α → SetSentence) :
    IsTransitive (sentenceForcingFrame σ) := by
  intro M N K hMN hNK
  exact htrans hMN hNK

/-- The CTM `.2` law has a direct soundness use on CTM sentence frames, with
reflexivity supplied by the trivial extension and transitivity by genuine
new-model iteration.  This is deliberately not a proof of the old
`ZFCProvableForcingValid` interface. -/
theorem ctm_sentence_s42_soundness_of_trans_and_twoLaw
    (htrans : ∀ {M N K : ZFCTransModel.{u}},
      ZFCForcingHL.ForcingExtends M N → ZFCForcingHL.ForcingExtends N K →
        ZFCForcingHL.ForcingExtends M K)
    (htwo : CTMFirstOrderForcingTwoLaw.{u})
    {α : Type (u + 1)} {φ : ModalFormula α} (hφ : S42Derivable φ)
    (σ : α → SetSentence) (M : CTM.{u}) :
    Satisfies (sentenceForcingFrame σ) M φ := by
  apply s42_soundness_of_axiomSemantics (sentenceForcingFrame σ) ?_ hφ M
  exact {
    refl := fun N => ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1
    trans := sentenceFrame_trans_of_zfc_forcingExtends_trans htrans σ
    two := fun ψ N => htwo σ ψ N }

#print axioms ZFCForcingIteration.firstOrderForcingTwoLaw_iff_explicit
#print axioms ZFCForcingIteration.no_old_model_with_ctm_carrier
#print axioms ZFCForcingIteration.no_carrier_preserving_old_bridge
#print axioms ZFCForcingIteration.sentenceFrame_trans_of_zfc_forcingExtends_trans
#print axioms ZFCForcingIteration.ctm_sentence_s42_soundness_of_trans_and_twoLaw

end ZFCForcingIteration


namespace ZFCForcingIteration

open FirstOrder
open TransZFStabilizationAndCanon
open HamkinsLoweModal
open ForcingModalHL
open ZFCForcingHL

universe u

namespace SyntaxBridge

open FirstOrder

/-- The membership-symbol map from the older duplicate set language to the
language used by the new forcing theorem. -/
def oldToNewLHom : ForcingModalHL.setLanguage →ᴸ ZFCForcingHL.setLanguage where
  onFunction := fun {_} f => Empty.elim f
  onRelation := fun {_} r =>
    match r with
    | ForcingModalHL.SetRelation.mem => ZFCForcingHL.SetRelation.mem

/-- The inverse membership-symbol map. -/
def newToOldLHom : ZFCForcingHL.setLanguage →ᴸ ForcingModalHL.setLanguage where
  onFunction := fun {_} f => Empty.elim f
  onRelation := fun {_} r =>
    match r with
    | ZFCForcingHL.SetRelation.mem => ForcingModalHL.SetRelation.mem

/-- The two copies of the language `{∈}` are explicitly isomorphic. -/
def setLanguageEquiv : ForcingModalHL.setLanguage ≃ᴸ ZFCForcingHL.setLanguage where
  toLHom := oldToNewLHom
  invLHom := newToOldLHom
  left_inv := by
    apply Language.LHom.funext
    · funext n f
      exact Empty.elim f
    · funext n r
      cases r
      rfl
  right_inv := by
    apply Language.LHom.funext
    · funext n f
      exact Empty.elim f
    · funext n r
      cases r
      rfl

/-- Translate an old set sentence to the language of the new forcing theorem. -/
def toNewSentence (φ : ForcingModalHL.SetSentence) : ZFCForcingHL.setLanguage.Sentence :=
  setLanguageEquiv.onSentence φ

/-- Translate a new set sentence back to the old language. -/
def toOldSentence (φ : ZFCForcingHL.setLanguage.Sentence) : ForcingModalHL.SetSentence :=
  setLanguageEquiv.symm.onSentence φ

@[simp] theorem toOld_toNewSentence (φ : ForcingModalHL.SetSentence) :
    toOldSentence (toNewSentence φ) = φ :=
  setLanguageEquiv.onSentence.symm_apply_apply φ

@[simp] theorem toNew_toOldSentence (φ : ZFCForcingHL.setLanguage.Sentence) :
    toNewSentence (toOldSentence φ) = φ :=
  setLanguageEquiv.onSentence.apply_symm_apply φ

/-- Sentence translation is faithful whenever the two structures interpret the
mapped relation symbols identically. -/
theorem realize_toNewSentence_iff (C : Set ZFSet.{u})
    [ForcingModalHL.setLanguage.Structure C]
    [ZFCForcingHL.setLanguage.Structure C]
    (hrel : ∀ {n : ℕ} (r : ForcingModalHL.setLanguage.Relations n) (x : Fin n → C),
      Language.Structure.RelMap (oldToNewLHom.onRelation r) x =
        Language.Structure.RelMap r x)
    (φ : ForcingModalHL.SetSentence) :
    (C ⊨ toNewSentence φ) ↔ (C ⊨ φ) := by
  let _ : oldToNewLHom.IsExpansionOn C := {
    map_onFunction := fun {_} f _ => Empty.elim f
    map_onRelation := hrel }
  exact Language.LHom.realize_onSentence (M := C) oldToNewLHom φ

/-- The inverse translation is faithful under the analogous relation equality. -/
theorem realize_toOldSentence_iff (C : Set ZFSet.{u})
    [ForcingModalHL.setLanguage.Structure C]
    [ZFCForcingHL.setLanguage.Structure C]
    (hrel : ∀ {n : ℕ} (r : ZFCForcingHL.setLanguage.Relations n) (x : Fin n → C),
      Language.Structure.RelMap (newToOldLHom.onRelation r) x =
        Language.Structure.RelMap r x)
    (φ : ZFCForcingHL.setLanguage.Sentence) :
    (C ⊨ toOldSentence φ) ↔ (C ⊨ φ) := by
  let _ : newToOldLHom.IsExpansionOn C := {
    map_onFunction := fun {_} f _ => Empty.elim f
    map_onRelation := hrel }
  exact Language.LHom.realize_onSentence (M := C) newToOldLHom φ

/-- The old ambient-membership structure on an arbitrary carrier, matching
`HamkinsLoweComplete.CTMRealizeIn`. -/
@[instance_reducible] def oldCarrierStructure (C : Set ZFSet.{u}) :
    ForcingModalHL.setLanguage.Structure C where
  funMap := fun f => Empty.elim f
  RelMap
    | .mem => fun x => (x 0).1 ∈ (x 1).1

/-- On the canonical ambient-membership structures, old-to-new sentence
translation preserves realization. -/
theorem realize_toNewSentence_carrier (C : Set ZFSet.{u})
    (φ : ForcingModalHL.SetSentence) :
    let _ := oldCarrierStructure C
    let _ := ZFCForcingHL.carrierStructure C
    (C ⊨ toNewSentence φ) ↔ (C ⊨ φ) := by
  let _ := oldCarrierStructure C
  let _ := ZFCForcingHL.carrierStructure C
  apply realize_toNewSentence_iff
  intro n r x
  cases r
  rfl

/-- The inverse translation is faithful on the canonical structures. -/
theorem realize_toOldSentence_carrier (C : Set ZFSet.{u})
    (φ : ZFCForcingHL.setLanguage.Sentence) :
    let _ := oldCarrierStructure C
    let _ := ZFCForcingHL.carrierStructure C
    (C ⊨ toOldSentence φ) ↔ (C ⊨ φ) := by
  let _ := oldCarrierStructure C
  let _ := ZFCForcingHL.carrierStructure C
  apply realize_toOldSentence_iff
  intro n r x
  cases r
  rfl

/-- The old CTM semantics agrees with new-carrier realization of the translated
sentence. -/
theorem ctmRealizeIn_iff_realizeSentence_toNew (M : HamkinsLoweComplete.CTM.{u})
    (φ : ForcingModalHL.SetSentence) :
    HamkinsLoweComplete.CTMRealizeIn M φ ↔
      ZFCForcingHL.RealizeSentence M.1.carrier (toNewSentence φ) := by
  unfold HamkinsLoweComplete.CTMRealizeIn ZFCForcingHL.RealizeSentence
  exact (realize_toNewSentence_carrier M.1.carrier φ).symm

#print axioms SyntaxBridge.ctmRealizeIn_iff_realizeSentence_toNew
#print axioms SyntaxBridge.setLanguageEquiv
#print axioms SyntaxBridge.realize_toNewSentence_iff
#print axioms SyntaxBridge.realize_toOldSentence_iff
#print axioms SyntaxBridge.realize_toNewSentence_carrier
#print axioms SyntaxBridge.realize_toOldSentence_carrier

end SyntaxBridge

namespace ForcingSentence

open FirstOrder

/-- The unique empty assignment of set names. -/
def emptyNames : Fin 0 → ZFSet.{u} := Fin.elim0

theorem internalNames_empty {M : ZFCTransModel.{u}} (P : ForcingPoset M) :
    InternalNames P emptyNames := fun i => Fin.elim0 i

/-- A sentence in the new set language, viewed as a bounded formula with its
empty parameter type replaced by `Fin 0`, as expected by `Forces`. -/
def toFinZero (φ : ZFCForcingHL.setLanguage.Sentence) :
    ZFCForcingHL.setLanguage.BoundedFormula (Fin 0) 0 :=
  φ.relabel (fun e => Empty.elim e)

/-- Realization by name values agrees with ordinary sentence realization in the
generic carrier. -/
theorem realizeVal_toFinZero_iff {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    (G : Set ZFSet.{u}) (φ : ZFCForcingHL.setLanguage.Sentence) :
    RealizeVal P G (toFinZero φ) emptyNames emptyNames ↔
      RealizeSentence (mgCarrier P G) φ := by
  let _ := carrierStructure (mgCarrier P G)
  rw [ZFCForcingTheorem.realizeVal_iff_realize P G (toFinZero φ)
    (internalNames_empty P) (internalNames_empty P)]
  rw [FirstOrder.Language.Formula.boundedFormula_realize_eq_realize]
  rw [toFinZero, FirstOrder.Language.Formula.realize_relabel]
  have hv :
      (ZFCForcingTheorem.valueAssignment P G (internalNames_empty P) ∘
        (fun e : Empty => Empty.elim e)) = (default : Empty → mgCarrier P G) :=
    Subsingleton.elim _ _
  rw [hv]
  rfl

/-- The full truth lemma specialized to a genuine first-order sentence. -/
theorem forcing_truth_sentence {M : ZFCTransModel.{u}} {P : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter P G)
    (φ : ZFCForcingHL.setLanguage.Sentence) :
    (∃ p : ZFSet.{u}, p ∈ G ∧
      Forces P p (toFinZero φ) emptyNames emptyNames) ↔
      RealizeSentence (mgCarrier P G) φ := by
  rw [← realizeVal_toFinZero_iff P G φ]
  exact (ZFCForcingIntegration.forcingTheoremHolds P).truth hG
    (toFinZero φ) emptyNames emptyNames (internalNames_empty P) (internalNames_empty P)

/-- Truth in one generic extension produces a condition which transfers the
same sentence to every generic filter containing that condition. -/
theorem exists_condition_transferring_sentence {M : ZFCTransModel.{u}}
    {P : ForcingPoset M} {G : Set ZFSet.{u}} (hG : IsMGenericFilter P G)
    {φ : ZFCForcingHL.setLanguage.Sentence}
    (hφ : RealizeSentence (mgCarrier P G) φ) :
    ∃ p : ZFSet.{u}, p ∈ G ∧ ∀ {H : Set ZFSet.{u}},
      IsMGenericFilter P H → p ∈ H → RealizeSentence (mgCarrier P H) φ := by
  obtain ⟨p, hpG, hp⟩ := (forcing_truth_sentence hG φ).mpr hφ
  refine ⟨p, hpG, ?_⟩
  intro H hH hpH
  exact (forcing_truth_sentence hH φ).mp ⟨p, hpH, hp⟩

#print axioms ForcingSentence.realizeVal_toFinZero_iff
#print axioms ForcingSentence.forcing_truth_sentence
#print axioms ForcingSentence.exists_condition_transferring_sentence

end ForcingSentence

namespace ProductTruth

open ZFCCohenLevy

/-- Genericity over a larger model projects to genericity over the ground model
for a lifted ground poset.  All filter and density clauses are definitionally
the same; only the collection of internal dense sets grows. -/
theorem ground_generic_of_lift_generic {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {P : ForcingPoset M} {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (GroundProduct.liftPoset hsub P) G) :
    IsMGenericFilter P G where
  one_mem := hG.one_mem
  subset := hG.subset
  upward := hG.upward
  compatible := hG.compatible
  dense := by
    intro D hDM hD
    exact hG.dense D (hsub hDM) hD

/-- Seeded genericity over a countable larger model supplies both the lifted
and ground genericity needed on the second factor of a ground--ground product. -/
theorem exists_ground_and_lift_generic_containing {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) (hN : N.carrier.Countable)
    (P : ForcingPoset M) {p : ZFSet.{u}} (hp : p ∈ P.P) :
    ∃ G : Set ZFSet.{u}, IsMGenericFilter P G ∧
      IsMGenericFilter (GroundProduct.liftPoset hsub P) G ∧ p ∈ G := by
  obtain ⟨G, hG, hpG⟩ := exists_mGenericFilter_of_countable_carrier_containing
    hN (GroundProduct.liftPoset hsub P) hp
  exact ⟨G, ground_generic_of_lift_generic hsub hG, hG, hpG⟩

/-- A sentence true in one generic extension remains true in a second generic
extension which is also generic over a prescribed countable overmodel.  The
second filter is freshly chosen to contain the forcing condition; no mutual
genericity of the two originally given filters is assumed. -/
theorem exists_ground_and_lift_generic_transferring_sentence
    {M N : ZFCTransModel.{u}} {P : ForcingPoset M} {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hsub : M.carrier ⊆ N.carrier)
    (hN : N.carrier.Countable) {φ : ZFCForcingHL.setLanguage.Sentence}
    (hφ : RealizeSentence (mgCarrier P G) φ) :
    ∃ H : Set ZFSet.{u}, IsMGenericFilter P H ∧
      IsMGenericFilter (GroundProduct.liftPoset hsub P) H ∧
      RealizeSentence (mgCarrier P H) φ := by
  obtain ⟨p, hpG, hp⟩ :=
    ForcingSentence.exists_condition_transferring_sentence hG hφ
  obtain ⟨H, hHground, hHlift, hpH⟩ :=
    exists_ground_and_lift_generic_containing hsub hN P (hG.subset hpG)
  exact ⟨H, hHground, hHlift, hp hHground hpH⟩

/-- The concrete product package used by the `.2` argument.  Given a first
factor satisfying a sentence and an arbitrary second branch `E`, a fresh
generic on the first poset is chosen over `E.toZFCTransModel`.  The resulting
literal product filter is generic, while the fresh ground-factor extension
still satisfies the sentence.  This theorem deliberately does not claim either
factor-to-product `ForcingExtends` relation: those require the separate
carrier/iteration computation. -/
theorem exists_product_generic_and_sentence_factor
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (E : PNameGenericExtension Q H)
    {φ : ZFCForcingHL.setLanguage.Sentence}
    (hφ : RealizeSentence (mgCarrier P G) φ) :
    ∃ J : Set ZFSet.{u}, IsMGenericFilter P J ∧
      RealizeSentence (mgCarrier P J) φ ∧
      IsMGenericFilter (GroundProduct.productPoset Q P)
        (GroundProduct.productFilter H J) := by
  obtain ⟨J, hJground, hJlift, hJφ⟩ :=
    exists_ground_and_lift_generic_transferring_sentence hG E.ext_toModel
      (CHSwitchAudit.mgCarrier_countable hM Q H) hφ
  exact ⟨J, hJground, hJφ, GroundProduct.productFilter_generic E hJlift⟩

#print axioms ProductTruth.exists_product_generic_and_sentence_factor
#print axioms ProductTruth.ground_generic_of_lift_generic
#print axioms ProductTruth.exists_ground_and_lift_generic_containing
#print axioms ProductTruth.exists_ground_and_lift_generic_transferring_sentence

end ProductTruth

/-- The semantic `.2` scheme follows from directedness on any Kripke frame.
This is only the general modal step: no forcing product is constructed here. -/
theorem satisfies_two_of_directed {W α : Type (u + 1)} (F : ModalFrame W α)
    (hdir : ∀ {M N K : W}, F.R M N → F.R M K →
      ∃ L : W, F.R N L ∧ F.R K L)
    (φ : ModalFormula α) (M : W) :
    Satisfies F M (ModalFormula.dia (ModalFormula.box φ) ⇒
      ModalFormula.box (ModalFormula.dia φ)) := by
  intro hleft K hMK
  rw [satisfies_dia_iff] at hleft ⊢
  obtain ⟨N, hMN, hNbox⟩ := hleft
  obtain ⟨L, hNL, hKL⟩ := hdir hMN hMK
  exact ⟨L, hKL, hNbox L hNL⟩

/-- The old first-order `.2` proposition has exactly the expected general
semantic reduction to directedness of the old forcing relation. -/
theorem firstOrderForcingTwoLaw_of_directed
    (hdir : ∀ {M N K : TransZFModel.{u}},
      ForcingModalHL.ForcingExtends M N → ForcingModalHL.ForcingExtends M K →
      ∃ L : TransZFModel.{u},
        ForcingModalHL.ForcingExtends N L ∧ ForcingModalHL.ForcingExtends K L) :
    HamkinsLoweComplete.FirstOrderForcingTwoLaw.{u} := by
  intro α σ φ M
  exact satisfies_two_of_directed (forcingFrame σ)
    (fun hMN hMK => hdir hMN hMK) φ M

/-- Consequently the directedness field of the old `ForcingFrameLaws` suffices
for the old semantic `.2` proposition, independently of reflexivity and
transitivity.  This does not establish that field. -/
theorem firstOrderForcingTwoLaw_of_forcingFrameLaws
    (laws : ForcingModalHL.ForcingFrameLaws.{u}) :
    HamkinsLoweComplete.FirstOrderForcingTwoLaw.{u} :=
  firstOrderForcingTwoLaw_of_directed (fun hMN hMK => laws.directed hMN hMK)

/-- The old model type has no countable carrier.  This is not an assumption
about consistency: it follows from ambient power-set closure in its fields. -/
theorem old_transZFModel_not_countable (M : TransZFModel.{u}) :
    ¬ M.carrier.Countable :=
  ForcingModalHL.Audit.not_countable_carrier M

/-- The countable version of the old model type is empty. -/
theorem oldCountableModelIsEmpty :
    IsEmpty {M : TransZFModel.{u} // M.carrier.Countable} := by
  constructor
  intro M
  exact old_transZFModel_not_countable M.1 M.2

/-- There is no carrier-preserving bridge from countable new CTMs to the old
model type.  In particular, `Nonempty CTM` cannot supply the missing premise
for a product argument about `FirstOrderForcingTwoLaw` by such a bridge. -/
theorem no_carrierPreserving_ctm_to_old [Nonempty HamkinsLoweComplete.CTM.{u}]
    (f : HamkinsLoweComplete.CTM.{u} → TransZFModel.{u})
    (hcarrier : ∀ M, (f M).carrier = M.1.carrier) : False := by
  let M : HamkinsLoweComplete.CTM.{u} := Classical.choice inferInstance
  exact old_transZFModel_not_countable (f M) (hcarrier M ▸ M.2)

/-- On the new type, literal directedness is refuted by Woodin's pair at any
countable ground model.  Hence the general directedness lemma above cannot be
used to prove a new countable-CTM `.2` law; a genuine product/forcing-truth
argument would have to avoid common amalgamation of the two given branches. -/
theorem new_ctm_forcing_not_directed [Nonempty HamkinsLoweComplete.CTM.{u}] :
    ¬ (∀ {M N K : ZFCTransModel.{u}},
      ZFCForcingHL.ForcingExtends M N → ZFCForcingHL.ForcingExtends M K →
      ∃ L : ZFCTransModel.{u},
        ZFCForcingHL.ForcingExtends N L ∧ ZFCForcingHL.ForcingExtends K L) := by
  let M : HamkinsLoweComplete.CTM.{u} := Classical.choice inferInstance
  exact Woodin.OrderType.not_genericExtensionDirected M.1 M.2

#print axioms ZFCForcingIteration.satisfies_two_of_directed
#print axioms ZFCForcingIteration.firstOrderForcingTwoLaw_of_directed
#print axioms ZFCForcingIteration.firstOrderForcingTwoLaw_of_forcingFrameLaws
#print axioms ZFCForcingIteration.old_transZFModel_not_countable
#print axioms ZFCForcingIteration.oldCountableModelIsEmpty
#print axioms ZFCForcingIteration.no_carrierPreserving_ctm_to_old
#print axioms ZFCForcingIteration.new_ctm_forcing_not_directed

end ZFCForcingIteration


set_option maxHeartbeats 800000

namespace ZFCForcingIteration

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

universe u

/-- The external set of conditions represented by an internal set `g`. -/
def conditionSet (g : ZFSet.{u}) : Set ZFSet.{u} := {p | p ∈ g}

@[simp] theorem mem_conditionSet {g p : ZFSet.{u}} : p ∈ conditionSet g ↔ p ∈ g := Iff.rfl

/-- Immediate name predecessors, restricted to an internal domain. -/
noncomputable def nameRelation (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep NamePred A A

@[simp] theorem mem_nameRelation {A σ τ : ZFSet.{u}} :
    ZFSet.pair σ τ ∈ nameRelation A ↔ σ ∈ A ∧ τ ∈ A ∧ NamePred σ τ := by
  rw [nameRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hx, hy, h⟩
  · rintro ⟨hσ, hτ, h⟩
    exact ⟨σ, hσ, τ, hτ, rfl, h⟩

section Model

variable (N : ZFCTransModel.{u})

/-- The restricted name-predecessor relation is internal. -/
theorem nameRelation_mem (A : N.carrier) : nameRelation A.1 ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    A.2 A.2 NamePred
    (ZFCForcingHL.SetFormula.namePred (bvar (n := 2) 1) (bvar (n := 2) 0))
    (fun i => Fin.elim0 i)
  intro σ τ
  exact ZFCForcingHL.SetFormula.realize_namePred N.transitive N.pair_mem _ _

/-- The restricted name-predecessor relation is well-founded. -/
theorem nameRelation_wf (A : N.carrier) :
    WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈
      (⟨nameRelation A.1, nameRelation_mem N A⟩ : N.carrier).1) := by
  apply Subrelation.wf (r := InvImage (· < ·) ZFSet.rank) ?_ wf_rankLt
  intro x y hxy
  exact rank_lt_of_namePred (mem_nameRelation.mp hxy).2.2

/-- The restricted relation is contained in the product of its domain. -/
theorem nameRelation_subset (A : N.carrier) :
    (⟨nameRelation A.1, nameRelation_mem N A⟩ : N.carrier).1 ⊆
      ZFSet.prod A.1 A.1 := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

namespace Evaluation

open InternalNames.SetFormula (allMem)

/-- The values read from a previous graph stay in the specified level and are
read only at immediate name predecessors. -/
def ValidOn (C : Set ZFSet.{u}) (g A B₀ x f : ZFSet.{u}) : Prop :=
  x ∈ A ∧ ∀ σ p v : C, ZFSet.pair σ.1 p.1 ∈ x → p.1 ∈ g →
    ZFSet.pair σ.1 v.1 ∈ f → v.1 ∈ B₀

/-- The two inclusions for one step of name evaluation. -/
def EntriesOn (C : Set ZFSet.{u}) (g x f y : ZFSet.{u}) : Prop :=
  (∀ t : C, t.1 ∈ y → ∃ σ p : C, ZFSet.pair σ.1 p.1 ∈ x ∧ p.1 ∈ g ∧
    ∃ v : C, ZFSet.pair σ.1 v.1 ∈ f ∧ t = v) ∧
  (∀ σ p : C, ZFSet.pair σ.1 p.1 ∈ x → p.1 ∈ g → ∀ v : C,
    ZFSet.pair σ.1 v.1 ∈ f → v.1 ∈ y)

namespace SetFormula

/-- The selected antecedent in the context with three extra variables
`σ,p,v` (bound-variable indices `2,1,0`). -/
def selectedBody {α : Type} {n : ℕ} (x f g : Term α (n + 3)) :
    setLanguage.BoundedFormula α (n + 3) :=
  (Architecture.pairMem (lift (lift (newVar n))) (lift (newVar (n + 1))) x ⊓
    mem (lift (newVar (n + 1))) g) ⊓
    Architecture.pairMem (lift (lift (newVar n))) (newVar (n + 2)) f

/-- A generated value: some pair `⟨σ,p⟩` lies in `x`, `p` lies in `g`, and
the previous graph maps `σ` to the candidate value. -/
def generatedEntry {α : Type} {n : ℕ} (t x f g : Term α n) :
    setLanguage.BoundedFormula α n :=
  (selectedBody (lift (lift (lift x))) (lift (lift (lift f)))
      (lift (lift (lift g))) ⊓
    eq (lift (lift (lift t))) (newVar (n + 2))).ex.ex.ex

/-- The dual implication: every selected previous value occurs in the output. -/
def includedEntries {α : Type} {n : ℕ} (x f g y : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((selectedBody (lift (lift (lift x))) (lift (lift (lift f)))
      (lift (lift (lift g)))).imp
    (mem (newVar (n + 2)) (lift (lift (lift y))))).all.all.all

/-- Both inclusions defining one evaluation step. -/
def entries {α : Type} {n : ℕ} (x f g y : Term α n) :
    setLanguage.BoundedFormula α n :=
  allMem y (generatedEntry (newVar n) (lift x) (lift f) (lift g)) ⊓
    includedEntries x f g y

/-- Validity of a previous graph for the next evaluation step. -/
def valid {α : Type} {n : ℕ} (x f g A B₀ : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem x A ⊓
    ((selectedBody (lift (lift (lift x))) (lift (lift (lift f)))
      (lift (lift (lift g)))).imp
      (mem (newVar (n + 2)) (lift (lift (lift B₀))))).all.all.all

/-- Static parameters are `A,B₀,g,∅`; distinguished variables are `x,f,y`. -/
def step : setLanguage.BoundedFormula (Fin 4 ⊕ Fin 3) 0 :=
  (valid (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inl 2))
      (param (Sum.inl 0)) (param (Sum.inl 1)) ⊓
    entries (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inl 2))
      (param (Sum.inr 2))) ⊔
    ((valid (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inl 2))
      (param (Sum.inl 0)) (param (Sum.inl 1))).not ⊓
      eq (param (Sum.inr 2)) (param (Sum.inl 3)))

end SetFormula

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_generatedEntry
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (t x f g : Term α n) :
    (SetFormula.generatedEntry t x f g).Realize v xs ↔
      ∃ σ p : C, ZFSet.pair σ.1 p.1 ∈ (x.realize (Sum.elim v xs)).1 ∧
        p.1 ∈ (g.realize (Sum.elim v xs)).1 ∧ ∃ w : C,
        ZFSet.pair σ.1 w.1 ∈ (f.realize (Sum.elim v xs)).1 ∧
        (t.realize (Sum.elim v xs)).1 = w.1 := by
  simp [SetFormula.generatedEntry, SetFormula.selectedBody, Architecture.realize_pairMem htrans hpair,
    FirstOrder.Language.BoundedFormula.realize_ex]
  constructor
  · rintro ⟨σ, ⟨p, hσp, hpC, hpg⟩, hσC, hσt⟩
    exact ⟨σ, hσC, p, hσp, hpg, hpC, hσt⟩
  · rintro ⟨σ, hσC, p, hσp, hpg, hpC, hσt⟩
    exact ⟨σ, ⟨p, hσp, hpC, hpg⟩, hσC, hσt⟩

theorem realize_includedEntries
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (x f g y : Term α n) :
    (SetFormula.includedEntries x f g y).Realize v xs ↔
      ∀ σ p : C, ZFSet.pair σ.1 p.1 ∈ (x.realize (Sum.elim v xs)).1 →
        p.1 ∈ (g.realize (Sum.elim v xs)).1 → ∀ w : C,
        ZFSet.pair σ.1 w.1 ∈ (f.realize (Sum.elim v xs)).1 →
        w.1 ∈ (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.includedEntries, SetFormula.selectedBody, Architecture.realize_pairMem htrans hpair]
  constructor
  · intro h σ hσC p hpC hσp hpg w hwC hσw
    exact h σ hσC p hpC w hwC hσp hpg hσw
  · intro h σ hσC p hpC w hwC hσp hpg hσw
    exact h σ hσC p hpC hσp hpg w hwC hσw

theorem realize_entries
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (x f g y : Term α n) :
    (SetFormula.entries x f g y).Realize v xs ↔
      EntriesOn C (g.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.entries, EntriesOn,
    realize_generatedEntry htrans hpair, realize_includedEntries htrans hpair]

theorem realize_valid
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (x f g A B₀ : Term α n) :
    (SetFormula.valid x f g A B₀).Realize v xs ↔
      ValidOn C (g.realize (Sum.elim v xs)).1 (A.realize (Sum.elim v xs)).1
        (B₀.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.valid, SetFormula.selectedBody, ValidOn, Architecture.realize_pairMem htrans hpair]

end Semantics

/-- Semantics of the totalized evaluation step. -/
theorem stepRealize_step (A B₀ g e x f y : N.carrier) :
    InternalRecursion.StepRealize N.carrier Evaluation.SetFormula.step
      ![A, B₀, g, e] x f y ↔
      (Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f.1 ∧
        Evaluation.EntriesOn N.carrier g.1 x.1 f.1 y.1) ∨
      (¬ Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f.1 ∧ y = e) := by
  simp [InternalRecursion.StepRealize, Evaluation.SetFormula.step,
    Evaluation.realize_valid N.transitive N.pair_mem,
    Evaluation.realize_entries N.transitive N.pair_mem]

/-- The two inclusions determine the output uniquely. -/
theorem entriesOn_unique {g x f y z : ZFSet.{u}} (hy : y ∈ N.carrier)
    (hz : z ∈ N.carrier) (hyE : Evaluation.EntriesOn N.carrier g x f y)
    (hzE : Evaluation.EntriesOn N.carrier g x f z) : y = z := by
  apply ZFSet.ext
  intro t
  constructor
  · intro ht
    obtain ⟨σ, p, hσp, hpg, v, hvf, htv⟩ := hyE.1 ⟨t, N.transitive hy ht⟩ ht
    have htv' : t = v.1 := congrArg Subtype.val htv
    rw [htv']
    exact hzE.2 σ p hσp hpg v hvf
  · intro ht
    obtain ⟨σ, p, hσp, hpg, v, hvf, htv⟩ := hzE.1 ⟨t, N.transitive hz ht⟩ ht
    have htv' : t = v.1 := congrArg Subtype.val htv
    rw [htv']
    exact hyE.2 σ p hσp hpg v hvf

/-- The totalized step is single-valued on any codomain. -/
theorem step_unique (A B₀ g e B : N.carrier) :
    InternalRecursion.StepUnique N Evaluation.SetFormula.step ![A, B₀, g, e] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_step] at hy hz
  rcases hy with ⟨hv, hyE⟩ | ⟨hnv, hye⟩
  · rcases hz with ⟨_hv, hzE⟩ | ⟨hnv', hze⟩
    · apply Subtype.ext
      exact entriesOn_unique N y.2 z.2 hyE hzE
    · exact False.elim (hnv' hv)
  · rcases hz with ⟨hv, _hzE⟩ | ⟨_hnv', hze⟩
    · exact False.elim (hnv hv)
    · apply Subtype.ext
      rw [hye, hze]

/-- The evaluation step reads its previous graph only at name predecessors. -/
theorem step_extensional (A B₀ g e : N.carrier) (hA : A.1.IsTransitive) :
    InternalRecursion.StepExtensional N Evaluation.SetFormula.step ![A, B₀, g, e]
      ⟨nameRelation A.1, nameRelation_mem N A⟩ := by
  intro x f f' y hagree
  by_cases hxA : x.1 ∈ A.1
  · have hR {σ : N.carrier} (hσ : NamePred σ.1 x.1) :
        ZFSet.pair σ.1 x.1 ∈ nameRelation A.1 := by
      exact mem_nameRelation.mpr ⟨PositiveTriples.namePred_mem_of_transitive hA hxA hσ, hxA, hσ⟩
    have hvalid : Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f.1 ↔
        Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f'.1 := by
      constructor
      · rintro ⟨hx, hv⟩
        refine ⟨hx, fun σ p v hσp hpg hvf' => ?_⟩
        exact hv σ p v hσp hpg ((hagree σ v (hR ⟨p.1, hσp⟩)).mpr hvf')
      · rintro ⟨hx, hv⟩
        refine ⟨hx, fun σ p v hσp hpg hvf => ?_⟩
        exact hv σ p v hσp hpg ((hagree σ v (hR ⟨p.1, hσp⟩)).mp hvf)
    have hentries : Evaluation.EntriesOn N.carrier g.1 x.1 f.1 y.1 ↔
        Evaluation.EntriesOn N.carrier g.1 x.1 f'.1 y.1 := by
      constructor
      · rintro ⟨hfwd, hbwd⟩
        constructor
        · intro t ht
          obtain ⟨σ, p, hσp, hpg, v, hvf, ht⟩ := hfwd t ht
          exact ⟨σ, p, hσp, hpg, v, (hagree σ v (hR ⟨p.1, hσp⟩)).mp hvf, ht⟩
        · intro σ p hσp hpg v hvf'
          exact hbwd σ p hσp hpg v ((hagree σ v (hR ⟨p.1, hσp⟩)).mpr hvf')
      · rintro ⟨hfwd, hbwd⟩
        constructor
        · intro t ht
          obtain ⟨σ, p, hσp, hpg, v, hvf', ht⟩ := hfwd t ht
          exact ⟨σ, p, hσp, hpg, v, (hagree σ v (hR ⟨p.1, hσp⟩)).mpr hvf', ht⟩
        · intro σ p hσp hpg v hvf
          exact hbwd σ p hσp hpg v ((hagree σ v (hR ⟨p.1, hσp⟩)).mp hvf)
    rw [stepRealize_step, stepRealize_step, hvalid, hentries]
  · have hf : ¬ Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f.1 :=
      fun h => hxA h.1
    have hf' : ¬ Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f'.1 :=
      fun h => hxA h.1
    rw [stepRealize_step, stepRealize_step]
    simp [hf, hf']

/-- Any level `B` closed under internal subsets of `B₀` makes the step total. -/
theorem step_total (A B₀ g B : N.carrier)
    (hclose : ∀ y : N.carrier, y.1 ⊆ B₀.1 → y.1 ∈ B.1) :
    InternalRecursion.StepTotal N Evaluation.SetFormula.step
      ![A, B₀, g, ⟨∅, empty_mem N⟩] B := by
  intro x f
  by_cases hv : Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x.1 f.1
  · let pred : ZFSet.{u} → Prop := fun t => ∃ σ : N.carrier, ∃ p : ZFSet.{u},
      ZFSet.pair σ.1 p ∈ x.1 ∧ p ∈ g.1 ∧ p ∈ N.carrier ∧
        ZFSet.pair σ.1 t ∈ f.1
    let ψ : setLanguage.BoundedFormula (Fin 3) 1 :=
      Evaluation.SetFormula.generatedEntry (bvar (n := 1) 0)
        (param (n := 1) 0) (param (n := 1) 1) (param (n := 1) 2)
    let params : Fin 3 → N.carrier := ![x, f, g]
    have hsem (t : N.carrier) : UnaryRealize N.carrier ψ params t ↔ pred t.1 := by
      simpa [ψ, params, pred, UnaryRealize] using
        (Evaluation.realize_generatedEntry (C := N.carrier) N.transitive N.pair_mem
          (bvar (n := 1) 0) (param (n := 1) 0) (param (n := 1) 1)
          (param (n := 1) 2) (v := params) (xs := ![t]))
    let yset : ZFSet.{u} := ZFSet.sep pred B₀.1
    have hyM : yset ∈ N.carrier := by
      exact ZFCForcingTheorem.sep_mem_of_unaryRealize B₀.2 pred ψ params
        (fun t _ht => hsem t)
    let y : N.carrier := ⟨yset, hyM⟩
    have hysub : y.1 ⊆ B₀.1 := by
      intro t ht
      exact (ZFSet.mem_sep.mp ht).1
    have hyE : Evaluation.EntriesOn N.carrier g.1 x.1 f.1 y.1 := by
      constructor
      · intro t ht
        obtain ⟨σ, p, hσp, hpg, hpN, hval⟩ := (ZFSet.mem_sep.mp ht).2
        exact ⟨σ, ⟨p, hpN⟩, hσp, hpg, t, hval, rfl⟩
      · intro σ p hσp hpg v hvf
        apply ZFSet.mem_sep.mpr
        exact ⟨hv.2 σ p v hσp hpg hvf, σ, p.1, hσp, hpg, p.2, hvf⟩
    refine ⟨y, hclose y hysub,
      (stepRealize_step N A B₀ g ⟨∅, empty_mem N⟩ x f y).mpr ?_⟩
    exact Or.inl ⟨hv, hyE⟩
  · let y : N.carrier := ⟨∅, empty_mem N⟩
    have hyB : y.1 ∈ B.1 := by
      apply hclose y
      intro t ht
      exact False.elim (ZFSet.notMem_empty t ht)
    refine ⟨y, hyB,
      (stepRealize_step N A B₀ g ⟨∅, empty_mem N⟩ x f y).mpr ?_⟩
    exact Or.inr ⟨hv, rfl⟩

/-- Internal recursion computes name evaluation on a transitive domain. -/
theorem exists_valG_graph_on (A B₀ g B δ f : N.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) (hf : RankHierarchy.IsHierarchyApprox N δ f)
    (hB₀ : B₀.1 = RankHierarchy.levelValue N δ f) (hA : A.1.IsTransitive)
    (hA_mem : A.1 ∈ B₀.1)
    (hclose : ∀ y : N.carrier, y.1 ⊆ B₀.1 → y.1 ∈ B.1) :
    ∃ F : N.carrier, ZFSet.IsFunc A.1 B.1 F.1 ∧
      ∀ x : ZFSet.{u}, x ∈ N.carrier → x ∈ A.1 →
        ZFSet.pair x (valG (conditionSet g.1) x) ∈ F.1 := by
  let e : N.carrier := ⟨∅, empty_mem N⟩
  let R : N.carrier := ⟨nameRelation A.1, nameRelation_mem N A⟩
  obtain ⟨F, hFfunc, hFrec⟩ := InternalRecursion.internal_recursion_exists N
    Evaluation.SetFormula.step ![A, B₀, g, e] A B R
    (nameRelation_wf N A) (step_extensional N A B₀ g e hA)
    (step_unique N A B₀ g e B) (step_total N A B₀ g B hclose)
    (nameRelation_subset N A)
  have hA_level : A.1 ∈ RankHierarchy.levelValue N δ f := by
    rwa [← hB₀]
  have hA_rank : ZFSet.rank A.1 < ZFSet.rank δ.1 :=
    ((RankHierarchy.mem_levelValue_rank_of_approx N hδord hf δ.1 δ.2 hδord
      (fun _ h => h) A.1).mp hA_level).2
  have mem_B₀_of_rank {z : ZFSet.{u}} (hzM : z ∈ N.carrier)
      (hzrank : ZFSet.rank z < ZFSet.rank δ.1) : z ∈ B₀.1 := by
    rw [hB₀]
    exact (RankHierarchy.mem_levelValue_rank_of_approx N hδord hf δ.1 δ.2 hδord
      (fun _ h => h) z).mpr ⟨hzM, hzrank⟩
  have hval : ∀ x : ZFSet.{u}, x ∈ N.carrier → x ∈ A.1 →
      ZFSet.pair x (valG (conditionSet g.1) x) ∈ F.1 := by
    intro x
    induction x using wf_namePred.induction with
    | h x ih =>
      intro hxM hxA
      have mem_A_of_pred {σ : ZFSet.{u}} (hσ : NamePred σ x) : σ ∈ A.1 :=
        PositiveTriples.namePred_mem_of_transitive hA hxA hσ
      have value_eq {σ v : N.carrier} (hσ : NamePred σ.1 x)
          (hvf : ZFSet.pair σ.1 v.1 ∈ F.1) :
          v.1 = valG (conditionSet g.1) σ.1 := by
        have hσA := mem_A_of_pred hσ
        have hσF := ih σ.1 hσ σ.2 hσA
        obtain ⟨w, _hwF, huniq⟩ := hFfunc.2 σ.1 hσA
        exact (huniq v.1 hvf).trans (huniq _ hσF).symm
      obtain ⟨y, hyF, _huniq⟩ := hFfunc.2 x hxA
      have hyM : y ∈ N.carrier := (mem_carrier_of_pair_mem F.2 hyF).2
      let yc : N.carrier := ⟨y, hyM⟩
      have hvalid : Evaluation.ValidOn N.carrier g.1 A.1 B₀.1 x F.1 := by
        refine ⟨hxA, fun σ p v hσp hpg hvf => ?_⟩
        have hσ : NamePred σ.1 x := ⟨p.1, hσp⟩
        have hσA := mem_A_of_pred hσ
        have hv_eq := value_eq hσ hvf
        have hσF := ih σ.1 hσ σ.2 hσA
        have hvM : valG (conditionSet g.1) σ.1 ∈ N.carrier :=
          (mem_carrier_of_pair_mem F.2 hσF).2
        rw [hv_eq]
        apply mem_B₀_of_rank hvM
        exact (ZFCCohenLevy.OrdinalPreservation.rank_valG_le
          (conditionSet g.1) σ.1).trans_lt
            ((ZFSet.rank_lt_of_mem hσA).trans hA_rank)
      have hs := hFrec ⟨x, hxM⟩ yc hyF
      rw [stepRealize_step] at hs
      have hyE : Evaluation.EntriesOn N.carrier g.1 x F.1 y := by
        rcases hs with ⟨_hv, hyE⟩ | ⟨hnv, _hye⟩
        · exact hyE
        · exact False.elim (hnv hvalid)
      have hy_eq : y = valG (conditionSet g.1) x := by
        apply ZFSet.ext
        intro t
        constructor
        · intro ht
          obtain ⟨σ, p, hσp, hpg, v, hvf, htv⟩ :=
            hyE.1 ⟨t, N.transitive hyM ht⟩ ht
          have hσ : NamePred σ.1 x := ⟨p.1, hσp⟩
          have hv_eq := value_eq hσ hvf
          have htv' : t = v.1 := congrArg Subtype.val htv
          rw [htv', hv_eq]
          exact mem_valG.mpr ⟨σ.1, p.1, hσp, hpg, rfl⟩
        · intro ht
          obtain ⟨σ, p, hσp, hpg, htv⟩ := mem_valG.mp ht
          rw [htv]
          have hcomp := mem_carrier_of_pair_mem hxM hσp
          have hσ : NamePred σ x := ⟨p, hσp⟩
          have hσA := mem_A_of_pred hσ
          have hσF := ih σ hσ hcomp.1 hσA
          have hvM : valG (conditionSet g.1) σ ∈ N.carrier :=
            (mem_carrier_of_pair_mem F.2 hσF).2
          exact hyE.2 ⟨σ, hcomp.1⟩ ⟨p, hcomp.2⟩ hσp hpg
            ⟨valG (conditionSet g.1) σ, hvM⟩ hσF
      rwa [hy_eq] at hyF
  exact ⟨F, hFfunc, hval⟩

/-- Name evaluation by an internal set of conditions stays in any transitive
ZFC carrier containing both the name and that set. -/
theorem valG_mem (τ g : N.carrier) :
    valG (conditionSet g.1) τ.1 ∈ N.carrier := by
  let A : N.carrier := ⟨InternalNames.internalTransitiveClosure N τ.1 τ.2,
    InternalNames.internalTransitiveClosure_carrier N τ.1 τ.2⟩
  have hA : A.1.IsTransitive :=
    InternalNames.isTransitive_internalTransitiveClosure N τ.1 τ.2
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
  obtain ⟨F, _hFfunc, hval⟩ := exists_valG_graph_on N A B₀ g B δ f
    hδord hf rfl hA hA_mem hclose
  have hroot : τ.1 ∈ A.1 := InternalNames.mem_internalTransitiveClosure N τ.1 τ.2
  have hp := hval τ.1 τ.2 hroot
  exact (mem_carrier_of_pair_mem F.2 hp).2

end Evaluation

end Model

section GenericFilter

open ZFCCohenLevy.Coordinates

variable {M N : ZFCTransModel.{u}} {P : ForcingPoset M} {G : Set ZFSet.{u}}

/-- On hereditary `P`-names, evaluation by the external filter agrees with
evaluation by its internal filter object. -/
theorem valG_conditionSet_filterObject (hG : IsMGenericFilter P G) {τ : ZFSet.{u}}
    (hτ : IsPName P τ) :
    valG (conditionSet (filterObject P G)) τ = valG G τ := by
  induction τ using wf_rankLt.induction with
  | h τ ih =>
    have entry {σ p : ZFSet.{u}} (hp : ZFSet.pair σ p ∈ τ) :
        p ∈ P.P ∧ IsPName P σ := by
      obtain ⟨σ', p', hpP, he, hσ'⟩ := IsPName.iff.mp hτ _ hp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨hpP, hσ'⟩
    apply ZFSet.ext
    intro x
    simp only [mem_valG]
    constructor
    · rintro ⟨σ, p, hp, hpg, rfl⟩
      obtain ⟨hpP, hσ⟩ := entry hp
      have hpG := (mem_filterObject_iff P hG.one_mem).mp hpg |>.2
      exact ⟨σ, p, hp, hpG, ih σ (rank_lt_of_pair_mem hp) hσ⟩
    · rintro ⟨σ, p, hp, hpG, rfl⟩
      obtain ⟨hpP, hσ⟩ := entry hp
      have hpg : p ∈ conditionSet (filterObject P G) :=
        (mem_filterObject_iff P hG.one_mem).mpr ⟨hpP, hpG⟩
      exact ⟨σ, p, hp, hpg, (ih σ (rank_lt_of_pair_mem hp) hσ).symm⟩

/-- A ZFC carrier containing the ground carrier and the internal filter object
contains every value of a ground name. -/
theorem valG_mem_of_filterObject_mem (hMN : M.carrier ⊆ N.carrier)
    (hG : IsMGenericFilter P G) (hg : filterObject P G ∈ N.carrier)
    {τ : ZFSet.{u}} (hτM : τ ∈ M.carrier) (hτ : IsPName P τ) :
    valG G τ ∈ N.carrier := by
  rw [← valG_conditionSet_filterObject hG hτ]
  exact Evaluation.valG_mem N ⟨τ, hMN hτM⟩ ⟨filterObject P G, hg⟩

/-- Carrier inclusion follows immediately from name-wise evaluation. -/
theorem mgCarrier_subset_of_filterObject_mem (hMN : M.carrier ⊆ N.carrier)
    (hG : IsMGenericFilter P G) (hg : filterObject P G ∈ N.carrier) :
    mgCarrier P G ⊆ N.carrier := by
  rintro x ⟨τ, hτM, hτ, rfl⟩
  exact valG_mem_of_filterObject_mem hMN hG hg hτM hτ

/-- The generic-filter object belongs to its packaged name extension. -/
theorem filterObject_mem_model {E : PNameGenericExtension P G} :
    filterObject P G ∈ E.toZFCTransModel.carrier := by
  simpa only [filterObject] using E.gName_mem_model

end GenericFilter

section ProductCarrier

open ZFCCohenLevy.Coordinates
open ZFCCohenLevy.GroundProduct

/-- First-coordinate projection of an internal set of ordered pairs. -/
noncomputable def firstProjection (A B j : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ q : ZFSet.{u}, q ∈ B ∧ ZFSet.pair p q ∈ j) A

/-- Second-coordinate projection of an internal set of ordered pairs. -/
noncomputable def secondProjection (A B j : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ p : ZFSet.{u}, p ∈ A ∧ ZFSet.pair p q ∈ j) B

@[simp] theorem mem_firstProjection {A B j p : ZFSet.{u}} :
    p ∈ firstProjection A B j ↔ p ∈ A ∧ ∃ q : ZFSet.{u},
      q ∈ B ∧ ZFSet.pair p q ∈ j := by
  simp [firstProjection]

@[simp] theorem mem_secondProjection {A B j q : ZFSet.{u}} :
    q ∈ secondProjection A B j ↔ q ∈ B ∧ ∃ p : ZFSet.{u},
      p ∈ A ∧ ZFSet.pair p q ∈ j := by
  simp [secondProjection]

namespace ProjectionFormula

/-- Parameters are `j,B`; the input is the first coordinate. -/
def firstBody : setLanguage.BoundedFormula (Fin 2) 1 :=
  (Architecture.pairMem (bvar 0) (bvar 1) (param 0) ⊓ mem (bvar 1) (param 1)).ex

/-- Parameters are `j,A`; the input is the second coordinate. -/
def secondBody : setLanguage.BoundedFormula (Fin 2) 1 :=
  (Architecture.pairMem (bvar 1) (bvar 0) (param 0) ⊓ mem (bvar 1) (param 1)).ex

end ProjectionFormula

variable {M N : ZFCTransModel.{u}}

/-- The first projection is internal by Separation. -/
theorem firstProjection_mem {A B j : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hB : B ∈ N.carrier) (hj : j ∈ N.carrier) :
    firstProjection A B j ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hA _
    ProjectionFormula.firstBody ![⟨j, hj⟩, ⟨B, hB⟩]
  intro p _hp
  let _ := carrierStructure N.carrier
  simp [UnaryRealize, ProjectionFormula.firstBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨q, hpq, _hqN, hqB⟩
    exact ⟨q, hqB, hpq⟩
  · rintro ⟨q, hqB, hpq⟩
    have hqN : q ∈ N.carrier := N.transitive hB hqB
    exact ⟨q, hpq, hqN, hqB⟩

/-- The second projection is internal by Separation. -/
theorem secondProjection_mem {A B j : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hB : B ∈ N.carrier) (hj : j ∈ N.carrier) :
    secondProjection A B j ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hB _
    ProjectionFormula.secondBody ![⟨j, hj⟩, ⟨A, hA⟩]
  intro q _hq
  let _ := carrierStructure N.carrier
  simp [UnaryRealize, ProjectionFormula.secondBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨p, hpq, _hpN, hpA⟩
    exact ⟨p, hpA, hpq⟩
  · rintro ⟨p, hpA, hpq⟩
    have hpN : p ∈ N.carrier := N.transitive hA hpA
    exact ⟨p, hpq, hpN, hpA⟩

/-- The internal object of a literal product filter is the product of the two
internal filter objects. -/
theorem filterObject_product {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hH : IsMGenericFilter Q H)
    (hJ : IsMGenericFilter (productPoset P Q) (productFilter G H)) :
    filterObject (productPoset P Q) (productFilter G H) =
      ZFSet.prod (filterObject P G) (filterObject Q H) := by
  apply ZFSet.ext
  intro z
  rw [mem_filterObject_iff _ hJ.one_mem, ZFSet.mem_prod]
  constructor
  · rintro ⟨hzP, hzJ⟩
    obtain ⟨p, q, hpG, hqH, rfl⟩ := mem_productFilter.mp hzJ
    have hpP : p ∈ P.P := hG.subset hpG
    have hqP : q ∈ Q.P := hH.subset hqH
    exact ⟨p, (mem_filterObject_iff P hG.one_mem).mpr ⟨hpP, hpG⟩,
      q, (mem_filterObject_iff Q hH.one_mem).mpr ⟨hqP, hqH⟩, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨hpP, hpG⟩ := (mem_filterObject_iff P hG.one_mem).mp hp
    obtain ⟨hqP, hqH⟩ := (mem_filterObject_iff Q hH.one_mem).mp hq
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hpP, hqP⟩,
      mem_productFilter.mpr ⟨p, q, hpG, hqH, rfl⟩⟩

/-- Lifting a ground poset does not change its filter object. -/
theorem filterObject_liftPoset {hsub : M.carrier ⊆ N.carrier}
    {Q : ForcingPoset M} {H : Set ZFSet.{u}} (hH : IsMGenericFilter (liftPoset hsub Q) H) :
    filterObject (liftPoset hsub Q) H = filterObject Q H := by
  apply ZFSet.ext
  intro p
  rw [mem_filterObject_iff (liftPoset hsub Q) hH.one_mem]
  change (p ∈ Q.P ∧ p ∈ H) ↔ p ∈ filterObject Q H
  exact (mem_filterObject_iff Q hH.one_mem).symm

/-- Genericity over a larger model projects to genericity over the ground. -/
theorem groundGenericOfLift {hsub : M.carrier ⊆ N.carrier}
    {Q : ForcingPoset M} {H : Set ZFSet.{u}}
    (hH : IsMGenericFilter (liftPoset hsub Q) H) : IsMGenericFilter Q H where
  one_mem := hH.one_mem
  subset := hH.subset
  upward := hH.upward
  compatible := hH.compatible
  dense := by
    intro D hDM hD
    exact hH.dense D (hsub hDM) hD

/-- The first projection of the product-filter object is the first filter. -/
theorem firstProjection_productFilter {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hH : IsMGenericFilter Q H)
    (hJ : IsMGenericFilter (productPoset P Q) (productFilter G H)) :
    firstProjection P.P Q.P (filterObject (productPoset P Q) (productFilter G H)) =
      filterObject P G := by
  apply ZFSet.ext
  intro p
  rw [mem_firstProjection, mem_filterObject_iff P hG.one_mem]
  constructor
  · rintro ⟨hpP, q, hqQ, hpq⟩
    obtain ⟨_hpqP, hpqJ⟩ := (mem_filterObject_iff _ hJ.one_mem).mp hpq
    obtain ⟨p', q', hpG, hqH, he⟩ := mem_productFilter.mp hpqJ
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hpP, hpG⟩
  · rintro ⟨hpP, hpG⟩
    refine ⟨hpP, Q.one, Q.one_mem, (mem_filterObject_iff _ hJ.one_mem).mpr ?_⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hpP, Q.one_mem⟩,
      mem_productFilter.mpr ⟨p, Q.one, hpG, hH.one_mem, rfl⟩⟩

/-- The second projection of the product-filter object is the second filter. -/
theorem secondProjection_productFilter {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (hG : IsMGenericFilter P G) (hH : IsMGenericFilter Q H)
    (hJ : IsMGenericFilter (productPoset P Q) (productFilter G H)) :
    secondProjection P.P Q.P (filterObject (productPoset P Q) (productFilter G H)) =
      filterObject Q H := by
  apply ZFSet.ext
  intro q
  rw [mem_secondProjection, mem_filterObject_iff Q hH.one_mem]
  constructor
  · rintro ⟨hqQ, p, hpP, hpq⟩
    obtain ⟨_hpqP, hpqJ⟩ := (mem_filterObject_iff _ hJ.one_mem).mp hpq
    obtain ⟨p', q', hpG, hqH, he⟩ := mem_productFilter.mp hpqJ
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hqQ, hqH⟩
  · rintro ⟨hqQ, hqH⟩
    refine ⟨hqQ, P.one, P.one_mem, (mem_filterObject_iff _ hJ.one_mem).mpr ?_⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨P.one_mem, hqQ⟩,
      mem_productFilter.mpr ⟨P.one, q, hG.one_mem, hqH, rfl⟩⟩

/-- The canonical packaged extension by a ground--ground product filter. -/
theorem productGenericExtension {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    PNameGenericExtension (productPoset P Q)
      (productFilter G H) :=
  ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M _)
    (productFilter_generic E F.generic)

/-- The ground--ground product carrier is exactly the two-step carrier. -/
theorem product_extension_eq_twoStep {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    (productGenericExtension E F).toZFCTransModel = F.toZFCTransModel := by
  let R := productPoset P Q
  let J := productFilter G H
  let L := productGenericExtension E F
  have hG : IsMGenericFilter P G := E.generic
  have hH : IsMGenericFilter (liftPoset E.ext_toModel Q) H := F.generic
  have hHg : IsMGenericFilter Q H := groundGenericOfLift hH
  have hJ : IsMGenericFilter R J := productFilter_generic E hH
  have hML : M.carrier ⊆ L.toZFCTransModel.carrier := L.ext_toModel
  have hjL : filterObject R J ∈ L.toZFCTransModel.carrier := filterObject_mem_model (E := L)
  have hgL : filterObject P G ∈ L.toZFCTransModel.carrier := by
    have hp := firstProjection_mem (N := L.toZFCTransModel)
      (hML P.P_mem) (hML Q.P_mem) hjL
    rwa [firstProjection_productFilter hG hHg hJ] at hp
  have hhL : filterObject Q H ∈ L.toZFCTransModel.carrier := by
    have hp := secondProjection_mem (N := L.toZFCTransModel)
      (hML P.P_mem) (hML Q.P_mem) hjL
    rwa [secondProjection_productFilter hG hHg hJ] at hp
  have hNL : E.toZFCTransModel.carrier ⊆ L.toZFCTransModel.carrier :=
    mgCarrier_subset_of_filterObject_mem hML hG hgL
  apply zfcTransModel_ext
  apply Set.Subset.antisymm
  · apply mgCarrier_subset_of_filterObject_mem
      (fun _ hx => F.ext_toModel (E.ext_toModel hx)) hJ
    rw [filterObject_product hG hHg hJ]
    apply ZFCCohenLevyAudit.prod_mem_internal
    · exact F.ext_toModel (filterObject_mem_model (E := E))
    · rw [← filterObject_liftPoset hH]
      exact filterObject_mem_model (E := F)
  · apply mgCarrier_subset_of_filterObject_mem hNL hH
    rwa [filterObject_liftPoset hH]

/-- Genuine composition of two forcing steps when the second poset is the lift
of a ground-model poset. -/
theorem ground_two_step_iteration_trans {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (F : PNameGenericExtension (liftPoset E.ext_toModel Q) H) :
    ForcingExtends M F.toZFCTransModel := by
  have hprod : ForcingExtends M (productGenericExtension E F).toZFCTransModel :=
    ⟨productPoset P Q, productFilter G H,
      productGenericExtension E F, rfl⟩
  rwa [product_extension_eq_twoStep E F] at hprod

#print axioms ZFCForcingIteration.Evaluation.exists_valG_graph_on
#print axioms ZFCForcingIteration.Evaluation.valG_mem
#print axioms ZFCForcingIteration.valG_conditionSet_filterObject
#print axioms ZFCForcingIteration.mgCarrier_subset_of_filterObject_mem
#print axioms ZFCForcingIteration.filterObject_product
#print axioms ZFCForcingIteration.product_extension_eq_twoStep
#print axioms ZFCForcingIteration.ground_two_step_iteration_trans

end ProductCarrier

end ZFCForcingIteration
