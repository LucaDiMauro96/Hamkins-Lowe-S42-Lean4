import Standalone.HL.HamkinsLoweModal
import Standalone.HL.S42Unraveling
import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem
import Standalone.HL.ZFCCohenLevy
import Standalone.HL.HamkinsLoweComplete
import Standalone.HL.ZFCForcingIteration
import Standalone.HL.HamkinsLoweMain

set_option warningAsError true

/-!
# Hamkins–Löwe: concrete box syntax, `.2`, and control infrastructure

The module proves a uniform first-order forcing box and its correctness, the
CTM `.2` law via an internal product projection, equivalence of one-step and
complete finite-pattern controls, finite reindexing, the `Def` recursion and
its fixed-level absoluteness, and a genuine first semantic collapse button.
The final assembly discharges box syntax and `.2`, leaving only a genuine
`V_eq_L` sentence and its rooted independent controls.

It does not prove `UniformDefinableOverFormula`, a closed `V_eq_L` sentence,
`exists_ctm_controls_of_V_eq_L`, or `hamkins_lowe_unconditional`.  The
non-ccc independence gap and the higher-GCH control construction remain
explicit rather than being replaced by semantic stubs.
-/

namespace HamkinsLoweModal.IndependentControls

open HamkinsLoweModal

universe u v

/-- One-step independence operations for a finite family of buttons and
switches.  A button operation presses exactly the selected button; a switch
operation sets exactly the selected switch.  Every other control keeps its
current value. -/
structure OneStepControlFamilyModal {W : Type u} {α : Type u}
    (F : ModalFrame W α) (r : W) (ι κ : Type v) [Fintype ι] [Fintype κ] :
    Type (max u v) where
  button : ι → ModalFormula α
  switch : κ → ModalFormula α
  initially_unpressed : ∀ i, ¬ Satisfies F r (ModalFormula.box (button i))
  push : ∀ (w : W) (i : ι), ∃ v : W, F.R w v ∧
    Satisfies F v (ModalFormula.box (button i)) ∧
    (∀ j, j ≠ i →
      (Satisfies F w (ModalFormula.box (button j)) ↔
        Satisfies F v (ModalFormula.box (button j)))) ∧
    ∀ j, Satisfies F w (switch j) ↔ Satisfies F v (switch j)
  setSwitch : ∀ (w : W) (j : κ) (b : Bool), ∃ v : W, F.R w v ∧
    (Satisfies F v (switch j) ↔ b = true) ∧
    (∀ i, Satisfies F w (ModalFormula.box (button i)) ↔
      Satisfies F v (ModalFormula.box (button i))) ∧
    ∀ k, k ≠ j →
      (Satisfies F w (switch k) ↔ Satisfies F v (switch k))

/-- The current Boolean values of any switch family, without the universe
restriction of the existing `currentSwitches` helper. -/
noncomputable def controlValues {W α : Type u} {κ : Type v}
    (F : ModalFrame W α) (s : κ → ModalFormula α) (w : W) : κ → Bool := by
  classical
  exact fun j => decide (Satisfies F w (s j))

@[simp] theorem controlValues_eq_true {W α : Type u} {κ : Type v}
    (F : ModalFrame W α) (s : κ → ModalFormula α) (w : W) (j : κ) :
    controlValues F s w j = true ↔ Satisfies F w (s j) := by
  classical
  simp [controlValues]

namespace OneStepControlFamilyModal

variable {W : Type u} {α : Type u} {F : ModalFrame W α} {r : W}
variable {ι κ : Type v} [Fintype ι] [Fintype κ]

/-- Push every button in a duplicate-free list, preserving all unlisted
buttons and every switch at each step. -/
theorem exists_push_list (C : OneStepControlFamilyModal F r ι κ)
    (hrefl : IsReflexive F) (htrans : IsTransitive F) (w : W) :
    ∀ l : List ι, l.Nodup → ∃ v : W, F.R w v ∧
      (∀ i ∈ l, Satisfies F v (ModalFormula.box (C.button i))) ∧
      (∀ i, i ∉ l →
        (Satisfies F w (ModalFormula.box (C.button i)) ↔
          Satisfies F v (ModalFormula.box (C.button i)))) ∧
      ∀ j, Satisfies F w (C.switch j) ↔ Satisfies F v (C.switch j) := by
  intro l
  induction l with
  | nil =>
      intro _hnodup
      refine ⟨w, hrefl w, ?_, ?_, ?_⟩
      · intro i hi
        simp at hi
      · intro _i _hi
        exact Iff.rfl
      · intro _j
        exact Iff.rfl
  | cons i l ih =>
      intro hnodup
      have hi : i ∉ l := (List.nodup_cons.mp hnodup).1
      have hl : l.Nodup := (List.nodup_cons.mp hnodup).2
      obtain ⟨v, hwv, hvpressed, hvoutside, hvswitch⟩ := ih hl
      obtain ⟨z, hvz, hiz, hzbutton, hzswitch⟩ := C.push v i
      refine ⟨z, htrans w v z hwv hvz, ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hiz
        · have hji : j ≠ i := by
            intro h
            subst j
            exact hi hj
          exact (hzbutton j hji).mp (hvpressed j hj)
      · intro j hj
        have hjl : j ∉ l := by
          intro hjl
          exact hj (List.mem_cons_of_mem i hjl)
        have hji : j ≠ i := by
          intro h
          subst j
          exact hj (by simp)
        exact (hvoutside j hjl).trans (hzbutton j hji)
      · intro j
        exact (hvswitch j).trans (hzswitch j)

/-- Set every switch in a duplicate-free list to its prescribed value,
preserving all unset switches and every (possibly pressed) button. -/
theorem exists_setSwitch_list (C : OneStepControlFamilyModal F r ι κ)
    (hrefl : IsReflexive F) (htrans : IsTransitive F) (w : W)
    (ε : κ → Bool) : ∀ l : List κ, l.Nodup → ∃ v : W, F.R w v ∧
      (∀ j ∈ l, Satisfies F v (C.switch j) ↔ ε j = true) ∧
      (∀ j, j ∉ l →
        (Satisfies F w (C.switch j) ↔ Satisfies F v (C.switch j))) ∧
      ∀ i, Satisfies F w (ModalFormula.box (C.button i)) ↔
        Satisfies F v (ModalFormula.box (C.button i)) := by
  intro l
  induction l with
  | nil =>
      intro _hnodup
      refine ⟨w, hrefl w, ?_, ?_, ?_⟩
      · intro j hj
        simp at hj
      · intro _j _hj
        exact Iff.rfl
      · intro _i
        exact Iff.rfl
  | cons j l ih =>
      intro hnodup
      have hj : j ∉ l := (List.nodup_cons.mp hnodup).1
      have hl : l.Nodup := (List.nodup_cons.mp hnodup).2
      obtain ⟨v, hwv, hvset, hvoutside, hvbutton⟩ := ih hl
      obtain ⟨z, hvz, hjz, hzbutton, hzswitch⟩ := C.setSwitch v j (ε j)
      refine ⟨z, htrans w v z hwv hvz, ?_, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hjz
        · have hkj : k ≠ j := by
            intro h
            subst k
            exact hj hk
          exact (hzswitch k hkj).symm.trans (hvset k hk)
      · intro k hk
        have hkl : k ∉ l := by
          intro hkl
          exact hk (List.mem_cons_of_mem j hkl)
        have hkj : k ≠ j := by
          intro h
          subst k
          exact hk (by simp)
        exact (hvoutside k hkl).trans (hzswitch k hkj)
      · intro i
        exact (hvbutton i).trans (hzbutton i)

end OneStepControlFamilyModal

variable {W : Type u} {α : Type u} {F : ModalFrame W α} {r : W}
variable {ι κ : Type v} [Fintype ι] [Fintype κ]

/-- The complete finite-pattern interface is the reflexive-transitive closure
of the usual one-button and one-switch independence operations. -/
noncomputable def OneStepControlFamilyModal.toIndependentControlFamilyModal
    (C : OneStepControlFamilyModal F r ι κ)
    (hrefl : IsReflexive F) (htrans : IsTransitive F) :
    IndependentControlFamilyModal F r ι κ where
  button := C.button
  switch := C.switch
  initially_unpressed := C.initially_unpressed
  realize := by
    classical
    intro w A hA ε
    obtain ⟨v, hwv, hvpressed, hvoutside, _hvswitch⟩ :=
      C.exists_push_list hrefl htrans w A.toList (Finset.nodup_toList A)
    obtain ⟨z, hvz, hzset, _hzoutside, hzbutton⟩ :=
      C.exists_setSwitch_list hrefl htrans v ε Finset.univ.toList
        (Finset.nodup_toList Finset.univ)
    refine ⟨z, htrans w v z hwv hvz,
      (satisfies_controlPattern F z C.button C.switch A ε).mpr ⟨?_, ?_⟩⟩
    · intro i
      constructor
      · intro hiA
        exact (hzbutton i).mp (hvpressed i (Finset.mem_toList.mpr hiA))
      · intro hiA hiz
        have hiv : Satisfies F v (ModalFormula.box (C.button i)) :=
          (hzbutton i).mpr hiz
        have hil : i ∉ A.toList := by
          simpa only [Finset.mem_toList] using hiA
        have hiw : Satisfies F w (ModalFormula.box (C.button i)) :=
          (hvoutside i hil).mpr hiv
        exact hiA (hA i hiw)
    · intro j
      exact hzset j (Finset.mem_toList.mpr (Finset.mem_univ j))

/-- Conversely, the complete-pattern operation supplies the usual one-step
operations, by prescribing the current values of all other controls. -/
noncomputable def IndependentControlFamilyModal.toOneStepControlFamilyModal
    (C : IndependentControlFamilyModal F r ι κ) :
    OneStepControlFamilyModal F r ι κ where
  button := C.button
  switch := C.switch
  initially_unpressed := C.initially_unpressed
  push := by
    classical
    intro w i
    let A : Finset ι := pressedButtons F C.button w ∪ {i}
    obtain ⟨v, hwv, hv⟩ := C.realize w A (by
      intro j hj
      exact Finset.mem_union_left {i} ((mem_pressedButtons F C.button w j).mpr hj))
      (controlValues F C.switch w)
    have hp := (satisfies_controlPattern F v C.button C.switch A
      (controlValues F C.switch w)).mp hv
    refine ⟨v, hwv, (hp.1 i).1 (Finset.mem_union_right _ (by simp)), ?_, ?_⟩
    · intro j hji
      have hjA : j ∈ A ↔ Satisfies F w (ModalFormula.box (C.button j)) := by
        constructor
        · intro hj
          rcases Finset.mem_union.mp hj with hj | hj
          · exact (mem_pressedButtons F C.button w j).mp hj
          · have hji' : j = i := by simpa using hj
            exact (hji hji').elim
        · intro hj
          exact Finset.mem_union_left {i} ((mem_pressedButtons F C.button w j).mpr hj)
      constructor
      · intro hj
        exact (hp.1 j).1 (hjA.mpr hj)
      · intro hj
        by_contra hjw
        have hjnot : j ∉ A := by
          intro hmem
          exact hjw (hjA.mp hmem)
        exact (hp.1 j).2 hjnot hj
    · intro j
      exact (controlValues_eq_true F C.switch w j).symm.trans (hp.2 j).symm
  setSwitch := by
    classical
    intro w j b
    let ε : κ → Bool := Function.update (controlValues F C.switch w) j b
    obtain ⟨v, hwv, hv⟩ := C.realize w (pressedButtons F C.button w) (by
      intro i hi
      exact (mem_pressedButtons F C.button w i).mpr hi) ε
    have hp := (satisfies_controlPattern F v C.button C.switch
      (pressedButtons F C.button w) ε).mp hv
    refine ⟨v, hwv, ?_, ?_, ?_⟩
    · simpa only [ε, Function.update_self] using hp.2 j
    · intro i
      constructor
      · intro hi
        exact (hp.1 i).1 ((mem_pressedButtons F C.button w i).mpr hi)
      · intro hi
        by_contra hiw
        have hinot : i ∉ pressedButtons F C.button w := by
          intro hmem
          exact hiw ((mem_pressedButtons F C.button w i).mp hmem)
        exact (hp.1 i).2 hinot hi
    · intro k hkj
      have hk := hp.2 k
      rw [show ε k = controlValues F C.switch w k from
        Function.update_of_ne hkj b (controlValues F C.switch w)] at hk
      exact (controlValues_eq_true F C.switch w k).symm.trans hk.symm

/-- On a reflexive-transitive frame, one-step independence and complete
finite-pattern independence are equivalent. -/
theorem nonempty_oneStepControlFamilyModal_iff
    (hrefl : IsReflexive F) (htrans : IsTransitive F) :
    Nonempty (OneStepControlFamilyModal F r ι κ) ↔
      Nonempty (IndependentControlFamilyModal F r ι κ) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.toIndependentControlFamilyModal hrefl htrans⟩
  · rintro ⟨C⟩
    exact ⟨C.toOneStepControlFamilyModal⟩

end HamkinsLoweModal.IndependentControls

namespace HamkinsLoweComplete

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open HamkinsLoweModal.S42Integration
open HamkinsLoweMain

universe u

/-- The rooted CTM control obligation, equivalently expressed by the exact
one-step operations used in the Hamkins--Löwe construction. -/
theorem ctm_arbitrarilyLargeControlsAt_iff_oneStep (r : CTM.{u}) :
    ctm_arbitrarilyLargeControlsAt r ↔
      ∀ (ι κ : Type (u + 1)) [Fintype ι] [Fintype κ],
        Nonempty (OneStepControlFamilyModal
          (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r ι κ) := by
  let hrefl : IsReflexive
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) :=
    fun N => ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl N.1
  let htrans : IsTransitive
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) :=
    ZFCForcingIteration.General.sentenceForcingFrame_isTransitive _
  constructor
  · intro h ι κ _ _
    exact (nonempty_oneStepControlFamilyModal_iff hrefl htrans).mpr (h ι κ)
  · intro h ι κ _ _
    exact (nonempty_oneStepControlFamilyModal_iff hrefl htrans).mp (h ι κ)

#print axioms HamkinsLoweComplete.ctm_arbitrarilyLargeControlsAt_iff_oneStep

end HamkinsLoweComplete

#print axioms HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal.exists_push_list
#print axioms HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal.exists_setSwitch_list
#print axioms HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal.toIndependentControlFamilyModal
#print axioms HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal.toOneStepControlFamilyModal
#print axioms HamkinsLoweModal.IndependentControls.nonempty_oneStepControlFamilyModal_iff


namespace HamkinsLoweUnconditionalAudit

open FirstOrder
open HamkinsLoweModal
open HamkinsLoweComplete
open ZFCForcingIteration
open ZFCForcingIteration.General

universe u

/-- The final application, checked independently of the concrete definition of
`V_eq_L`.  The only remaining inputs are the three constructions requested in
the target; transitivity is taken from the genuine iteration theorem. -/
theorem unconditional_assembly
    (V_eq_L : ForcingModalHL.SetSentence)
    (B : CTMForcingBoxSyntax.{u})
    (htwo : CTMFirstOrderForcingTwoLaw.{u})
    (hcontrols : ∀ r : CTM.{u}, CTMRealizeIn r V_eq_L →
      ctm_arbitrarilyLargeControlsAt r)
    (r : CTM.{u}) (hr : CTMRealizeIn r V_eq_L)
    {α : Type (u + 1)} {φ : ModalFormula α} :
    S42Derivable φ ↔ HamkinsLoweMain.CTMForcingValidAt r φ :=
  HamkinsLoweMain.hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls
    B r (sentenceForcingFrame_isTransitive HamkinsLoweMain.baseSentenceValuation)
      htwo (hcontrols r hr)

#print axioms unconditional_assembly

end HamkinsLoweUnconditionalAudit


namespace HamkinsLoweUnconditional

open FirstOrder
open HamkinsLoweModal
open HamkinsLoweComplete
open ForcingModalHL
open ZFCForcingHL
open ZFCForcingIteration
open ZFCCohenLevy
open ZFCCohenLevy.GroundProduct

universe u

namespace ProductProjection

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open ZFCForcingTheorem

/-- The non-internality part of density, for a set of conditions, an order
graph, and a candidate dense set. -/
def RawDenseData (A L D : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ A → ∃ w : ZFSet.{u},
    w ∈ A ∧ w ∈ D ∧ ZFSet.pair w z ∈ L

namespace DenseFormula

/-- Parameters are the condition set, order graph, and candidate dense set. -/
def all : ZFCForcingHL.setLanguage.BoundedFormula (Fin 3) 0 :=
  ((mem (bvar 0) (param 0)).imp
    ((mem (bvar 1) (param 0) ⊓ mem (bvar 1) (param 2) ⊓
      Architecture.pairMem (bvar 1) (bvar 0) (param 1))).ex).all

end DenseFormula

section FormulaSemantics

variable {C : Set ZFSet.{u}}
local instance : ZFCForcingHL.setLanguage.Structure C := carrierStructure C

theorem realize_denseFormula
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (A L D : C) :
    (DenseFormula.all.Realize ![A, L, D] ![]) ↔ RawDenseData A.1 L.1 D.1 := by
  simp [DenseFormula.all, FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair, RawDenseData]
  constructor
  · intro h z hz
    have hzC : z ∈ C := htrans A.2 hz
    obtain ⟨w, ⟨hwA, hwD⟩, _hwC, hwz⟩ := h z hzC hz
    exact ⟨w, hwA, hwD, hwz⟩
  · intro h z hzC hz
    obtain ⟨w, hwA, hwD, hwz⟩ := h z hz
    have hwzC : ZFSet.pair w z ∈ C := htrans L.2 hwz
    have hs : ({w} : ZFSet.{u}) ∈ C := htrans hwzC (by simp [ZFSet.pair])
    have hwC : w ∈ C := htrans hs (by simp)
    exact ⟨w, ⟨hwA, hwD⟩, hwC, hwz⟩

end FormulaSemantics

/-- A condition below which three names denote dense data on every generic
extension. -/
def ForcesDenseData {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    (p A L D : ZFSet.{u}) : Prop :=
  ∀ {G : Set ZFSet.{u}}, IsMGenericFilter P G → p ∈ G →
    RawDenseData (valG G A) (valG G L) (valG G D)

/-- Choose a condition below which a name denotes a dense subset of a fixed
ground poset. -/
theorem exists_forcesDenseData {M : ZFCTransModel.{u}}
    {P Q : ForcingPoset M} {G : Set ZFSet.{u}}
    (E : PNameGenericExtension P G) {D : ZFSet.{u}}
    (hDM : D ∈ M.carrier) (hDN : IsPName P D)
    (hD : IsDenseIn Q (valG G D)) :
    ∃ p : ZFSet.{u}, p ∈ G ∧
      ∀ {J : Set ZFSet.{u}}, IsMGenericFilter P J → p ∈ J →
        IsDenseIn Q (valG J D) := by
  let A := checkName P Q.P
  let L := checkName P Q.leGraph
  have hAM : A ∈ M.carrier := E.names.checkName_mem Q.P_mem
  have hLM : L ∈ M.carrier := E.names.checkName_mem Q.leGraph_mem
  have hAN : IsPName P A := isPName_checkName P Q.P
  have hLN : IsPName P L := isPName_checkName P Q.leGraph
  let π : Fin 3 → ZFSet.{u} := ![A, L, D]
  have hπ : InternalNames P π := by
    intro i
    fin_cases i
    · exact ⟨hAM, hAN⟩
    · exact ⟨hLM, hLN⟩
    · exact ⟨hDM, hDN⟩
  have hval : valueAssignment P G hπ =
      ![⟨valG G A, val_mem_mgCarrier hAM hAN⟩,
        ⟨valG G L, val_mem_mgCarrier hLM hLN⟩,
        ⟨valG G D, val_mem_mgCarrier hDM hDN⟩] := by
    funext i
    fin_cases i <;> rfl
  have hxs : InternalNames P (![] : Fin 0 → ZFSet.{u}) := fun i => Fin.elim0 i
  have hr : RealizeVal P G DenseFormula.all π ![] := by
    rw [ZFCForcingTheorem.realizeVal_iff_realize P G DenseFormula.all hπ hxs]
    let _ := carrierStructure (mgCarrier P G)
    change DenseFormula.all.Realize (valueAssignment P G hπ) ![]
    rw [hval]
    apply (realize_denseFormula E.toZFCTransModel.transitive
      E.toZFCTransModel.pair_mem _ _ _).mpr
    simpa [A, L, valG_checkName P E.generic.one_mem, RawDenseData, IsDenseIn] using hD
  obtain ⟨p, hpG, hp⟩ :=
    ZFCForcingIteration.General.exists_condition_transferring_realizeVal
      E.generic DenseFormula.all π hπ hr
  refine ⟨p, hpG, ?_⟩
  intro J hJ hpJ
  have hrJ := hp hJ hpJ
  rw [ZFCForcingTheorem.realizeVal_iff_realize P J DenseFormula.all hπ hxs] at hrJ
  let EJ := ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M P) hJ
  have hvJ : valueAssignment P J hπ =
      ![⟨valG J A, val_mem_mgCarrier hAM hAN⟩,
        ⟨valG J L, val_mem_mgCarrier hLM hLN⟩,
        ⟨valG J D, val_mem_mgCarrier hDM hDN⟩] := by
    funext i
    fin_cases i <;> rfl
  let _ := carrierStructure (mgCarrier P J)
  change DenseFormula.all.Realize (valueAssignment P J hπ) ![] at hrJ
  rw [hvJ] at hrJ
  have hraw := (realize_denseFormula EJ.toZFCTransModel.transitive
    EJ.toZFCTransModel.pair_mem _ _ _).mp hrJ
  simpa [A, L, valG_checkName P hJ.one_mem, RawDenseData, IsDenseIn] using hraw

end ProductProjection

/-- Genericity of a ground--ground product projects to genericity of the second
factor over the canonical extension by the first factor. -/
def GroundGroundProductProjection : Prop :=
  ∀ {M : ZFCTransModel.{u}} (_hM : M.carrier.Countable)
    {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G), IsMGenericFilter Q H →
    IsMGenericFilter (productPoset P Q) (productFilter G H) →
    IsMGenericFilter (liftPoset E.ext_toModel Q) H

namespace ProductProjection

open ChoiceDirect

/-- Product genericity projects to the second factor over the first canonical
extension.  The proof uses an internal dense-below set built from the ground
`checkName` and membership-forcing graphs. -/
theorem groundGroundProductProjection : GroundGroundProductProjection.{u} := by
  intro M hM P Q G H E hH hprod
  refine {
    one_mem := hH.one_mem
    subset := hH.subset
    upward := hH.upward
    compatible := hH.compatible
    dense := ?_ }
  intro D hDM hD
  change D ∈ mgCarrier P G at hDM
  obtain ⟨Dname, hDnameM, hDnameN, rfl⟩ := hDM
  change IsDenseIn Q (valG G Dname) at hD
  obtain ⟨root, hrootG, hroot⟩ := exists_forcesDenseData E hDnameM hDnameN hD
  obtain ⟨F, B, hFM, hBM, hFfunc, hcheck⟩ :=
    ChoiceAssembly.checkNameGraphs P E.names Q.P Q.P_mem
  let K := groundMemForcingGraph P B Dname
  have hKM : K ∈ M.carrier := groundMemForcingGraph_mem
    (ZFCForcingTruth.ForcesInduction.uniformRepresentation P)
    hBM hDnameM hDnameN
  let C := compGraph F K Q.P P.P
  let R := inverseGraph C Q.P P.P
  have hCM : C ∈ M.carrier := compGraph_mem M hFM hKM Q.P_mem P.P_mem
  have hRM : R ∈ M.carrier := inverseGraph_mem M hCM Q.P_mem P.P_mem
  have hRsub : R ⊆ (productPoset P Q).P := by
    intro z hz
    simp only [R, inverseGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨r, hrP, q, hqQ, rfl, _hzC⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hrP, hqQ⟩
  have hsep : ZFSet.sep (fun z => z ∈ R) (productPoset P Q).P = R := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    exact ⟨And.right, fun hz => ⟨hRsub hz, hz⟩⟩
  have hSM : ZFSet.sep (fun z => z ∈ R) (productPoset P Q).P ∈ M.carrier := by
    rw [hsep]
    exact hRM
  have hrootProd : ZFSet.pair root Q.one ∈ productFilter G H :=
    ⟨root, Q.one, hrootG, hH.one_mem, rfl⟩
  have hdense : ∀ z : ZFSet.{u}, z ∈ (productPoset P Q).P →
      (productPoset P Q).le z (ZFSet.pair root Q.one) →
      ∃ w : ZFSet.{u}, w ∈ (productPoset P Q).P ∧
        (productPoset P Q).le w z ∧ w ∈ R := by
    intro z hzP hzroot
    obtain ⟨r, hrP, q, hqQ, rfl⟩ := ZFSet.mem_prod.mp hzP
    obtain ⟨r₀, q₀, root₀, one₀, he₁, he₂, hrr, _hqo⟩ :=
      (pair_mem_productLeGraph.mp hzroot).2.2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    obtain ⟨J, hJ, hrJ⟩ :=
      ZFCCohenLevy.exists_mGenericFilter_of_countable_carrier_containing
        hM P hrP
    have hrootJ : root ∈ J := hJ.upward hrJ (E.generic.subset hrootG) hrr
    obtain ⟨q', hq'Q, hq'D, hq'q⟩ := hroot hJ hrootJ q hqQ
    have hq'M : q' ∈ M.carrier := Q.mem_carrier hq'Q
    obtain ⟨s, hsJ, hsF⟩ :=
      (forcesMem_checkName_iff (ZFCForcingIntegration.forcingTheoremHolds P)
        hJ E.names hDnameM hDnameN hq'M).mpr hq'D
    obtain ⟨t, htJ, htr, hts⟩ := hJ.compatible hrJ hsJ
    have htP : t ∈ P.P := hJ.subset htJ
    have htF : forcesMem P t (checkName P q') Dname :=
      forcesMem_mono P (hJ.subset hsJ) hsF htP hts
    refine ⟨ZFSet.pair t q', ZFSet.pair_mem_prod.mpr ⟨htP, hq'Q⟩, ?_, ?_⟩
    · apply pair_mem_productLeGraph.mpr
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨htP, hq'Q⟩,
        ZFSet.pair_mem_prod.mpr ⟨hrP, hqQ⟩,
        t, q', r, q, rfl, rfl, htr, hq'q⟩
    · simp only [R, mem_inverseGraph]
      refine ⟨htP, hq'Q, ?_⟩
      simp only [C, mem_compGraph]
      refine ⟨hq'Q, htP, checkName P q', hcheck q' hq'Q, ?_⟩
      simp only [K, pair_mem_groundMemForcingGraph]
      exact ⟨(isFunc_pair_mem hFfunc (hcheck q' hq'Q)).2, htP, htF⟩
  obtain ⟨w, hwprod, hwR⟩ :=
    ZFCForcingTruth.UniformRepresentation.exists_mem_of_denseBelow_sep
      hprod hrootProd hSM hdense
  obtain ⟨r, q, hrG, hqH, rfl⟩ := hwprod
  simp only [R, mem_inverseGraph] at hwR
  obtain ⟨_hrP, hqQ, hwC⟩ := hwR
  simp only [C, mem_compGraph] at hwC
  obtain ⟨hqQ, _hrP, c, hqc, hcrK⟩ := hwC
  have hc : c = checkName P q := isFunc_value_unique hFfunc hqc (hcheck q hqQ)
  subst c
  have hforce := (pair_mem_groundMemForcingGraph.mp hcrK).2.2
  have hqD : q ∈ valG G Dname :=
    (forcesMem_checkName_iff (ZFCForcingIntegration.forcingTheoremHolds P)
      E.generic E.names hDnameM hDnameN (Q.mem_carrier hqQ)).mp ⟨r, hrG, hforce⟩
  exact ⟨q, hqD, hqH⟩

end ProductProjection

/-- The syntactic `.2` argument, with only the product-projection step kept
separate.  The fresh `P`-generic is selected over the arbitrary second branch;
no genericity of either originally given filter over the other branch is
assumed. -/
theorem ctmForcingTwoLaw_of_productProjection
    (B : CTMForcingBoxSyntax.{u}) (hproj : GroundGroundProductProjection.{u}) :
    CTMFirstOrderForcingTwoLaw.{u} := by
  intro α σ φ M hleft K hMK
  rw [satisfies_dia_iff] at hleft ⊢
  obtain ⟨N, hMN, hNbox⟩ := hleft
  obtain ⟨P, G, E, hN⟩ := hMN
  obtain ⟨Q, H, F, hK⟩ := hMK
  have hNboxReal : CTMRealizeIn N
      (B.box (ForceTranslationZFC B σ φ)) :=
    (realize_forceTranslationZFC B σ (.box φ) N).mpr hNbox
  have hNboxNew : RealizeSentence N.1.carrier
      (ZFCForcingIteration.SyntaxBridge.toNewSentence
        (B.box (ForceTranslationZFC B σ φ))) :=
    (ZFCForcingIteration.SyntaxBridge.ctmRealizeIn_iff_realizeSentence_toNew N _).mp
      hNboxReal
  rw [hN] at hNboxNew
  obtain ⟨p, hpG, hp⟩ :=
    (ZFCForcingIteration.ForcingSentence.forcing_truth_sentence E.generic
      (ZFCForcingIteration.SyntaxBridge.toNewSentence
        (B.box (ForceTranslationZFC B σ φ)))).mpr hNboxNew
  have hKcount : F.toZFCTransModel.carrier.Countable := by
    rw [← hK]
    exact K.2
  obtain ⟨J, hJground, hJlift, hpJ⟩ :=
    ZFCForcingIteration.ProductTruth.exists_ground_and_lift_generic_containing
      F.ext_toModel hKcount P (E.generic.subset hpG)
  let E₀ : PNameGenericExtension P J :=
    ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed M.1 P) hJground
  let Jext : PNameGenericExtension (liftPoset F.ext_toModel P) J :=
    ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed F.toZFCTransModel
        (liftPoset F.ext_toModel P)) hJlift
  have hQP : IsMGenericFilter (productPoset Q P) (productFilter H J) :=
    productFilter_generic F Jext.generic
  have hPQ : IsMGenericFilter (productPoset P Q) (productFilter J H) :=
    ZFCForcingIteration.ProductSwap.productFilter_generic_swap
      hJground F.generic hQP
  have hHlift : IsMGenericFilter (liftPoset E₀.ext_toModel Q) H :=
    hproj M.2 E₀ F.generic hPQ
  let Hext : PNameGenericExtension (liftPoset E₀.ext_toModel Q) H :=
    ChoiceAssembly.pNameGenericExtension
      (ZFCCohenLevy.UnboundedRecursion.nameClosed E₀.toZFCTransModel
        (liftPoset E₀.ext_toModel Q)) hHlift
  let L : CTM.{u} := ⟨(productGenericExtension E₀ Hext).toZFCTransModel,
    ZFCCohenLevy.CHSwitchAudit.mgCarrier_countable M.2
      (productPoset P Q) (productFilter J H)⟩
  have hNL : CTMForcingExtends ⟨E₀.toZFCTransModel,
      ZFCCohenLevy.CHSwitchAudit.mgCarrier_countable M.2 P J⟩ L := by
    exact ZFCForcingIteration.ProductCarrier.forcingExtends_initialStage_product
      E₀ Hext
  have hKL : CTMForcingExtends K L := by
    change ForcingExtends K.1 L.1
    rw [hK]
    have h := ZFCForcingIteration.ProductCarrier.forcingExtends_initialStage_product
      F Jext
    have hswap := ZFCForcingIteration.ProductSwap.productExtension_swap_eq
      hJground F.generic (productFilter_generic E₀ Hext.generic) hQP
    change ForcingExtends F.toZFCTransModel
      (productGenericExtension E₀ Hext).toZFCTransModel
    change ForcingExtends F.toZFCTransModel
      (productGenericExtension F Jext).toZFCTransModel at h
    rw [hswap]
    exact h
  let E₀ctm : CTM.{u} := ⟨E₀.toZFCTransModel,
    ZFCCohenLevy.CHSwitchAudit.mgCarrier_countable M.2 P J⟩
  have hE₀boxNew : RealizeSentence E₀.toZFCTransModel.carrier
      (ZFCForcingIteration.SyntaxBridge.toNewSentence
        (B.box (ForceTranslationZFC B σ φ))) :=
    (ZFCForcingIteration.ForcingSentence.forcing_truth_sentence hJground _).mp
      ⟨p, hpJ, hp⟩
  have hE₀boxReal : CTMRealizeIn E₀ctm
      (B.box (ForceTranslationZFC B σ φ)) :=
    (ZFCForcingIteration.SyntaxBridge.ctmRealizeIn_iff_realizeSentence_toNew
      E₀ctm _).mpr hE₀boxNew
  have hE₀box : Satisfies (sentenceForcingFrame σ) E₀ctm (.box φ) :=
    (realize_forceTranslationZFC B σ (.box φ) E₀ctm).mp hE₀boxReal
  exact ⟨L, hKL, hE₀box L hNL⟩

/-- The CTM `.2` law from any correct forcing-box syntax. -/
theorem ctmForcingTwoLaw_of_boxSyntax (B : CTMForcingBoxSyntax.{u}) :
    CTMFirstOrderForcingTwoLaw.{u} :=
  ctmForcingTwoLaw_of_productProjection B
    ProductProjection.groundGroundProductProjection

#print axioms HamkinsLoweUnconditional.ProductProjection.realize_denseFormula
#print axioms HamkinsLoweUnconditional.ProductProjection.exists_forcesDenseData
#print axioms HamkinsLoweUnconditional.ProductProjection.groundGroundProductProjection
#print axioms HamkinsLoweUnconditional.ctmForcingTwoLaw_of_productProjection
#print axioms HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax

end HamkinsLoweUnconditional


set_option maxHeartbeats 800000

namespace HamkinsLoweUnconditional.BoxSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem
open ZFCForcingTruth
open ZFCForcingTruth.ForcesInduction
open ZFCForcingTruth.UniformRepresentation
open ZFCForcingHL.PositiveTriples.DirectMem
open ZFCForcingIteration.SyntaxBridge
open ZFCForcingIteration.ForcingSentence
open ZFCForcingIteration.General
open HamkinsLoweComplete

universe u

/-- A forcing representation whose parameters are explicit copies of the
underlying set and order graph of the poset. -/
structure PLRep (M : ZFCTransModel.{u}) (P : ForcingPoset M) {r : ℕ}
    (R : (Fin r → M.carrier) → Prop) where
  m : ℕ
  formula : FreeFormula m r
  paramMap : Fin m → Fin 2
  spec : ∀ args, FreeRealize formula
    (fun i => ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩] (paramMap i)) args ↔ R args

namespace PLRep

variable {M : ZFCTransModel.{u}} {P : ForcingPoset M} {r : ℕ}
  {R : (Fin r → M.carrier) → Prop}

/-- Forget the explicit parameter map. -/
abbrev toFreeRep (A : PLRep M P R) : FreeRep M r R where
  m := A.m
  formula := A.formula
  params := fun i => ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩] (A.paramMap i)
  spec := A.spec

/-- Read a representation with the displayed parameter map. -/
def ofFreeRep (A : FreeRep M r R) (ν : Fin A.m → Fin 2)
    (hparams : A.params = fun i =>
      ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩] (ν i)) : PLRep M P R where
  m := A.m
  formula := A.formula
  paramMap := ν
  spec := by
    intro args
    rw [← hparams]
    exact A.spec args

/-- Collapse all copies of `P` and `L` to two actual parameters. -/
def collapse (A : PLRep M P R) : FreeRep M r R where
  m := 2
  formula := compile 0 A.formula
    (Sum.elim (fun i => .inl (.inl (A.paramMap i))) (fun j => .inl (.inr j)))
  params := ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩]
  spec := by
    intro args
    let _ := carrierStructure M.carrier
    apply realize_compile_rep A.toFreeRep _ _ _ args
    funext z
    cases z with
    | inl i => rfl
    | inr j => rfl

end PLRep

/-- The formula-forcing representation, specialized to sentences with no
constant parameters.  Unlike `forcesFreeRep`, its parameter map is retained. -/
noncomputable def plForcesRep {M : ZFCTransModel.{u}} (P : ForcingPoset M) :
    ∀ {n : ℕ} (φ : setLanguage.BoundedFormula (Fin 0) n),
      PLRep M P (R := ForcesRelation P φ emptyNames) (r := n + 1) := by
  intro n φ
  induction φ with
  | falsum =>
      refine PLRep.ofFreeRep {
        m := 0
        formula := .falsum
        params := fun i => Fin.elim0 i
        spec := ?_ } (fun i => Fin.elim0 i) ?_
      · intro _args
        simp [FreeRealize, ForcesRelation, Forces,
          FirstOrder.Language.BoundedFormula.Realize]
      · funext i
        exact Fin.elim0 i
  | equal t₁ t₂ =>
      let A := atomicTermRep (forcesEqFreeRep P)
        (fun i : Fin 0 => Fin.elim0 i) t₁ t₂
      let E : FreeRep M _ (ForcesRelation P (.equal t₁ t₂) emptyNames) := {
        m := A.m
        formula := A.formula
        params := A.params
        spec := by
          intro args
          have hπ : (fun j : Fin 0 => (Fin.elim0 j : M.carrier).1) = emptyNames :=
            Subsingleton.elim _ _
          simpa [A, ForcesRelation, Forces, hπ] using A.spec args }
      exact PLRep.ofFreeRep E (Fin.append ![0, 1] ![]) (by
        funext i
        fin_cases i <;> rfl)
  | rel R ts =>
      cases R with
      | mem =>
          let A := atomicTermRep (forcesMemFreeRep P)
            (fun i : Fin 0 => Fin.elim0 i) (ts 0) (ts 1)
          let E : FreeRep M _ (ForcesRelation P (.rel SetRelation.mem ts) emptyNames) := {
            m := A.m
            formula := A.formula
            params := A.params
            spec := by
              intro args
              have hπ : (fun j : Fin 0 => (Fin.elim0 j : M.carrier).1) = emptyNames :=
                Subsingleton.elim _ _
              simpa [A, ForcesRelation, Forces, hπ] using A.spec args }
          exact PLRep.ofFreeRep E
            (Fin.append (Fin.append ![0, 1] ![0, 1]) ![]) (by
              funext i
              fin_cases i <;> rfl)
  | imp φ ψ ihφ ihψ =>
      let A := ihφ
      let B := ihψ
      let E := impForcesRep A.toFreeRep B.toFreeRep
      exact PLRep.ofFreeRep E
        (Fin.append (Fin.append A.paramMap B.paramMap) ![0, 1]) (by
          funext i
          refine Fin.addCases ?_ ?_ i
          · intro j
            rw [Fin.append_left]
            refine Fin.addCases ?_ ?_ j
            · intro a
              simp only [E, impForcesRep, impParams, PLRep.toFreeRep]
              rw [Fin.append_left, Fin.append_left]
              rw [Fin.append_left A.paramMap B.paramMap a]
            · intro b
              simp only [E, impForcesRep, impParams, PLRep.toFreeRep]
              rw [Fin.append_left, Fin.append_right]
              rw [Fin.append_right A.paramMap B.paramMap b]
          · intro j
            fin_cases j <;> simp [E, impForcesRep, impParams, PLRep.toFreeRep])
  | all φ ih =>
      let N := internalIsPNameRep P
      let A := ih
      let E := allForcesRep N A.toFreeRep
      exact PLRep.ofFreeRep E (Fin.append ![0] A.paramMap) (by
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro j
          fin_cases j
          simp [E, allForcesRep, allParams, N, internalIsPNameRep,
            freeRepOfBounded, PLRep.toFreeRep]
        · intro j
          simp only [E, allForcesRep, allParams, PLRep.toFreeRep]
          rw [Fin.append_right]
          exact congrArg (fun k : Fin 2 =>
            (![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩] : Fin 2 → M.carrier) k)
            (Fin.append_right (![0] : Fin 1 → Fin 2) A.paramMap j).symm)

/-- A fixed poset used only to expose the common syntactic shape. -/
noncomputable def templatePoset : ForcingPoset fullZFCTransModel.{u} :=
  trivialPoset fullZFCTransModel

/-- The syntactic part of a `PLRep`, packaged dependently so that its length
need not be definitionally independent of the poset. -/
structure PLShape (r : ℕ) where
  m : ℕ
  formula : FreeFormula m r
  paramMap : Fin m → Fin 2

/-- Forget the semantic fields of a parameterized representation. -/
def PLRep.shape {M : ZFCTransModel.{u}} {P : ForcingPoset M} {r : ℕ}
    {R : (Fin r → M.carrier) → Prop} (A : PLRep M P R) : PLShape r where
  m := A.m
  formula := A.formula
  paramMap := A.paramMap

/-- Collapse a syntactic shape to the two parameters `P,L`. -/
def PLShape.collapseFormula {r : ℕ} (S : PLShape r) : FreeFormula 2 r :=
  compile 0 S.formula
    (Sum.elim (fun i => .inl (.inl (S.paramMap i))) (fun j => .inl (.inr j)))

namespace PLShape

/-- Formula for binary membership, with no static parameters. -/
def membershipFormula : FreeFormula 0 2 :=
  SetFormula.mem (SetFormula.param (.inr 0)) (SetFormula.param (.inr 1))

/-- Formula for ordered-pair membership, with no static parameters. -/
def pairMembershipFormula : FreeFormula 0 3 :=
  Architecture.pairMem (SetFormula.param (.inr 0))
    (SetFormula.param (.inr 1)) (SetFormula.param (.inr 2))

/-- Left recursive parameter in the implication shape. -/
def impAParam {n : ℕ} (A B : PLShape (n + 1)) (i : Fin A.m) :
    Fin (A.m + B.m + 2) := Fin.castAdd 2 (Fin.castAdd B.m i)

/-- Right recursive parameter in the implication shape. -/
def impBParam {n : ℕ} (A B : PLShape (n + 1)) (i : Fin B.m) :
    Fin (A.m + B.m + 2) := Fin.castAdd 2 (Fin.natAdd A.m i)

/-- Underlying-set parameter in the implication shape. -/
def impPParam {n : ℕ} (A B : PLShape (n + 1)) : Fin (A.m + B.m + 2) :=
  Fin.natAdd (A.m + B.m) 0

/-- Order-graph parameter in the implication shape. -/
def impLeParam {n : ℕ} (A B : PLShape (n + 1)) : Fin (A.m + B.m + 2) :=
  Fin.natAdd (A.m + B.m) 1

/-- Variables for the antecedent below a new condition. -/
def impAVars {n : ℕ} (A B : PLShape (n + 1)) :
    Fin A.m ⊕ Fin (n + 1) → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (impAParam A B i)))
    (fun j => Fin.cases (.inr 0) (fun l => .inl (.inr l.succ)) j)

/-- Variables for the consequent below a new condition. -/
def impBVars {n : ℕ} (A B : PLShape (n + 1)) :
    Fin B.m ⊕ Fin (n + 1) → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (impBParam A B i)))
    (fun j => Fin.cases (.inr 0) (fun l => .inl (.inr l.succ)) j)

/-- Variables for `q ∈ P`. -/
def impPVars {n : ℕ} (A B : PLShape (n + 1)) :
    Fin 0 ⊕ Fin 2 → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => Fin.elim0 i) ![.inr 0, .inl (.inl (impPParam A B))]

/-- Variables for `⟨q,p⟩ ∈ L`. -/
def impLeVars {n : ℕ} (A B : PLShape (n + 1)) :
    Fin 0 ⊕ Fin 3 → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => Fin.elim0 i)
    ![.inr 0, .inl (.inr 0), .inl (.inl (impLeParam A B))]

/-- Implication at the purely syntactic level. -/
def impShape {n : ℕ} (A B : PLShape (n + 1)) : PLShape (n + 1) where
  m := A.m + B.m + 2
  formula := (((compile 1 membershipFormula (impPVars A B)).imp
    ((compile 1 pairMembershipFormula (impLeVars A B)).imp
      ((compile 1 A.formula (impAVars A B)).imp
        (compile 1 B.formula (impBVars A B))))).all)
  paramMap := Fin.append (Fin.append A.paramMap B.paramMap) ![0, 1]

/-- Variables for the hereditary-name test below a new name. -/
def allNVars {n : ℕ} (A : PLShape (n + 1 + 1)) :
    Fin 1 ⊕ Fin 1 → (Fin (1 + A.m) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (Fin.castAdd A.m i))) (fun _ => .inr 0)

/-- Variables for the body below a new name. -/
def allAVars {n : ℕ} (A : PLShape (n + 1 + 1)) :
    Fin A.m ⊕ Fin (n + 1 + 1) → (Fin (1 + A.m) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (Fin.natAdd 1 i)))
    (fun j => Fin.cases (.inl (.inr 0))
      (fun l => Fin.lastCases (.inr 0) (fun t => .inl (.inr t.succ)) l) j)

/-- Universal quantification at the purely syntactic level. -/
def allShape {n : ℕ} (A : PLShape (n + 1 + 1)) : PLShape (n + 1) where
  m := 1 + A.m
  formula := (((compile 1 InternalNames.SetFormula.isPName.toFormula
    (allNVars A)).imp (compile 1 A.formula (allAVars A))).all)
  paramMap := Fin.append ![0] A.paramMap

end PLShape

/-- The complete syntactic shape is independent of the ground model and poset. -/
theorem plForcesRep_shape {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    {n : ℕ} (φ : setLanguage.BoundedFormula (Fin 0) n) :
    (plForcesRep P φ).shape = (plForcesRep (templatePoset.{u}) φ).shape := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => rfl
  | rel R ts => cases R; rfl
  | imp φ ψ ihφ ihψ =>
      change PLShape.impShape (plForcesRep P φ).shape (plForcesRep P ψ).shape =
        PLShape.impShape (plForcesRep (templatePoset.{u}) φ).shape
          (plForcesRep (templatePoset.{u}) ψ).shape
      rw [ihφ, ihψ]
  | all φ ih =>
      change PLShape.allShape (plForcesRep P φ).shape =
        PLShape.allShape (plForcesRep (templatePoset.{u}) φ).shape
      rw [ih]

/-- Consequently the compressed formula is genuinely uniform. -/
theorem collapse_formula_uniform {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    {n : ℕ} (φ : setLanguage.BoundedFormula (Fin 0) n) :
    (plForcesRep P φ).collapse.formula =
      PLShape.collapseFormula (plForcesRep (templatePoset.{u}) φ).shape := by
  exact congrArg PLShape.collapseFormula (plForcesRep_shape P φ)

/-- Uniform forcing of a sentence, with parameters `P,L` and one condition. -/
noncomputable def uniformForcingFormula (φ : setLanguage.Sentence) : FreeFormula 2 1 :=
  PLShape.collapseFormula (plForcesRep (templatePoset.{u}) (toFinZero φ)).shape

/-- Exact semantics of the uniform forcing formula. -/
theorem realize_uniformForcingFormula {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    (p : M.carrier) (φ : setLanguage.Sentence) :
    FreeRealize (uniformForcingFormula.{u} φ)
      ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩] ![p] ↔
      Forces P p.1 (toFinZero φ) emptyNames emptyNames := by
  rw [uniformForcingFormula, ← collapse_formula_uniform P (toFinZero φ)]
  have hnames : (fun _ : Fin 0 => p.1) = emptyNames := Subsingleton.elim _ _
  simpa [PLRep.collapse, ForcesRelation, hnames] using
    (plForcesRep P (toFinZero φ)).collapse.spec ![p]

/-- Place `P,L,1` in the three parameter positions. -/
def forceAtTopVars : Fin 2 ⊕ Fin 1 → Fin 3 ⊕ Fin 0 :=
  Sum.elim (fun i => .inl (![0, 1] i)) (fun _ => .inl 2)

/-- The uniform forcing formula evaluated at the top condition. -/
noncomputable def forceAtTopFormula (φ : setLanguage.Sentence) :
    setLanguage.BoundedFormula (Fin 3) 0 :=
  compile 0 (uniformForcingFormula.{u} φ) forceAtTopVars

/-- Semantics of `forceAtTopFormula`. -/
theorem realize_forceAtTopFormula {M : ZFCTransModel.{u}} (P : ForcingPoset M)
    (o : M.carrier) (φ : setLanguage.Sentence) :
    let _ := carrierStructure M.carrier
    (forceAtTopFormula.{u} φ).Realize
      ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩, o] ![] ↔
      Forces P o.1 (toFinZero φ) emptyNames emptyNames := by
  let _ := carrierStructure M.carrier
  change (forceAtTopFormula.{u} φ).Realize
    ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩, o] ![] ↔ _
  have hc := realize_compile (uniformForcingFormula.{u} φ) forceAtTopVars
    ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩, o] ![]
  change (compile 0 (uniformForcingFormula.{u} φ) forceAtTopVars).Realize
    ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩, o] ![] ↔ _ at hc
  rw [forceAtTopFormula]
  refine hc.trans ?_
  have hv : Sum.elim ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩, o]
      (![] : Fin 0 → M.carrier) ∘ forceAtTopVars =
      Sum.elim ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩] ![o] := by
    funext z
    cases z with
    | inl i => fin_cases i <;> rfl
    | inr j => fin_cases j; rfl
  rw [hv]
  exact realize_uniformForcingFormula P o φ

/-- Close three free parameters as three bounded variables. -/
def close3 (ψ : setLanguage.BoundedFormula (Fin 3) 0) :
    setLanguage.BoundedFormula Empty 3 :=
  ψ.relabel (fun i : Fin 3 => (.inr i : Empty ⊕ Fin 3))

/-- Semantics of the three-variable closure. -/
theorem realize_close3 {M : ZFCTransModel.{u}} (ψ : setLanguage.BoundedFormula (Fin 3) 0)
    (xs : Fin 3 → M.carrier) :
    let _ := carrierStructure M.carrier
    (close3 ψ).Realize (default : Empty → M.carrier) xs ↔ ψ.Realize xs ![] := by
  let _ := carrierStructure M.carrier
  change (close3 ψ).Realize (default : Empty → M.carrier) xs ↔ ψ.Realize xs ![]
  rw [close3, FirstOrder.Language.BoundedFormula.realize_relabel]
  have hv : Sum.elim (default : Empty → M.carrier) (xs ∘ Fin.castAdd 0) ∘
      (fun i : Fin 3 => (.inr i : Empty ⊕ Fin 3)) = xs := by
    funext i
    rfl
  rw [hv]
  have hx : xs ∘ Fin.natAdd 3 = (![] : Fin 0 → M.carrier) := by
    funext i
    exact Fin.elim0 i
  rw [hx]

/-- First-order syntax for forcing in every internal poset. -/
noncomputable def newBox (φ : setLanguage.Sentence) : setLanguage.Sentence :=
  ((close3 PosetFormula.all).imp (close3 (forceAtTopFormula.{u} φ))).all.all.all

/-- Package raw internal poset data. -/
def posetOfRaw {M : ZFCTransModel.{u}} {A L o : M.carrier}
    (h : RawPosetData A.1 L.1 o.1) : ForcingPoset M where
  P := A.1
  P_mem := A.2
  leGraph := L.1
  leGraph_mem := L.2
  leGraph_spec := h.2.1
  one := o.1
  one_mem := h.1
  le_refl := h.2.2.1
  le_trans := h.2.2.2.1
  one_le := h.2.2.2.2

/-- The raw data of an already packaged poset. -/
theorem rawPosetData_of_poset {M : ZFCTransModel.{u}} (P : ForcingPoset M) :
    RawPosetData P.P P.leGraph P.one :=
  ⟨P.one_mem, P.leGraph_spec, P.le_refl, P.le_trans, P.one_le⟩

/-- The closed box sentence says precisely that every top condition forces the
input sentence. -/
theorem realize_newBox {M : ZFCTransModel.{u}} (φ : setLanguage.Sentence) :
    RealizeSentence M.carrier (newBox.{u} φ) ↔
      ∀ P : ForcingPoset M, Forces P P.one (toFinZero φ) emptyNames emptyNames := by
  let _ := carrierStructure M.carrier
  have hsnoc (a b c : M.carrier) :
      Fin.snoc (Fin.snoc (Fin.snoc ![] a) b) c = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  simp only [newBox, RealizeSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp, Matrix.empty_eq, hsnoc]
  constructor
  · intro h P
    have hraw : RawPosetData P.P P.leGraph P.one := rawPosetData_of_poset P
    have hposet : (close3 PosetFormula.all).Realize (default : Empty → M.carrier)
        ![⟨P.P, P.P_mem⟩, ⟨P.leGraph, P.leGraph_mem⟩, ⟨P.one, P.one_mem_carrier⟩] :=
      (realize_close3 PosetFormula.all _).mpr
        ((realize_posetFormula M.transitive M.pair_mem _ _ _).mpr hraw)
    have hf := h ⟨P.P, P.P_mem⟩ ⟨P.leGraph, P.leGraph_mem⟩ ⟨P.one, P.one_mem_carrier⟩ hposet
    exact (realize_forceAtTopFormula P _ φ).mp ((realize_close3 _ _).mp hf)
  · intro h A L o hposet
    have hraw : RawPosetData A.1 L.1 o.1 :=
      (realize_posetFormula M.transitive M.pair_mem A L o).mp
        ((realize_close3 _ _).mp hposet)
    let P := posetOfRaw hraw
    exact (realize_close3 _ _).mpr ((realize_forceAtTopFormula P o φ).mpr (h P))

/-- The concrete box in the original set-theoretic language. -/
noncomputable def forcingBoxSentence (φ : ForcingModalHL.SetSentence) :
    ForcingModalHL.SetSentence :=
  toOldSentence (newBox.{u} (toNewSentence φ))

/-- Bridge from the original CTM semantics to the uniform closed box. -/
theorem ctmRealize_forcingBoxSentence (M : CTM.{u})
    (φ : ForcingModalHL.SetSentence) :
    CTMRealizeIn M (forcingBoxSentence.{u} φ) ↔
      RealizeSentence M.1.carrier (newBox.{u} (toNewSentence φ)) := by
  simpa [forcingBoxSentence] using
    (ctmRealizeIn_iff_realizeSentence_toNew M (forcingBoxSentence.{u} φ))

/-- Semantic characterization in the original language. -/
theorem ctmRealize_forcingBoxSentence_iff (M : CTM.{u})
    (φ : ForcingModalHL.SetSentence) :
    CTMRealizeIn M (forcingBoxSentence.{u} φ) ↔
      ∀ P : ForcingPoset M.1,
        Forces P P.one (toFinZero (toNewSentence φ)) emptyNames emptyNames :=
  (ctmRealize_forcingBoxSentence M φ).trans (realize_newBox _)

/-- Correctness of the concrete forcing box on countable transitive models. -/
theorem ctm_forcingBoxSentence_correct (M : CTM.{u})
    (φ : ForcingModalHL.SetSentence) :
    CTMRealizeIn M (forcingBoxSentence.{u} φ) ↔ ∀ N : CTM.{u},
      CTMForcingExtends M N → CTMRealizeIn N φ := by
  rw [ctmRealize_forcingBoxSentence_iff]
  constructor
  · intro h N hMN
    obtain ⟨P, G, E, hNE⟩ := hMN
    rw [ctmRealizeIn_iff_realizeSentence_toNew]
    rw [hNE]
    change RealizeSentence (mgCarrier P G) (toNewSentence φ)
    apply (forcing_truth_sentence E.generic (toNewSentence φ)).mp
    exact ⟨P.one, E.generic.one_mem, h P⟩
  · intro h P
    by_contra hn
    obtain ⟨q, hqP, _hqone, hqneg⟩ :=
      forcesStable P (toFinZero (toNewSentence φ)) emptyNames emptyNames
        P.one P.one_mem hn
    obtain ⟨G, hG, hqG⟩ :=
      ZFCCohenLevy.exists_mGenericFilter_of_countable_carrier_containing M.2 P hqP
    let E : PNameGenericExtension P G :=
      ChoiceAssembly.pNameGenericExtension
        (ZFCCohenLevy.UnboundedRecursion.nameClosed M.1 P) hG
    let N : CTM.{u} := ⟨E.toZFCTransModel,
      ZFCCohenLevy.CHSwitchAudit.mgCarrier_countable M.2 P G⟩
    have hExt : CTMForcingExtends M N := ⟨P, G, E, rfl⟩
    have hNφ := h N hExt
    rw [ctmRealizeIn_iff_realizeSentence_toNew] at hNφ
    have htrue : RealizeSentence (mgCarrier P G) (toNewSentence φ) := by
      exact hNφ
    obtain ⟨p, hpG, hpforce⟩ := (forcing_truth_sentence hG (toNewSentence φ)).mpr htrue
    obtain ⟨r, hrG, hrq, hrp⟩ := hG.compatible hqG hpG
    have hrP : r ∈ P.P := hG.subset hrG
    have hrneg : Forces P r
        (.imp (toFinZero (toNewSentence φ)) .falsum) emptyNames emptyNames :=
      forces_mono P hqP hqneg hrP hrq
    have hrforce : Forces P r (toFinZero (toNewSentence φ)) emptyNames emptyNames :=
      forces_mono P (hG.subset hpG) hpforce hrP hrp
    unfold Forces at hrneg
    have hf := hrneg r hrP (P.le_refl' hrP) hrforce
    unfold Forces at hf
    exact hf

/-- The requested concrete, unconditional forcing-box syntax on CTMs. -/
noncomputable def ctmForcingBoxSyntax : CTMForcingBoxSyntax.{u} where
  box := forcingBoxSentence.{u}
  box_correct := ctm_forcingBoxSentence_correct

#print axioms ctmForcingBoxSyntax
#print axioms ctm_forcingBoxSentence_correct

end HamkinsLoweUnconditional.BoxSyntax


namespace HamkinsLoweUnconditional.SwitchBoundary

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls
open HamkinsLoweComplete
open HamkinsLoweMain.Controls
open ZFCForcingHL

universe u v

/-- GCH at an internal cardinal `κ`, with its successor `κ⁺` explicitly
identified. The power set is relativized to `M`; no ambient power set or
external-cardinality assertion is used. -/
def GCHAt (M : ZFCTransModel.{u}) {κ : ZFSet.{u}} (hκ : κ ∈ M.carrier)
    (κnext : ZFSet.{u}) : Prop :=
  ZFCForcingHL.CHGraphs.IsInternalSuccessorCardinal M.carrier κ κnext ∧
    ZFCForcingHL.InternalBij M (internalPowerset M κ hκ) κnext

/-- The parameter-free semantic predicate "GCH holds at ℵ₀". -/
def GCHAtOmega (M : ZFCTransModel.{u}) : Prop :=
  ∃ w : ZFSet.{u}, GCHAt M M.omega_mem w

/-- A successor cardinal of `ω` is precisely an internal `ω₁`. -/
theorem isInternalOmega1_of_successorCardinal_omega {M : ZFCTransModel.{u}}
    {w : ZFSet.{u}}
    (hs : ZFCForcingHL.CHGraphs.IsInternalSuccessorCardinal M.carrier
      ZFSet.omega w) : IsInternalOmega1 M w := by
  have hsub : ZFSet.omega ⊆ w := by
    intro x hx
    exact hs.ordinal.2.mem_trans hx hs.gt
  exact {
    ordinal := hs.ordinal
    uncountable := hs.not_inj
    injection := ⟨ZFCCohenLevy.Hartogs.inclusionGraph ZFSet.omega w,
      ZFCCohenLevy.Hartogs.isInternalInj_inclusionGraph
        M M.omega_mem hs.ordinal.1 hsub⟩
    omega_subset := hsub
    predecessors_countable := hs.predecessors }

/-- The successor-cardinal packaging of an internal `ω₁`. -/
theorem successorCardinal_omega_of_isInternalOmega1 {M : ZFCTransModel.{u}}
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ZFCForcingHL.CHGraphs.IsInternalSuccessorCardinal M.carrier
      ZFSet.omega w where
  ordinal := hw.ordinal
  gt := hw.omega_mem
  not_inj := hw.uncountable
  predecessors := hw.predecessors_countable

/-- At `ω`, the semantic GCH definition is exactly CH, once the displayed
successor is known to be an internal `ω₁`. -/
theorem gchAt_omega_iff_CH {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    GCHAt M M.omega_mem w ↔ CH_internal M := by
  constructor
  · rintro ⟨_hs, hbij⟩
    exact (ch_internal_iff_bij hw).mpr hbij
  · intro hCH
    exact ⟨successorCardinal_omega_of_isInternalOmega1 hw,
      (ch_internal_iff_bij hw).mp hCH⟩

/-- The existential semantic form of GCH at `ω` needs no designated `ω₁` and
is equivalent to the already proved internal CH predicate. -/
theorem gchAtOmega_iff_CH (M : ZFCTransModel.{u}) :
    GCHAtOmega M ↔ CH_internal M := by
  constructor
  · rintro ⟨w, hs, hbij⟩
    have hw := isInternalOmega1_of_successorCardinal_omega hs
    exact (ch_internal_iff_bij hw).mpr hbij
  · rintro ⟨w, hw, hbij⟩
    exact ⟨w, successorCardinal_omega_of_isInternalOmega1 hw, hbij⟩

/-- Hence the existing strong CH switch is precisely the degree-zero case of
the semantic GCH switch family. No analogous theorem at `ℵ_(ω+m)` is claimed. -/
theorem ctmStrongSwitch_gchAtOmega :
    CTMStrongSwitch.{u} (fun M => GCHAtOmega M.1) := by
  intro M N hMN
  have h := ctmStrongSwitch_CH (M := M) (N := N) hMN
  constructor
  · obtain ⟨K, hNK, hK⟩ := h.1
    exact ⟨K, hNK, (gchAtOmega_iff_CH K.1).mpr hK⟩
  · obtain ⟨K, hNK, hK⟩ := h.2
    exact ⟨K, hNK, fun hGCH => hK ((gchAtOmega_iff_CH K.1).mp hGCH)⟩

/-- Independent Boolean switches realize the discriminating pattern
`switch true ∧ ¬ switch false`. -/
theorem independent_bool_switch_pattern
    {W α : Type u} {ι : Type} [Fintype ι]
    (F : ModalFrame W α) {r : W}
    (C : IndependentControlFamilyModal F r ι Bool) :
    ∃ w, Satisfies F w (C.switch true) ∧ ¬ Satisfies F w (C.switch false) := by
  let ε : Bool → Bool := id
  obtain ⟨v, _hrv, hv⟩ := C.realize_current r ε
  have hp := (satisfies_controlPattern F v C.button C.switch
    (pressedButtons F C.button r) ε).mp hv
  have hf := hp.2 false
  have ht := hp.2 true
  simp [ε] at hf ht
  exact ⟨v, ht, hf⟩

/-- Two independent Boolean switch slots cannot be pointwise equivalent, even
if their formulas are syntactically different. -/
theorem independent_switches_not_pointwise_equivalent
    {W α : Type u} {ι : Type} [Fintype ι]
    (F : ModalFrame W α) {r : W}
    (C : IndependentControlFamilyModal F r ι Bool) :
    ¬ ∀ w, Satisfies F w (C.switch false) ↔ Satisfies F w (C.switch true) := by
  intro heq
  obtain ⟨w, ht, hf⟩ := independent_bool_switch_pattern F C
  exact hf ((heq w).mpr ht)

/-- Two independent Boolean switch slots cannot contain the same formula. -/
theorem independent_switch_false_ne_switch_true
    {W α : Type u} {ι : Type} [Fintype ι]
    (F : ModalFrame W α) {r : W}
    (C : IndependentControlFamilyModal F r ι Bool) :
    C.switch false ≠ C.switch true := by
  intro heq
  apply independent_switches_not_pointwise_equivalent F C
  intro w
  rw [heq]

/-- One-step independence also realizes the discriminating pattern, using
only two set operations and no reflexivity or transitivity of the frame. -/
theorem oneStep_bool_switch_pattern
    {W α : Type u} {ι : Type} [Fintype ι]
    (F : ModalFrame W α) {r : W}
    (C : OneStepControlFamilyModal F r ι Bool) :
    ∃ w, Satisfies F w (C.switch true) ∧ ¬ Satisfies F w (C.switch false) := by
  obtain ⟨v, _hrv, hvfalse, _hvbuttons, _hvswitches⟩ :=
    C.setSwitch r false false
  obtain ⟨w, _hvw, hwtrue, _hwbuttons, hwswitches⟩ :=
    C.setSwitch v true true
  simp at hvfalse hwtrue
  have hp := hwswitches false (by decide)
  exact ⟨w, hwtrue, fun hwfalse => hvfalse (hp.mpr hwfalse)⟩

/-- Pointwise equivalence is likewise impossible for the two switch slots of
a one-step independent family. -/
theorem oneStep_switches_not_pointwise_equivalent
    {W α : Type u} {ι : Type} [Fintype ι]
    (F : ModalFrame W α) {r : W}
    (C : OneStepControlFamilyModal F r ι Bool) :
    ¬ ∀ w, Satisfies F w (C.switch false) ↔ Satisfies F w (C.switch true) := by
  intro heq
  obtain ⟨w, ht, hf⟩ := oneStep_bool_switch_pattern F C
  exact hf ((heq w).mpr ht)

/-- The same obstruction applies to literally equal one-step switch formulas. -/
theorem oneStep_switch_false_ne_switch_true
    {W α : Type u} {ι : Type} [Fintype ι]
    (F : ModalFrame W α) {r : W}
    (C : OneStepControlFamilyModal F r ι Bool) :
    C.switch false ≠ C.switch true := by
  intro heq
  apply oneStep_switches_not_pointwise_equivalent F C
  intro w
  rw [heq]

/-- On the actual CTM sentence frame, two switch formulas both representing
`CH_internal` cannot form the Boolean switch part of a one-step independent
family. The formulas themselves need not be syntactically equal. -/
theorem no_oneStep_two_CH_switches
    {r : CTM.{u}} {ι : Type} [Fintype ι]
    (C : OneStepControlFamilyModal
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r ι Bool)
    (h₀ : ∀ w, Satisfies
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) w
        (C.switch false) ↔ CH_internal w.1)
    (h₁ : ∀ w, Satisfies
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) w
        (C.switch true) ↔ CH_internal w.1) : False := by
  apply oneStep_switches_not_pointwise_equivalent
    (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) C
  intro w
  exact (h₀ w).trans (h₁ w).symm

/-- The same obstruction in the exact representation format consumed by
`isSwitch_sentenceCH_of_representation`. -/
theorem no_oneStep_two_represented_CH_switches
    {r : CTM.{u}} {ι : Type} [Fintype ι]
    (C : OneStepControlFamilyModal
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r ι Bool)
    {φ₀ φ₁ : ForcingModalHL.SetSentence}
    (hs₀ : C.switch false = ModalFormula.var (ULift.up φ₀))
    (hs₁ : C.switch true = ModalFormula.var (ULift.up φ₁))
    (h₀ : RepresentsOnCTM.{u} (fun M => CH_internal M.1) φ₀)
    (h₁ : RepresentsOnCTM.{u} (fun M => CH_internal M.1) φ₁) : False := by
  apply no_oneStep_two_CH_switches C
  · intro w
    rw [hs₀]
    exact h₀ w
  · intro w
    rw [hs₁]
    exact h₁ w

#print axioms GCHAt
#print axioms gchAt_omega_iff_CH
#print axioms gchAtOmega_iff_CH
#print axioms ctmStrongSwitch_gchAtOmega
#print axioms independent_bool_switch_pattern
#print axioms independent_switches_not_pointwise_equivalent
#print axioms independent_switch_false_ne_switch_true
#print axioms oneStep_bool_switch_pattern
#print axioms oneStep_switches_not_pointwise_equivalent
#print axioms oneStep_switch_false_ne_switch_true
#print axioms no_oneStep_two_CH_switches
#print axioms no_oneStep_two_represented_CH_switches

end HamkinsLoweUnconditional.SwitchBoundary


namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL

universe u

/-- Add a fresh final static parameter, leaving bound variables unchanged. -/
def liftTerm {m n : ℕ} (t : SetFormula.Term (Fin m) n) :
    SetFormula.Term (Fin (m + 1)) n :=
  t.relabel (Sum.map Fin.castSucc id)

/-- Relativize every quantifier to the fresh final static parameter. -/
def relativize {m : ℕ} : ∀ {n : ℕ},
    setLanguage.BoundedFormula (Fin m) n →
      setLanguage.BoundedFormula (Fin (m + 1)) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (liftTerm t₁) (liftTerm t₂)
  | _, .rel R ts => .rel R (fun i => liftTerm (ts i))
  | _, .imp φ ψ => .imp (relativize φ) (relativize ψ)
  | n, .all φ =>
      ((SetFormula.mem (SetFormula.newVar n)
        (SetFormula.param (Fin.last m))).imp (relativize φ)).all

/-- View an element of an internal set as an element of the ambient model. -/
def liftElem {M : ZFCTransModel.{u}} (W : M.carrier) (x : W.1) : M.carrier :=
  ⟨x.1, M.transitive W.2 x.2⟩

/-- Lift parameters and append the set `W` as the fresh final parameter. -/
def liftParams {M : ZFCTransModel.{u}} (W : M.carrier) {m : ℕ}
    (v : Fin m → W.1) : Fin (m + 1) → M.carrier :=
  Fin.snoc (fun i => liftElem W (v i)) W

/-- Lift a bounded assignment to the ambient model. -/
def liftBound {M : ZFCTransModel.{u}} (W : M.carrier) {n : ℕ}
    (xs : Fin n → W.1) : Fin n → M.carrier :=
  fun i => liftElem W (xs i)

/-- Evaluation of a term after adding the final parameter is just the
ambient image of its evaluation over `W`. -/
theorem realize_liftTerm {M : ZFCTransModel.{u}} (W : M.carrier)
    {m n : ℕ} (t : SetFormula.Term (Fin m) n) (v : Fin m → W.1)
    (xs : Fin n → W.1) :
    let _ := carrierStructure M.carrier
    let _ := carrierStructure (W.1 : Set ZFSet.{u})
    (liftTerm t).realize (Sum.elim (liftParams W v) (liftBound W xs)) =
      liftElem W (t.realize (Sum.elim v xs)) := by
  let _ := carrierStructure M.carrier
  let _ := carrierStructure (W.1 : Set ZFSet.{u})
  induction t with
  | var x =>
      cases x with
      | inl i => simp [liftTerm, liftParams, liftElem,
          FirstOrder.Language.Term.relabel]
      | inr i => rfl
  | func f ts ih => exact Empty.elim f

/-- Relativization has exactly the semantics of the original formula over the
set structure `(W, ∈)`. -/
theorem realize_relativize {M : ZFCTransModel.{u}} (W : M.carrier) :
    ∀ {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
      (v : Fin m → W.1) (xs : Fin n → W.1),
      let _ := carrierStructure M.carrier
      (relativize φ).Realize (liftParams W v) (liftBound W xs) ↔
        let _ := carrierStructure (W.1 : Set ZFSet.{u})
        φ.Realize v xs := by
  intro m n φ
  induction φ with
  | falsum =>
      intro v xs
      simp [relativize, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
      intro v xs
      let _ := carrierStructure M.carrier
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      change ((liftTerm t₁).realize (Sum.elim (liftParams W v) (liftBound W xs)) =
          (liftTerm t₂).realize (Sum.elim (liftParams W v) (liftBound W xs)) ↔
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs))
      rw [realize_liftTerm, realize_liftTerm]
      exact ⟨fun h => Subtype.ext (congrArg (fun x : M.carrier => x.1) h),
        fun h => congrArg (liftElem W) h⟩
  | rel R ts =>
      intro v xs
      let _ := carrierStructure M.carrier
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      cases R
      simp only [relativize]
      change (((liftTerm (ts 0)).realize
          (Sum.elim (liftParams W v) (liftBound W xs))).1 ∈
        ((liftTerm (ts 1)).realize
          (Sum.elim (liftParams W v) (liftBound W xs))).1 ↔
        ((ts 0).realize (Sum.elim v xs)).1 ∈ ((ts 1).realize (Sum.elim v xs)).1)
      rw [realize_liftTerm, realize_liftTerm]
      rfl
  | imp φ ψ ihφ ihψ =>
      intro v xs
      simp only [relativize, FirstOrder.Language.BoundedFormula.realize_imp]
      constructor
      · intro h hp
        exact (ihψ v xs).mp (h ((ihφ v xs).mpr hp))
      · intro h hp
        exact (ihψ v xs).mpr (h ((ihφ v xs).mp hp))
  | @all n φ ih =>
      intro v xs
      let _ := carrierStructure M.carrier
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      simp only [relativize, FirstOrder.Language.BoundedFormula.realize_all,
        FirstOrder.Language.BoundedFormula.realize_imp]
      constructor
      · intro h a
        have ha := h (liftElem W a) (by
          simp only [SetFormula.realize_mem, SetFormula.realize_newVar,
            SetFormula.realize_param, liftParams, Fin.snoc_last]
          exact a.2)
        have hlift : liftBound W (Fin.snoc xs a) =
            Fin.snoc (liftBound W xs) (liftElem W a) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [liftBound]
          · intro j
            simp [liftBound]
        rw [← hlift] at ha
        exact (ih v (Fin.snoc xs a)).mp ha
      · intro h a haW
        have haW' : a.1 ∈ W.1 := by
          simpa only [SetFormula.realize_mem, SetFormula.realize_newVar,
            SetFormula.realize_param, liftParams, Fin.snoc_last] using haW
        let a' : W.1 := ⟨a.1, haW'⟩
        have ha := h a'
        have hlift : liftBound W (Fin.snoc xs a') =
            Fin.snoc (liftBound W xs) a := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [liftBound, liftElem, a']
          · intro j
            simp [liftBound]
        rw [← hlift]
        apply (ih v (Fin.snoc xs a')).mpr
        exact ha

/-- Unary form of `realize_relativize`. -/
theorem unaryRealize_relativize {M : ZFCTransModel.{u}} (W : M.carrier)
    {m : ℕ} (φ : setLanguage.BoundedFormula (Fin m) 1)
    (v : Fin m → W.1) (x : W.1) :
    UnaryRealize M.carrier (relativize φ) (liftParams W v) (liftElem W x) ↔
      UnaryRealize (W.1 : Set ZFSet.{u}) φ v x := by
  have hl : liftBound W ![x] = ![liftElem W x] := by
    funext i
    fin_cases i
    rfl
  simp only [UnaryRealize]
  rw [← hl]
  exact realize_relativize W φ v ![x]

/-- The subsets of `W` definable over `(W, ∈)` with finitely many parameters
from `W`.  Quantifiers range over `W`, not over the ambient universe. -/
def DefinableOver (W z : ZFSet.{u}) : Prop :=
  z ⊆ W ∧ ∃ (m : ℕ) (φ : setLanguage.BoundedFormula (Fin m) 1)
    (v : Fin m → W), ∀ x : W,
      x.1 ∈ z ↔ UnaryRealize (W : Set ZFSet.{u}) φ v x

/-- Separation produces every subset definable over an internal set `W`.
This is the closure property needed at a successor stage of the `L`-hierarchy. -/
theorem definableOver_mem {M : ZFCTransModel.{u}} {W z : ZFSet.{u}}
    (hW : W ∈ M.carrier) (h : DefinableOver W z) : z ∈ M.carrier := by
  let W' : M.carrier := ⟨W, hW⟩
  obtain ⟨hzW, m, φ, v, hv⟩ := h
  obtain ⟨b, hbM, hb⟩ := M.sep_mem (relativize φ) (liftParams W' v) hW
  have hbz : b = z := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hxb
      have hxM : x ∈ M.carrier := M.transitive hbM hxb
      have hxW : x ∈ W := ((hb ⟨x, hxM⟩).mp hxb).1
      let xW : W := ⟨x, hxW⟩
      have hxM' : (⟨x, hxM⟩ : M.carrier) = liftElem W' xW := Subtype.ext rfl
      have hr : UnaryRealize M.carrier (relativize φ) (liftParams W' v)
          (liftElem W' xW) := by
        rw [← hxM']
        exact ((hb ⟨x, hxM⟩).mp hxb).2
      exact (hv xW).mpr ((unaryRealize_relativize W' φ v xW).mp hr)
    · intro hxz
      have hxW : x ∈ W := hzW hxz
      let xW : W := ⟨x, hxW⟩
      have hr : UnaryRealize M.carrier (relativize φ) (liftParams W' v)
          (liftElem W' xW) :=
        (unaryRealize_relativize W' φ v xW).mpr ((hv xW).mp hxz)
      exact (hb (liftElem W' xW)).mpr ⟨hxW, hr⟩
  rwa [hbz] at hbM

/-- The uniform recursion equation for the constructible hierarchy.  At level
`α` it collects all subsets definable over earlier values, with only sets in
the current model admitted.  This is the `Def` analogue of
`RankHierarchy.LevelStep`, not the full power-set step for `V`. -/
def LLevelStep (M : ZFCTransModel.{u}) (α f V : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ V ↔ z ∈ M.carrier ∧
    ∃ β W : ZFSet.{u}, β ∈ α ∧ ZFSet.pair β W ∈ f ∧ DefinableOver W z

/-- A fixed hierarchy value is absolute between nested transitive ZFC models.
The approximant graph and value must belong to the smaller model; no
absoluteness axiom for arbitrary formulas is assumed. -/
theorem lLevelStep_iff_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) {α f V : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hV : V ∈ M.carrier) :
    LLevelStep M α f V ↔ LLevelStep N α f V := by
  constructor
  · intro h z
    constructor
    · intro hzV
      obtain ⟨hzM, β, W, hβ, hpair, hdef⟩ := (h z).mp hzV
      exact ⟨hMN hzM, β, W, hβ, hpair, hdef⟩
    · intro hz
      obtain ⟨hzN, β, W, hβ, hpair, hdef⟩ := hz
      have hW : W ∈ M.carrier := (mem_carrier_of_pair_mem (M := M) hf hpair).2
      have hzM : z ∈ M.carrier := definableOver_mem hW hdef
      exact (h z).mpr ⟨hzM, β, W, hβ, hpair, hdef⟩
  · intro h z
    constructor
    · intro hzV
      have hzM : z ∈ M.carrier := M.transitive hV hzV
      obtain ⟨_, β, W, hβ, hpair, hdef⟩ := (h z).mp hzV
      exact ⟨hzM, β, W, hβ, hpair, hdef⟩
    · intro hz
      obtain ⟨hzM, β, W, hβ, hpair, hdef⟩ := hz
      exact (h z).mpr ⟨hMN hzM, β, W, hβ, hpair, hdef⟩

/-- Specialization of level-value absoluteness to a genuine forcing extension. -/
theorem lLevelStep_forcingExtends_iff {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) {α f V : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hV : V ∈ M.carrier) :
    LLevelStep M α f V ↔ LLevelStep N α f V :=
  lLevelStep_iff_of_subset h.carrier_subset hf hV

/-- The first syntactic obligation missing from the current development: one
fixed binary formula representing `DefinableOver` in every internal model.
This proposition is not asserted.  An external `∃ m φ` cannot be used as a
substitute: a `SetSentence` must quantify over internal formula codes and
finite parameter tuples, not over Lean's formula type. -/
def UniformDefinableOverFormula : Prop :=
  ∃ φ : setLanguage.BoundedFormula (Fin 0) 2,
    ∀ (M : ZFCTransModel.{u}) (W z : M.carrier),
      BinaryRealize M.carrier φ ![] W z ↔ DefinableOver W.1 z.1

/-- A finite approximant of the constructible hierarchy, with ordinal domain
`δ`, graph `f`, and the `Def` recursion at every entry. -/
structure IsLHierarchyApprox (M : ZFCTransModel.{u}) (δ f : M.carrier) : Prop where
  ordinal : ZFSet.IsOrdinal δ.1
  entries : ∀ z : M.carrier, z.1 ∈ f.1 → ∃ α V : M.carrier,
    z.1 = ZFSet.pair α.1 V.1
  functional : ∀ α V W : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
    ZFSet.pair α.1 W.1 ∈ f.1 → V = W
  domainExact : ∀ α : M.carrier, α.1 ∈ δ.1 ↔ ∃ V : M.carrier,
    ZFSet.pair α.1 V.1 ∈ f.1
  recursive : ∀ α V : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
    LLevelStep M α.1 f.1 V.1

/-- Absoluteness of a fixed finite constructible-hierarchy approximant. -/
theorem isLHierarchyApprox_iff_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (δ f : M.carrier) :
    IsLHierarchyApprox M δ f ↔
      IsLHierarchyApprox N ⟨δ.1, hMN δ.2⟩ ⟨f.1, hMN f.2⟩ := by
  constructor
  · intro h
    refine ⟨h.ordinal, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hzM : z.1 ∈ M.carrier := M.transitive f.2 hz
      obtain ⟨α, V, heq⟩ := h.entries ⟨z.1, hzM⟩ hz
      exact ⟨⟨α.1, hMN α.2⟩, ⟨V.1, hMN V.2⟩, heq⟩
    · intro α V W hαV hαW
      have hαVM := mem_carrier_of_pair_mem (M := M) f.2 hαV
      have hαWM := mem_carrier_of_pair_mem (M := M) f.2 hαW
      have heq := h.functional ⟨α.1, hαVM.1⟩ ⟨V.1, hαVM.2⟩
        ⟨W.1, hαWM.2⟩ hαV hαW
      apply Subtype.ext
      exact congrArg (fun x : M.carrier => x.1) heq
    · intro α
      constructor
      · intro hαδ
        have hαM : α.1 ∈ M.carrier := M.transitive δ.2 hαδ
        obtain ⟨V, hV⟩ := (h.domainExact ⟨α.1, hαM⟩).mp hαδ
        exact ⟨⟨V.1, hMN V.2⟩, hV⟩
      · rintro ⟨V, hαV⟩
        have hαM := mem_carrier_of_pair_mem (M := M) f.2 hαV
        exact (h.domainExact ⟨α.1, hαM.1⟩).mpr ⟨⟨V.1, hαM.2⟩, hαV⟩
    · intro α V hαV
      have hαVM := mem_carrier_of_pair_mem (M := M) f.2 hαV
      exact (lLevelStep_iff_of_subset hMN f.2 hαVM.2).mp
        (h.recursive ⟨α.1, hαVM.1⟩ ⟨V.1, hαVM.2⟩ hαV)
  · intro h
    refine ⟨h.ordinal, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨α, V, heq⟩ := h.entries ⟨z.1, hMN z.2⟩ hz
      have hpair : ZFSet.pair α.1 V.1 ∈ f.1 := by rwa [← heq]
      have hαVM := mem_carrier_of_pair_mem (M := M) f.2 hpair
      exact ⟨⟨α.1, hαVM.1⟩, ⟨V.1, hαVM.2⟩, heq⟩
    · intro α V W hαV hαW
      have heq := h.functional ⟨α.1, hMN α.2⟩ ⟨V.1, hMN V.2⟩
        ⟨W.1, hMN W.2⟩ hαV hαW
      apply Subtype.ext
      exact congrArg (fun x : N.carrier => x.1) heq
    · intro α
      constructor
      · intro hαδ
        obtain ⟨V, hV⟩ := (h.domainExact ⟨α.1, hMN α.2⟩).mp hαδ
        have hVM := mem_carrier_of_pair_mem (M := M) f.2 hV
        exact ⟨⟨V.1, hVM.2⟩, hV⟩
      · rintro ⟨V, hαV⟩
        exact (h.domainExact ⟨α.1, hMN α.2⟩).mpr ⟨⟨V.1, hMN V.2⟩, hαV⟩
    · intro α V hαV
      exact (lLevelStep_iff_of_subset hMN f.2 V.2).mpr
        (h.recursive ⟨α.1, hMN α.2⟩ ⟨V.1, hMN V.2⟩ hαV)

/-- Membership in some level of a finite constructible-hierarchy approximant. -/
def IsConstructible (M : ZFCTransModel.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ δ f : M.carrier, IsLHierarchyApprox M δ f ∧
    ∃ α V : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 ∧ x ∈ V.1

/-- Semantic `V = L`, kept distinct from the still-missing closed formula. -/
def VEqualsL (M : ZFCTransModel.{u}) : Prop :=
  ∀ x : M.carrier, IsConstructible M x.1

/-- Constructibility of an old set is preserved when the ambient model grows. -/
theorem isConstructible_mono {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) {x : ZFSet.{u}}
    (h : IsConstructible M x) : IsConstructible N x := by
  obtain ⟨δ, f, happrox, α, V, hαV, hxV⟩ := h
  refine ⟨⟨δ.1, hMN δ.2⟩, ⟨f.1, hMN f.2⟩,
    (isLHierarchyApprox_iff_of_subset hMN δ f).mp happrox,
    ⟨α.1, hMN α.2⟩, ⟨V.1, hMN V.2⟩, hαV, hxV⟩

/-- Constructibility of a ground set persists in every forcing extension. -/
theorem isConstructible_forcing_mono {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) {x : ZFSet.{u}} :
    IsConstructible M x → IsConstructible N x :=
  isConstructible_mono h.carrier_subset

#print axioms realize_liftTerm
#print axioms realize_relativize
#print axioms unaryRealize_relativize
#print axioms definableOver_mem
#print axioms lLevelStep_iff_of_subset
#print axioms lLevelStep_forcingExtends_iff
#print axioms isLHierarchyApprox_iff_of_subset
#print axioms isConstructible_forcing_mono

end HamkinsLoweUnconditional.Constructibility


namespace HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal

open HamkinsLoweModal

universe u v v'

variable {W α : Type u} {F : ModalFrame W α} {r : W}
variable {ι κ : Type v} [Fintype ι] [Fintype κ]
variable {ι' κ' : Type v'} [Fintype ι'] [Fintype κ']

/-- Transport one-step controls along embeddings of both index types. -/
def reindex (C : OneStepControlFamilyModal F r ι κ)
    (b : ι' → ι) (hb : Function.Injective b)
    (s : κ' → κ) (hs : Function.Injective s) :
    OneStepControlFamilyModal F r ι' κ' where
  button := C.button ∘ b
  switch := C.switch ∘ s
  initially_unpressed := fun i => C.initially_unpressed (b i)
  push := by
    intro w i
    obtain ⟨v, hwv, hiv, hvbutton, hvswitch⟩ := C.push w (b i)
    refine ⟨v, hwv, hiv, ?_, ?_⟩
    · intro j hji
      exact hvbutton (b j) (fun h => hji (hb h))
    · intro j
      exact hvswitch (s j)
  setSwitch := by
    intro w j value
    obtain ⟨v, hwv, hjv, hvbutton, hvswitch⟩ := C.setSwitch w (s j) value
    refine ⟨v, hwv, hjv, ?_, ?_⟩
    · intro i
      exact hvbutton (b i)
    · intro k hkj
      exact hvswitch (s k) (fun h => hkj (hs h))

/-- Cardinality form of `reindex`. -/
noncomputable def reindexOfCardLe (C : OneStepControlFamilyModal F r ι κ)
    (hι : Fintype.card ι' ≤ Fintype.card ι)
    (hκ : Fintype.card κ' ≤ Fintype.card κ) :
    OneStepControlFamilyModal F r ι' κ' := by
  classical
  let b : ι' ↪ ι := Classical.choice (Function.Embedding.nonempty_of_card_le hι)
  let s : κ' ↪ κ := Classical.choice (Function.Embedding.nonempty_of_card_le hκ)
  exact reindex C b b.injective s s.injective

end HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal

namespace HamkinsLoweComplete

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u

/-- Exact assembly boundary: it suffices to construct equally large finite
families of one-step controls. The reindexing then handles unrelated finite
button and switch types. -/
theorem ctm_arbitrarilyLargeControlsAt_of_fin_oneStep (r : CTM.{u})
    (h : ∀ n : ℕ, Nonempty (OneStepControlFamilyModal
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r (Fin n) (Fin n))) :
    ctm_arbitrarilyLargeControlsAt r := by
  rw [ctm_arbitrarilyLargeControlsAt_iff_oneStep]
  intro ι κ _ _
  let n := max (Fintype.card ι) (Fintype.card κ)
  obtain ⟨C⟩ := h n
  have hι : Fintype.card ι ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact Nat.le_max_left _ _
  have hκ : Fintype.card κ ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact Nat.le_max_right _ _
  exact ⟨C.reindexOfCardLe hι hκ⟩

/-- Pattern-forcing assembly: a complete finite-pattern family of each equal
finite size also gives all rooted controls. This uses the already proved
reindexing for complete families, with no one-step argument. -/
theorem ctm_arbitrarilyLargeControlsAt_of_fin (r : CTM.{u})
    (h : ∀ n : ℕ, Nonempty (IndependentControlFamilyModal
      (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) r (Fin n) (Fin n))) :
    ctm_arbitrarilyLargeControlsAt r := by
  intro ι κ _ _
  let n := max (Fintype.card ι) (Fintype.card κ)
  obtain ⟨C⟩ := h n
  have hι : Fintype.card ι ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact Nat.le_max_left _ _
  have hκ : Fintype.card κ ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact Nat.le_max_right _ _
  exact ⟨S42Integration.IndependentControlFamilyModal.reindexOfCardLe C hι hκ⟩

#print axioms HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal.reindex
#print axioms HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal.reindexOfCardLe
#print axioms HamkinsLoweComplete.ctm_arbitrarilyLargeControlsAt_of_fin_oneStep
#print axioms HamkinsLoweComplete.ctm_arbitrarilyLargeControlsAt_of_fin

end HamkinsLoweComplete


namespace HamkinsLoweComplete

open HamkinsLoweModal
open ForcingModalHL
open ZFCCohenLevy
open HamkinsLoweMain.Controls

universe u

/-- A predicate on countable models persists along genuine forcing
extensions. -/
def CTMPersistent (P : CTM.{u} → Prop) : Prop :=
  ∀ {M N : CTM.{u}}, CTMForcingExtends M N → P M → P N

/-- A represented persistent predicate is boxed at every world where it
holds. -/
theorem satisfies_box_atom_of_persistent {P : CTM.{u} → Prop}
    (hP : CTMPersistent P) (φ : SetSentence)
    (hφ : RepresentsOnCTM P φ) {M : CTM.{u}} (hM : P M) :
    Satisfies (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) M
      (ModalFormula.box (ModalFormula.var (ULift.up φ))) := by
  intro N hMN
  exact (hφ N).mpr (hP hMN hM)

/-- Reflexivity reduces failure of a represented predicate at a root to the
initially-unpressed obligation for its atom. -/
theorem not_satisfies_box_atom {P : CTM.{u} → Prop}
    (φ : SetSentence) (hφ : RepresentsOnCTM P φ) {M : CTM.{u}} (hM : ¬ P M) :
    ¬ Satisfies (sentenceForcingFrame (fun a : SentenceAtom.{u} => a.down)) M
      (ModalFormula.box (ModalFormula.var (ULift.up φ))) := by
  intro hbox
  apply hM
  exact (hφ M).mp (hbox M (UnboundedRecursion.forcingExtends_refl M.1))

#print axioms HamkinsLoweComplete.satisfies_box_atom_of_persistent
#print axioms HamkinsLoweComplete.not_satisfies_box_atom

end HamkinsLoweComplete


namespace HamkinsLoweUnconditional.Audit

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

/-- After `UniformDefinableOverFormula`, a witness of this proposition is the
next missing analogue of `RankHierarchy.SetFormula.hierarchyApprox` together
with `RankHierarchy.binaryRealize_hierarchyApprox` for `L`. -/
def LHierarchyApproxRepresentable : Prop :=
  ∃ ψ : setLanguage.BoundedFormula (Fin 0) 2,
    ∀ (M : ZFCTransModel.{u}) (δ f : M.carrier),
      BinaryRealize M.carrier ψ (fun i => Fin.elim0 i) δ f ↔
        IsLHierarchyApprox M δ f

#check UniformDefinableOverFormula
#check LHierarchyApproxRepresentable
#check RankHierarchy.binaryRealize_hierarchyApprox
#print axioms UniformDefinableOverFormula
#print axioms LHierarchyApproxRepresentable

end HamkinsLoweUnconditional.Audit


namespace HamkinsLoweUnconditional.CollapseButtons

open ZFCForcingHL
open ZFCForcingHL.CohenAdd
open ZFCCohenLevy

universe u

/-- An ordinal is an internal initial ordinal (a cardinal) when it admits no
internal injection into any of its ordinal predecessors. -/
structure IsInternalInitialOrdinal (M : ZFCTransModel.{u}) (κ : ZFSet.{u}) : Prop where
  ordinal : IsInternalOrdinal M κ
  no_smaller_injection : ∀ {μ : ZFSet.{u}}, IsInternalOrdinal M μ → μ ∈ κ →
    ¬ InternalInj M κ μ

/-- The semantic assertion that `κ` has been collapsed: some ordinal
predecessor already admits an internal injection from `κ`. -/
def InternalNoncardinal (M : ZFCTransModel.{u}) (κ : ZFSet.{u}) : Prop :=
  ∃ μ : ZFSet.{u}, IsInternalOrdinal M μ ∧ μ ∈ κ ∧ InternalInj M κ μ

/-- An internal initial ordinal and its collapse assertion are incompatible. -/
theorem not_internalNoncardinal_of_initial {M : ZFCTransModel.{u}} {κ : ZFSet.{u}}
    (hκ : IsInternalInitialOrdinal M κ) : ¬ InternalNoncardinal M κ := by
  rintro ⟨μ, hμ, hμκ, hinj⟩
  exact hκ.no_smaller_injection hμ hμκ hinj

/-- Collapse assertions persist under every enlargement of the internal
carrier: the old ordinal and the old injection graph remain available. -/
theorem internalNoncardinal_mono {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {κ : ZFSet.{u}}
    (h : InternalNoncardinal M κ) : InternalNoncardinal N κ := by
  obtain ⟨μ, hμ, hμκ, hinj⟩ := h
  exact ⟨μ, ⟨hsub hμ.1, hμ.2⟩, hμκ, internalInj_mono hsub hinj⟩

/-- In particular, once pressed, a collapse button stays pressed in every
further genuine forcing extension. -/
theorem internalNoncardinal_forcing_mono {M N : ZFCTransModel.{u}}
    (hMN : ForcingExtends M N) {κ : ZFSet.{u}}
    (h : InternalNoncardinal M κ) : InternalNoncardinal N κ :=
  internalNoncardinal_mono hMN.carrier_subset h

/-- The library's faithful internal `ω₁` is an internal initial ordinal. -/
theorem isInternalInitialOrdinal_omega1 {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : IsInternalInitialOrdinal M w where
  ordinal := hw.ordinal
  no_smaller_injection := by
    intro μ hμ hμw hinj
    apply hw.uncountable
    exact InternalInj.trans hw.ordinal.1 M.omega_mem hinj
      (hw.predecessors_countable μ hμ hμw)

/-- The library's faithful internal `ω₂` is an internal initial ordinal. -/
theorem isInternalInitialOrdinal_omega2 {M : ZFCTransModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) : IsInternalInitialOrdinal M w₂ where
  ordinal := h₂.ordinal
  no_smaller_injection := by
    intro μ hμ hμw hinj
    apply h₂.not_inj
    exact InternalInj.trans h₂.ordinal.1 h₂.omega1.ordinal.1 hinj
      (h₂.predecessors μ hμ hμw)

/-- The exact cross-preservation needed for the first two collapse buttons.
If a forcing extension has no new injection `w₂ ↪ w₁`, then it cannot make
`w₂` noncardinal, even when it collapses `w₁` itself. -/
theorem not_internalNoncardinal_omega2_of_not_inj
    {M N : ZFCTransModel.{u}} (hsub : M.carrier ⊆ N.carrier)
    {w₁ w₂ : ZFSet.{u}} (h₂ : IsInternalOmega2 M w₁ w₂)
    (hpres : ¬ InternalInj N w₂ w₁) : ¬ InternalNoncardinal N w₂ := by
  rintro ⟨μ, hμ, hμw₂, hinj⟩
  apply hpres
  have hμM : IsInternalOrdinal M μ :=
    ⟨M.transitive h₂.ordinal.1 hμw₂, hμ.2⟩
  exact InternalInj.trans (hsub h₂.ordinal.1) (hsub h₂.omega1.ordinal.1) hinj
    (internalInj_mono hsub (h₂.predecessors μ hμM hμw₂))

/-- The iterated Hartogs tower in a fixed internal model.  Its stage `n+1`
is the semantic candidate for the button on `ω_(n+1)` in that model. -/
noncomputable def internalHartogsBase (M : ZFCTransModel.{u}) : ℕ → M.carrier
  | 0 => ⟨ZFSet.omega, M.omega_mem⟩
  | n + 1 => ⟨Hartogs.hartogsOrdinal M (internalHartogsBase M n),
      Hartogs.hartogsOrdinal_mem M _⟩

/-- Every stage of the Hartogs tower is an internal ordinal. -/
theorem isInternalOrdinal_internalHartogsBase (M : ZFCTransModel.{u}) :
    ∀ n : ℕ, IsInternalOrdinal M (internalHartogsBase M n).1
  | 0 => ⟨M.omega_mem, isOrdinal_omega⟩
  | _n + 1 => ⟨Hartogs.hartogsOrdinal_mem M _,
      Hartogs.isOrdinal_hartogsOrdinal M _⟩

/-- `ω` injects into every stage of the Hartogs tower. -/
theorem internalInj_omega_internalHartogsBase (M : ZFCTransModel.{u}) :
    ∀ n : ℕ, InternalInj M ZFSet.omega (internalHartogsBase M n).1
  | 0 => Hartogs.internalInj_omega_self M
  | n + 1 => Hartogs.internalInj_omega_hartogsOrdinal M _
      (internalInj_omega_internalHartogsBase M n)

/-- Every successor stage of the Hartogs tower is an internal initial
ordinal.  No regularity or constructibility hypothesis is needed for this
cardinality statement. -/
theorem isInternalInitialOrdinal_internalHartogsBase_succ
    (M : ZFCTransModel.{u}) (n : ℕ) :
    IsInternalInitialOrdinal M (internalHartogsBase M (n + 1)).1 where
  ordinal := isInternalOrdinal_internalHartogsBase M (n + 1)
  no_smaller_injection := by
    intro μ hμ hμκ hinj
    apply Hartogs.not_internalInj_hartogsOrdinal M (internalHartogsBase M n)
      (internalInj_omega_internalHartogsBase M n)
    exact InternalInj.trans (Hartogs.hartogsOrdinal_mem M _)
      (internalHartogsBase M n).2 hinj
      (Hartogs.internalInj_of_mem_hartogsOrdinal M (internalHartogsBase M n) hμ hμκ)

/-- A definable sequence of uncountable collapse-button candidates in a fixed
model.  Index `n` corresponds to the `(n+1)`-st uncountable internal cardinal,
avoiding the impossible button saying that `ω` itself is noncardinal. -/
noncomputable def internalCollapseCandidate (M : ZFCTransModel.{u}) (n : ℕ) : M.carrier :=
  internalHartogsBase M (n + 1)

/-- All fixed-model collapse-button candidates are initially unpressed. -/
theorem not_internalNoncardinal_internalCollapseCandidate
    (M : ZFCTransModel.{u}) (n : ℕ) :
    ¬ InternalNoncardinal M (internalCollapseCandidate M n).1 :=
  not_internalNoncardinal_of_initial
    (isInternalInitialOrdinal_internalHartogsBase_succ M n)

/-- The concrete Lévy poset in the library is `Col(w, 𝒫(ω))`, not a collapse
of `w` to a smaller ordinal.  It therefore preserves the first button in its
unpressed state. -/
theorem isInternalInitialOrdinal_levyGenericExtension
    {M : ZFCTransModel.{u}} {G : Set ZFSet.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    IsInternalInitialOrdinal E.toZFCTransModel w :=
  isInternalInitialOrdinal_omega1
    (LevyNoNewReals.isInternalOmega1_levyGenericExtension hw E)

/-- Kernel-checked obstruction to reusing the existing Lévy extension as the
`ω₁` collapse button: it cannot make `ω₁` noncardinal. -/
theorem not_internalNoncardinal_levyGenericExtension
    {M : ZFCTransModel.{u}} {G : Set ZFSet.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    ¬ InternalNoncardinal E.toZFCTransModel w :=
  not_internalNoncardinal_of_initial
    (isInternalInitialOrdinal_levyGenericExtension hw E)

/-- ccc preserves the initial-ordinal status of a ground internal `ω₁`. -/
theorem isInternalInitialOrdinal_omega1_of_ccc
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    IsInternalInitialOrdinal
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w := by
  apply isInternalInitialOrdinal_omega1
  exact isInternalOmega1_mono
    (ChoiceAssembly.pNameGenericExtension hN hG).ext_toModel hw
    (CoverArithmetic.not_internalInj_omega1_omega_of_ccc hM hccc hN hG hw)

/-- ccc preserves the initial-ordinal status of a ground internal `ω₂`. -/
theorem isInternalInitialOrdinal_omega2_of_ccc
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) :
    IsInternalInitialOrdinal
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₂ := by
  apply isInternalInitialOrdinal_omega2
  exact isInternalOmega2_mono
    (ChoiceAssembly.pNameGenericExtension hN hG).ext_toModel h₂
    (CoverArithmetic.not_internalInj_omega1_omega_of_ccc hM hccc hN hG h₂.omega1)
    (CoverArithmetic.not_internalInj_omega2_omega1_of_ccc_complete hM hccc hN hG h₂)

/-- The concrete Cohen `Add(ω,ω₂)` extension presses neither of the first two
collapse buttons. -/
theorem not_internalNoncardinal_cohenOmegaTwo
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {w₁ w₂ : ZFSet.{u}} (h₂ : IsInternalOmega2 M w₁ w₂)
    {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (cohenOmegaTwoForcingPoset M h₂.ordinal.1) G) :
    let hN := UnboundedRecursion.nameClosed M (cohenOmegaTwoForcingPoset M h₂.ordinal.1)
    let E := ChoiceAssembly.pNameGenericExtension hN hG
    (¬ InternalNoncardinal E.toZFCTransModel w₁) ∧
      (¬ InternalNoncardinal E.toZFCTransModel w₂) := by
  let hN := UnboundedRecursion.nameClosed M (cohenOmegaTwoForcingPoset M h₂.ordinal.1)
  let E := ChoiceAssembly.pNameGenericExtension hN hG
  have hccc : CountableChainCondition (cohenOmegaTwoForcingPoset M h₂.ordinal.1) :=
    countableChainCondition_of_setCCC
      (InternalCohen.cohenOmegaTwoSetCountableChainCondition M h₂.ordinal.1)
  have hpres := CoverArithmetic.preservation_of_ccc hM hccc hN hG h₂
  have h₂E : IsInternalOmega2 E.toZFCTransModel w₁ w₂ :=
    isInternalOmega2_mono E.ext_toModel h₂ hpres.1 hpres.2
  exact ⟨not_internalNoncardinal_of_initial
      (isInternalInitialOrdinal_omega1 h₂E.omega1),
    not_internalNoncardinal_of_initial (isInternalInitialOrdinal_omega2 h₂E)⟩

#print axioms HamkinsLoweUnconditional.CollapseButtons.internalNoncardinal_forcing_mono
#print axioms HamkinsLoweUnconditional.CollapseButtons.not_internalNoncardinal_omega2_of_not_inj
#print axioms HamkinsLoweUnconditional.CollapseButtons.not_internalNoncardinal_levyGenericExtension
#print axioms HamkinsLoweUnconditional.CollapseButtons.not_internalNoncardinal_cohenOmegaTwo

end HamkinsLoweUnconditional.CollapseButtons


namespace HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse

open FirstOrder
open HamkinsLoweComplete
open ZFCForcingHL
open ZFCForcingHL.CohenAdd
open ZFCForcingHL.CohenLevy
open ZFCCohenLevy

universe u

/-- Finite partial graphs from `ω` to the designated internal `ω₁`. -/
noncomputable def condSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : ZFSet.{u} :=
  finitePartialFunctions M M.omega_mem M.omega_mem hw.ordinal.1

theorem condSet_mem (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : condSet M hw ∈ M.carrier :=
  finitePartialFunctions_mem M M.omega_mem M.omega_mem hw.ordinal.1

@[simp] theorem mem_condSet (M : ZFCTransModel.{u}) {w p : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    p ∈ condSet M hw ↔ p ∈ M.carrier ∧ IsPartialGraph ZFSet.omega w p ∧
      InternallyFinite M ZFSet.omega p :=
  mem_finitePartialFunctions M M.omega_mem M.omega_mem hw.ordinal.1

/-- The finite-condition Lévy collapse `Col(ω,w)`. -/
noncomputable def forcingPoset (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : ForcingPoset M where
  P := condSet M hw
  P_mem := condSet_mem M hw
  leGraph := extensionGraph M (condSet_mem M hw)
  leGraph_mem := extensionGraph_mem M (condSet_mem M hw)
  leGraph_spec := by
    intro p q h
    change ZFSet.pair p q ∈ extensionGraph M (condSet_mem M hw) at h
    rw [extensionGraph, mem_binaryGraph] at h
    obtain ⟨x, y, hx, hy, hpair, _hrel⟩ := h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
    exact ⟨hx, hy⟩
  one := ∅
  one_mem := empty_mem_finitePartialFunctions M M.omega_mem ZFSet.omega_zero
    M.omega_mem hw.ordinal.1
  le_refl := by
    intro p hp
    exact extensionGraph_refl M (condSet_mem M hw) hp
  le_trans := by
    intro p q r hp hq hr hpq hqr
    exact extensionGraph_trans M (condSet_mem M hw) hp hq hr hpq hqr
  one_le := by
    intro p hp
    exact empty_mem_extensionGraph M (condSet_mem M hw) hp
      (empty_mem_finitePartialFunctions M M.omega_mem ZFSet.omega_zero
        M.omega_mem hw.ordinal.1)

theorem subset_of_le {M : ZFCTransModel.{u}} {w p q : ZFSet.{u}}
    {hw : IsInternalOmega1 M w} (h : (forcingPoset M hw).le p q) : q ⊆ p := by
  have hp : p ∈ condSet M hw := (forcingPoset M hw).le_left h
  have hq : q ∈ condSet M hw := (forcingPoset M hw).le_right h
  change ZFSet.pair p q ∈ extensionGraph M (condSet_mem M hw) at h
  exact (pair_mem_extensionGraph M (condSet_mem M hw) hp hq).mp h

theorem le_of_subset {M : ZFCTransModel.{u}} {w p q : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hp : p ∈ condSet M hw) (hq : q ∈ condSet M hw)
    (h : q ⊆ p) : (forcingPoset M hw).le p q := by
  change ZFSet.pair p q ∈ extensionGraph M (condSet_mem M hw)
  exact (pair_mem_extensionGraph M (condSet_mem M hw) hp hq).mpr h

/-- A finite graph uses only finitely many natural coordinates. -/
theorem exists_fresh_natZ_coordinate {p : ZFSet.{u}}
    (hp : {z | z ∈ p}.Finite) :
    ∃ n : ℕ, ∀ y : ZFSet.{u}, ZFSet.pair (natZ n) y ∉ p := by
  classical
  let S : Set ℕ := {n | ∃ y : ZFSet.{u}, ZFSet.pair (natZ n) y ∈ p}
  let F : S → GraphDomain p := fun n =>
    ⟨natZ n.1, ⟨Classical.choose n.2, Classical.choose_spec n.2⟩⟩
  have hF : Function.Injective F := by
    intro m n hmn
    apply Subtype.ext
    apply natZ_injective
    exact congrArg Subtype.val hmn
  let _ : Finite (GraphDomain p) := (graphDomain_finite hp).to_subtype
  have hSfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective F hF)
  obtain ⟨N, hN⟩ := hSfin.bddAbove
  refine ⟨N + 1, ?_⟩
  intro y hmem
  have hn : N + 1 ∈ S := ⟨y, hmem⟩
  exact (Nat.not_succ_le_self N) (hN hn)

/-- Adjoin a prescribed value at a fresh coordinate to a finite condition. -/
theorem exists_extend_fresh (M : ZFCTransModel.{u}) {w p x y : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hp : p ∈ condSet M hw)
    (hx : x ∈ ZFSet.omega) (hy : y ∈ w)
    (hfresh : ∀ z : ZFSet.{u}, ZFSet.pair x z ∉ p) :
    ∃ q : ZFSet.{u}, q ∈ condSet M hw ∧ p ⊆ q ∧ ZFSet.pair x y ∈ q := by
  have hp' := (mem_condSet M hw).mp hp
  let q : ZFSet.{u} := insert (ZFSet.pair x y) p
  have hxM : x ∈ M.carrier := M.transitive M.omega_mem hx
  have hyM : y ∈ M.carrier := M.transitive hw.ordinal.1 hy
  have hxyM : ZFSet.pair x y ∈ M.carrier := kuratowskiPair_mem M hxM hyM
  have hqM : q ∈ M.carrier := by
    dsimp [q]
    rw [ZFSet.insert_eq]
    exact union_pair_mem M (singleton_mem M hxyM) hp'.1
  have hpartial : IsPartialGraph ZFSet.omega w q := by
    constructor
    · intro z hz
      change z ∈ insert (ZFSet.pair x y) p at hz
      rw [ZFSet.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
      · exact hp'.2.1.1 hz
    · intro a b c h₁ h₂
      change ZFSet.pair a b ∈ insert (ZFSet.pair x y) p at h₁
      change ZFSet.pair a c ∈ insert (ZFSet.pair x y) p at h₂
      rw [ZFSet.mem_insert_iff] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact ((ZFSet.pair_inj.mp h₁).2).trans (ZFSet.pair_inj.mp h₂).2.symm
      · have hax : a = x := (ZFSet.pair_inj.mp h₁).1
        subst a
        exact False.elim (hfresh c h₂)
      · have hax : a = x := (ZFSet.pair_inj.mp h₂).1
        subst a
        exact False.elim (hfresh b h₁)
      · exact hp'.2.1.2 a b c h₁ h₂
  have hpfin : {z | z ∈ p}.Finite := finite_of_internallyFinite_omega M hp'.2.2
  have hqfin : {z | z ∈ q}.Finite := by
    have heq : {z | z ∈ q} = insert (ZFSet.pair x y) {z | z ∈ p} := by
      ext z
      simp [q]
    rw [heq]
    exact hpfin.insert _
  have hqfinite : InternallyFinite M ZFSet.omega q :=
    internallyFinite_omega_of_finite M hqM hqfin
  refine ⟨q, (mem_condSet M hw).mpr ⟨hqM, hpartial, hqfinite⟩, ?_, ?_⟩
  · intro z hz
    exact ZFSet.mem_insert_of_mem _ hz
  · exact ZFSet.mem_insert _ _

/-- Formula for conditions having the parameter `x` in their domain. -/
def domainDensePredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  (ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.param 0)
    (ZFCForcingHL.SetFormula.bvar 1) (ZFCForcingHL.SetFormula.bvar 0)).ex

/-- Conditions having `x` in their domain. -/
noncomputable def domainDenseSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ y : ZFSet.{u}, ZFSet.pair x y ∈ p) (condSet M hw)

/-- Conditions having `y` in their range. -/
noncomputable def rangeDenseSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (y : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ p) (condSet M hw)

@[simp] theorem mem_domainDenseSet {M : ZFCTransModel.{u}} {w x p : ZFSet.{u}}
    {hw : IsInternalOmega1 M w} :
    p ∈ domainDenseSet M hw x ↔ p ∈ condSet M hw ∧
      ∃ y : ZFSet.{u}, ZFSet.pair x y ∈ p := ZFSet.mem_sep

@[simp] theorem mem_rangeDenseSet {M : ZFCTransModel.{u}} {w y p : ZFSet.{u}}
    {hw : IsInternalOmega1 M w} :
    p ∈ rangeDenseSet M hw y ↔ p ∈ condSet M hw ∧
      ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ p := ZFSet.mem_sep

theorem unaryRealize_domainDensePredicate (M : ZFCTransModel.{u})
    (x p : M.carrier) :
    UnaryRealize M.carrier domainDensePredicate ![x] p ↔
      ∃ y : M.carrier, ZFSet.pair x.1 y.1 ∈ p.1 := by
  let _ := carrierStructure M.carrier
  change (domainDensePredicate.Realize ![x] ![p] ↔ _)
  simp [domainDensePredicate,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

theorem domainDenseSet_mem (M : ZFCTransModel.{u}) {w x : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hx : x ∈ ZFSet.omega) :
    domainDenseSet M hw x ∈ M.carrier := by
  have hxM : x ∈ M.carrier := M.transitive M.omega_mem hx
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (condSet_mem M hw) _
    domainDensePredicate ![⟨x, hxM⟩]
  intro p hp
  rw [unaryRealize_domainDensePredicate]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.1, hy⟩
  · rintro ⟨y, hy⟩
    have hpM : p.1 ∈ M.carrier := M.transitive (condSet_mem M hw) hp
    have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem hpM hy).2
    exact ⟨⟨y, hyM⟩, hy⟩

theorem rangeDenseSet_mem (M : ZFCTransModel.{u}) {w y : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hy : y ∈ w) : rangeDenseSet M hw y ∈ M.carrier := by
  have hyM : y ∈ M.carrier := M.transitive hw.ordinal.1 hy
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (condSet_mem M hw) _
    SetFormula.levyRangeDensePredicate ![⟨y, hyM⟩]
  intro p hp
  rw [unaryRealize_levyRangeDensePredicate]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, hx⟩
  · rintro ⟨x, hx⟩
    have hpM : p.1 ∈ M.carrier := M.transitive (condSet_mem M hw) hp
    have hxM : x ∈ M.carrier := (mem_carrier_of_pair_mem hpM hx).1
    exact ⟨⟨x, hxM⟩, hx⟩

/-- Every natural coordinate can be put into the domain of a strengthening
of any finite condition. -/
theorem domainDenseSet_dense (M : ZFCTransModel.{u}) {w x : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hx : x ∈ ZFSet.omega) :
    IsDenseIn (forcingPoset M hw) (domainDenseSet M hw x) := by
  intro p hp
  change p ∈ condSet M hw at hp
  by_cases h : ∃ y : ZFSet.{u}, ZFSet.pair x y ∈ p
  · obtain ⟨y, hy⟩ := h
    exact ⟨p, hp, mem_domainDenseSet.mpr ⟨hp, y, hy⟩, (forcingPoset M hw).le_refl' hp⟩
  · have hfresh : ∀ z : ZFSet.{u}, ZFSet.pair x z ∉ p := by
      intro z hz
      exact h ⟨z, hz⟩
    obtain ⟨q, hq, hpq, hxy⟩ := exists_extend_fresh M hw hp hx
      (hw.omega_subset ZFSet.omega_zero) hfresh
    exact ⟨q, hq, mem_domainDenseSet.mpr ⟨hq, ∅, hxy⟩, le_of_subset hw hq hp hpq⟩

/-- Every ground ordinal below `w` can be put into the range of a
strengthening of any finite condition. -/
theorem rangeDenseSet_dense (M : ZFCTransModel.{u}) {w y : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hy : y ∈ w) :
    IsDenseIn (forcingPoset M hw) (rangeDenseSet M hw y) := by
  intro p hp
  change p ∈ condSet M hw at hp
  have hpfin : {z | z ∈ p}.Finite :=
    finite_of_internallyFinite_omega M ((mem_condSet M hw).mp hp).2.2
  obtain ⟨n, hn⟩ := exists_fresh_natZ_coordinate hpfin
  obtain ⟨q, hq, hpq, hxy⟩ := exists_extend_fresh M hw hp (natZ_mem_omega n) hy hn
  exact ⟨q, hq, mem_rangeDenseSet.mpr ⟨hq, natZ n, hxy⟩, le_of_subset hw hq hp hpq⟩

/-- The union of the conditions in the generic filter, evaluated through the
standard name of the filter. -/
noncomputable def genericGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : ZFSet.{u} :=
  (valG G (GName ℙ)).sUnion

@[simp] theorem mem_genericGraph {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) {z : ZFSet.{u}} :
    z ∈ genericGraph ℙ G ↔ ∃ p : ZFSet.{u}, p ∈ G ∧ z ∈ p := by
  rw [genericGraph, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [valG_GName _ hG.one_mem, ZFSet.mem_sep] at hp
    exact ⟨p, hp.2, hz⟩
  · rintro ⟨p, hpG, hz⟩
    refine ⟨p, ?_, hz⟩
    rw [valG_GName _ hG.one_mem, ZFSet.mem_sep]
    exact ⟨hG.subset hpG, hpG⟩

/-- The generic union is a total functional graph from `ω` onto the ground
internal `ω₁`. -/
theorem isFunc_genericGraph {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (forcingPoset M hw) G) :
    ZFSet.IsFunc ZFSet.omega w (genericGraph (forcingPoset M hw) G) := by
  constructor
  · intro z hz
    obtain ⟨p, hpG, hzp⟩ := (mem_genericGraph hG).mp hz
    have hp := (mem_condSet M hw).mp (hG.subset hpG)
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hp.2.1.1 hzp)
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  · intro x hx
    obtain ⟨p, hpD, hpG⟩ := hG.dense (domainDenseSet M hw x)
      (domainDenseSet_mem M hw hx) (domainDenseSet_dense M hw hx)
    obtain ⟨hpP, y, hxy⟩ := mem_domainDenseSet.mp hpD
    refine ⟨y, (mem_genericGraph hG).mpr ⟨p, hpG, hxy⟩, ?_⟩
    intro z hz
    obtain ⟨q, hqG, hxz⟩ := (mem_genericGraph hG).mp hz
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    have hrP : r ∈ condSet M hw := hG.subset hrG
    have hyr : ZFSet.pair x y ∈ r := subset_of_le hrp hxy
    have hzr : ZFSet.pair x z ∈ r := subset_of_le hrq hxz
    exact ((mem_condSet M hw).mp hrP).2.1.2 x z y hzr hyr

/-- The generic union covers every ordinal of the ground internal `ω₁`. -/
theorem graphSurjective_genericGraph {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (forcingPoset M hw) G) :
    CHGraphs.GraphSurjective (genericGraph (forcingPoset M hw) G) w := by
  intro y hy
  obtain ⟨p, hpD, hpG⟩ := hG.dense (rangeDenseSet M hw y)
    (rangeDenseSet_mem M hw hy) (rangeDenseSet_dense M hw hy)
  obtain ⟨hpP, x, hxy⟩ := mem_rangeDenseSet.mp hpD
  exact ⟨x, (mem_genericGraph hG).mpr ⟨p, hpG, hxy⟩⟩

/-- The generic graph is an object of the packaged generic extension. -/
theorem genericGraph_mem_model {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (forcingPoset M hw) G) :
    genericGraph (forcingPoset M hw) G ∈ E.toZFCTransModel.carrier := by
  exact E.toZFCTransModel.union_mem (PNameGenericExtension.gName_mem_model E)

/-- The concrete finite-condition forcing really collapses the ground internal
`ω₁`: a section of the generic surjection is an internal injection into `ω`. -/
theorem internalNoncardinal_genericExtension {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (forcingPoset M hw) G) :
    InternalNoncardinal E.toZFCTransModel w := by
  refine ⟨ZFSet.omega, ⟨E.toZFCTransModel.omega_mem, isOrdinal_omega⟩,
    hw.omega_mem, ?_⟩
  exact exists_internalInj_section_of_ordinal_surjection E.toZFCTransModel
    (E.ext_toModel hw.ordinal.1) ⟨E.toZFCTransModel.omega_mem, isOrdinal_omega⟩
    (genericGraph_mem_model hw E) (isFunc_genericGraph hw E.generic)
    (graphSurjective_genericGraph hw E.generic)

/-- Countable transitive models have an actual forcing extension in which the
chosen ground internal `ω₁` is noncardinal. -/
theorem exists_forcingExtends_internalNoncardinal {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧ InternalNoncardinal N w := by
  obtain ⟨G, hG⟩ := exists_mGenericFilter_of_countable_carrier hM (forcingPoset M hw)
  let E : PNameGenericExtension (forcingPoset M hw) G :=
    ChoiceAssembly.pNameGenericExtension
      (UnboundedRecursion.nameClosed M (forcingPoset M hw)) hG
  exact ⟨E.toZFCTransModel, ⟨forcingPoset M hw, G, E, rfl⟩,
    internalNoncardinal_genericExtension hw E⟩

/-- A fixed ground `ω₁` is a semantic button at every node of the countable
CTM forcing frame.  If it is still unpressed, it is still an internal `ω₁`
and the concrete collapse applies; otherwise reflexivity suffices. -/
theorem exists_ctm_forcingExtends_internalNoncardinal_of_extension
    (r N : CTM.{u}) {w : ZFSet.{u}} (hw : IsInternalOmega1 r.1 w)
    (hMN : CTMForcingExtends r N) :
    ∃ K : CTM.{u}, CTMForcingExtends N K ∧ InternalNoncardinal K.1 w := by
  by_cases h : InternalNoncardinal N.1 w
  · exact ⟨N, UnboundedRecursion.forcingExtends_refl N.1, h⟩
  · have hpres : ¬ InternalInj N.1 w ZFSet.omega := by
      intro hinj
      apply h
      exact ⟨ZFSet.omega, ⟨N.1.omega_mem, isOrdinal_omega⟩, hw.omega_mem, hinj⟩
    have hwN : IsInternalOmega1 N.1 w :=
      isInternalOmega1_mono hMN.carrier_subset hw hpres
    obtain ⟨K, hNK, hK⟩ := exists_forcingExtends_internalNoncardinal N.2 hwN
    exact ⟨⟨K, CHSwitch.forcingExtends_countable N.2 hNK⟩, hNK, hK⟩

/-- Once the semantic `ω₁` button is pressed, every further CTM forcing
extension keeps it pressed. -/
theorem internalNoncardinal_ctm_persistent {N K : CTM.{u}} {w : ZFSet.{u}}
    (hNK : CTMForcingExtends N K) (h : InternalNoncardinal N.1 w) :
    InternalNoncardinal K.1 w :=
  internalNoncardinal_forcing_mono hNK h

#print axioms HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.internalNoncardinal_genericExtension
#print axioms HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.exists_forcingExtends_internalNoncardinal
#print axioms HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.exists_ctm_forcingExtends_internalNoncardinal_of_extension

end HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse


namespace HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.CCC

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.CohenAdd
open ZFCForcingHL.CohenLevy
open ZFCForcingHL.SetFormula
open ZFCCohenLevy

universe u

/-- The condition assigning exactly `y` to the natural coordinate zero. -/
noncomputable def singletonCondition (y : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair (natZ 0) y}

@[simp] theorem mem_singletonCondition {y z : ZFSet.{u}} :
    z ∈ singletonCondition y ↔ z = ZFSet.pair (natZ 0) y := by
  simp [singletonCondition]

theorem singletonCondition_mem_condSet (M : ZFCTransModel.{u}) {w y : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hy : y ∈ w) : singletonCondition y ∈ condSet M hw := by
  have hyM : y ∈ M.carrier := M.transitive hw.ordinal.1 hy
  have hzM : natZ (0 : ℕ) ∈ M.carrier := M.transitive M.omega_mem (natZ_mem_omega 0)
  have hpM : ZFSet.pair (natZ 0) y ∈ M.carrier := kuratowskiPair_mem M hzM hyM
  have hsM : singletonCondition y ∈ M.carrier := singleton_mem M hpM
  have hpartial : IsPartialGraph ZFSet.omega w (singletonCondition y) := by
    constructor
    · intro z hz
      rw [mem_singletonCondition] at hz
      subst z
      exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_omega 0, hy⟩
    · intro x a b h₁ h₂
      rw [mem_singletonCondition] at h₁ h₂
      exact ((ZFSet.pair_inj.mp h₁).2).trans (ZFSet.pair_inj.mp h₂).2.symm
  have hsfin : {z | z ∈ singletonCondition y}.Finite := by
    have heq : {z | z ∈ singletonCondition y} = {ZFSet.pair (natZ 0) y} := by
      ext z
      simp
    rw [heq]
    exact Set.finite_singleton _
  exact (mem_condSet M hw).mpr
    ⟨hsM, hpartial, internallyFinite_omega_of_finite M hsM hsfin⟩

/-- Formula saying that the second variable is the singleton condition at the
first variable, with `natZ 0` supplied as the sole parameter. -/
def singletonConditionFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  ((isKPair (bvar 2) (param 0) (bvar 0)) ⊓
    isSingleton (bvar 1) (bvar 2)).ex

theorem binaryRealize_singletonConditionFormula (M : ZFCTransModel.{u})
    (x q : M.carrier) :
    BinaryRealize M.carrier singletonConditionFormula
      ![⟨natZ 0, M.transitive M.omega_mem (natZ_mem_omega 0)⟩] x q ↔
      q.1 = singletonCondition x.1 := by
  have hpM : ZFSet.pair (natZ 0) x.1 ∈ M.carrier :=
    kuratowskiPair_mem M (M.transitive M.omega_mem (natZ_mem_omega 0)) x.2
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, singletonConditionFormula, singletonCondition,
    realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    realize_isSingleton]
  constructor
  · rintro ⟨_hpM, h⟩
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_singleton]
    constructor
    · intro hz
      exact (h z (M.transitive q.2 hz)).mp hz
    · intro hz
      subst z
      exact (h _ hpM).mpr rfl
  · intro heq
    refine ⟨hpM, ?_⟩
    intro a haM
    rw [heq]
    simp only [ZFSet.mem_singleton]

/-- The internal graph `x ↦ {(0,x)}` on the ground `ω₁`. -/
noncomputable def singletonConditionGraph (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : ZFSet.{u} :=
  binaryGraph M singletonConditionFormula
    ![⟨natZ 0, M.transitive M.omega_mem (natZ_mem_omega 0)⟩]
    hw.ordinal.1 (condSet_mem M hw)

theorem singletonConditionGraph_mem (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : singletonConditionGraph M hw ∈ M.carrier :=
  binaryGraph_mem M singletonConditionFormula _ hw.ordinal.1 (condSet_mem M hw)

@[simp] theorem pair_mem_singletonConditionGraph (M : ZFCTransModel.{u})
    {w x q : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hx : x ∈ w) (hq : q ∈ condSet M hw) :
    ZFSet.pair x q ∈ singletonConditionGraph M hw ↔ q = singletonCondition x := by
  rw [singletonConditionGraph, pair_mem_binaryGraph M singletonConditionFormula
    _ hw.ordinal.1 (condSet_mem M hw)
    ⟨x, M.transitive hw.ordinal.1 hx⟩ ⟨q, M.transitive (condSet_mem M hw) hq⟩]
  simp only [hx, hq, true_and]
  exact binaryRealize_singletonConditionFormula M ⟨x, _⟩ ⟨q, _⟩

/-- Membership in the singleton graph without an a priori condition proof. -/
@[simp] theorem pair_mem_singletonConditionGraph_iff (M : ZFCTransModel.{u})
    {w x q : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ZFSet.pair x q ∈ singletonConditionGraph M hw ↔ x ∈ w ∧ q = singletonCondition x := by
  constructor
  · intro h
    rw [singletonConditionGraph, mem_binaryGraph] at h
    obtain ⟨x', q', hx', hq', hpair, hrel⟩ := h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
    exact ⟨hx', (binaryRealize_singletonConditionFormula M x' q').mp hrel⟩
  · rintro ⟨hx, rfl⟩
    exact (pair_mem_singletonConditionGraph M hw hx
      (singletonCondition_mem_condSet M hw hx)).mpr rfl

/-- The singleton assignment is an internal functional graph from `w` to the
conditions of the collapse poset. -/
theorem isFunc_singletonConditionGraph (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    ZFSet.IsFunc w (forcingPoset M hw).P (singletonConditionGraph M hw) := by
  constructor
  · intro z hz
    rw [singletonConditionGraph, mem_binaryGraph] at hz
    obtain ⟨x, q, hx, hq, rfl, _hrel⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hq⟩
  · intro x hx
    refine ⟨singletonCondition x, (pair_mem_singletonConditionGraph_iff M hw).mpr
      ⟨hx, rfl⟩, ?_⟩
    intro z hz
    exact ((pair_mem_singletonConditionGraph_iff M hw).mp hz).2

/-- Distinct singleton conditions are incompatible: a common extension would
be a single-valued graph assigning two different values to coordinate zero. -/
theorem isAntichainGraph_singletonCondition (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    IsAntichainGraph (forcingPoset M hw) w (singletonConditionGraph M hw) := by
  intro x₁ hx₁ x₂ hx₂ q₁ q₂ h₁ h₂ hne r hrP hrle
  have hq₁ : q₁ = singletonCondition x₁ :=
    ((pair_mem_singletonConditionGraph_iff M hw).mp h₁).2
  have hq₂ : q₂ = singletonCondition x₂ :=
    ((pair_mem_singletonConditionGraph_iff M hw).mp h₂).2
  subst q₁
  subst q₂
  have h₁r : ZFSet.pair (natZ 0) x₁ ∈ r :=
    subset_of_le hrle.1 (mem_singletonCondition.mpr rfl)
  have h₂r : ZFSet.pair (natZ 0) x₂ ∈ r :=
    subset_of_le hrle.2 (mem_singletonCondition.mpr rfl)
  have heq : x₁ = x₂ := ((mem_condSet M hw).mp hrP).2.1.2 (natZ 0) x₁ x₂ h₁r h₂r
  exact hne heq

/-- The finite `ω₁` collapse is not ccc in the internal indexed-antichain
sense used by the preservation library. -/
theorem not_countableChainCondition_forcingPoset
    (M : ZFCTransModel.{u}) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ¬ CountableChainCondition (forcingPoset M hw) := by
  intro hccc
  exact hw.uncountable (hccc w (singletonConditionGraph M hw) hw.ordinal.1
    (singletonConditionGraph_mem M hw) (isFunc_singletonConditionGraph M hw)
    (isAntichainGraph_singletonCondition M hw))

/-- Nor does it satisfy the set-antichain form of ccc. -/
theorem not_setCountableChainCondition_forcingPoset
    (M : ZFCTransModel.{u}) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ¬ SetCountableChainCondition (forcingPoset M hw) := by
  intro hccc
  exact not_countableChainCondition_forcingPoset M hw
    (countableChainCondition_of_setCCC hccc)

#print axioms HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.CCC.not_countableChainCondition_forcingPoset
#print axioms HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.CCC.not_setCountableChainCondition_forcingPoset

end HamkinsLoweUnconditional.CollapseButtons.FiniteCollapse.CCC

namespace HamkinsLoweUnconditional

open FirstOrder
open HamkinsLoweModal
open HamkinsLoweComplete

universe u

/-- The final assembly with box syntax and the CTM `.2` law already
discharged.  Only a genuine `V_eq_L` sentence and its independent-control
construction remain as inputs. -/
theorem hamkins_lowe_unconditional_of_control_constructor
    (V_eq_L : ForcingModalHL.SetSentence)
    (hcontrols : ∀ r : CTM.{u}, CTMRealizeIn r V_eq_L →
      ctm_arbitrarilyLargeControlsAt r)
    (r : CTM.{u}) (hr : CTMRealizeIn r V_eq_L)
    {α : Type (u + 1)} {φ : ModalFormula α} :
    S42Derivable φ ↔ HamkinsLoweMain.CTMForcingValidAt r φ :=
  HamkinsLoweUnconditionalAudit.unconditional_assembly
    V_eq_L BoxSyntax.ctmForcingBoxSyntax
      (ctmForcingTwoLaw_of_boxSyntax BoxSyntax.ctmForcingBoxSyntax)
      hcontrols r hr

#print axioms HamkinsLoweUnconditional.hamkins_lowe_unconditional_of_control_constructor

end HamkinsLoweUnconditional
