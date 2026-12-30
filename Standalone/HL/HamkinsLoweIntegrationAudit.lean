import DeltaLog.DLForcingNames
import Standalone.HL.HamkinsLoweModal

set_option warningAsError true

/-!
# Adversarial integration audit for the Hamkins--Löwe development

This file proves two structural facts which an integration must not hide:

* `CH_internal` uses the ambient power set of `ω` as the domain of its
  internal bijection.  On a countable carrier this is impossible, by Cantor.
* `TransExt` has a directed S4.2 frame, but directedness is witnessed by the
  improper full-carrier model.  Thus this frame is not evidence for product
  forcing.

No new mathematical axioms are introduced.
-/

namespace HamkinsLoweIntegrationAudit

open TransZFStabilizationAndCanon
open DeltaForcing
open HamkinsLoweModal

universe u

/-- The domain used by `CH_internal` is independent of the model. -/
theorem powersetOmegaObj_eq (M N : TransZFModel.{u}) :
    powersetOmegaObj M = powersetOmegaObj N := rfl

/-- An internal total function on the ambient `𝒫(ω)` forces every ambient real
into the carrier. -/
theorem mem_carrier_of_isFunc_on_powersetOmegaObj
    {M : TransZFModel.{u}} {f w x : ZFSet.{u}}
    (hfM : f ∈ M.carrier)
    (hf : ZFSet.IsFunc (powersetOmegaObj M) w f)
    (hx : x ∈ powersetOmegaObj M) : x ∈ M.carrier := by
  obtain ⟨y, hxy, _⟩ := hf.2 x hx
  have hpairM : ZFSet.pair x y ∈ M.carrier := M.transitive hfM hxy
  have hsingleton : ({x} : ZFSet.{u}) ∈ ZFSet.pair x y := by
    simp [ZFSet.pair]
  have hsingletonM : ({x} : ZFSet.{u}) ∈ M.carrier :=
    M.transitive hpairM hsingleton
  exact M.transitive hsingletonM (by simp)

/-- Consequently, `CH_internal M` implies that every ambient subset of `ω`
belongs to `M`. -/
theorem all_reals_mem_carrier_of_CH_internal
    {M : TransZFModel.{u}} (hCH : CH_internal M)
    {x : ZFSet.{u}} (hx : x ∈ powersetOmegaObj M) : x ∈ M.carrier := by
  obtain ⟨w, _hw, f, hf⟩ := hCH
  exact mem_carrier_of_isFunc_on_powersetOmegaObj hf.1.1 hf.1.2 hx

/-- More fundamentally, the `powerset_mem` field already forces every ambient
real into every `TransZFModel` carrier. -/
theorem all_reals_mem_carrier_of_transZFModel (M : TransZFModel.{u})
    {x : ZFSet.{u}} (hx : x ∈ powersetOmegaObj M) : x ∈ M.carrier :=
  M.transitive (M.powerset_mem M.omega_mem) hx

/-- The empty set belongs to every current model. -/
theorem empty_mem_carrier (M : TransZFModel.{u}) :
    (∅ : ZFSet.{u}) ∈ M.carrier :=
  M.transitive M.omega_mem ZFSet.omega_zero

/-- No internal total function can map a set with a chosen element to `∅`. -/
theorem not_internalBij_to_empty {M : TransZFModel.{u}} {a x : ZFSet.{u}}
    (hx : x ∈ a) : ¬ InternalBij M a (∅ : ZFSet.{u}) := by
  rintro ⟨f, ⟨⟨_hfM, hf⟩, _hsurj, _hinj⟩⟩
  obtain ⟨y, hy, _⟩ := hf.2 x hx
  have hp := hf.1 hy
  rw [ZFSet.mem_prod] at hp
  obtain ⟨z, _hz, w, hw, _heq⟩ := hp
  exact ZFSet.notMem_empty w hw

/-- The current `IsInternalOmega1` omits infinitude and is satisfied by `∅`. -/
theorem isInternalOmega1_empty (M : TransZFModel.{u}) :
    IsInternalOmega1 M (∅ : ZFSet.{u}) := by
  refine ⟨?_, not_internalBij_to_empty ZFSet.omega_zero, ?_⟩
  · refine ⟨empty_mem_carrier M, ?_, ?_⟩ <;> intro y hy
    · exact False.elim (ZFSet.notMem_empty y hy)
    · exact False.elim (ZFSet.notMem_empty y hy)
  · intro y _hyOrd _hyNotBij
    exact ZFSet.empty_subset y

theorem isInternalOmega1_eq_empty {M : TransZFModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : w = (∅ : ZFSet.{u}) :=
  internalOmega1_unique hw (isInternalOmega1_empty M)

/-- Stronger than the countable counterexample: current `CH_internal` is false
on every model of the current type. -/
theorem not_CH_internal_every_model (M : TransZFModel.{u}) : ¬ CH_internal M := by
  rintro ⟨w, hw, hbij⟩
  have hwempty := isInternalOmega1_eq_empty hw
  subst w
  exact not_internalBij_to_empty
    (a := powersetOmegaObj M)
    (mem_powersetOmegaObj.mpr (ZFSet.empty_subset ZFSet.omega)) hbij

/-- No extension of the current structures can add a real. -/
theorem not_addsReal_every_pair (M N : TransZFModel.{u}) : ¬ AddsReal M N := by
  rintro ⟨r, hrN, hrM⟩
  apply hrM
  rw [mem_powersetOmega_iff] at hrN ⊢
  exact ⟨all_reals_mem_carrier_of_transZFModel M hrN.2, hrN.2⟩

theorem not_addsRealExt_every_pair (M N : TransZFModel.{u}) : ¬ AddsRealExt M N := by
  intro h
  exact not_addsReal_every_pair M N h.addsReal

/-- `StrictCanon` is vacuously true, rather than an open strict-growth fact. -/
theorem strictCanon_vacuous : StrictCanon.{u} := by
  intro M N h
  exact False.elim (not_addsRealExt_every_pair M N h)

/-- The real coded by a set of natural numbers, using the concrete `natZ`
enumeration already present in `DeltaForcing`. -/
noncomputable def realOfSet (s : Set ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ n : ℕ, n ∈ s ∧ z = natZ n) ZFSet.omega

theorem realOfSet_subset_omega (s : Set ℕ) :
    realOfSet.{u} s ⊆ ZFSet.omega := ZFSet.sep_subset

theorem natZ_mem_realOfSet_iff (s : Set ℕ) (n : ℕ) :
    natZ.{u} n ∈ realOfSet s ↔ n ∈ s := by
  simp only [realOfSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, m, hm, hnm⟩
    have h : n = m := natZ_injective hnm
    simpa [h] using hm
  · intro hn
    exact ⟨natZ_mem_omega n, n, hn, rfl⟩

theorem realOfSet_injective :
    Function.Injective (realOfSet.{u} : Set ℕ → ZFSet.{u}) := by
  intro s t hst
  ext n
  rw [← natZ_mem_realOfSet_iff s n, ← natZ_mem_realOfSet_iff t n, hst]

/-- Cantor's theorem rules out a countable carrier as soon as it contains all
ambient reals. -/
theorem not_countable_carrier_of_all_reals {M : TransZFModel.{u}}
    (hAll : ∀ x : ZFSet.{u}, x ∈ powersetOmegaObj M → x ∈ M.carrier) :
    ¬ M.carrier.Countable := by
  intro hM
  let _ : Countable M.carrier := hM
  obtain ⟨e, he⟩ := Countable.exists_injective_nat M.carrier
  let g : Set ℕ → M.carrier := fun s =>
    ⟨realOfSet s, hAll _ (mem_powersetOmegaObj.mpr (realOfSet_subset_omega s))⟩
  have hg : Function.Injective g := by
    intro s t hst
    apply realOfSet_injective
    exact congrArg Subtype.val hst
  exact Function.cantor_injective (e ∘ g) (he.comp hg)

/-- **Nondegeneracy failure of the present `CH_internal`.**  It cannot hold on
any countable carrier. -/
theorem not_CH_internal_of_countable {M : TransZFModel.{u}}
    (hM : M.carrier.Countable) : ¬ CH_internal M := by
  intro hCH
  exact not_countable_carrier_of_all_reals
    (fun _ hx => all_reals_mem_carrier_of_CH_internal hCH hx) hM

/-- The stronger structural obstruction: the current `TransZFModel` has no
countable instances at all, independently of CH. -/
theorem not_countable_TransZFModel (M : TransZFModel.{u}) :
    ¬ M.carrier.Countable :=
  not_countable_carrier_of_all_reals
    (fun _ hx => all_reals_mem_carrier_of_transZFModel M hx)

/-! ### External replacement collapses the proposed generic extensions -/

/-- Under the external collection principle used by
`nameClosed_of_replacementClosed`, every value of an internal name stays in the
ground model. -/
theorem valG_mem_carrier_of_replacementClosed {M : TransZFModel.{u}}
    (hM : IsReplacementClosed M) {ℙ : ForcingPoset M} (G : Set ZFSet.{u}) :
    ∀ {τ : ZFSet.{u}}, τ ∈ M.carrier → IsPName ℙ τ → valG G τ ∈ M.carrier := by
  intro τ
  refine wf_rankLt.induction
    (C := fun τ => τ ∈ M.carrier → IsPName ℙ τ → valG G τ ∈ M.carrier) τ ?_
  intro τ ih hτM hτN
  rw [valG_def]
  refine hM (ValIdx τ G) (fun q => valG G q.1.1) (fun q => ?_)
  exact ih q.1.1 (rank_lt_of_pair_mem q.2.1)
    (mem_carrier_of_pair_mem hτM q.2.1).1 (IsPName.of_pair_mem hτN q.2.1)

theorem mgCarrier_eq_ground_of_replacementClosed {M : TransZFModel.{u}}
    (hM : IsReplacementClosed M) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (E : PNameGenericExtension ℙ G) : mgCarrier ℙ G = M.carrier := by
  apply Set.Subset.antisymm
  · rintro x ⟨τ, hτM, hτN, rfl⟩
    exact valG_mem_carrier_of_replacementClosed hM G hτM hτN
  · exact subset_mgCarrier E.names E.generic

/-- Equality of the current model structures follows from equality of carriers. -/
theorem transZFModel_ext {M N : TransZFModel.{u}} (h : M.carrier = N.carrier) : M = N := by
  obtain ⟨cM, tM, oM, pM, uM, sM, pwM⟩ := M
  obtain ⟨cN, tN, oN, pN, uN, sN, pwN⟩ := N
  simp only at h
  subst h
  rfl

/-- The non-stub existential generic-extension relation used in the audit. -/
def CertifiedForcingExtends (M N : TransZFModel.{u}) : Prop :=
  ∃ (ℙ : ForcingPoset M) (G : Set ZFSet.{u}) (E : PNameGenericExtension ℙ G),
    N = E.toTransZFModel

/-- The supplied way of discharging `NameClosed` makes every such extension the
identity; it therefore cannot produce buttons, switches or CH independence. -/
theorem certifiedForcingExtends_eq_of_replacementClosed {M N : TransZFModel.{u}}
    (hM : IsReplacementClosed M) (h : CertifiedForcingExtends M N) : N = M := by
  obtain ⟨ℙ, G, E, rfl⟩ := h
  exact transZFModel_ext (mgCarrier_eq_ground_of_replacementClosed hM E)

/-! ### Finite S4.2 is strictly wider than finite pre-lattices

The original Hamkins--Löwe simulation lemma concerns finite pre-lattices.  The
following six-world frame is reflexive, transitive and directed, but the two
middle lower worlds have no least upper bound.  Hence a pre-lattice-only
simulation theorem cannot be applied to every finite S4.2 frame.
-/

inductive SixWorld : Type
  | bottom | left | right | leftTop | rightTop | top
  deriving DecidableEq, Repr

open SixWorld

instance sixWorldFintype : Fintype SixWorld where
  elems := {SixWorld.bottom, SixWorld.left, SixWorld.right, SixWorld.leftTop,
    SixWorld.rightTop, SixWorld.top}
  complete := by intro x; cases x <;> simp

def sixR : SixWorld → SixWorld → Prop
  | x, y => x = y ∨ y = SixWorld.top ∨ x = bottom ∨
      (x = left ∧ (y = leftTop ∨ y = rightTop)) ∨
      (x = right ∧ (y = leftTop ∨ y = rightTop))

instance sixRDecidable (x y : SixWorld) : Decidable (sixR x y) := by
  unfold sixR
  infer_instance

def sixFrame : ModalFrame SixWorld Unit where
  R := sixR
  V := fun _ _ => False

theorem sixFrame_isS42 : IsS42Frame sixFrame := by
  refine ⟨?_, ?_, ?_⟩
  · change ∀ x, sixR x x
    decide
  · change ∀ x y z, sixR x y → sixR y z → sixR x z
    decide
  · change ∀ x y z, sixR x y → sixR x z → ∃ w, sixR y w ∧ sixR z w
    decide

/-- `z` is a least upper bound of `x` and `y` in the six-world order. -/
def SixIsJoin (x y z : SixWorld) : Prop :=
  sixR x z ∧ sixR y z ∧ ∀ w, sixR x w → sixR y w → sixR z w

instance sixIsJoinDecidable (x y z : SixWorld) : Decidable (SixIsJoin x y z) := by
  unfold SixIsJoin
  infer_instance

theorem sixWorld_no_join_left_right :
    ¬ ∃ z, SixIsJoin left right z := by decide

/-- The full-carrier object is a common `TransExt`-extension of every pair.
This is precisely why directedness of `TransExt` does not formalize product
forcing. -/
theorem transExt_directed_by_full (M N : TransZFModel.{u}) :
    ∃ K : TransZFModel.{u}, TransExt M K ∧ TransExt N K := by
  refine ⟨fullTransZFModel, ?_, ?_⟩ <;>
    intro x hx <;> exact Set.mem_univ x

/-- The inclusion frame on all `TransZFModel`s.  Its name deliberately says
`TransExt`, not forcing. -/
def transExtFrame : ModalFrame TransZFModel.{u} (ULift.{u + 1} Unit) where
  R := TransExt
  V := fun _ _ => False

theorem transExtFrame_isS42 : IsS42Frame transExtFrame := by
  refine ⟨transExt_refl, ?_, ?_⟩
  · intro M N K hMN hNK
    exact transExt_trans hMN hNK
  · intro M N K _hMN _hMK
    obtain ⟨L, hNL, hKL⟩ := transExt_directed_by_full N K
    exact ⟨L, hNL, hKL⟩

/-- Every S4.2 theorem is valid on the inclusion frame.  This is a diagnostic
result, not a forcing-validity theorem. -/
theorem transExt_validates_s42 {φ : ModalFormula (ULift.{u + 1} Unit)}
    (h : S42Derivable φ) (M : TransZFModel.{u}) :
    Satisfies transExtFrame M φ :=
  s42_soundness transExtFrame transExtFrame_isS42 h M

#print axioms HamkinsLoweModal.s42_finite_completeness
#print axioms sixFrame_isS42
#print axioms sixWorld_no_join_left_right
#print axioms isInternalOmega1_empty
#print axioms not_CH_internal_every_model
#print axioms not_addsReal_every_pair
#print axioms strictCanon_vacuous
#print axioms not_CH_internal_of_countable
#print axioms not_countable_TransZFModel
#print axioms valG_mem_carrier_of_replacementClosed
#print axioms mgCarrier_eq_ground_of_replacementClosed
#print axioms certifiedForcingExtends_eq_of_replacementClosed
#print axioms transExtFrame_isS42
#print axioms transExt_validates_s42
#print axioms DeltaForcing.levy_collapse_mgCarrier
#print axioms DeltaForcing.levy_collapse_refutes_ch_internal

end HamkinsLoweIntegrationAudit
