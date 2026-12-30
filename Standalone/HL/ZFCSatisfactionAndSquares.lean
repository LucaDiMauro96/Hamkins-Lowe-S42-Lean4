import Standalone.HL.ZFCConstructibility
import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem
import Standalone.HL.ZFCCohenLevy
import Standalone.HL.HamkinsLoweUnconditional

set_option warningAsError true

namespace ZFCConstructibility

open ZFCForcingHL
open ZFCCohenLevy
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.CollapseButtons

universe u

/-- The zeroth iterated Hartogs stage is definitionally the internal `ω`. -/
@[simp] theorem internalHartogsBase_zero_val (M : ZFCTransModel.{u}) :
    (internalHartogsBase M 0).1 = ZFSet.omega := rfl

/-- The first iterated Hartogs stage is the Hartogs ordinal of internal `ω`. -/
@[simp] theorem internalHartogsBase_one_val (M : ZFCTransModel.{u}) :
    (internalHartogsBase M 1).1 =
      Hartogs.hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩ := rfl

/-- The existing least-fresh pairing recursion gives the square code at stage zero. -/
theorem internalInj_internalHartogsBase_zero_prod (M : ZFCTransModel.{u}) :
    InternalInj M
      (ZFSet.prod (internalHartogsBase M 0).1 (internalHartogsBase M 0).1)
      (internalHartogsBase M 0).1 := by
  exact OmegaPairing.internalInj_omegaProd M

/-- No internal graph can inject `ω` into a standard finite ordinal. -/
theorem not_internalInj_omega_natZ (M : ZFCTransModel.{u}) (n : ℕ) :
    ¬ InternalInj M ZFSet.omega (natZ n) := by
  classical
  rintro ⟨f, hf⟩
  let g : ℕ → {z : ZFSet.{u} // z ∈ natZ n} := fun k =>
    ⟨Classical.choose (hf.isInternalMap.2.2 (natZ k) (natZ_mem_omega k)),
      hf.isInternalMap.mem_cod (Classical.choose_spec
        (hf.isInternalMap.2.2 (natZ k) (natZ_mem_omega k))).1⟩
  have hgmem (k : ℕ) : ZFSet.pair (natZ k) (g k).1 ∈ f := by
    exact (Classical.choose_spec
      (hf.isInternalMap.2.2 (natZ k) (natZ_mem_omega k))).1
  have hg : Function.Injective g := by
    intro a b hab
    apply natZ_injective
    apply hf.2 (natZ a) (natZ_mem_omega a) (natZ b) (natZ_mem_omega b)
      (g a).1 (hgmem a)
    have habval : (g a).1 = (g b).1 := congrArg Subtype.val hab
    rw [habval]
    exact hgmem b
  let _ : Finite {z : ZFSet.{u} // z ∈ natZ n} :=
    (ZFCForcingHL.CohenAdd.finite_mem_natZ n).to_subtype
  exact (Finite.of_injective g hg).false

/-- Internal `ω`, the zeroth Hartogs stage, is an initial ordinal. -/
theorem isInternalInitialOrdinal_internalHartogsBase_zero (M : ZFCTransModel.{u}) :
    IsInternalInitialOrdinal M (internalHartogsBase M 0).1 where
  ordinal := isInternalOrdinal_internalHartogsBase M 0
  no_smaller_injection := by
    intro μ _hμ hμκ hinj
    change μ ∈ ZFSet.omega at hμκ
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hμκ
    exact not_internalInj_omega_natZ M n hinj

/-- Every iterated Hartogs stage is an internal initial ordinal. -/
theorem isInternalInitialOrdinal_internalHartogsBase (M : ZFCTransModel.{u}) :
    ∀ n : ℕ, IsInternalInitialOrdinal M (internalHartogsBase M n).1
  | 0 => isInternalInitialOrdinal_internalHartogsBase_zero M
  | n + 1 => isInternalInitialOrdinal_internalHartogsBase_succ M n

/-- The first Hartogs stage is a faithful internal `ω₁`. -/
theorem isInternalOmega1_internalHartogsBase_one (M : ZFCTransModel.{u}) :
    IsInternalOmega1 M (internalHartogsBase M 1).1 := by
  exact Hartogs.isInternalOmega1_hartogsOmega M

/-- The existing max-lexicographic `ω₁` square construction applies at stage one. -/
theorem internalInj_internalHartogsBase_one_prod (M : ZFCTransModel.{u}) :
    InternalInj M
      (ZFSet.prod (internalHartogsBase M 1).1 (internalHartogsBase M 1).1)
      (internalHartogsBase M 1).1 := by
  exact ConstructibilityCardinalBridge.Internal.GenericCover.internalInj_omegaOneSquare
    M (isInternalOmega1_internalHartogsBase_one M)

/-- Internal regularity of the first Hartogs successor, with no product premise. -/
theorem isInternallyRegular_internalHartogsBase_one (M : ZFCTransModel.{u}) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M 1).1 := by
  exact isInternallyRegular_internalHartogsBase_succ_of_prod 0
    (internalInj_internalHartogsBase_zero_prod M)

/-- Internal regularity of the second Hartogs successor, with no product premise. -/
theorem isInternallyRegular_internalHartogsBase_two (M : ZFCTransModel.{u}) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M 2).1 := by
  exact isInternallyRegular_internalHartogsBase_succ_of_prod 1
    (internalInj_internalHartogsBase_one_prod M)

#print axioms internalInj_internalHartogsBase_zero_prod
#print axioms not_internalInj_omega_natZ
#print axioms isInternalInitialOrdinal_internalHartogsBase_zero
#print axioms isInternalInitialOrdinal_internalHartogsBase
#print axioms isInternalOmega1_internalHartogsBase_one
#print axioms internalInj_internalHartogsBase_one_prod
#print axioms isInternallyRegular_internalHartogsBase_one
#print axioms isInternallyRegular_internalHartogsBase_two

end ZFCConstructibility

namespace ZFCConstructibility.HessenbergRecursion

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy
open ZFCCohenLevy.OmegaOnePairing
open ZFCCohenLevy.OmegaPairing
open ConstructibilityCardinalBridge.Internal.GenericCover

universe u

section StepSemantics

variable (M : ZFCTransModel.{u}) (R : M.carrier) {w : ZFSet.{u}}
  (hw : IsInternalOrdinal M w) (x f y : M.carrier)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- Semantics of freshness at an arbitrary internal ordinal. -/
theorem realize_freshFormulaI :
    (SetFormula.freshFormula.Realize (Sum.elim ![R, ⟨w, hw.1⟩] ![x, f, y]) ![]) ↔
      ∀ z v : M.carrier, ZFSet.pair z.1 x.1 ∈ R.1 →
        ZFSet.pair z.1 v.1 ∈ f.1 → v ≠ y := by
  simp [SetFormula.freshFormula, SetFormula.Rp, SetFormula.Xp,
    SetFormula.Fp, SetFormula.Yp, SetFormula.realize_param,
    SetFormula.realize_bvar, FirstOrder.Language.BoundedFormula.Realize,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the used-value existential at an arbitrary internal ordinal. -/
theorem realize_usedExistsI (k : M.carrier) :
    (SetFormula.usedExists.Realize (Sum.elim ![R, ⟨w, hw.1⟩] ![x, f, y]) ![k]) ↔
      ∃ z v : M.carrier, ZFSet.pair z.1 x.1 ∈ R.1 ∧
        ZFSet.pair z.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.usedExists, SetFormula.Rp, SetFormula.Xp,
    SetFormula.Fp, SetFormula.realize_param, SetFormula.realize_bvar,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the minimality clause at an arbitrary internal ordinal. -/
theorem realize_belowUsedFormulaI :
    (SetFormula.belowUsedFormula.Realize
      (Sum.elim ![R, ⟨w, hw.1⟩] ![x, f, y]) ![]) ↔
      ∀ k : M.carrier, k.1 ∈ w → k.1 ∈ y.1 →
        ∃ z v : M.carrier, ZFSet.pair z.1 x.1 ∈ R.1 ∧
          ZFSet.pair z.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.belowUsedFormula, SetFormula.Op, SetFormula.Yp]
  constructor
  · intro h a b ha hay
    obtain ⟨z, v, hzR, hzf, hvk⟩ :=
      (realize_usedExistsI M R hw x f y ⟨a, b⟩).mp (h a b ha hay)
    exact ⟨z.1, hzR, by simpa [hvk] using hzf⟩
  · intro h a b ha hay
    obtain ⟨z, hzR, hzM, hzf⟩ := h a b ha hay
    exact (realize_usedExistsI M R hw x f y ⟨a, b⟩).mpr
      ⟨⟨z, hzM⟩, ⟨a, b⟩, hzR, hzf, rfl⟩

/-- Semantics of the empty-output test. -/
theorem realize_emptyFormulaI :
    (SetFormula.emptyFormula.Realize
      (Sum.elim ![R, ⟨w, hw.1⟩] ![x, f, y]) ![]) ↔ y.1 = ∅ := by
  simp only [SetFormula.emptyFormula,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    SetFormula.realize_mem, SetFormula.Yp, SetFormula.realize_param,
    SetFormula.realize_bvar]
  change (∀ z : M.carrier, ¬ z.1 ∈ y.1) ↔ y.1 = ∅
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    exact h ⟨z, M.transitive y.2 hz⟩ hz
  · intro h z hz
    rw [h] at hz
    exact ZFSet.notMem_empty z.1 hz

/-- Semantics of the no-fresh-output clause at an arbitrary internal ordinal. -/
theorem realize_noFreshFormulaI :
    (SetFormula.noFreshFormula.Realize
      (Sum.elim ![R, ⟨w, hw.1⟩] ![x, f, y]) ![]) ↔
      ∀ k : M.carrier, k.1 ∈ w →
        ∃ z v : M.carrier, ZFSet.pair z.1 x.1 ∈ R.1 ∧
          ZFSet.pair z.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.noFreshFormula, SetFormula.Op]
  constructor
  · intro h a b ha
    obtain ⟨z, v, hzR, hzf, hvk⟩ :=
      (realize_usedExistsI M R hw x f y ⟨a, b⟩).mp (h a b ha)
    exact ⟨z.1, hzR, by simpa [hvk] using hzf⟩
  · intro h a b ha
    obtain ⟨z, hzR, hzM, hzf⟩ := h a b ha
    exact (realize_usedExistsI M R hw x f y ⟨a, b⟩).mpr
      ⟨⟨z, hzM⟩, ⟨a, b⟩, hzR, hzf, rfl⟩

/-- Exact semantics of the total recursive step at an arbitrary internal ordinal. -/
theorem stepRealize_freshStepI :
    InternalRecursion.StepRealize M.carrier SetFormula.freshStepFormula
      ![R, ⟨w, hw.1⟩] x f y ↔ FreshStepO M R w f.1 x.1 y.1 := by
  let v := Sum.elim ![R, ⟨w, hw.1⟩] ![x, f, y]
  change (SetFormula.freshStepFormula.Realize v ![] ↔ _)
  simp only [SetFormula.freshStepFormula,
    FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.Op, SetFormula.Yp,
    SetFormula.realize_param]
  rw [realize_freshFormulaI M R hw x f y, realize_belowUsedFormulaI M R hw x f y,
    realize_emptyFormulaI M R hw x f y, realize_noFreshFormulaI M R hw x f y]
  constructor
  · rintro (⟨hyw, hfresh, hbelow⟩ | ⟨hempty, hno⟩)
    · left
      refine ⟨hyw, ?_, ?_⟩
      · intro z hz
        obtain ⟨q, hqR, hqf⟩ := hz
        have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hqf).2
        have hqM : q ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hqR).1
        intro heq
        exact hfresh ⟨q, hqM⟩ ⟨z, hzM⟩ hqR hqf (Subtype.ext heq)
      · intro k hkw hky
        have hkM : k ∈ M.carrier := M.transitive hw.1 hkw
        obtain ⟨z, v, hzR, hzf, hvk⟩ := hbelow ⟨k, hkM⟩ hkw hky
        exact ⟨z.1, hzR, by simpa [hvk] using hzf⟩
    · right
      exact ⟨hempty, by
        intro k hkw
        have hkM : k ∈ M.carrier := M.transitive hw.1 hkw
        obtain ⟨z, v, hzR, hzf, hvk⟩ := hno ⟨k, hkM⟩ hkw
        exact ⟨z.1, hzR, by simpa [hvk] using hzf⟩⟩
  · rintro (⟨hyw, hfresh, hbelow⟩ | ⟨hempty, hno⟩)
    · refine Or.inl ⟨hyw, ?_, ?_⟩
      · intro z v hzR hzf hv
        exact hfresh v.1 ((uses_iff M R x f v).mpr ⟨z, hzR, hzf⟩)
          (congrArg Subtype.val hv)
      · intro k hkw hky
        obtain ⟨z, hzR, hzf⟩ := hbelow k.1 hkw hky
        have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hzR).1
        exact ⟨⟨z, hzM⟩, k, hzR, hzf, rfl⟩
    · refine Or.inr ⟨hempty, ?_⟩
      intro k hkw
      obtain ⟨z, hzR, hzf⟩ := hno k.1 hkw
      have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hzR).1
      exact ⟨⟨z, hzM⟩, k, hzR, hzf, rfl⟩

end StepSemantics

section StepProperties

variable (M : ZFCTransModel.{u}) (R : M.carrier) {w : ZFSet.{u}}
  (hw : IsInternalOrdinal M w)

/-- The least-fresh step depends only on predecessor values. -/
theorem freshStep_extensionalI :
    InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, ⟨w, hw.1⟩] R := by
  intro x f g y hfg
  rw [stepRealize_freshStepI M R hw, stepRealize_freshStepI M R hw]
  have hu (v : ZFSet.{u}) : Uses R.1 f x v ↔ Uses R.1 g.1 x.1 v := by
    constructor <;> rintro ⟨z, hzR, hzv⟩
    · have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hzR).1
      have hvM : v ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hzv).2
      exact ⟨z, hzR, (hfg ⟨z, hzM⟩ ⟨v, hvM⟩ hzR).mp hzv⟩
    · have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hzR).1
      have hvM : v ∈ M.carrier := (mem_carrier_of_pair_mem g.2 hzv).2
      exact ⟨z, hzR, (hfg ⟨z, hzM⟩ ⟨v, hvM⟩ hzR).mpr hzv⟩
  simp only [FreshStepO, LeastFreshO, NoFreshO, hu]

/-- The least-fresh step has a unique output. -/
theorem freshStep_uniqueI :
    InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, ⟨w, hw.1⟩] ⟨w, hw.1⟩ := by
  intro x f y z hyw hzw hy hz
  rw [stepRealize_freshStepI M R hw] at hy hz
  apply Subtype.ext
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · obtain h | h | h := ZFSet.IsOrdinal.mem_trichotomous
      (hw.2.mem hyw) (hw.2.mem hzw)
    · exact False.elim (hy.2.1 y.1 (hz.2.2 y.1 hyw h) rfl)
    · exact h
    · exact False.elim (hz.2.1 z.1 (hy.2.2 z.1 hzw h) rfl)
  · exact False.elim (hy.2.1 y.1 (hz.2 y.1 hy.1) rfl)
  · exact False.elim (hz.2.1 z.1 (hy.2 z.1 hz.1) rfl)
  · exact hy.1.trans hz.1.symm

/-- The least-fresh step is total on any internal ordinal containing `ω`. -/
theorem freshStep_totalI (hω : ZFSet.omega ⊆ w) :
    InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, ⟨w, hw.1⟩] ⟨w, hw.1⟩ := by
  classical
  intro x f
  by_cases h : ∃ k : ZFSet.{u}, k ∈ w ∧
      ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ k
  · let Q : Set ↥w := {k | ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ k.1}
    have hQ : Q.Nonempty := by
      obtain ⟨k, hk, hfresh⟩ := h
      exact ⟨⟨k, hk⟩, hfresh⟩
    have hwf : WellFounded (Subrel (· ∈ ·) (· ∈ w)) := hw.2.isWellOrder.wf
    obtain ⟨k, hkQ, hmin⟩ := hwf.has_min Q hQ
    have hkM : k.1 ∈ M.carrier := M.transitive hw.1 k.2
    refine ⟨⟨k.1, hkM⟩, k.2, ?_⟩
    apply (stepRealize_freshStepI M R hw x f ⟨k.1, hkM⟩).mpr
    left
    refine ⟨k.2, hkQ, ?_⟩
    intro l hlw hlk
    by_contra hnot
    have hlQ : ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ l := by
      intro v hv heq
      apply hnot
      simpa [heq] using hv
    exact hmin ⟨l, hlw⟩ hlQ hlk
  · refine ⟨⟨∅, empty_mem M⟩, hω ZFSet.omega_zero, ?_⟩
    apply (stepRealize_freshStepI M R hw x f ⟨∅, empty_mem M⟩).mpr
    right
    refine ⟨rfl, ?_⟩
    intro k hkw
    by_contra hnot
    apply h
    refine ⟨k, hkw, ?_⟩
    intro v hv heq
    apply hnot
    simpa [heq] using hv

end StepProperties

section Recursion

variable (M : ZFCTransModel.{u}) {a w : ZFSet.{u}}
  (hw : IsInternalOrdinal M w) (ha : a ∈ M.carrier)

include ha

/-- Values used below a node inject into the same bound as the predecessors. -/
theorem internalInj_usedSet_of_predecessor_bound {R f c d : ZFSet.{u}}
    (hR : R ∈ M.carrier)
    (hRsub : R ⊆ ZFSet.prod (internalProd M hw.1 hw.1)
      (internalProd M hw.1 hw.1))
    (hfM : f ∈ M.carrier)
    (hf : ZFSet.IsFunc (internalProd M hw.1 hw.1) w f)
    (hc : c ∈ w) (hd : d ∈ w) {x : ZFSet.{u}}
    (hx : x = ZFSet.pair c d)
    (hpred : InternalInj M (predecessorSet M R (ZFSet.pair c d) hw.1 hw.1) a) :
    InternalInj M (usedSet M R f x hw.1 hw.1) a := by
  have hUsedM : usedSet M R f x hw.1 hw.1 ∈ M.carrier :=
    usedSet_mem M R f x hw.1 hw.1 hR
      (by
        rw [hx]
        exact kuratowskiPair_mem M (M.transitive hw.1 hc)
          (M.transitive hw.1 hd)) hfM
  have hcoverM : usedCover M R f x hw.1 hw.1 hw.1 ∈ M.carrier :=
    usedCover_mem M R f x hw.1 hw.1 hw.1 hR
      (by
        rw [hx]
        exact kuratowskiPair_mem M (M.transitive hw.1 hc)
          (M.transitive hw.1 hd)) hfM
  have hcover : ZFSet.IsFunc (predecessorSet M R (ZFSet.pair c d)
      hw.1 hw.1) (usedSet M R f x hw.1 hw.1)
      (usedCover M R f x hw.1 hw.1 hw.1) := by
    rw [← hx]
    exact isFunc_usedCover M R f x hw.1 hw.1 hw.1 hRsub hf
  have hsurj : CHGraphs.GraphSurjective
      (usedCover M R f x hw.1 hw.1 hw.1)
      (usedSet M R f x hw.1 hw.1) :=
    usedCover_surjective M R f x hw.1 hw.1 hw.1 hRsub
  have hback : InternalInj M (usedSet M R f x hw.1 hw.1)
      (predecessorSet M R (ZFSet.pair c d) hw.1 hw.1) :=
    ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
      ⟨hcoverM, hcover⟩ hsurj hUsedM
  exact InternalInj.trans hUsedM ha hback hpred

variable (R : M.carrier)

/-- A fresh value exists whenever all predecessor sets have a common strict
cardinal bound. -/
theorem exists_freshI {D f x : ZFSet.{u}}
    (hD : D = internalProd M hw.1 hw.1) (hxD : x ∈ D)
    (hRsub : R.1 ⊆ ZFSet.prod (internalProd M hw.1 hw.1)
      (internalProd M hw.1 hw.1))
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc D w f)
    (hnotinj : ¬ InternalInj M w a)
    (hpred : ∀ {c d : ZFSet.{u}}, c ∈ w → d ∈ w →
      InternalInj M (predecessorSet M R.1 (ZFSet.pair c d) hw.1 hw.1) a) :
    ∃ k : ZFSet.{u}, k ∈ w ∧ ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ k := by
  by_contra h
  have hall : ∀ k ∈ w, Uses R.1 f x k := by
    intro k hk
    by_contra hnot
    apply h
    refine ⟨k, hk, ?_⟩
    intro v hv heq
    apply hnot
    simpa [heq] using hv
  have hUsed : usedSet M R.1 f x hw.1 hw.1 = w := by
    apply ZFSet.ext
    intro v
    rw [mem_usedSet]
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, hall v hv⟩⟩
  have hxD' : x ∈ internalProd M hw.1 hw.1 := by rwa [hD] at hxD
  obtain ⟨c, hc, d, hd, hx⟩ := ZFSet.mem_prod.mp
    ((mem_internalProd M hw.1 hw.1).mp hxD')
  have hcount := internalInj_usedSet_of_predecessor_bound M hw ha R.2
    hRsub hfM (by rw [hD] at hf; exact hf) hc hd hx (hpred hc hd)
  exact hnotinj (hUsed ▸ hcount)

/-- A functional graph takes the genuine least-fresh branch. -/
theorem leastFresh_of_freshStep_of_funcI {D f x y : ZFSet.{u}}
    (hD : D = internalProd M hw.1 hw.1) (hxD : x ∈ D)
    (hRsub : R.1 ⊆ ZFSet.prod (internalProd M hw.1 hw.1)
      (internalProd M hw.1 hw.1))
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc D w f)
    (hnotinj : ¬ InternalInj M w a)
    (hpred : ∀ {c d : ZFSet.{u}}, c ∈ w → d ∈ w →
      InternalInj M (predecessorSet M R.1 (ZFSet.pair c d) hw.1 hw.1) a)
    (h : FreshStepO M R w f x y) : LeastFreshO M R w f x y := by
  rcases h with h | h
  · exact h
  · exfalso
    obtain ⟨k, hkw, hfresh⟩ := exists_freshI M hw ha R hD hxD hRsub
      hfM hf hnotinj hpred
    exact hfresh k (h.2 k hkw) rfl

/-- Least-fresh max-lexicographic recursion gives a square code from a common
strict predecessor bound. -/
theorem internalInj_square_of_predecessor_bound (hω : ZFSet.omega ⊆ w)
    (hnotinj : ¬ InternalInj M w a)
    (hpred : ∀ {c d : ZFSet.{u}}, c ∈ w → d ∈ w →
      InternalInj M (predecessorSet M
        (maxLexRelationOn M hw.1 hw.1) (ZFSet.pair c d) hw.1 hw.1) a) :
    InternalInj M (ZFSet.prod w w) w := by
  let D : M.carrier := ⟨internalProd M hw.1 hw.1,
    internalProd_mem M hw.1 hw.1⟩
  let R : M.carrier := ⟨maxLexRelationOn M hw.1 hw.1,
    maxLexRelationOn_mem M hw.1 hw.1⟩
  let B : M.carrier := ⟨w, hw.1⟩
  have hwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) :=
    wellFounded_maxLexRelationOn M hw.1 hw.1
      (fun x hx => hw.2.mem hx) (fun x hx => hw.2.mem hx)
  have hext : InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, B] R := freshStep_extensionalI M R hw
  have hunique : InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, B] B := freshStep_uniqueI M R hw
  have htotal : InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, B] B := freshStep_totalI M R hw hω
  obtain ⟨F, hF, hFrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.freshStepFormula ![R, B] D B R hwf hext hunique htotal
    (maxLexRelationOn_subset M hw.1 hw.1)
  change ZFSet.IsFunc D.1 w F.1 at hF
  have hInj : IsInternalInj M F.1 D.1 w := by
    refine ⟨⟨F.2, hF⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hx₁M : x₁ ∈ M.carrier := M.transitive D.2 hx₁
    have hx₂M : x₂ ∈ M.carrier := M.transitive D.2 hx₂
    have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem F.2 h₂).2
    have hx₁raw : x₁ ∈ ZFSet.prod w w :=
      (mem_internalProd M hw.1 hw.1).mp hx₁
    have hx₂raw : x₂ ∈ ZFSet.prod w w :=
      (mem_internalProd M hw.1 hw.1).mp hx₂
    rcases maxLex_totalOn M hw.1 hw.1
      (fun x hx => hw.2.mem hx) (fun x hx => hw.2.mem hx)
      hx₁raw hx₂raw with heq | h12 | h21
    · exact heq
    · exfalso
      have hs := hFrec ⟨x₂, hx₂M⟩ ⟨y, hyM⟩ h₂
      have hfresh : FreshStepO M R w F.1 x₂ y :=
        (stepRealize_freshStepI M R hw ⟨x₂, hx₂M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFreshO M R w F.1 x₂ y :=
        leastFresh_of_freshStep_of_funcI M hw ha R rfl hx₂
          (maxLexRelationOn_subset M hw.1 hw.1) F.2 hF hnotinj hpred hfresh
      exact hleast.2.1 y ⟨x₁, h12, h₁⟩ rfl
    · exfalso
      have hs := hFrec ⟨x₁, hx₁M⟩ ⟨y, hyM⟩ h₁
      have hfresh : FreshStepO M R w F.1 x₁ y :=
        (stepRealize_freshStepI M R hw ⟨x₁, hx₁M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFreshO M R w F.1 x₁ y :=
        leastFresh_of_freshStep_of_funcI M hw ha R rfl hx₁
          (maxLexRelationOn_subset M hw.1 hw.1) F.2 hF hnotinj hpred hfresh
      exact hleast.2.1 y ⟨x₂, h21, h₂⟩ rfl
  have hprod : D.1 = ZFSet.prod w w := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M hw.1 hw.1
  rw [hprod] at hInj
  exact ⟨F.1, hInj⟩

end Recursion

section ProductMap

/-- The internal graph of `j × j`, with an arbitrary internal codomain. -/
noncomputable def productMapGraphI (M : ZFCTransModel.{u}) {j K E : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hE : E ∈ M.carrier)
    (hj : IsInternalMap M j K E) : ZFSet.{u} :=
  CohenLevy.binaryGraph M productMapFormula ![⟨j, hj.1⟩]
    (CohenAdd.prod_mem M hK hK) (CohenAdd.prod_mem M hE hE)

theorem productMapGraphI_mem (M : ZFCTransModel.{u}) {j K E : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hE : E ∈ M.carrier)
    (hj : IsInternalMap M j K E) : productMapGraphI M hK hE hj ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M productMapFormula _ _ _

theorem isInternalMap_productMapGraphI (M : ZFCTransModel.{u}) {j K E : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hE : E ∈ M.carrier)
    (hj : IsInternalMap M j K E) :
    IsInternalMap M (productMapGraphI M hK hE hj) (ZFSet.prod K K)
      (ZFSet.prod E E) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro e o he hrel
    obtain ⟨a, b, c, d, heq, hoe, hac, hbd⟩ :=
      (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel
    have hc : c.1 ∈ E := hj.mem_cod hac
    have hd : d.1 ∈ E := hj.mem_cod hbd
    rw [hoe]
    exact ZFSet.pair_mem_prod.mpr ⟨hc, hd⟩
  · intro e he
    obtain ⟨a, ha, b, hb, heq⟩ := ZFSet.mem_prod.mp he
    have haM : a ∈ M.carrier := M.transitive hK ha
    have hbM : b ∈ M.carrier := M.transitive hK hb
    have heq' : e = ⟨ZFSet.pair a b, kuratowskiPair_mem M haM hbM⟩ := Subtype.ext heq
    subst e
    obtain ⟨c, hac, huniqA⟩ := hj.2.2 a ha
    obtain ⟨d, hbd, huniqB⟩ := hj.2.2 b hb
    have hcM : c ∈ M.carrier := (mem_carrier_of_pair_mem hj.1 hac).2
    have hdM : d ∈ M.carrier := (mem_carrier_of_pair_mem hj.1 hbd).2
    have hoM : ZFSet.pair c d ∈ M.carrier := kuratowskiPair_mem M hcM hdM
    refine ⟨⟨ZFSet.pair c d, hoM⟩, ?_, ?_⟩
    · apply (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mpr
      exact ⟨⟨a, haM⟩, ⟨b, hbM⟩, ⟨c, hcM⟩, ⟨d, hdM⟩, rfl, rfl, hac, hbd⟩
    · intro o hrel
      obtain ⟨a', b', c', d', heq, hoe, hac', hbd'⟩ :=
        (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel
      obtain ⟨haa, hbb⟩ := ZFSet.pair_inj.mp heq
      have hac'' : ZFSet.pair a c'.1 ∈ j := by simpa [← haa] using hac'
      have hbd'' : ZFSet.pair b d'.1 ∈ j := by simpa [← hbb] using hbd'
      apply Subtype.ext
      have hc' : c'.1 = c := huniqA c'.1 hac''
      have hd' : d'.1 = d := huniqB d'.1 hbd''
      exact hoe.trans (congrArg₂ ZFSet.pair hc' hd')

/-- Injectivity of `j × j` follows from injectivity of `j`. -/
theorem isInternalInj_productMapGraphI (M : ZFCTransModel.{u}) {j K E : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hE : E ∈ M.carrier)
    (hj : IsInternalInj M j K E) :
    IsInternalInj M (productMapGraphI M hK hE hj.isInternalMap) (ZFSet.prod K K)
      (ZFSet.prod E E) := by
  refine ⟨isInternalMap_productMapGraphI M hK hE hj.isInternalMap, ?_⟩
  intro e₁ he₁ e₂ he₂ o h₁ h₂
  have he₁M : e₁ ∈ M.carrier := (mem_carrier_of_pair_mem
    (productMapGraphI_mem M hK hE hj.isInternalMap) h₁).1
  have he₂M : e₂ ∈ M.carrier := (mem_carrier_of_pair_mem
    (productMapGraphI_mem M hK hE hj.isInternalMap) h₂).1
  have hoM : o ∈ M.carrier := (mem_carrier_of_pair_mem
    (productMapGraphI_mem M hK hE hj.isInternalMap) h₁).2
  have hrel₁ := (CohenLevy.pair_mem_binaryGraph M productMapFormula _
    (CohenAdd.prod_mem M hK hK) (CohenAdd.prod_mem M hE hE)
    ⟨e₁, he₁M⟩ ⟨o, hoM⟩).mp h₁
  have hrel₂ := (CohenLevy.pair_mem_binaryGraph M productMapFormula _
    (CohenAdd.prod_mem M hK hK) (CohenAdd.prod_mem M hE hE)
    ⟨e₂, he₂M⟩ ⟨o, hoM⟩).mp h₂
  obtain ⟨a₁, b₁, c₁, d₁, he₁q, ho₁, hac₁, hbd₁⟩ :=
    (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel₁.2.2
  obtain ⟨a₂, b₂, c₂, d₂, he₂q, ho₂, hac₂, hbd₂⟩ :=
    (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel₂.2.2
  have ho : ZFSet.pair c₁ d₁ = ZFSet.pair c₂ d₂ := ho₁.symm.trans ho₂
  obtain ⟨hc, hd⟩ := ZFSet.pair_inj.mp ho
  have hac₂' : ZFSet.pair a₂.1 c₁ ∈ j := by rwa [← hc] at hac₂
  have hbd₂' : ZFSet.pair b₂.1 d₁ ∈ j := by rwa [← hd] at hbd₂
  have he₁' : ZFSet.pair a₁.1 b₁.1 ∈ ZFSet.prod K K := by
    simpa only [← he₁q] using he₁
  have he₂' : ZFSet.pair a₂.1 b₂.1 ∈ ZFSet.prod K K := by
    simpa only [← he₂q] using he₂
  have ha : a₁.1 = a₂.1 := hj.2 a₁ (ZFSet.pair_mem_prod.mp he₁').1
    a₂ (ZFSet.pair_mem_prod.mp he₂').1 c₁ hac₁ hac₂'
  have hb : b₁.1 = b₂.1 := hj.2 b₁ (ZFSet.pair_mem_prod.mp he₁').2
    b₂ (ZFSet.pair_mem_prod.mp he₂').2 d₁ hbd₁ hbd₂'
  exact he₁q.trans ((congrArg₂ ZFSet.pair ha hb).trans he₂q.symm)

end ProductMap

section SuccessorExtension

open ZFCCohenLevy.Hartogs

/-- Shift an internal graph through the canonical injection `a + 1 ↪ a`. -/
noncomputable def shiftedInfiniteGraph (g δ a : ZFSet.{u}) : ZFSet.{u} :=
  compGraph (compGraph g (inclusionGraph a (insert a a)) δ (insert a a))
    (infiniteOrdinalSuccGraph a) δ a

/-- Add a new point mapped to zero after shifting an infinite-codomain graph. -/
noncomputable def extendInfiniteGraph (g δ a : ZFSet.{u}) : ZFSet.{u} :=
  insert (ZFSet.pair δ ∅) (shiftedInfiniteGraph g δ a)

theorem shiftedInfiniteGraph_isInternalInj (M : ZFCTransModel.{u})
    {δ g a : ZFSet.{u}} (hδM : δ ∈ M.carrier) (ha : a ∈ M.carrier)
    (hω : ZFSet.omega ⊆ a) (hg : IsInternalInj M g δ a) :
    IsInternalInj M (shiftedInfiniteGraph g δ a) δ a := by
  have haSucc : insert a a ∈ M.carrier := (RankHierarchy.succCarrier M ⟨a, ha⟩).2
  have hincl : IsInternalInj M (inclusionGraph a (insert a a)) a (insert a a) :=
    isInternalInj_inclusionGraph M ha haSucc (fun _ hx => ZFSet.mem_insert_of_mem _ hx)
  have h₁ : IsInternalInj M
      (compGraph g (inclusionGraph a (insert a a)) δ (insert a a)) δ (insert a a) :=
    hg.comp hincl hδM haSucc
  exact h₁.comp (isInternalInj_infiniteOrdinalSuccGraph M ha hω) hδM ha

theorem value_ne_empty_of_mem_shiftedInfiniteGraph (M : ZFCTransModel.{u})
    {δ g a x y : ZFSet.{u}} (hg : IsInternalInj M g δ a)
    (h : ZFSet.pair x y ∈ shiftedInfiniteGraph g δ a) : y ≠ ∅ := by
  obtain ⟨_hx, _hy, z, hxz, hzy⟩ := mem_compGraph.mp h
  obtain ⟨_hx', _hz, q, hxq, hqz⟩ := mem_compGraph.mp hxz
  have hqA : q ∈ a := hg.isInternalMap.mem_cod hxq
  have hqz' : z = q := (pair_mem_inclusionGraph.mp hqz).2.2.symm
  subst z
  have hp := (pair_mem_infiniteOrdinalSuccGraph.mp hzy).2.2
  rcases hp with hp | hp | hp
  · exact False.elim (ZFSet.mem_irrefl a (hp.1 ▸ hqA))
  · intro hy
    have hmem : q ∈ y := by rw [hp.2]; exact ZFSet.mem_insert _ _
    rw [hy] at hmem
    exact ZFSet.notMem_empty _ hmem
  · intro hy
    apply hp.2.1
    rw [← hp.2.2, hy]
    exact ZFSet.omega_zero

/-- An internal injection extends by one ordinal point whenever the codomain
contains `ω`. -/
theorem isInternalInj_extendInfiniteGraph (M : ZFCTransModel.{u})
    {δ g a : ZFSet.{u}} (hδM : δ ∈ M.carrier) (ha : a ∈ M.carrier)
    (hω : ZFSet.omega ⊆ a) (hg : IsInternalInj M g δ a) :
    IsInternalInj M (extendInfiniteGraph g δ a) (insert δ δ) a := by
  have hshift : IsInternalInj M (shiftedInfiniteGraph g δ a) δ a :=
    shiftedInfiniteGraph_isInternalInj M hδM ha hω hg
  have hnewM : ZFSet.pair δ (∅ : ZFSet.{u}) ∈ M.carrier :=
    kuratowskiPair_mem M hδM (empty_mem M)
  have hsingM : ({ZFSet.pair δ (∅ : ZFSet.{u})} : ZFSet.{u}) ∈ M.carrier :=
    singleton_mem M hnewM
  have hmem : extendInfiniteGraph g δ a ∈ M.carrier := by
    rw [extendInfiniteGraph, ZFSet.insert_eq]
    exact union_pair_mem M hsingM hshift.isInternalMap.1
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · constructor
    · intro z hz
      rw [extendInfiniteGraph, ZFSet.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (Or.inl rfl),
          hω ZFSet.omega_zero⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hshift.isInternalMap.2.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_of_mem _ hx, hy⟩
    · intro x hx
      rw [ZFSet.mem_insert_iff] at hx
      rcases hx with hxδ | hx
      · subst x
        refine ⟨∅, ZFSet.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
        intro y hy
        rw [extendInfiniteGraph, ZFSet.mem_insert_iff] at hy
        rcases hy with he | hy
        · exact (ZFSet.pair_inj.mp he).2
        · have hdom : δ ∈ δ := CHGraphs.pair_mem_left hshift.isInternalMap.2 hy
          exact False.elim (ZFSet.mem_irrefl δ hdom)
      · obtain ⟨y, hy, huniq⟩ := hshift.isInternalMap.2.2 x hx
        refine ⟨y, ZFSet.mem_insert_of_mem _ hy, ?_⟩
        intro z hz
        rw [extendInfiniteGraph, ZFSet.mem_insert_iff] at hz
        rcases hz with he | hz
        · have hxδ : x = δ := (ZFSet.pair_inj.mp he).1
          subst x
          exact False.elim (ZFSet.mem_irrefl δ hx)
        · exact huniq z hz
  · intro x₁ _hx₁ x₂ _hx₂ y h₁ h₂
    rw [extendInfiniteGraph, ZFSet.mem_insert_iff] at h₁ h₂
    rcases h₁ with he₁ | h₁ <;> rcases h₂ with he₂ | h₂
    · exact ((ZFSet.pair_inj.mp he₁).1.trans (ZFSet.pair_inj.mp he₂).1.symm)
    · have hy : y = ∅ := (ZFSet.pair_inj.mp he₁).2
      exact False.elim (value_ne_empty_of_mem_shiftedInfiniteGraph M hg h₂ hy)
    · have hy : y = ∅ := (ZFSet.pair_inj.mp he₂).2
      exact False.elim (value_ne_empty_of_mem_shiftedInfiniteGraph M hg h₁ hy)
    · exact hshift.2 x₁ (CHGraphs.pair_mem_left hshift.isInternalMap.2 h₁)
        x₂ (CHGraphs.pair_mem_left hshift.isInternalMap.2 h₂) y h₁ h₂

/-- A successor internal cardinal with infinite base is closed under ordinal
successors. -/
theorem succ_mem_of_internalSuccessorCardinal (M : ZFCTransModel.{u})
    {a w δ : ZFSet.{u}} (hs : CHGraphs.IsInternalSuccessorCardinal M.carrier a w)
    (hω : ZFSet.omega ⊆ a) (hδw : δ ∈ w) : insert δ δ ∈ w := by
  have hδM : δ ∈ M.carrier := M.transitive hs.ordinal.1 hδw
  have hδord : IsInternalOrdinal M δ := ⟨hδM, hs.ordinal.2.mem hδw⟩
  have hsuccord : ZFSet.IsOrdinal (insert δ δ) := ZFSet.isOrdinal_succ hδord.2
  have hsub : insert δ δ ⊆ w := by
    intro x hx
    rw [ZFSet.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact hδw
    · exact hs.ordinal.2.mem_trans hx hδw
  by_contra hnot
  obtain heq | hmem := (ZFSet.IsOrdinal.subset_iff_eq_or_mem
    hsuccord hs.ordinal.2).mp hsub
  · obtain ⟨g, hg⟩ := hs.predecessors δ hδord hδw
    have hext := isInternalInj_extendInfiniteGraph M hδM
      (M.transitive hs.ordinal.1 hs.gt) hω hg
    apply hs.not_inj
    have hi : InternalInj M (insert δ δ) a := ⟨extendInfiniteGraph g δ a, hext⟩
    rwa [heq] at hi
  · exact hnot hmem

end SuccessorExtension

section HartogsSquares

open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.CollapseButtons

/-- Max-lexicographic predecessors at a successor internal cardinal inject
into its base, given the base square code. -/
theorem internalInj_predecessorSet_successor (M : ZFCTransModel.{u})
    {a w c d : ZFSet.{u}}
    (hs : CHGraphs.IsInternalSuccessorCardinal M.carrier a w)
    (hω : ZFSet.omega ⊆ a)
    (hcode : InternalInj M (ZFSet.prod a a) a) (hc : c ∈ w) (hd : d ∈ w) :
    InternalInj M (predecessorSet M (maxLexRelationOn M hs.ordinal.1 hs.ordinal.1)
      (ZFSet.pair c d) hs.ordinal.1 hs.ordinal.1) a := by
  have ha : a ∈ M.carrier := M.transitive hs.ordinal.1 hs.gt
  let K := c ∪ d
  have hcord : ZFSet.IsOrdinal c := hs.ordinal.2.mem hc
  have hdord : ZFSet.IsOrdinal d := hs.ordinal.2.mem hd
  have hK : K = c ∨ K = d := ordinal_union_eq hcord hdord
  have hKw : K ∈ w := by
    rcases hK with hK | hK
    · rw [hK]
      exact hc
    · rw [hK]
      exact hd
  let Ks := insert K K
  have hKsw : Ks ∈ w := succ_mem_of_internalSuccessorCardinal M hs hω hKw
  have hKsM : Ks ∈ M.carrier := M.transitive hs.ordinal.1 hKsw
  have hKs_inj : InternalInj M Ks a :=
    hs.predecessors Ks ⟨hKsM, hs.ordinal.2.mem hKsw⟩ hKsw
  obtain ⟨j, hj⟩ := hKs_inj
  let P := productMapGraphI M hKsM ha hj.isInternalMap
  have hP : IsInternalInj M P (ZFSet.prod Ks Ks) (ZFSet.prod a a) :=
    isInternalInj_productMapGraphI M hKsM ha hj
  have hsub : predecessorSet M (maxLexRelationOn M hs.ordinal.1 hs.ordinal.1)
      (ZFSet.pair c d) hs.ordinal.1 hs.ordinal.1 ⊆ ZFSet.prod Ks Ks := by
    intro e he
    obtain ⟨heprod, hrel⟩ := (mem_predecessorSet M
      (maxLexRelationOn M hs.ordinal.1 hs.ordinal.1) (ZFSet.pair c d) e).mp he
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp heprod
    obtain ⟨x', y', c', d', he₁, he₂, h⟩ :=
      (pair_mem_maxLexRelationOn M).mp hrel |>.2.2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    have hxord : ZFSet.IsOrdinal x := hs.ordinal.2.mem hx
    have hyord : ZFSet.IsOrdinal y := hs.ordinal.2.mem hy
    have hxSub : x ⊆ K := by
      intro z hz
      rcases h with huv | ⟨huv, _⟩
      · exact (isOrdinal_union hcord hdord).subset_of_mem huv
          (ZFSet.mem_union.mpr (Or.inl hz))
      · change z ∈ c ∪ d
        rw [← huv]
        exact ZFSet.mem_union.mpr (Or.inl hz)
    have hySub : y ⊆ K := by
      intro z hz
      rcases h with huv | ⟨huv, _⟩
      · exact (isOrdinal_union hcord hdord).subset_of_mem huv
          (ZFSet.mem_union.mpr (Or.inr hz))
      · change z ∈ c ∪ d
        rw [← huv]
        exact ZFSet.mem_union.mpr (Or.inr hz)
    have hxK : x ∈ Ks := by
      change x ∈ insert K K
      rw [ZFSet.mem_insert_iff]
      exact (hxord.subset_iff_eq_or_mem (isOrdinal_union hcord hdord)).mp hxSub
    have hyK : y ∈ Ks := by
      change y ∈ insert K K
      rw [ZFSet.mem_insert_iff]
      exact (hyord.subset_iff_eq_or_mem (isOrdinal_union hcord hdord)).mp hySub
    exact ZFSet.pair_mem_prod.mpr ⟨hxK, hyK⟩
  have hpredM : predecessorSet M (maxLexRelationOn M hs.ordinal.1 hs.ordinal.1)
      (ZFSet.pair c d) hs.ordinal.1 hs.ordinal.1 ∈ M.carrier :=
    predecessorSet_mem M (maxLexRelationOn M hs.ordinal.1 hs.ordinal.1)
      (ZFSet.pair c d) hs.ordinal.1 hs.ordinal.1
      (kuratowskiPair_mem M (M.transitive hs.ordinal.1 hc)
        (M.transitive hs.ordinal.1 hd))
      (maxLexRelationOn_mem M hs.ordinal.1 hs.ordinal.1)
  have hrestrict := CohenLevy.isInternalMap_restrictGraph (M := M)
    hP.isInternalMap hpredM hsub
  refine InternalInj.trans hpredM ha
    ⟨CohenLevy.restrictGraph M hP.isInternalMap.1 hpredM, hrestrict, ?_⟩
    hcode
  intro e₁ he₁ e₂ he₂ o h₁ h₂
  exact hP.2 e₁ (hsub he₁) e₂ (hsub he₂) o
    ((CohenLevy.pair_mem_restrictGraph M hP.isInternalMap.1 hpredM).mp h₁).1
    ((CohenLevy.pair_mem_restrictGraph M hP.isInternalMap.1 hpredM).mp h₂).1

/-- A square code at an infinite internal cardinal lifts to its successor. -/
theorem internalInj_successorSquare (M : ZFCTransModel.{u}) {a w : ZFSet.{u}}
    (hs : CHGraphs.IsInternalSuccessorCardinal M.carrier a w)
    (hω : ZFSet.omega ⊆ a) (hcode : InternalInj M (ZFSet.prod a a) a) :
    InternalInj M (ZFSet.prod w w) w := by
  have ha : a ∈ M.carrier := M.transitive hs.ordinal.1 hs.gt
  have hωw : ZFSet.omega ⊆ w := by
    intro x hx
    exact hs.ordinal.2.mem_trans (hω hx) hs.gt
  exact internalInj_square_of_predecessor_bound M hs.ordinal ha hωw hs.not_inj
    (fun hc hd => internalInj_predecessorSet_successor M hs hω hcode hc hd)

/-- Every stage of the internal Hartogs tower has a genuine internal square
code. -/
theorem internalInj_internalHartogsBase_square (M : ZFCTransModel.{u}) :
    ∀ n : ℕ, InternalInj M
      (ZFSet.prod (internalHartogsBase M n).1 (internalHartogsBase M n).1)
      (internalHartogsBase M n).1
  | 0 => by
      change InternalInj M (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega
      exact OmegaPairing.internalInj_omegaProd M
  | n + 1 =>
      internalInj_successorSquare M
        (isInternalSuccessorCardinal_internalHartogsBase_succ M n)
        (omega_subset_internalHartogsBase M n)
        (internalInj_internalHartogsBase_square M n)

/-- Internal regularity at every successor Hartogs stage, with no arithmetic
premise. -/
theorem isInternallyRegular_internalHartogsBase_succ (M : ZFCTransModel.{u})
    (n : ℕ) :
    IsInternallyRegular M (internalHartogsBase M (n + 1)).1 :=
  isInternallyRegular_internalHartogsBase_succ_of_prod n
    (internalInj_internalHartogsBase_square M n)

#print axioms internalInj_predecessorSet_successor
#print axioms internalInj_successorSquare
#print axioms internalInj_internalHartogsBase_square
#print axioms isInternallyRegular_internalHartogsBase_succ

end HartogsSquares

end ZFCConstructibility.HessenbergRecursion

namespace HamkinsLoweUnconditional.Constructibility.DirectSatisfaction

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

/-- Raw term evaluation on natural-indexed assignments. -/
def evalRawTerm {W : ZFSet.{u}} (v xs : ℕ → W) : RawTerm → W
  | .param i => v i
  | .bvar i => xs i

/-- Raw formula semantics. The depth `n` is the next fresh de-Bruijn index. -/
def RawRealize {W : ZFSet.{u}} : ∀ (_n : ℕ) (_v _xs : ℕ → W),
    RawFormula → Prop
  | _, _, _, .falsum => False
  | _, v, xs, .equal s t => evalRawTerm v xs s = evalRawTerm v xs t
  | _, v, xs, .mem s t => (evalRawTerm v xs s).1 ∈ (evalRawTerm v xs t).1
  | n, v, xs, .imp φ ψ => RawRealize n v xs φ → RawRealize n v xs ψ
  | n, v, xs, .all φ => ∀ a : W,
      RawRealize (n + 1) v (Function.update xs n a) φ

section Semantics

variable {W : ZFSet.{u}} {m : ℕ}

local instance : setLanguage.Structure W := carrierStructure W

/-- Evaluation of a bounded term agrees with its raw code on any extensions
of its two finite assignments. -/
theorem evalRawTerm_termCode {n : ℕ}
    (t : SetFormula.Term (Fin m) n) (v : Fin m → W) (xs : Fin n → W)
    (V X : ℕ → W) (hv : ∀ i, V i.1 = v i) (hx : ∀ i, X i.1 = xs i) :
    evalRawTerm V X (termCode t) = t.realize (Sum.elim v xs) := by
  induction t with
  | var i =>
      cases i with
      | inl i => simp [evalRawTerm, termCode, hv]
      | inr i => simp [evalRawTerm, termCode, hx]
  | func f ts ih => exact Empty.elim f

/-- The pointwise update of an infinite assignment agrees with `Fin.snoc`
on its first `n + 1` coordinates. -/
theorem update_eq_snoc {n : ℕ} (X : ℕ → W) (xs : Fin n → W) (a : W)
    (hx : ∀ i, X i.1 = xs i) :
    (fun i : Fin (n + 1) => Function.update X n a i.1) = Fin.snoc xs a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Function.update_of_ne (Nat.ne_of_lt j.2), hx j]

/-- Structural raw semantics is exactly ordinary bounded-formula semantics.
No well-formedness premise is needed because the formula is known to be the
raw code of a bounded formula. -/
theorem rawRealize_rawCode :
    ∀ {n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
      (v : Fin m → W) (xs : Fin n → W) (V X : ℕ → W),
      (∀ i, V i.1 = v i) → (∀ i, X i.1 = xs i) →
      (RawRealize n V X (rawCode φ) ↔ φ.Realize v xs) := by
  intro n φ
  induction φ with
  | falsum =>
      intro v xs V X hv hx
      rfl
  | equal s t =>
      intro v xs V X hv hx
      change evalRawTerm V X (termCode s) = evalRawTerm V X (termCode t) ↔ _
      rw [evalRawTerm_termCode s v xs V X hv hx,
        evalRawTerm_termCode t v xs V X hv hx]
      rfl
  | rel R ts =>
      cases R
      intro v xs V X hv hx
      change (evalRawTerm V X (termCode (ts 0))).1 ∈
        (evalRawTerm V X (termCode (ts 1))).1 ↔ _
      rw [evalRawTerm_termCode (ts 0) v xs V X hv hx,
        evalRawTerm_termCode (ts 1) v xs V X hv hx]
      rfl
  | imp φ ψ ihφ ihψ =>
      intro v xs V X hv hx
      exact Iff.imp (ihφ v xs V X hv hx) (ihψ v xs V X hv hx)
  | @all n φ ih =>
      intro v xs V X hv hx
      simp only [rawCode, RawRealize,
        FirstOrder.Language.BoundedFormula.realize_all]
      apply forall_congr'
      intro a
      have hupdate := update_eq_snoc X xs a hx
      exact ih v (Fin.snoc xs a) V (Function.update X n a) hv (fun i => by
        have hi := congrFun hupdate i
        exact hi)

/-- Extend a finite parameter tuple to all natural indices, using a fixed
internal fallback outside its domain. -/
def extendParams {W : ZFSet.{u}} {m : ℕ} (v : Fin m → W) (fallback : W) : ℕ → W :=
  fun i => if h : i < m then v ⟨i, h⟩ else fallback

@[simp] theorem extendParams_apply {W : ZFSet.{u}} {m : ℕ}
    (v : Fin m → W) (fallback : W) (i : Fin m) :
    extendParams v fallback i.1 = v i := by
  simp [extendParams, i.2]

/-- Unary satisfaction of a coded assignment is precisely raw satisfaction
at depth one. -/
theorem unaryRealize_iff_rawRealize {W : ZFSet.{u}}
    (a : CodedAssignment W) (x : W) :
    UnaryRealize (W : Set ZFSet.{u}) a.formula a.params x ↔
      RawRealize 1 (extendParams a.params x) (fun _ => x) (rawCode a.formula) := by
  let _ : setLanguage.Structure W := carrierStructure W
  change a.formula.Realize a.params ![x] ↔ _
  exact (rawRealize_rawCode a.formula a.params ![x]
    (extendParams a.params x) (fun _ => x) (fun i => extendParams_apply a.params x i)
    (fun i => by fin_cases i; rfl)).symm

/-- `CodedSatisfaction` with its usual bounded semantics replaced by the
structural raw recursion. This is an equivalence, not a new definition of
satisfaction. -/
theorem codedSatisfaction_iff_raw {W c t x : ZFSet.{u}} :
    CodedSatisfaction W c t x ↔
      CodedTuple W c t ∧
        ∀ (a : CodedAssignment W), c = formulaCode a.formula →
          t = tupleCode a.params → ∀ hx : x ∈ W,
            RawRealize 1 (extendParams a.params ⟨x, hx⟩) (fun _ => ⟨x, hx⟩)
              (rawCode a.formula) := by
  unfold CodedSatisfaction
  apply and_congr_right
  intro hct
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro hc
  apply imp_congr_right
  intro ht
  apply forall_congr'
  intro hx
  exact unaryRealize_iff_rawRealize a ⟨x, hx⟩

end Semantics

end HamkinsLoweUnconditional.Constructibility.DirectSatisfaction

namespace HamkinsLoweUnconditional.Constructibility.DirectSatisfaction

open HamkinsLoweUnconditional.Constructibility
open ZFCForcingHL

universe u

/-- Numeral leaf in the encoding tree used by `deriving Encodable`. -/
def sNat (n : ℕ) : ℕ := Nat.pair 0 n

/-- Cons node in the encoding tree used by `deriving Encodable`. -/
def sCons (a b : ℕ) : ℕ := Nat.pair (a + 1) b

/-- Transparent term code, proved below to equal the derived `Encodable` code. -/
def rawTermCode : RawTerm → ℕ
  | .param i => sCons (sNat 0) (sCons (sNat i) (sNat 0))
  | .bvar i => sCons (sNat 1) (sCons (sNat i) (sNat 0))

/-- Transparent formula code, proved below to equal the derived `Encodable` code. -/
def rawFormulaCode : RawFormula → ℕ
  | .falsum => sCons (sNat 0) (sNat 0)
  | .equal s t => sCons (sNat 1) (sCons (sNat (rawTermCode s))
      (sCons (sNat (rawTermCode t)) (sNat 0)))
  | .mem s t => sCons (sNat 2) (sCons (sNat (rawTermCode s))
      (sCons (sNat (rawTermCode t)) (sNat 0)))
  | .imp φ ψ => sCons (sNat 3) (sCons (rawFormulaCode φ)
      (sCons (rawFormulaCode ψ) (sNat 0)))
  | .all φ => sCons (sNat 4) (sCons (rawFormulaCode φ) (sNat 0))

theorem rawTermCode_eq_encode (t : RawTerm) :
    rawTermCode t = Encodable.encode t := by
  cases t <;> rfl

theorem rawFormulaCode_eq_encode (φ : RawFormula) :
    rawFormulaCode φ = Encodable.encode φ := by
  induction φ with
  | falsum => rfl
  | equal s t =>
      change sCons (sNat 1) (sCons (sNat (rawTermCode s))
        (sCons (sNat (rawTermCode t)) (sNat 0))) = _
      rw [rawTermCode_eq_encode, rawTermCode_eq_encode]
      rfl
  | mem s t =>
      change sCons (sNat 2) (sCons (sNat (rawTermCode s))
        (sCons (sNat (rawTermCode t)) (sNat 0))) = _
      rw [rawTermCode_eq_encode, rawTermCode_eq_encode]
      rfl
  | imp φ ψ ihφ ihψ =>
      change sCons (sNat 3) (sCons (rawFormulaCode φ)
        (sCons (rawFormulaCode ψ) (sNat 0))) = _
      rw [ihφ, ihψ]
      rfl
  | all φ ih =>
      change sCons (sNat 4) (sCons (rawFormulaCode φ) (sNat 0)) = _
      rw [ih]
      rfl

theorem formulaCode_eq_natPair {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1) :
    formulaCode.{u} φ = natZ (Nat.pair m (rawFormulaCode (rawCode φ))) := by
  unfold formulaCode
  rw [Encodable.encode_prod_val, Encodable.encode_nat, rawFormulaCode_eq_encode]

/-- The left immediate subformula has a strictly smaller numeral code. -/
theorem rawFormulaCode_imp_left_lt (φ ψ : RawFormula) :
    rawFormulaCode φ < rawFormulaCode (.imp φ ψ) := by
  change rawFormulaCode φ < Nat.pair (Nat.pair 0 3 + 1)
    (Nat.pair (rawFormulaCode φ + 1)
      (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0)))
  have h₁ : rawFormulaCode φ + 1 ≤
      Nat.pair (rawFormulaCode φ + 1)
        (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0)) := Nat.left_le_pair _ _
  have h₂ : Nat.pair (rawFormulaCode φ + 1)
      (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0)) ≤
      Nat.pair (Nat.pair 0 3 + 1)
        (Nat.pair (rawFormulaCode φ + 1)
          (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0))) := Nat.right_le_pair _ _
  exact (Nat.lt_succ_self _).trans_le (h₁.trans h₂)

/-- The right immediate subformula has a strictly smaller numeral code. -/
theorem rawFormulaCode_imp_right_lt (φ ψ : RawFormula) :
    rawFormulaCode ψ < rawFormulaCode (.imp φ ψ) := by
  change rawFormulaCode ψ < Nat.pair (Nat.pair 0 3 + 1)
    (Nat.pair (rawFormulaCode φ + 1)
      (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0)))
  have h₀ : rawFormulaCode ψ + 1 ≤ Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0) :=
    Nat.left_le_pair _ _
  have h₁ : Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0) ≤
      Nat.pair (rawFormulaCode φ + 1)
        (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0)) := Nat.right_le_pair _ _
  have h₂ : Nat.pair (rawFormulaCode φ + 1)
      (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0)) ≤
      Nat.pair (Nat.pair 0 3 + 1)
        (Nat.pair (rawFormulaCode φ + 1)
          (Nat.pair (rawFormulaCode ψ + 1) (Nat.pair 0 0))) := Nat.right_le_pair _ _
  exact (Nat.lt_succ_self _).trans_le (h₀.trans (h₁.trans h₂))

/-- The body of a universal quantifier has a strictly smaller numeral code. -/
theorem rawFormulaCode_all_lt (φ : RawFormula) :
    rawFormulaCode φ < rawFormulaCode (.all φ) := by
  change rawFormulaCode φ < Nat.pair (Nat.pair 0 4 + 1)
    (Nat.pair (rawFormulaCode φ + 1) (Nat.pair 0 0))
  have h₁ : rawFormulaCode φ + 1 ≤ Nat.pair (rawFormulaCode φ + 1) (Nat.pair 0 0) :=
    Nat.left_le_pair _ _
  have h₂ : Nat.pair (rawFormulaCode φ + 1) (Nat.pair 0 0) ≤
      Nat.pair (Nat.pair 0 4 + 1) (Nat.pair (rawFormulaCode φ + 1) (Nat.pair 0 0)) :=
    Nat.right_le_pair _ _
  exact (Nat.lt_succ_self _).trans_le (h₁.trans h₂)

end HamkinsLoweUnconditional.Constructibility.DirectSatisfaction

namespace HamkinsLoweUnconditional.Constructibility.DirectSatisfaction

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- `y` is the von-Neumann successor of `x`. -/
def succAt {α : Type} {n : ℕ} (x y : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift y)).iff
    (eq (newVar n) (lift x) ⊔ mem (newVar n) (lift x))).all

/-- Two, three and four successive bounded-variable lifts. -/
def lift2 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 2) := lift (lift t)
def lift3 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 3) := lift (lift2 t)
def lift4 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 4) := lift (lift3 t)

/-- The zero/base entry of an arithmetic recursion graph. -/
def zeroEntryAt {α : Type} {n : ℕ} (a F : Term α n) :
    setLanguage.BoundedFormula α n :=
  (ZFCCohenLevy.SetFormula.emptyAt (newVar n) ⊓
    pairMem (newVar n) (lift a) (lift F)).ex

/-- The successor clause of an addition recursion on the interval `b`. -/
def addStepAt {α : Type} {n : ℕ} (b F : Term α n) :
    setLanguage.BoundedFormula α n :=
  let body : setLanguage.BoundedFormula α (n + 4) :=
    (mem (lift3 (newVar n)) (lift4 b) ⊓
      pairMem (lift3 (newVar n)) (lift2 (newVar (n + 1))) (lift4 F) ⊓
      succAt (lift3 (newVar n)) (lift (newVar (n + 2))) ⊓
      succAt (lift2 (newVar (n + 1))) (newVar (n + 3))).imp
    (pairMem (lift (newVar (n + 2))) (newVar (n + 3)) (lift4 F))
  body.all.all.all.all

/-- An addition graph on the finite interval through `b`. -/
def addApproxAt {α : Type} {n : ℕ} (O a b F : Term α n) :
    setLanguage.BoundedFormula α n :=
  (succAt (lift b) (newVar n) ⊓
    CohenLevy.SetFormula.isFunc (newVar n) (lift O) (lift F) ⊓
    zeroEntryAt (lift a) (lift F) ⊓
    addStepAt (lift b) (lift F)).ex

/-- Read the `b`-th value of an addition recursion graph. -/
def additionAt {α : Type} {n : ℕ} (O a b c : Term α n) :
    setLanguage.BoundedFormula α n :=
  (addApproxAt (lift O) (lift a) (lift b) (newVar n) ⊓
    pairMem (lift b) (lift c) (newVar n)).ex

end SetFormula

section Semantics

variable {M : ZFCTransModel.{u}} {α : Type} {n : ℕ}
variable {v : α → M.carrier} {xs : Fin n → M.carrier}

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- The semantic successor clause of an addition graph. -/
def AddStepOn (C : Set ZFSet.{u}) (b F : ZFSet.{u}) : Prop :=
  ∀ k q sk r : C, k.1 ∈ b → ZFSet.pair k.1 q.1 ∈ F →
    sk.1 = insert k.1 k.1 → r.1 = insert q.1 q.1 →
      ZFSet.pair sk.1 r.1 ∈ F

/-- A graph computing addition on the interval through `b`. -/
def AddApproxOn (C : Set ZFSet.{u}) (O a b F : ZFSet.{u}) : Prop :=
  ∃ sb : ZFSet.{u}, sb = insert b b ∧ ZFSet.IsFunc sb O F ∧
    ZFSet.pair ∅ a ∈ F ∧ AddStepOn C b F

theorem realize_succAt (x y : SetFormula.Term α n) :
    (SetFormula.succAt x y).Realize v xs ↔
      (y.realize (Sum.elim v xs)).1 = insert (x.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.succAt, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_sup,
    SetFormula.realize_mem, SetFormula.realize_eq,
    SetFormula.realize_newVar, SetFormula.realize_lift, Subtype.ext_iff]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzM := M.transitive (y.realize (Sum.elim v xs)).2 hz
      exact ZFSet.mem_insert_iff.mpr ((h ⟨z, hzM⟩).mp hz)
    · intro hz
      have hx : (x.realize (Sum.elim v xs)).1 ∈ M.carrier :=
        (x.realize (Sum.elim v xs)).2
      have hzM : z ∈ M.carrier := by
        rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
        · exact hx
        · exact M.transitive hx hz
      exact (h ⟨z, hzM⟩).mpr (ZFSet.mem_insert_iff.mp hz)
  · intro hy z
    rw [hy]
    constructor
    · intro hz
      rcases ZFSet.mem_insert_iff.mp hz with heq | hmem
      · exact Or.inl heq
      · exact Or.inr hmem
    · intro hz
      apply ZFSet.mem_insert_iff.mpr
      rcases hz with heq | hmem
      · exact Or.inl heq
      · exact Or.inr hmem

theorem realize_zeroEntryAt (a F : SetFormula.Term α n) :
    (SetFormula.zeroEntryAt a F).Realize v xs ↔
      ZFSet.pair ∅ (a.realize (Sum.elim v xs)).1 ∈
        (F.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.zeroEntryAt, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCCohenLevy.realize_emptyAt, Architecture.realize_pairMem M.transitive M.pair_mem,
    SetFormula.realize_newVar, SetFormula.realize_lift]
  constructor
  · rintro ⟨z, hz, hp⟩
    have hz0 : z.1 = ∅ := by
      apply ZFSet.ext
      intro w
      constructor
      · intro hw
        exact False.elim (hz ⟨w, M.transitive z.2 hw⟩ hw)
      · intro hw
        exact False.elim (ZFSet.notMem_empty w hw)
    rwa [hz0] at hp
  · intro hp
    refine ⟨⟨∅, empty_mem M⟩, ?_, hp⟩
    intro z hz
    exact ZFSet.notMem_empty z.1 hz

theorem realize_addStepAt (b F : SetFormula.Term α n) :
    (SetFormula.addStepAt b F).Realize v xs ↔
      AddStepOn M.carrier (b.realize (Sum.elim v xs)).1
        (F.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.addStepAt, SetFormula.lift2, SetFormula.lift3, SetFormula.lift4,
    AddStepOn, Architecture.realize_pairMem M.transitive M.pair_mem, realize_succAt]

theorem realize_addApproxAt (O a b F : SetFormula.Term α n) :
    (SetFormula.addApproxAt O a b F).Realize v xs ↔
      AddApproxOn M.carrier (O.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1
        (F.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.addApproxAt, AddApproxOn, realize_succAt,
    CohenLevy.realize_isFunc, realize_zeroEntryAt, realize_addStepAt]
  constructor
  · intro h
    exact ⟨h.1.1.2, h.1.2, h.2⟩
  · intro h
    have hsM : insert (b.realize (Sum.elim v xs)).1
        (b.realize (Sum.elim v xs)).1 ∈ M.carrier := by
      rw [ZFSet.insert_eq]
      exact union_pair_mem M (singleton_mem M (b.realize (Sum.elim v xs)).2)
        (b.realize (Sum.elim v xs)).2
    exact ⟨⟨⟨hsM, h.1⟩, h.2.1⟩, h.2.2⟩

theorem realize_additionAt (O a b c : SetFormula.Term α n) :
    (SetFormula.additionAt O a b c).Realize v xs ↔
      ∃ F : M.carrier, AddApproxOn M.carrier (O.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 F.1 ∧
        ZFSet.pair (b.realize (Sum.elim v xs)).1 (c.realize (Sum.elim v xs)).1 ∈ F.1 := by
  simp [SetFormula.additionAt, realize_addApproxAt,
    Architecture.realize_pairMem M.transitive M.pair_mem]

/-- On standard finite ordinals, `additionAt` computes exactly ordinary
natural-number addition. -/
theorem realize_additionAt_nat (O A B C : SetFormula.Term α n) (a b : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a)
    (hB : (B.realize (Sum.elim v xs)).1 = natZ b) :
    (SetFormula.additionAt O A B C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (a + b) := by
  rw [realize_additionAt]
  simp only [hO, hA, hB]
  constructor
  · rintro ⟨F, ⟨sb, hsb, hfunc, hzero, hstep⟩, hread⟩
    have hval : ∀ k : ℕ, k ≤ b → ZFSet.pair (natZ k) (natZ (a + k)) ∈ F.1 := by
      intro k
      induction k with
      | zero =>
          intro hk
          simpa [natZ_zero] using hzero
      | succ k ih =>
          intro hkb
          have hklt : k < b := by omega
          have hprev := ih (by omega)
          let kc : M.carrier := ⟨natZ k, M.transitive M.omega_mem (natZ_mem_omega k)⟩
          let qc : M.carrier := ⟨natZ (a + k),
            M.transitive M.omega_mem (natZ_mem_omega (a + k))⟩
          let skc : M.carrier := ⟨natZ (k + 1),
            M.transitive M.omega_mem (natZ_mem_omega (k + 1))⟩
          let rc : M.carrier := ⟨natZ (a + (k + 1)),
            M.transitive M.omega_mem (natZ_mem_omega (a + (k + 1)))⟩
          have hs := hstep kc qc skc rc (natZ_mem_natZ_iff.mpr hklt) hprev
            (natZ_succ k).symm (by
              change natZ (a + (k + 1)) = insert (natZ (a + k)) (natZ (a + k))
              rw [Nat.add_succ]
              exact (natZ_succ (a + k)).symm)
          exact hs
    have hb := hval b (Nat.le_refl b)
    exact (isFunc_value_unique hfunc hb hread).symm
  · intro hC
    let vals : Fin (b + 1) → ZFSet.omega := fun i =>
      ⟨natZ (a + i.1), natZ_mem_omega (a + i.1)⟩
    let F : M.carrier := ⟨tupleCode vals, tupleCode_mem M M.omega_mem vals⟩
    have hF : ZFSet.IsFunc (natZ (b + 1)) ZFSet.omega F.1 := isFunc_tupleCode vals
    have hzero : ZFSet.pair ∅ (natZ a) ∈ F.1 := by
      let i : Fin (b + 1) := ⟨0, Nat.zero_lt_succ b⟩
      change ZFSet.pair ∅ (natZ a) ∈ tupleCode vals
      rw [← natZ_zero]
      apply (pair_mem_tupleCode_iff vals).mpr
      refine ⟨i, rfl, ?_⟩
      simp only [i, vals, Nat.add_zero]
    have hstep : AddStepOn M.carrier (natZ b) F.1 := by
      intro k q sk r hkb hread hsk hr
      obtain ⟨i, hx, hy⟩ := (pair_mem_tupleCode_iff vals).mp hread
      have hi : i.1 < b := by
        apply natZ_mem_natZ_iff.mp
        rwa [← hx]
      let i1 : Fin (b + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      apply (pair_mem_tupleCode_iff vals).mpr
      refine ⟨i1, ?_, ?_⟩
      · calc
          sk.1 = insert k.1 k.1 := hsk
          _ = insert (natZ i.1) (natZ i.1) := by rw [hx]
          _ = natZ (i.1 + 1) := (natZ_succ i.1).symm
          _ = natZ i1.1 := rfl
      · change q.1 = natZ (a + i.1) at hy
        change r.1 = natZ (a + (i.1 + 1))
        calc
          r.1 = insert q.1 q.1 := hr
          _ = insert (natZ (a + i.1)) (natZ (a + i.1)) := by rw [hy]
          _ = natZ (a + i.1 + 1) := (natZ_succ (a + i.1)).symm
          _ = natZ (a + (i.1 + 1)) := by rw [Nat.add_assoc]
    refine ⟨F, ⟨natZ (b + 1), natZ_succ b, hF, hzero, hstep⟩, ?_⟩
    have hp := (pair_mem_tupleCode_iff vals).mpr ⟨Fin.last b, rfl, rfl⟩
    rw [hC]
    exact hp

/-- The semantic relation read off an addition graph. -/
def AdditionOn (C : Set ZFSet.{u}) (O a b c : ZFSet.{u}) : Prop :=
  ∃ F : C, AddApproxOn C O a b F.1 ∧ ZFSet.pair b c ∈ F.1

/-- The semantic relation read off an addition graph is ordinary addition on
standard finite ordinals. -/
theorem additionOn_nat_iff (p q : ℕ) (r : M.carrier) :
    AdditionOn M.carrier ZFSet.omega (natZ p) (natZ q) r.1 ↔
      r.1 = natZ (p + q) := by
  let O : SetFormula.Term (Fin 4) 0 := SetFormula.param 0
  let A : SetFormula.Term (Fin 4) 0 := SetFormula.param 1
  let B : SetFormula.Term (Fin 4) 0 := SetFormula.param 2
  let C : SetFormula.Term (Fin 4) 0 := SetFormula.param 3
  let args : Fin 4 → M.carrier := ![⟨ZFSet.omega, M.omega_mem⟩,
    ⟨natZ p, M.transitive M.omega_mem (natZ_mem_omega p)⟩,
    ⟨natZ q, M.transitive M.omega_mem (natZ_mem_omega q)⟩, r]
  have h := realize_additionAt_nat (M := M) (v := args)
    (xs := ![]) O A B C p q (by simp [O, args]) (by simp [A, args])
      (by simp [B, args])
  rw [realize_additionAt] at h
  exact h

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- The zero entry `0 ↦ 0` of a multiplication graph. -/
def zeroZeroEntryAt {α : Type} {n : ℕ} (F : Term α n) :
    setLanguage.BoundedFormula α n :=
  (ZFCCohenLevy.SetFormula.emptyAt (newVar n) ⊓
    pairMem (newVar n) (newVar n) (lift F)).ex

/-- One step `k,q ↦ k+1,q+a` of a multiplication graph. -/
def mulStepAt {α : Type} {n : ℕ} (O a b F : Term α n) :
    setLanguage.BoundedFormula α n :=
  let body : setLanguage.BoundedFormula α (n + 4) :=
    (mem (lift3 (newVar n)) (lift4 b) ⊓
      pairMem (lift3 (newVar n)) (lift2 (newVar (n + 1))) (lift4 F) ⊓
      succAt (lift3 (newVar n)) (lift (newVar (n + 2))) ⊓
      additionAt (lift4 O) (lift2 (newVar (n + 1))) (lift4 a)
        (newVar (n + 3))).imp
    (pairMem (lift (newVar (n + 2))) (newVar (n + 3)) (lift4 F))
  body.all.all.all.all

/-- A multiplication graph on the finite interval through `b`. -/
def mulApproxAt {α : Type} {n : ℕ} (O a b F : Term α n) :
    setLanguage.BoundedFormula α n :=
  (succAt (lift b) (newVar n) ⊓
    CohenLevy.SetFormula.isFunc (newVar n) (lift O) (lift F) ⊓
    zeroZeroEntryAt (lift F) ⊓
    mulStepAt (lift O) (lift a) (lift b) (lift F)).ex

/-- Read the `b`-th value of a multiplication recursion graph. -/
def multiplicationAt {α : Type} {n : ℕ} (O a b c : Term α n) :
    setLanguage.BoundedFormula α n :=
  (mulApproxAt (lift O) (lift a) (lift b) (newVar n) ⊓
    pairMem (lift b) (lift c) (newVar n)).ex

end SetFormula

/-- The successor clause of a multiplication graph. -/
def MulStepOn (C : Set ZFSet.{u}) (O a b F : ZFSet.{u}) : Prop :=
  ∀ k q sk r : C, k.1 ∈ b → ZFSet.pair k.1 q.1 ∈ F →
    sk.1 = insert k.1 k.1 → AdditionOn C O q.1 a r.1 →
      ZFSet.pair sk.1 r.1 ∈ F

/-- A graph computing multiplication on the interval through `b`. -/
def MulApproxOn (C : Set ZFSet.{u}) (O a b F : ZFSet.{u}) : Prop :=
  ∃ sb : ZFSet.{u}, sb = insert b b ∧ ZFSet.IsFunc sb O F ∧
    ZFSet.pair ∅ ∅ ∈ F ∧ MulStepOn C O a b F

theorem realize_zeroZeroEntryAt (F : SetFormula.Term α n) :
    (SetFormula.zeroZeroEntryAt F).Realize v xs ↔
      ZFSet.pair ∅ ∅ ∈ (F.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.zeroZeroEntryAt,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCCohenLevy.realize_emptyAt, Architecture.realize_pairMem M.transitive M.pair_mem,
    SetFormula.realize_newVar, SetFormula.realize_lift]
  constructor
  · rintro ⟨z, hz, hp⟩
    have hz0 : z.1 = ∅ := by
      apply ZFSet.ext
      intro w
      constructor
      · intro hw
        exact False.elim (hz ⟨w, M.transitive z.2 hw⟩ hw)
      · intro hw
        exact False.elim (ZFSet.notMem_empty w hw)
    rwa [hz0] at hp
  · intro hp
    refine ⟨⟨∅, empty_mem M⟩, ?_, hp⟩
    intro z hz
    exact ZFSet.notMem_empty z.1 hz

theorem realize_mulStepAt (O a b F : SetFormula.Term α n) :
    (SetFormula.mulStepAt O a b F).Realize v xs ↔
      MulStepOn M.carrier (O.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1
        (F.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.mulStepAt, SetFormula.lift2, SetFormula.lift3, SetFormula.lift4,
    MulStepOn, AdditionOn, Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_succAt, realize_additionAt]

theorem realize_mulApproxAt (O a b F : SetFormula.Term α n) :
    (SetFormula.mulApproxAt O a b F).Realize v xs ↔
      MulApproxOn M.carrier (O.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1
        (F.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.mulApproxAt, MulApproxOn, realize_succAt,
    CohenLevy.realize_isFunc, realize_zeroZeroEntryAt, realize_mulStepAt]
  constructor
  · intro h
    exact ⟨h.1.1.2, h.1.2, h.2⟩
  · intro h
    have hsM : insert (b.realize (Sum.elim v xs)).1
        (b.realize (Sum.elim v xs)).1 ∈ M.carrier := by
      rw [ZFSet.insert_eq]
      exact union_pair_mem M (singleton_mem M (b.realize (Sum.elim v xs)).2)
        (b.realize (Sum.elim v xs)).2
    exact ⟨⟨⟨hsM, h.1⟩, h.2.1⟩, h.2.2⟩

theorem realize_multiplicationAt (O a b c : SetFormula.Term α n) :
    (SetFormula.multiplicationAt O a b c).Realize v xs ↔
      ∃ F : M.carrier, MulApproxOn M.carrier (O.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 F.1 ∧
        ZFSet.pair (b.realize (Sum.elim v xs)).1 (c.realize (Sum.elim v xs)).1 ∈ F.1 := by
  simp [SetFormula.multiplicationAt, realize_mulApproxAt,
    Architecture.realize_pairMem M.transitive M.pair_mem]

/-- On standard finite ordinals, `multiplicationAt` computes exactly ordinary
natural-number multiplication. -/
theorem realize_multiplicationAt_nat (O A B C : SetFormula.Term α n) (a b : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a)
    (hB : (B.realize (Sum.elim v xs)).1 = natZ b) :
    (SetFormula.multiplicationAt O A B C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (a * b) := by
  rw [realize_multiplicationAt]
  simp only [hO, hA, hB]
  constructor
  · rintro ⟨F, ⟨sb, hsb, hfunc, hzero, hstep⟩, hread⟩
    have hval : ∀ k : ℕ, k ≤ b → ZFSet.pair (natZ k) (natZ (a * k)) ∈ F.1 := by
      intro k
      induction k with
      | zero =>
          intro hk
          simpa [natZ_zero] using hzero
      | succ k ih =>
          intro hkb
          have hklt : k < b := by omega
          have hprev := ih (by omega)
          let kc : M.carrier := ⟨natZ k, M.transitive M.omega_mem (natZ_mem_omega k)⟩
          let qc : M.carrier := ⟨natZ (a * k),
            M.transitive M.omega_mem (natZ_mem_omega (a * k))⟩
          let skc : M.carrier := ⟨natZ (k + 1),
            M.transitive M.omega_mem (natZ_mem_omega (k + 1))⟩
          let rc : M.carrier := ⟨natZ (a * (k + 1)),
            M.transitive M.omega_mem (natZ_mem_omega (a * (k + 1)))⟩
          have hadd : AdditionOn M.carrier ZFSet.omega qc.1 (natZ a) rc.1 := by
            rw [additionOn_nat_iff]
            change natZ (a * (k + 1)) = natZ (a * k + a)
            rw [Nat.mul_succ]
          exact hstep kc qc skc rc (natZ_mem_natZ_iff.mpr hklt) hprev
            (natZ_succ k).symm hadd
    have hb := hval b (Nat.le_refl b)
    exact (isFunc_value_unique hfunc hb hread).symm
  · intro hC
    let vals : Fin (b + 1) → ZFSet.omega := fun i =>
      ⟨natZ (a * i.1), natZ_mem_omega (a * i.1)⟩
    let F : M.carrier := ⟨tupleCode vals, tupleCode_mem M M.omega_mem vals⟩
    have hF : ZFSet.IsFunc (natZ (b + 1)) ZFSet.omega F.1 := isFunc_tupleCode vals
    have hzero : ZFSet.pair ∅ ∅ ∈ F.1 := by
      let i : Fin (b + 1) := ⟨0, Nat.zero_lt_succ b⟩
      change ZFSet.pair ∅ ∅ ∈ tupleCode vals
      rw [← natZ_zero]
      apply (pair_mem_tupleCode_iff vals).mpr
      refine ⟨i, rfl, ?_⟩
      simp only [i, vals, Nat.mul_zero]
    have hstep : MulStepOn M.carrier ZFSet.omega (natZ a) (natZ b) F.1 := by
      intro k q sk r hkb hread hsk hadd
      obtain ⟨i, hx, hy⟩ := (pair_mem_tupleCode_iff vals).mp hread
      have hi : i.1 < b := by
        apply natZ_mem_natZ_iff.mp
        rwa [← hx]
      let i1 : Fin (b + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      have hr : r.1 = natZ (a * (i.1 + 1)) := by
        change q.1 = natZ (a * i.1) at hy
        rw [hy, additionOn_nat_iff] at hadd
        rw [hadd, Nat.mul_succ]
      apply (pair_mem_tupleCode_iff vals).mpr
      refine ⟨i1, ?_, ?_⟩
      · calc
          sk.1 = insert k.1 k.1 := hsk
          _ = insert (natZ i.1) (natZ i.1) := by rw [hx]
          _ = natZ (i.1 + 1) := (natZ_succ i.1).symm
          _ = natZ i1.1 := rfl
      · exact hr
    refine ⟨F, ⟨natZ (b + 1), natZ_succ b, hF, hzero, hstep⟩, ?_⟩
    have hp := (pair_mem_tupleCode_iff vals).mpr ⟨Fin.last b, rfl, rfl⟩
    rw [hC]
    exact hp

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- The `a < b` branch of the max-square pairing function. -/
def pairCodeLeftAt {α : Type} {n : ℕ} (O A B C : Term α n) :
    setLanguage.BoundedFormula α n :=
  (multiplicationAt (lift O) (lift B) (lift B) (newVar n) ⊓
    additionAt (lift O) (newVar n) (lift A) (lift C)).ex

/-- The `¬ a < b` branch of the max-square pairing function. -/
def pairCodeRightAt {α : Type} {n : ℕ} (O A B C : Term α n) :
    setLanguage.BoundedFormula α n :=
  (multiplicationAt (lift O) (lift A) (lift A) (newVar n) ⊓
    (additionAt (lift2 O) (lift (newVar n)) (lift2 A) (newVar (n + 1)) ⊓
      additionAt (lift2 O) (newVar (n + 1)) (lift2 B) (lift2 C)).ex).ex

/-- First-order graph of `Nat.pair`, with `O` a parameter for `ω`. -/
def natPairAt {α : Type} {n : ℕ} (O A B C : Term α n) :
    setLanguage.BoundedFormula α n :=
  (mem A B ⊓ pairCodeLeftAt O A B C) ⊔
    ((mem A B).not ⊓ pairCodeRightAt O A B C)

end SetFormula

/-- Correctness of the `a < b` pairing branch. -/
theorem realize_pairCodeLeftAt_nat (O A B C : SetFormula.Term α n) (a b : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a)
    (hB : (B.realize (Sum.elim v xs)).1 = natZ b) :
    (SetFormula.pairCodeLeftAt O A B C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (b * b + a) := by
  simp only [SetFormula.pairCodeLeftAt,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  constructor
  · rintro ⟨u, hmul, hadd⟩
    have hu : u.1 = natZ (b * b) := by
      have h := (realize_multiplicationAt_nat (M := M) (v := v)
        (xs := Fin.snoc xs u) (SetFormula.lift O) (SetFormula.lift B)
        (SetFormula.lift B) (SetFormula.newVar n) b b
        (by simpa using hO) (by simpa using hB) (by simpa using hB)).mp hmul
      simpa using h
    have hC := (realize_additionAt_nat (M := M) (v := v)
      (xs := Fin.snoc xs u) (SetFormula.lift O) (SetFormula.newVar n)
      (SetFormula.lift A) (SetFormula.lift C) (b * b) a
      (by simpa using hO) (by simpa using hu) (by simpa using hA)).mp hadd
    simpa using hC
  · intro hC
    let u : M.carrier := ⟨natZ (b * b),
      M.transitive M.omega_mem (natZ_mem_omega (b * b))⟩
    refine ⟨u, ?_, ?_⟩
    · apply (realize_multiplicationAt_nat (M := M) (v := v)
        (xs := Fin.snoc xs u) (SetFormula.lift O) (SetFormula.lift B)
        (SetFormula.lift B) (SetFormula.newVar n) b b
        (by simpa using hO) (by simpa using hB) (by simpa using hB)).mpr
      simp [u]
    · apply (realize_additionAt_nat (M := M) (v := v)
        (xs := Fin.snoc xs u) (SetFormula.lift O) (SetFormula.newVar n)
        (SetFormula.lift A) (SetFormula.lift C) (b * b) a
        (by simpa using hO) (by simp [u]) (by simpa using hA)).mpr
      simpa using hC

/-- Correctness of the `¬ a < b` pairing branch. -/
theorem realize_pairCodeRightAt_nat (O A B C : SetFormula.Term α n) (a b : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a)
    (hB : (B.realize (Sum.elim v xs)).1 = natZ b) :
    (SetFormula.pairCodeRightAt O A B C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (a * a + a + b) := by
  simp only [SetFormula.pairCodeRightAt,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  constructor
  · rintro ⟨u, hmul, w, hadd₁, hadd₂⟩
    have hu : u.1 = natZ (a * a) := by
      have h := (realize_multiplicationAt_nat (M := M) (v := v)
        (xs := Fin.snoc xs u) (SetFormula.lift O) (SetFormula.lift A)
        (SetFormula.lift A) (SetFormula.newVar n) a a
        (by simpa using hO) (by simpa using hA) (by simpa using hA)).mp hmul
      simpa using h
    have hv : w.1 = natZ (a * a + a) := by
      have h := (realize_additionAt_nat (M := M) (v := v)
        (xs := Fin.snoc (Fin.snoc xs u) w) (SetFormula.lift2 O)
        (SetFormula.lift (SetFormula.newVar n)) (SetFormula.lift2 A)
        (SetFormula.newVar (n + 1)) (a * a) a
        (by simpa [SetFormula.lift2] using hO) (by simpa using hu)
        (by simpa [SetFormula.lift2] using hA)).mp hadd₁
      simpa using h
    have hC := (realize_additionAt_nat (M := M) (v := v)
      (xs := Fin.snoc (Fin.snoc xs u) w) (SetFormula.lift2 O)
      (SetFormula.newVar (n + 1)) (SetFormula.lift2 B) (SetFormula.lift2 C)
      (a * a + a) b (by simpa [SetFormula.lift2] using hO) (by simpa using hv)
      (by simpa [SetFormula.lift2] using hB)).mp hadd₂
    simpa [SetFormula.lift2] using hC
  · intro hC
    let u : M.carrier := ⟨natZ (a * a),
      M.transitive M.omega_mem (natZ_mem_omega (a * a))⟩
    let w : M.carrier := ⟨natZ (a * a + a),
      M.transitive M.omega_mem (natZ_mem_omega (a * a + a))⟩
    refine ⟨u, ?_, w, ?_, ?_⟩
    · apply (realize_multiplicationAt_nat (M := M) (v := v)
        (xs := Fin.snoc xs u) (SetFormula.lift O) (SetFormula.lift A)
        (SetFormula.lift A) (SetFormula.newVar n) a a
        (by simpa using hO) (by simpa using hA) (by simpa using hA)).mpr
      simp [u]
    · apply (realize_additionAt_nat (M := M) (v := v)
        (xs := Fin.snoc (Fin.snoc xs u) w) (SetFormula.lift2 O)
        (SetFormula.lift (SetFormula.newVar n)) (SetFormula.lift2 A)
        (SetFormula.newVar (n + 1)) (a * a) a
        (by simpa [SetFormula.lift2] using hO) (by simp [u])
        (by simpa [SetFormula.lift2] using hA)).mpr
      simp [w]
    · apply (realize_additionAt_nat (M := M) (v := v)
        (xs := Fin.snoc (Fin.snoc xs u) w) (SetFormula.lift2 O)
        (SetFormula.newVar (n + 1)) (SetFormula.lift2 B) (SetFormula.lift2 C)
        (a * a + a) b (by simpa [SetFormula.lift2] using hO) (by simp [w])
        (by simpa [SetFormula.lift2] using hB)).mpr
      simpa [SetFormula.lift2] using hC

/-- The formula `natPairAt` computes exactly the library pairing function on
standard finite ordinals. -/
theorem realize_natPairAt_nat (O A B C : SetFormula.Term α n) (a b : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a)
    (hB : (B.realize (Sum.elim v xs)).1 = natZ b) :
    (SetFormula.natPairAt O A B C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (Nat.pair a b) := by
  simp only [SetFormula.natPairAt, FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not,
    SetFormula.realize_mem, hA, hB, natZ_mem_natZ_iff,
    realize_pairCodeLeftAt_nat O A B C a b hO hA hB,
    realize_pairCodeRightAt_nat O A B C a b hO hA hB]
  by_cases h : a < b
  · simp [Nat.pair, h]
  · simp [Nat.pair, h]

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Graph of the S-expression numeral leaf `Nat.pair 0 a`. -/
def sNatAt {α : Type} {n : ℕ} (O A C : Term α n) :
    setLanguage.BoundedFormula α n :=
  (ZFCCohenLevy.SetFormula.emptyAt (newVar n) ⊓
    natPairAt (lift O) (newVar n) (lift A) (lift C)).ex

/-- Graph of the S-expression cons node `Nat.pair (a+1) b`. -/
def sConsAt {α : Type} {n : ℕ} (O A B C : Term α n) :
    setLanguage.BoundedFormula α n :=
  (succAt (lift A) (newVar n) ⊓
    natPairAt (lift O) (newVar n) (lift B) (lift C)).ex

end SetFormula

/-- Correctness of the S-expression numeral-leaf graph. -/
theorem realize_sNatAt_nat (O A C : SetFormula.Term α n) (a : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a) :
    (SetFormula.sNatAt O A C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (Nat.pair 0 a) := by
  simp only [SetFormula.sNatAt, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCCohenLevy.realize_emptyAt, SetFormula.realize_newVar]
  constructor
  · rintro ⟨z, hz, hpair⟩
    have hz0 : z.1 = ∅ := by
      apply ZFSet.ext
      intro w
      constructor
      · intro hw
        exact False.elim (hz ⟨w, M.transitive z.2 hw⟩ hw)
      · intro hw
        exact False.elim (ZFSet.notMem_empty w hw)
    have hC := (realize_natPairAt_nat (M := M) (v := v) (xs := Fin.snoc xs z)
      (SetFormula.lift O) (SetFormula.newVar n) (SetFormula.lift A)
      (SetFormula.lift C) 0 a (by simpa using hO) (by simp [hz0, natZ_zero])
      (by simpa using hA)).mp hpair
    simpa using hC
  · intro hC
    let z : M.carrier := ⟨∅, empty_mem M⟩
    refine ⟨z, ?_, ?_⟩
    · intro w hw
      exact ZFSet.notMem_empty w.1 hw
    · apply (realize_natPairAt_nat (M := M) (v := v) (xs := Fin.snoc xs z)
        (SetFormula.lift O) (SetFormula.newVar n) (SetFormula.lift A)
        (SetFormula.lift C) 0 a (by simpa using hO)
        (by simp [z, natZ_zero]) (by simpa using hA)).mpr
      simpa using hC

/-- Correctness of the S-expression cons-node graph. -/
theorem realize_sConsAt_nat (O A B C : SetFormula.Term α n) (a b : ℕ)
    (hO : (O.realize (Sum.elim v xs)).1 = ZFSet.omega)
    (hA : (A.realize (Sum.elim v xs)).1 = natZ a)
    (hB : (B.realize (Sum.elim v xs)).1 = natZ b) :
    (SetFormula.sConsAt O A B C).Realize v xs ↔
      (C.realize (Sum.elim v xs)).1 = natZ (Nat.pair (a + 1) b) := by
  simp only [SetFormula.sConsAt, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_succAt,
    SetFormula.realize_newVar, SetFormula.realize_lift]
  constructor
  · rintro ⟨s, hs, hpair⟩
    have hs' : s.1 = natZ (a + 1) := by
      rw [hs, hA, natZ_succ]
    have hC := (realize_natPairAt_nat (M := M) (v := v) (xs := Fin.snoc xs s)
      (SetFormula.lift O) (SetFormula.newVar n) (SetFormula.lift B)
      (SetFormula.lift C) (a + 1) b (by simpa using hO) (by simpa using hs')
      (by simpa using hB)).mp hpair
    simpa using hC
  · intro hC
    let s : M.carrier := ⟨natZ (a + 1),
      M.transitive M.omega_mem (natZ_mem_omega (a + 1))⟩
    refine ⟨s, ?_, ?_⟩
    · rw [hA]
      change natZ (a + 1) = insert (natZ a) (natZ a)
      exact natZ_succ a
    · apply (realize_natPairAt_nat (M := M) (v := v) (xs := Fin.snoc xs s)
        (SetFormula.lift O) (SetFormula.newVar n) (SetFormula.lift B)
        (SetFormula.lift C) (a + 1) b (by simpa using hO) (by simp [s])
        (by simpa using hB)).mpr
      simpa using hC

#print axioms realize_additionAt_nat
#print axioms additionOn_nat_iff
#print axioms realize_multiplicationAt_nat
#print axioms realize_natPairAt_nat
#print axioms realize_sNatAt_nat
#print axioms realize_sConsAt_nat

end Semantics

end HamkinsLoweUnconditional.Constructibility.DirectSatisfaction

namespace HamkinsLoweUnconditional.Constructibility.EncodingAudit

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

/-- Numeral leaf in the derived `Encodable` S-expression code. -/
def sNatCode (n : ℕ) : ℕ := Nat.pair 0 n

/-- Cons node in the derived `Encodable` S-expression code. -/
def sConsCode (a b : ℕ) : ℕ := Nat.pair (a + 1) b

/-- Explicit arithmetic form of the derived `RawTerm` encoding. -/
def rawTermArithmeticCode : RawTerm → ℕ
  | .param i => sConsCode (sNatCode 0)
      (sConsCode (sNatCode i) (sNatCode 0))
  | .bvar i => sConsCode (sNatCode 1)
      (sConsCode (sNatCode i) (sNatCode 0))

/-- Explicit arithmetic form of the derived `RawFormula` encoding. Recursive
subformulas are cons children; terms are encoded leaves. -/
def rawFormulaArithmeticCode : RawFormula → ℕ
  | .falsum => sConsCode (sNatCode 0) (sNatCode 0)
  | .equal s t => sConsCode (sNatCode 1)
      (sConsCode (sNatCode (rawTermArithmeticCode s))
        (sConsCode (sNatCode (rawTermArithmeticCode t)) (sNatCode 0)))
  | .mem s t => sConsCode (sNatCode 2)
      (sConsCode (sNatCode (rawTermArithmeticCode s))
        (sConsCode (sNatCode (rawTermArithmeticCode t)) (sNatCode 0)))
  | .imp φ ψ => sConsCode (sNatCode 3)
      (sConsCode (rawFormulaArithmeticCode φ)
        (sConsCode (rawFormulaArithmeticCode ψ) (sNatCode 0)))
  | .all φ => sConsCode (sNatCode 4)
      (sConsCode (rawFormulaArithmeticCode φ) (sNatCode 0))

theorem encode_rawTerm_eq_arithmetic (t : RawTerm) :
    Encodable.encode t = rawTermArithmeticCode t := by
  cases t <;> rfl

theorem encode_rawFormula_eq_arithmetic : ∀ φ : RawFormula,
    Encodable.encode φ = rawFormulaArithmeticCode φ
  | .falsum => rfl
  | .equal s t => by
      change sConsCode (sNatCode 1)
        (sConsCode (sNatCode (Encodable.encode s))
          (sConsCode (sNatCode (Encodable.encode t)) (sNatCode 0))) = _
      rw [encode_rawTerm_eq_arithmetic s, encode_rawTerm_eq_arithmetic t]
      rfl
  | .mem s t => by
      change sConsCode (sNatCode 2)
        (sConsCode (sNatCode (Encodable.encode s))
          (sConsCode (sNatCode (Encodable.encode t)) (sNatCode 0))) = _
      rw [encode_rawTerm_eq_arithmetic s, encode_rawTerm_eq_arithmetic t]
      rfl
  | .imp φ ψ => by
      change sConsCode (sNatCode 3)
        (sConsCode (Encodable.encode φ)
          (sConsCode (Encodable.encode ψ) (sNatCode 0))) = _
      rw [encode_rawFormula_eq_arithmetic φ, encode_rawFormula_eq_arithmetic ψ]
      rfl
  | .all φ => by
      change sConsCode (sNatCode 4)
        (sConsCode (Encodable.encode φ) (sNatCode 0)) = _
      rw [encode_rawFormula_eq_arithmetic φ]
      rfl

theorem rawTermArithmeticCode_injective :
    Function.Injective rawTermArithmeticCode := by
  intro s t h
  apply Encodable.encode_injective (α := RawTerm)
  simpa only [encode_rawTerm_eq_arithmetic] using h

theorem rawFormulaArithmeticCode_injective :
    Function.Injective rawFormulaArithmeticCode := by
  intro φ ψ h
  apply Encodable.encode_injective (α := RawFormula)
  simpa only [encode_rawFormula_eq_arithmetic] using h

/-- The exact numerical content of `formulaCode`, with no opaque derived
`Encodable` instance left in the recursive arithmetic obligation. -/
theorem formulaCode_eq_arithmetic {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1) :
    formulaCode.{u} φ = natZ (Nat.pair m (rawFormulaArithmeticCode (rawCode φ))) := by
  rw [formulaCode, Encodable.encode_prod_val, encode_rawFormula_eq_arithmetic]
  rfl

/-- A numeral known to be a formula code has the expected two arithmetic
`unpair` components. -/
theorem unpair_of_formulaCode_eq {m : ℕ} {c : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1)
    (h : formulaCode.{u} φ = natZ c) :
    Nat.unpair c = (m, rawFormulaArithmeticCode (rawCode φ)) := by
  have hc : Nat.pair m (rawFormulaArithmeticCode (rawCode φ)) = c := by
    apply natZ_injective
    rwa [← formulaCode_eq_arithmetic]
  rw [← hc, Nat.unpair_pair]

/-- Numerical S-expressions which are well-scoped raw terms. Unlike a
backwards decoder, this predicate uses only the forward `Nat.pair` equations. -/
inductive ScopedTermCode (m n : ℕ) : ℕ → Prop
  | param {i : ℕ} (hi : i < m) : ScopedTermCode m n (rawTermArithmeticCode (.param i))
  | bvar {i : ℕ} (hi : i < n) : ScopedTermCode m n (rawTermArithmeticCode (.bvar i))

/-- Numerical S-expressions which are well-scoped raw formulas. The `all`
clause increments the bounded-variable arity exactly as `BoundedFormula.all`
does. -/
inductive ScopedFormulaCode : ℕ → ℕ → ℕ → Prop
  | falsum {m n : ℕ} : ScopedFormulaCode m n (rawFormulaArithmeticCode .falsum)
  | equal {m n s t : ℕ} : ScopedTermCode m n s → ScopedTermCode m n t →
      ScopedFormulaCode m n (sConsCode (sNatCode 1)
        (sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0))))
  | mem {m n s t : ℕ} : ScopedTermCode m n s → ScopedTermCode m n t →
      ScopedFormulaCode m n (sConsCode (sNatCode 2)
        (sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0))))
  | imp {m n φ ψ : ℕ} : ScopedFormulaCode m n φ → ScopedFormulaCode m n ψ →
      ScopedFormulaCode m n (sConsCode (sNatCode 3)
        (sConsCode φ (sConsCode ψ (sNatCode 0))))
  | all {m n φ : ℕ} : ScopedFormulaCode m (n + 1) φ →
      ScopedFormulaCode m n (sConsCode (sNatCode 4)
        (sConsCode φ (sNatCode 0)))

/-- Well-scoped numerical term codes are exactly codes of bounded terms. -/
theorem scopedTermCode_iff_exists {m n c : ℕ} :
    ScopedTermCode m n c ↔ ∃ t : SetFormula.Term (Fin m) n,
      c = rawTermArithmeticCode (termCode t) := by
  constructor
  · intro h
    induction h with
    | param hi => exact ⟨SetFormula.param ⟨_ , hi⟩, rfl⟩
    | bvar hi => exact ⟨SetFormula.bvar ⟨_ , hi⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | var i =>
        cases i with
        | inl i => exact ScopedTermCode.param i.2
        | inr i => exact ScopedTermCode.bvar i.2
    | func f ts ih => exact Empty.elim f

/-- Well-scoped numerical formula codes are exactly codes of bounded
formulas, including all variable-bound checks. -/
theorem scopedFormulaCode_iff_exists {m n c : ℕ} :
    ScopedFormulaCode m n c ↔ ∃ φ : setLanguage.BoundedFormula (Fin m) n,
      c = rawFormulaArithmeticCode (rawCode φ) := by
  constructor
  · intro h
    induction h with
    | falsum => exact ⟨.falsum, rfl⟩
    | equal hs ht =>
        obtain ⟨s, rfl⟩ := scopedTermCode_iff_exists.mp hs
        obtain ⟨t, rfl⟩ := scopedTermCode_iff_exists.mp ht
        exact ⟨.equal s t, rfl⟩
    | mem hs ht =>
        obtain ⟨s, rfl⟩ := scopedTermCode_iff_exists.mp hs
        obtain ⟨t, rfl⟩ := scopedTermCode_iff_exists.mp ht
        exact ⟨SetFormula.mem s t, rfl⟩
    | imp ha hb iha ihb =>
        obtain ⟨φ, rfl⟩ := iha
        obtain ⟨ψ, rfl⟩ := ihb
        exact ⟨FirstOrder.Language.BoundedFormula.imp φ ψ, rfl⟩
    | all ha iha =>
        obtain ⟨φ, rfl⟩ := iha
        exact ⟨FirstOrder.Language.BoundedFormula.all φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    induction φ with
    | falsum => exact ScopedFormulaCode.falsum
    | equal s t =>
        exact ScopedFormulaCode.equal
          (scopedTermCode_iff_exists.mpr ⟨s, rfl⟩)
          (scopedTermCode_iff_exists.mpr ⟨t, rfl⟩)
    | rel R ts =>
        cases R
        exact ScopedFormulaCode.mem
          (scopedTermCode_iff_exists.mpr ⟨ts 0, rfl⟩)
          (scopedTermCode_iff_exists.mpr ⟨ts 1, rfl⟩)
    | imp φ ψ ihφ ihψ => exact ScopedFormulaCode.imp ihφ ihψ
    | all φ ih => exact ScopedFormulaCode.all ih

/-- The numerical range of unary formula codes, before the tuple component is
considered. -/
def IsUnaryFormulaNumber (c : ℕ) : Prop :=
  ∃ m r : ℕ, c = Nat.pair m r ∧ ScopedFormulaCode m 1 r

/-- Exact arithmetic characterization of numerals occurring as `formulaCode`. -/
theorem isUnaryFormulaNumber_iff {c : ℕ} :
    IsUnaryFormulaNumber c ↔ ∃ (m : ℕ)
      (φ : setLanguage.BoundedFormula (Fin m) 1), natZ.{u} c = formulaCode φ := by
  constructor
  · rintro ⟨m, r, rfl, hr⟩
    obtain ⟨φ, rfl⟩ := scopedFormulaCode_iff_exists.mp hr
    exact ⟨m, φ, by rw [formulaCode_eq_arithmetic]⟩
  · rintro ⟨m, φ, h⟩
    have hc : c = Nat.pair m (rawFormulaArithmeticCode (rawCode φ)) := by
      apply natZ_injective
      rw [h, formulaCode_eq_arithmetic]
    refine ⟨m, _, hc, ?_⟩
    exact scopedFormulaCode_iff_exists.mpr ⟨φ, rfl⟩

example : rawFormulaArithmeticCode .falsum = 2 := rfl
example : rawFormulaArithmeticCode (.imp .falsum .falsum) = 21619 := rfl

/-- Non-vacuity: a genuinely scoped term is accepted. -/
example : ScopedTermCode 1 0 (rawTermArithmeticCode (.param 0)) :=
  ScopedTermCode.param Nat.zero_lt_one

/-- Counterexample to an unscoped certificate: at arity `(0,0)` there is no
bounded term, so the raw `bvar 0` code is rejected. -/
example : ¬ ScopedTermCode 0 0 (rawTermArithmeticCode (.bvar 0)) := by
  intro h
  obtain ⟨t, _ht⟩ := scopedTermCode_iff_exists.mp h
  cases t with
  | var i =>
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => exact Fin.elim0 i
  | func f ts => exact Empty.elim f

#print axioms encode_rawTerm_eq_arithmetic
#print axioms encode_rawFormula_eq_arithmetic
#print axioms rawTermArithmeticCode_injective
#print axioms rawFormulaArithmeticCode_injective
#print axioms formulaCode_eq_arithmetic
#print axioms unpair_of_formulaCode_eq
#print axioms scopedTermCode_iff_exists
#print axioms scopedFormulaCode_iff_exists
#print axioms isUnaryFormulaNumber_iff

end HamkinsLoweUnconditional.Constructibility.EncodingAudit

namespace HamkinsLoweUnconditional.Constructibility.SatisfactionAudit

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

/-- One representative suffices: the universal quantifier over all coded
representations in `CodedSatisfaction` can be eliminated by code injectivity.
This is an exact semantic restatement, not a weaker definition. -/
theorem codedSatisfaction_iff_exists_representative {W c t x : ZFSet.{u}} :
    CodedSatisfaction W c t x ↔
      ∃ a : CodedAssignment W,
        c = formulaCode a.formula ∧ t = tupleCode a.params ∧
          ∀ hx : x ∈ W, UnaryRealize (W : Set ZFSet.{u})
            a.formula a.params ⟨x, hx⟩ := by
  constructor
  · rintro ⟨⟨a, hc, ht⟩, hsat⟩
    exact ⟨a, hc, ht, hsat a hc ht⟩
  · rintro ⟨a, hc, ht, ha⟩
    refine ⟨⟨a, hc, ht⟩, ?_⟩
    intro b hbc hbt hx
    have hba : b = a := codedAssignment_eq_of_code_eq b a
      (hbc.symm.trans hc) (hbt.symm.trans ht)
    subst b
    exact ha hx

/-- In particular, validity of the code is all that is required at a point
outside `W`; the dummy evaluation `x = W` uses precisely this branch. -/
theorem codedSatisfaction_of_not_mem {W c t x : ZFSet.{u}}
    (hvalid : CodedTuple W c t) (hx : x ∉ W) :
    CodedSatisfaction W c t x := by
  refine ⟨hvalid, ?_⟩
  intro a _hc _ht hxW
  exact False.elim (hx hxW)

/-- The unique value of an exact finite-domain graph. -/
noncomputable def tupleGraphValue {W t : ZFSet.{u}} {m : ℕ}
    (hf : ZFSet.IsFunc (natZ m) W t) (j : Fin m) : W :=
  ⟨Classical.choose (hf.2 (natZ j.1) (natZ_mem_natZ_iff.mpr j.2)),
    (ZFSet.pair_mem_prod.mp (hf.1
      (Classical.choose_spec (hf.2 (natZ j.1)
        (natZ_mem_natZ_iff.mpr j.2))).1)).2⟩

theorem pair_tupleGraphValue_mem {W t : ZFSet.{u}} {m : ℕ}
    (hf : ZFSet.IsFunc (natZ m) W t) (j : Fin m) :
    ZFSet.pair (natZ j.1) (tupleGraphValue hf j).1 ∈ t :=
  (Classical.choose_spec (hf.2 (natZ j.1)
    (natZ_mem_natZ_iff.mpr j.2))).1

theorem eq_tupleGraphValue {W t : ZFSet.{u}} {m : ℕ}
    (hf : ZFSet.IsFunc (natZ m) W t) (j : Fin m) {y : ZFSet.{u}}
    (hy : ZFSet.pair (natZ j.1) y ∈ t) : y = (tupleGraphValue hf j).1 :=
  (Classical.choose_spec (hf.2 (natZ j.1)
    (natZ_mem_natZ_iff.mpr j.2))).2 y hy

/-- Every exact finite-domain graph is literally the tuple graph of its
pointwise values. -/
theorem tupleCode_graphValue {W t : ZFSet.{u}} {m : ℕ}
    (hf : ZFSet.IsFunc (natZ m) W t) : t = tupleCode (tupleGraphValue hf) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
    obtain ⟨j, hj, rfl⟩ := mem_natZ_iff.mp hx
    let j' : Fin m := ⟨j, hj⟩
    have hy' : y = (tupleGraphValue hf j').1 := eq_tupleGraphValue hf j' hz
    rw [hy']
    exact (pair_mem_tupleCode_iff (tupleGraphValue hf)).mpr ⟨j', rfl, rfl⟩
  · intro hz
    obtain ⟨x, _hx, y, _hy, rfl, j, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
    exact pair_tupleGraphValue_mem hf j

/-- A coded tuple can be described using only formula-code existence and the
exact graph-functionality predicate; no literal `pairSep` remains. -/
def CodedTupleGraph (W c t : ZFSet.{u}) : Prop :=
  ∃ (m : ℕ) (φ : setLanguage.BoundedFormula (Fin m) 1),
    c = formulaCode φ ∧ ZFSet.IsFunc (natZ m) W t

theorem codedTuple_iff_graph {W c t : ZFSet.{u}} :
    CodedTuple W c t ↔ CodedTupleGraph W c t := by
  constructor
  · rintro ⟨⟨m, φ, v⟩, rfl, rfl⟩
    exact ⟨m, φ, rfl, isFunc_tupleCode v⟩
  · rintro ⟨m, φ, rfl, hf⟩
    exact ⟨⟨m, φ, tupleGraphValue hf⟩, rfl, tupleCode_graphValue hf⟩

/-- At the dummy point `x = W`, coded satisfaction is exactly code validity. -/
theorem codedSatisfaction_self_iff {W c t : ZFSet.{u}} :
    CodedSatisfaction W c t W ↔ CodedTuple W c t := by
  constructor
  · exact And.left
  · intro hvalid
    exact codedSatisfaction_of_not_mem hvalid (ZFSet.mem_irrefl W)

/-- Invalid codes satisfy nothing, including at points outside `W`. -/
theorem not_codedSatisfaction_of_not_codedTuple {W c t x : ZFSet.{u}}
    (h : ¬ CodedTuple W c t) : ¬ CodedSatisfaction W c t x :=
  fun hs => h hs.1

/-- The actual formula-code reduction is the derived `Encodable` instance;
these examples make explicit that it is not a small constructor-tag code. -/
example : Encodable.encode RawFormula.falsum = 2 := rfl
example : Encodable.encode (RawFormula.imp .falsum .falsum) = 21619 := rfl

#print axioms codedSatisfaction_iff_exists_representative
#print axioms codedSatisfaction_of_not_mem
#print axioms tupleCode_graphValue
#print axioms codedTuple_iff_graph
#print axioms codedSatisfaction_self_iff
#print axioms not_codedSatisfaction_of_not_codedTuple

end HamkinsLoweUnconditional.Constructibility.SatisfactionAudit

namespace SatisfactionExtraction

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open HamkinsLoweUnconditional.Constructibility

universe u

/-- Evaluate a raw term in a finite assignment.  Ill-scoped variables make the
term undefined; this is never encountered for `termCode`. -/
def rawTermValue {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) : RawTerm → Option C
  | .param i => if h : i < m then some (v ⟨i, h⟩) else none
  | .bvar i => if h : i < n then some (xs ⟨i, h⟩) else none

@[simp] theorem rawTermValue_termCode {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (t : SetFormula.Term (Fin m) n) :
    let _ := carrierStructure C
    rawTermValue v xs (termCode t) = some (t.realize (Sum.elim v xs)) := by
  let _ := carrierStructure C
  induction t with
  | var i =>
      cases i with
      | inl i => simp [rawTermValue, termCode, i.2]
      | inr i => simp [rawTermValue, termCode, i.2]
  | func f ts ih => exact Empty.elim f

/-- The Tarski clauses for raw formulas, with finite static and bounded
assignments.  The quantifier clause is exactly `Fin.snoc`, so no external
assignment-update convention is needed. -/
def rawRealize {C : Set ZFSet.{u}} {m : ℕ} {n : ℕ}
    (φ : RawFormula) (v : Fin m → C) (xs : Fin n → C) : Prop :=
  let _ := carrierStructure C
  match φ with
  | .falsum => False
  | .equal s t =>
      match rawTermValue v xs s, rawTermValue v xs t with
      | some a, some b => a = b
      | _, _ => False
  | .mem s t =>
      match rawTermValue v xs s, rawTermValue v xs t with
      | some a, some b => a.1 ∈ b.1
      | _, _ => False
  | .imp φ ψ => rawRealize φ v xs → rawRealize ψ v xs
  | .all φ => ∀ x : C, rawRealize φ v (Fin.snoc xs x)

/-- On codes of actual bounded formulas, the raw Tarski clauses are exactly
Mathlib's full realization semantics. -/
theorem rawRealize_rawCode {C : Set ZFSet.{u}} {m : ℕ} : ∀ {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → C) (xs : Fin n → C),
    let _ := carrierStructure C
    rawRealize (rawCode φ) v xs ↔ φ.Realize v xs := by
  intro n φ
  induction φ with
  | falsum => intro v xs; rfl
  | equal s t =>
      intro v xs
      simp only [rawRealize, rawCode, rawTermValue_termCode]
      rfl
  | rel R ts =>
      cases R
      intro v xs
      simp only [rawRealize, rawCode, rawTermValue_termCode]
      rfl
  | imp φ ψ ihφ ihψ =>
      intro v xs
      simp only [rawRealize, rawCode, ihφ, ihψ,
        FirstOrder.Language.BoundedFormula.realize_imp]
  | all φ ih =>
      intro v xs
      simp only [rawRealize, rawCode, ih,
        FirstOrder.Language.BoundedFormula.realize_all]

/-- Unary form of `rawRealize_rawCode`, matching coded assignments. -/
theorem rawRealize_rawCode_unary {W : Set ZFSet.{u}} {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1)
    (v : Fin m → W) (x : W) :
    rawRealize (rawCode φ) v ![x] ↔ UnaryRealize W φ v x := by
  let _ := carrierStructure W
  exact rawRealize_rawCode φ v ![x]

/-- The semantic relation which the uniform syntax has to decode.  Unlike
`CodedSatisfaction`, this has only one coded-assignment witness. -/
def ExistsCodedRawRealize (W c t x : ZFSet.{u}) : Prop :=
  ∃ a : CodedAssignment W,
    c = formulaCode a.formula ∧ t = tupleCode a.params ∧
      ∀ hx : x ∈ W, rawRealize (rawCode a.formula) a.params ![⟨x, hx⟩]

/-- Code and tuple injectivity reduce the universal representation clause to a
single decoded assignment. -/
theorem codedSatisfaction_iff_exists_codedRawRealize {W c t x : ZFSet.{u}} :
    CodedSatisfaction W c t x ↔
      CodedTuple W c t ∧ (x ∈ W → ExistsCodedRawRealize W c t x) := by
  constructor
  · rintro ⟨hc, hsat⟩
    refine ⟨hc, fun hx => ?_⟩
    obtain ⟨a, hca, hta⟩ := hc
    exact ⟨a, hca, hta, fun hx' =>
      (rawRealize_rawCode_unary a.formula a.params ⟨x, hx'⟩).mpr
        (hsat a hca hta hx')⟩
  · rintro ⟨hc, hroot⟩
    refine ⟨hc, ?_⟩
    intro a hca hta hx
    obtain ⟨b, hcb, htb, hb⟩ := hroot hx
    have hab : a = b := codedAssignment_eq_of_code_eq a b
      (hca.symm.trans hcb) (hta.symm.trans htb)
    subst b
    exact (rawRealize_rawCode_unary a.formula a.params ⟨x, hx⟩).mp (hb hx)

/-- A stronger one-witness formulation: the tuple itself supplies the witness
when `x ∈ W`, and no satisfaction demand is made otherwise. -/
theorem codedSatisfaction_iff_exists_codedAssignment {W c t x : ZFSet.{u}} :
    CodedSatisfaction W c t x ↔
      ∃ a : CodedAssignment W,
        c = formulaCode a.formula ∧ t = tupleCode a.params ∧
          ∀ hx : x ∈ W, UnaryRealize (W : Set ZFSet.{u}) a.formula a.params ⟨x, hx⟩ := by
  constructor
  · rintro ⟨⟨a, hca, hta⟩, hsat⟩
    exact ⟨a, hca, hta, hsat a hca hta⟩
  · rintro ⟨a, hca, hta, ha⟩
    refine ⟨⟨a, hca, hta⟩, ?_⟩
    intro b hcb htb hx
    have hab : b = a := codedAssignment_eq_of_code_eq b a
      (hcb.symm.trans hca) (htb.symm.trans hta)
    subst a
    exact ha hx

/-- The one-witness raw relation already includes coded-tuple validity, so it is
exactly coded satisfaction without a separate dummy-case conjunct. -/
theorem codedSatisfaction_iff_exists_codedRawRealize_direct {W c t x : ZFSet.{u}} :
    CodedSatisfaction W c t x ↔ ExistsCodedRawRealize W c t x := by
  constructor
  · intro h
    obtain ⟨a, hca, hta, ha⟩ := codedSatisfaction_iff_exists_codedAssignment.mp h
    exact ⟨a, hca, hta, fun hx =>
      (rawRealize_rawCode_unary a.formula a.params ⟨x, hx⟩).mpr (ha hx)⟩
  · rintro ⟨a, hca, hta, ha⟩
    apply codedSatisfaction_iff_exists_codedRawRealize.mpr
    refine ⟨⟨a, hca, hta⟩, fun _ => ?_⟩
    exact ⟨a, hca, hta, ha⟩

/-- Exact one-formula interface for Gap A. -/
theorem uniformSatisfactionFormula_of_root (root : FreeFormula 0 4)
    (hroot : ∀ (M : ZFCTransModel.{u}) (W c t x : M.carrier),
      FreeRealize root (fun i => Fin.elim0 i) ![W, c, t, x] ↔
        ExistsCodedRawRealize W.1 c.1 t.1 x.1) :
    UniformSatisfactionFormula.{u} := by
  refine ⟨root, ?_⟩
  intro M W c t x
  exact (hroot M W c t x).trans codedSatisfaction_iff_exists_codedRawRealize_direct.symm

#print axioms codedSatisfaction_iff_exists_codedRawRealize_direct
#print axioms uniformSatisfactionFormula_of_root

/-- At the validity-conferring dummy value `x = W`, coded satisfaction is just
well-formedness of the coded tuple. -/
theorem codedSatisfaction_dummy {W c t : ZFSet.{u}} :
    CodedSatisfaction W c t W ↔ CodedTuple W c t := by
  constructor
  · exact And.left
  · intro hc
    rw [codedSatisfaction_iff_exists_codedRawRealize]
    exact ⟨hc, fun hx => (ZFSet.mem_irrefl W hx).elim⟩

/-- Reindex the relation arguments of a genuine free formula. -/
def reindexFree {m r r' : ℕ} (e : Fin r → Fin r')
    (ψ : FreeFormula m r) : FreeFormula m r' :=
  ψ.relabel (Sum.inl ∘ Sum.map id e)

@[simp] theorem freeRealize_reindexFree {C : Set ZFSet.{u}} {m r r' : ℕ}
    (e : Fin r → Fin r') (ψ : FreeFormula m r)
    (params : Fin m → C) (args : Fin r' → C) :
    FreeRealize (reindexFree e ψ) params args ↔
      FreeRealize ψ params (args ∘ e) := by
  let _ := carrierStructure C
  unfold FreeRealize reindexFree
  rw [FirstOrder.Language.BoundedFormula.realize_relabel]
  simp only [Nat.add_zero, Matrix.empty_eq]
  have h : Sum.elim (Sum.elim params args) (![] : Fin 0 → C) ∘
      (Sum.inl ∘ Sum.map id e) = Sum.elim params (args ∘ e) := by
    funext i
    cases i <;> rfl
  rw [h]

/-- Conjunction of free formulas with the same parameter and argument types. -/
def freeAnd {m r : ℕ} (ψ χ : FreeFormula m r) : FreeFormula m r := ψ ⊓ χ

@[simp] theorem freeRealize_freeAnd {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ χ : FreeFormula m r) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeAnd ψ χ) params args ↔
      FreeRealize ψ params args ∧ FreeRealize χ params args := by
  let _ := carrierStructure C
  unfold FreeRealize freeAnd
  simp only [FirstOrder.Language.BoundedFormula.realize_inf]

/-- Implication of free formulas with the same parameter and argument types. -/
def freeImp {m r : ℕ} (ψ χ : FreeFormula m r) : FreeFormula m r := ψ.imp χ

@[simp] theorem freeRealize_freeImp {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ χ : FreeFormula m r) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeImp ψ χ) params args ↔
      (FreeRealize ψ params args → FreeRealize χ params args) := by
  let _ := carrierStructure C
  unfold FreeRealize freeImp
  simp only [FirstOrder.Language.BoundedFormula.realize_imp]

/-- Variable map which turns the last relation argument into the sole bounded
variable. -/
def existLastVars {m r : ℕ} :
    Fin m ⊕ Fin (r + 1) → (Fin m ⊕ Fin r) ⊕ Fin 1
  | .inl i => .inl (.inl i)
  | .inr j => Fin.lastCases (.inr 0) (fun k => .inl (.inr k)) j

/-- Existentially quantify the last relation argument of a free formula. -/
def freeExistsLast {m r : ℕ} (ψ : FreeFormula m (r + 1)) : FreeFormula m r :=
  (ψ.relabel existLastVars).ex

@[simp] theorem freeRealize_freeExistsLast {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ : FreeFormula m (r + 1)) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeExistsLast ψ) params args ↔
      ∃ a : C, FreeRealize ψ params (Fin.snoc args a) := by
  let _ := carrierStructure C
  unfold FreeRealize freeExistsLast
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_relabel]
  apply exists_congr
  intro a
  simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [Matrix.empty_eq ((Fin.snoc (![] : Fin 0 → C) a) ∘ Fin.natAdd 1)]
  have hsnoc : Fin.snoc (![] : Fin 0 → C) a = ![a] := by
    funext i
    fin_cases i
    rfl
  rw [hsnoc]
  have hvars : Sum.elim (Sum.elim params args) ![a] ∘ existLastVars =
      Sum.elim params (Fin.snoc args a) := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [existLastVars]
        · simp [existLastVars]
  rw [hvars]

/-- Turn every static parameter into an additional relation argument. -/
def allArgsEquiv {m r : ℕ} : (Fin m ⊕ Fin r) ≃ (Fin 0 ⊕ Fin (m + r)) :=
  finSumFinEquiv.trans (Equiv.emptySum (Fin 0) (Fin (m + r))).symm

def freeAllToArgs {m r : ℕ} (ψ : FreeFormula m r) : FreeFormula 0 (m + r) :=
  FirstOrder.Language.BoundedFormula.relabelEquiv allArgsEquiv ψ

@[simp] theorem freeRealize_freeAllToArgs {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ : FreeFormula m r) (args : Fin (m + r) → C) :
    FreeRealize (freeAllToArgs ψ) (fun i => Fin.elim0 i) args ↔
      FreeRealize ψ
        (fun i => args (finSumFinEquiv (Sum.inl i)))
        (fun j => args (finSumFinEquiv (Sum.inr j))) := by
  let _ := carrierStructure C
  unfold FreeRealize freeAllToArgs
  rw [FirstOrder.Language.BoundedFormula.realize_relabelEquiv]
  have h : Sum.elim (fun i : Fin 0 => Fin.elim0 i) args ∘ allArgsEquiv =
      Sum.elim (fun i => args (finSumFinEquiv (Sum.inl i)))
        (fun j => args (finSumFinEquiv (Sum.inr j))) := by
    funext a
    cases a <;> rfl
  rw [h]

/-- Disjunction of free formulas. -/
def freeOr {m r : ℕ} (ψ χ : FreeFormula m r) : FreeFormula m r := ψ ⊔ χ

@[simp] theorem freeRealize_freeOr {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ χ : FreeFormula m r) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeOr ψ χ) params args ↔
      FreeRealize ψ params args ∨ FreeRealize χ params args := by
  let _ := carrierStructure C
  unfold FreeRealize freeOr
  simp only [FirstOrder.Language.BoundedFormula.realize_sup]

/-- Negation of a free formula. -/
def freeNot {m r : ℕ} (ψ : FreeFormula m r) : FreeFormula m r := ψ.not

@[simp] theorem freeRealize_freeNot {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ : FreeFormula m r) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeNot ψ) params args ↔ ¬ FreeRealize ψ params args := by
  let _ := carrierStructure C
  rfl

/-- Variable map which turns argument `i` into the sole bounded variable and
keeps the remaining arguments in their original order. -/
def existAtVars {m r : ℕ} (i : Fin (r + 1)) :
    Fin m ⊕ Fin (r + 1) → (Fin m ⊕ Fin r) ⊕ Fin 1
  | .inl a => .inl (.inl a)
  | .inr j => Fin.succAboveCases i (.inr 0) (fun k => .inl (.inr k)) j

/-- Existentially quantify an arbitrary relation argument. -/
def freeExistsAt {m r : ℕ} (i : Fin (r + 1))
    (ψ : FreeFormula m (r + 1)) : FreeFormula m r :=
  (ψ.relabel (existAtVars i)).ex

@[simp] theorem freeRealize_freeExistsAt {C : Set ZFSet.{u}} {m r : ℕ}
    (i : Fin (r + 1)) (ψ : FreeFormula m (r + 1))
    (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeExistsAt i ψ) params args ↔
      ∃ a : C, FreeRealize ψ params (Fin.succAboveCases i a args) := by
  let _ := carrierStructure C
  unfold FreeRealize freeExistsAt
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_relabel]
  apply exists_congr
  intro a
  simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [Matrix.empty_eq ((Fin.snoc (![] : Fin 0 → C) a) ∘ Fin.natAdd 1)]
  have hsnoc : Fin.snoc (![] : Fin 0 → C) a = ![a] := by
    funext j
    fin_cases j
    rfl
  rw [hsnoc]
  have hvars : Sum.elim (Sum.elim params args) ![a] ∘ existAtVars i =
      Sum.elim params (Fin.succAboveCases i a args) := by
    funext j
    cases j with
    | inl j => rfl
    | inr j =>
        refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · simp [existAtVars]
        · simp [existAtVars]
  rw [hvars]

#print axioms freeRealize_freeAllToArgs
#print axioms freeRealize_freeExistsAt

/-- The ordered-pair entry atom in the context `(x,y,f)`. -/
def pairEntryFree (m : ℕ) : FreeFormula m 3 :=
  ZFCForcingHL.Architecture.pairMem
    (SetFormula.param (Sum.inr (0 : Fin 3)))
    (SetFormula.param (Sum.inr (1 : Fin 3)))
    (SetFormula.param (Sum.inr (2 : Fin 3)))

@[simp] theorem freeRealize_pairEntryFree {M : ZFCTransModel.{u}} {m : ℕ}
    (params : Fin m → M.carrier) (x y f : M.carrier) :
    FreeRealize (pairEntryFree m) params ![x, y, f] ↔
      ZFSet.pair x.1 y.1 ∈ f.1 := by
  let _ := carrierStructure M.carrier
  exact ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem _ _ _

/-- Put the approximant predicate in the context `(x,y,f)`, using only `f`. -/
def recApproxFree {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0) :
    FreeFormula (n + 3) 3 :=
  reindexFree ![2] (InternalRecursion.approxPredicate θ).toFormula

theorem freeRealize_recApproxFree {M : ZFCTransModel.{u}} {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
    (params : Fin (n + 3) → M.carrier) (π : Fin n → M.carrier)
    (hstatic : ∀ i, params (InternalRecursion.staticIdx i) = π i)
    (A B R : M.carrier)
    (hA : params InternalRecursion.domainIdx = A)
    (hB : params InternalRecursion.codomainIdx = B)
    (hR : params InternalRecursion.relationIdx = R)
    (x y f : M.carrier) :
    FreeRealize (recApproxFree θ) params ![x, y, f] ↔
      InternalRecursion.IsRecApprox M.carrier θ π A B R f := by
  let _ := carrierStructure M.carrier
  rw [recApproxFree, freeRealize_reindexFree]
  have h : (![x, y, f] : Fin 3 → M.carrier) ∘ ![2] = ![f] := by
    funext i
    fin_cases i
    rfl
  rw [h, ZFCForcingTruth.freeRealize_toFormula]
  change UnaryRealize M.carrier (InternalRecursion.approxPredicate θ) params f ↔ _
  exact InternalRecursion.unaryRealize_approxPredicate
    M.transitive M.pair_mem hstatic A B R f hA hB hR

/-- Genuine first-order syntax for an entry of the union of all recursion
approximants.  Static parameters are the step parameters followed by the
ambient domain, codomain, and predecessor relation. -/
def recEntryFormula {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0) :
    FreeFormula (n + 3) 2 :=
  freeExistsLast (freeAnd (recApproxFree θ) (pairEntryFree (n + 3)))

@[simp] theorem freeRealize_recEntryFormula {M : ZFCTransModel.{u}} {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
    (params : Fin (n + 3) → M.carrier) (π : Fin n → M.carrier)
    (hstatic : ∀ i, params (InternalRecursion.staticIdx i) = π i)
    (A B R : M.carrier)
    (hA : params InternalRecursion.domainIdx = A)
    (hB : params InternalRecursion.codomainIdx = B)
    (hR : params InternalRecursion.relationIdx = R)
    (x y : M.carrier) :
    FreeRealize (recEntryFormula θ) params ![x, y] ↔
      ZFSet.pair x.1 y.1 ∈ InternalRecursion.recUnion M θ π A B R := by
  rw [recEntryFormula, freeRealize_freeExistsLast,
    InternalRecursion.mem_recUnion_iff M θ π A B R]
  apply exists_congr
  intro f
  rw [ZFCForcingTruth.snoc_double, freeRealize_freeAnd,
    freeRealize_recApproxFree θ params π hstatic A B R hA hB hR,
    freeRealize_pairEntryFree]

#print axioms freeRealize_recEntryFormula

/-- The membership atom `x ∈ W` in the argument context `(W,c,t,x)`. -/
def satisfactionMem : FreeFormula 0 4 :=
  SetFormula.mem (SetFormula.param (Sum.inr (3 : Fin 4)))
    (SetFormula.param (Sum.inr (0 : Fin 4)))

@[simp] theorem freeRealize_satisfactionMem {C : Set ZFSet.{u}}
    (args : Fin 4 → C) :
    FreeRealize satisfactionMem (fun i => Fin.elim0 i) args ↔
      (args 3).1 ∈ (args 0).1 := by
  let _ := carrierStructure C
  rfl

/-- Put a ternary coded-tuple formula in the four-argument satisfaction
context, ignoring the final evaluation point. -/
def tupleInSatisfactionContext (ψ : FreeFormula 0 3) : FreeFormula 0 4 :=
  reindexFree ![0, 1, 2] ψ

@[simp] theorem freeRealize_tupleInSatisfactionContext {C : Set ZFSet.{u}}
    (ψ : FreeFormula 0 3) (W c t x : C) :
    FreeRealize (tupleInSatisfactionContext ψ) (fun i => Fin.elim0 i) ![W, c, t, x] ↔
      FreeRealize ψ (fun i => Fin.elim0 i) ![W, c, t] := by
  rw [tupleInSatisfactionContext, freeRealize_reindexFree]
  have h : (![W, c, t, x] : Fin 4 → C) ∘ ![0, 1, 2] = ![W, c, t] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

/-- Assemble the uniform satisfaction formula from a genuine coded-tuple
recognizer and a genuine raw-root satisfaction formula. -/
def satisfactionFormulaOfComponents (tuple root : FreeFormula 0 4) :
    FreeFormula 0 4 :=
  freeAnd tuple (freeImp satisfactionMem root)

/-- Exact syntax-extraction interface.  The two premises are formulas, not
model-dependent predicates; the conclusion is the original unconditional gap
statement. -/
theorem uniformSatisfactionFormula_of_components
    (tuple3 : FreeFormula 0 3) (root : FreeFormula 0 4)
    (htuple : ∀ (M : ZFCTransModel.{u}) (W c t : M.carrier),
      FreeRealize tuple3 (fun i => Fin.elim0 i) ![W, c, t] ↔
        CodedTuple W.1 c.1 t.1)
    (hroot : ∀ (M : ZFCTransModel.{u}) (W c t x : M.carrier),
      FreeRealize root (fun i => Fin.elim0 i) ![W, c, t, x] ↔
        ExistsCodedRawRealize W.1 c.1 t.1 x.1) :
    UniformSatisfactionFormula.{u} := by
  refine ⟨satisfactionFormulaOfComponents (tupleInSatisfactionContext tuple3) root, ?_⟩
  intro M W c t x
  rw [satisfactionFormulaOfComponents, freeRealize_freeAnd,
    freeRealize_tupleInSatisfactionContext, htuple,
    freeRealize_freeImp, freeRealize_satisfactionMem, hroot]
  exact codedSatisfaction_iff_exists_codedRawRealize.symm

#print axioms freeRealize_freeExistsLast
#print axioms uniformSatisfactionFormula_of_components

#print axioms rawRealize_rawCode
#print axioms codedSatisfaction_iff_exists_codedRawRealize
#print axioms codedSatisfaction_iff_exists_codedAssignment
#print axioms codedSatisfaction_dummy

end SatisfactionExtraction

namespace SatisfactionExtraction.Arithmetic

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open HamkinsLoweUnconditional.Constructibility

universe u

/-- Data selecting the unique predecessor and previous value for addition. -/
def AddData (M : ZFCTransModel.{u}) (R Ω x f w v : M.carrier) : Prop :=
  ZFSet.pair w.1 x.1 ∈ R.1 ∧ ZFSet.pair w.1 v.1 ∈ f.1 ∧
    x.1 = insert w.1 w.1 ∧ v.1 ∈ Ω.1 ∧
      ∀ v' : M.carrier, ZFSet.pair w.1 v'.1 ∈ f.1 → v' = v

/-- The total single-valued recursion step for addition by the static value `b`.
The final branch is only a default outside genuine recursive graphs. -/
def AddStep (M : ZFCTransModel.{u}) (b R Ω x f y : M.carrier) : Prop :=
  (x.1 = ∅ ∧ y = b) ∨
  (∃ w v : M.carrier, AddData M R Ω x f w v ∧ y.1 = insert v.1 v.1) ∨
  (x.1 ≠ ∅ ∧ ¬ (∃ w v : M.carrier, AddData M R Ω x f w v) ∧ y.1 = ∅)

lemma emptyOn_iff_eq_empty {M : ZFCTransModel.{u}} (x : M.carrier) :
    ZFCCohenLevy.EmptyOn M.carrier x.1 ↔ x.1 = ∅ := by
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    exact h ⟨z, M.transitive x.2 hz⟩ hz
  · intro hx z
    rw [hx]
    exact ZFSet.notMem_empty z.1

lemma addData_congr {M : ZFCTransModel.{u}} {R Ω x f g w v : M.carrier}
    (h : ∀ a b : M.carrier, ZFSet.pair a.1 x.1 ∈ R.1 →
      (ZFSet.pair a.1 b.1 ∈ f.1 ↔ ZFSet.pair a.1 b.1 ∈ g.1))
    (hR : ZFSet.pair w.1 x.1 ∈ R.1) :
    AddData M R Ω x f w v ↔ AddData M R Ω x g w v := by
  unfold AddData
  rw [h w v hR]
  apply and_congr_right
  intro _h
  apply and_congr_right
  intro _h
  apply and_congr_right
  intro _h
  apply and_congr_right
  intro _h
  constructor
  · intro hu v' hv'
    exact hu v' ((h w v' hR).mpr hv')
  · intro hu v' hv'
    exact hu v' ((h w v' hR).mp hv')

lemma addData_R_mem {M : ZFCTransModel.{u}} {R Ω x f w v : M.carrier}
    (hR : R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1)
    (h : AddData M R Ω x f w v) : w.1 ∈ x.1 ∧ w.1 ∈ Ω.1 := by
  have hw : ZFSet.pair w.1 x.1 ∈
      ChoiceCheck.CheckRecursion.membershipRelation Ω.1 := by
    rw [← hR]
    exact h.1
  exact ⟨(ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hw).2.2,
    (ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hw).1⟩

lemma addData_R_mem_Ω {M : ZFCTransModel.{u}} {R Ω x f w v : M.carrier}
    (hR : R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1)
    (h : AddData M R Ω x f w v) : w.1 ∈ Ω.1 := by
  have hw : ZFSet.pair w.1 x.1 ∈
      ChoiceCheck.CheckRecursion.membershipRelation Ω.1 := by
    rw [← hR]
    exact h.1
  exact (ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hw).1

lemma addStep_congr {M : ZFCTransModel.{u}} {b R Ω x f g y : M.carrier}
    (h : ∀ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 →
      (ZFSet.pair w.1 v.1 ∈ f.1 ↔ ZFSet.pair w.1 v.1 ∈ g.1)) :
    AddStep M b R Ω x f y ↔ AddStep M b R Ω x g y := by
  have hd (w v : M.carrier) : AddData M R Ω x f w v ↔ AddData M R Ω x g w v := by
    constructor
    · intro hf
      exact (addData_congr h hf.1).mp hf
    · intro hg
      exact (addData_congr h hg.1).mpr hg
  unfold AddStep
  simp_rw [hd]

lemma addStep_unique_semantic {M : ZFCTransModel.{u}} {b R Ω x f y z : M.carrier}
    (hR : R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1)
    (hΩ : Ω.1 = ZFSet.omega)
    (_hy : y.1 ∈ Ω.1) (_hz : z.1 ∈ Ω.1)
    (hy : AddStep M b R Ω x f y) (hz : AddStep M b R Ω x f z) : y = z := by
  have hwΩ {w v : M.carrier} (h : AddData M R Ω x f w v) : w.1 ∈ ZFSet.omega := by
    rw [← hΩ]
    exact addData_R_mem_Ω hR h
  rcases hy with hy | hsy | hy
  · rcases hz with hz | ⟨w₂, v₂, h₂, hz⟩ | hz
    · exact hy.2.trans hz.2.symm
    · have hw := (addData_R_mem hR h₂).1
      rw [hy.1] at hw
      exact (ZFSet.notMem_empty w₂.1 hw).elim
    · exact (hz.1 hy.1).elim
  · obtain ⟨w₁, v₁, h₁, hy⟩ := hsy
    rcases hz with hz | ⟨w₂, v₂, h₂, hz⟩ | hz
    · have hw := (addData_R_mem hR h₁).1
      rw [hz.1] at hw
      exact (ZFSet.notMem_empty w₁.1 hw).elim
    · have hw : w₁ = w₂ := by
        apply Subtype.ext
        exact ZFCCohenLevy.Hartogs.vnSucc_injective
          (hwΩ h₁) (hwΩ h₂) (h₁.2.2.1.symm.trans h₂.2.2.1)
      subst w₂
      have hv : v₁ = v₂ := (h₁.2.2.2.2 v₂ h₂.2.1).symm
      subst v₂
      exact Subtype.ext (hy.trans hz.symm)
    · exact (hz.2.1 ⟨w₁, v₁, h₁⟩).elim
  · rcases hz with hz | ⟨w₂, v₂, h₂, hz⟩ | hz
    · exact (hy.1 hz.1).elim
    · exact (hy.2.1 ⟨w₂, v₂, h₂⟩).elim
    · exact Subtype.ext (hy.2.2.trans hz.2.2.symm)

lemma addStep_total_semantic {M : ZFCTransModel.{u}} (b R Ω : M.carrier)
    (hΩ : Ω.1 = ZFSet.omega) (hb : b.1 ∈ Ω.1) (x f : M.carrier) :
    ∃ y : M.carrier, y.1 ∈ Ω.1 ∧ AddStep M b R Ω x f y := by
  have he : (∅ : ZFSet.{u}) ∈ Ω.1 := by
    rw [hΩ]
    exact ZFSet.omega_zero
  by_cases hx : x.1 = ∅
  · exact ⟨b, hb, Or.inl ⟨hx, rfl⟩⟩
  · by_cases hd : ∃ w v : M.carrier, AddData M R Ω x f w v
    · obtain ⟨w, v, hv⟩ := hd
      have hs : insert v.1 v.1 ∈ Ω.1 := by
        rw [hΩ]
        apply ZFSet.omega_succ
        rw [← hΩ]
        exact hv.2.2.2.1
      exact ⟨⟨insert v.1 v.1, M.transitive Ω.2 hs⟩, hs,
        Or.inr (Or.inl ⟨w, v, hv, rfl⟩)⟩
    · exact ⟨⟨∅, M.transitive Ω.2 he⟩, he,
        Or.inr (Or.inr ⟨hx, hd, rfl⟩)⟩


namespace AddSyntax

open ZFCForcingHL.SetFormula

abbrev Vars := Fin 3 ⊕ Fin 3

def b : Term Vars 0 := param (Sum.inl 0)
def R : Term Vars 0 := param (Sum.inl 1)
def Ω : Term Vars 0 := param (Sum.inl 2)
def x : Term Vars 0 := param (Sum.inr 0)
def f : Term Vars 0 := param (Sum.inr 1)
def y : Term Vars 0 := param (Sum.inr 2)

def lift2 (t : Term Vars 0) : Term Vars 2 := lift (lift t)

/-- Uniqueness of the value at the selected predecessor. -/
def uniquePrevious {α : Type} {n : ℕ} (w v F : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.Architecture.pairMem (lift w) (newVar n) (lift F)).imp
    (eq (newVar n) (lift v))).all

/-- Formula-level counterpart of `AddData`. -/
def dataAt {α : Type} {n : ℕ} (R Ω x F w v : Term α n) :
    setLanguage.BoundedFormula α n :=
  ZFCForcingHL.Architecture.pairMem w x R ⊓
    (ZFCForcingHL.Architecture.pairMem w v F ⊓
      (ZFCCohenLevy.SetFormula.isVNSucc x w ⊓
        (mem v Ω ⊓ uniquePrevious w v F)))

/-- Data body in bounded context `[w,v]`. -/
def dataBody : setLanguage.BoundedFormula Vars 2 :=
  dataAt (lift2 R) (lift2 Ω) (lift2 x) (lift2 f) (bvar 0) (bvar 1)

/-- Existence of a unique predecessor/value pair. -/
def dataExists : setLanguage.BoundedFormula Vars 0 := dataBody.ex.ex

/-- Successor branch, including the successor output. -/
def succBody : setLanguage.BoundedFormula Vars 2 :=
  dataBody ⊓ ZFCCohenLevy.SetFormula.isVNSucc (lift2 y) (bvar 1)

def succExists : setLanguage.BoundedFormula Vars 0 := succBody.ex.ex

/-- The genuine first-order addition recursion step. -/
def step : setLanguage.BoundedFormula Vars 0 :=
  (ZFCCohenLevy.SetFormula.emptyAt x ⊓ eq y b) ⊔
    (succExists ⊔
      ((ZFCCohenLevy.SetFormula.emptyAt x).not ⊓
        (dataExists.not ⊓ ZFCCohenLevy.SetFormula.emptyAt y)))

section Semantics

variable {M : ZFCTransModel.{u}} (b R Ω x F y : M.carrier)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

@[simp] theorem realize_uniquePrevious {α : Type} {n : ℕ}
    {v : α → M.carrier} {xs : Fin n → M.carrier}
    (w z F : Term α n) :
    (uniquePrevious w z F).Realize v xs ↔
      ∀ z' : M.carrier,
        ZFSet.pair (w.realize (Sum.elim v xs)).1 z'.1 ∈
          (F.realize (Sum.elim v xs)).1 → z' = z.realize (Sum.elim v xs) := by
  simp [uniquePrevious,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

@[simp] theorem realize_dataBody (w v : M.carrier) :
    dataBody.Realize (Sum.elim ![b, R, Ω] ![x, F, y]) ![w, v] ↔
      AddData M R Ω x F w v := by
  simp [dataBody, dataAt, lift2, AddSyntax.R, AddSyntax.Ω,
    AddSyntax.x, AddSyntax.f, SetFormula.lift, SetFormula.param, SetFormula.bvar,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem,
    ZFCCohenLevy.realize_isVNSucc M.transitive, AddData]

@[simp] theorem realize_dataExists :
    dataExists.Realize (Sum.elim ![b, R, Ω] ![x, F, y]) ![] ↔
      ∃ w v : M.carrier, AddData M R Ω x F w v := by
  unfold dataExists
  simp only [FirstOrder.Language.BoundedFormula.realize_ex]
  have h₁ (w : M.carrier) : Fin.snoc (![] : Fin 0 → M.carrier) w = ![w] := by
    funext i
    fin_cases i
    rfl
  simp_rw [h₁, ZFCForcingTruth.snoc_single, realize_dataBody]

@[simp] theorem realize_succExists :
    succExists.Realize (Sum.elim ![b, R, Ω] ![x, F, y]) ![] ↔
      ∃ w v : M.carrier, AddData M R Ω x F w v ∧ y.1 = insert v.1 v.1 := by
  unfold succExists
  simp only [FirstOrder.Language.BoundedFormula.realize_ex]
  have h₁ (w : M.carrier) : Fin.snoc (![] : Fin 0 → M.carrier) w = ![w] := by
    funext i
    fin_cases i
    rfl
  simp_rw [h₁, ZFCForcingTruth.snoc_single]
  apply exists_congr
  intro w
  apply exists_congr
  intro v
  simp [succBody, lift2, AddSyntax.y, SetFormula.lift, SetFormula.param,
    SetFormula.bvar,
    ZFCCohenLevy.realize_isVNSucc M.transitive]

@[simp] theorem stepRealize_step :
    InternalRecursion.StepRealize M.carrier step ![b, R, Ω] x F y ↔
      AddStep M b R Ω x F y := by
  simp [InternalRecursion.StepRealize, step, AddSyntax.b, AddSyntax.x, AddSyntax.y,
    ZFCCohenLevy.realize_emptyAt, emptyOn_iff_eq_empty, AddStep]

end Semantics

end AddSyntax

/-- The actual syntax has the intended extensionality property. -/
theorem addStep_extensional (M : ZFCTransModel.{u}) (b R Ω : M.carrier) :
    InternalRecursion.StepExtensional M AddSyntax.step ![b, R, Ω] R := by
  intro x F G y h
  rw [AddSyntax.stepRealize_step, AddSyntax.stepRealize_step]
  exact addStep_congr h

/-- The actual syntax is single-valued on the membership recursion relation. -/
theorem addStep_unique {M : ZFCTransModel.{u}} (b R Ω : M.carrier)
    (hR : R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1)
    (hΩ : Ω.1 = ZFSet.omega) :
    InternalRecursion.StepUnique M AddSyntax.step ![b, R, Ω] Ω := by
  intro x F y z hy hz hy' hz'
  rw [AddSyntax.stepRealize_step] at hy' hz'
  exact addStep_unique_semantic hR hΩ hy hz hy' hz'

/-- The actual syntax is total on `ω`. -/
theorem addStep_total (M : ZFCTransModel.{u}) (b R Ω : M.carrier)
    (hΩ : Ω.1 = ZFSet.omega) (hb : b.1 ∈ Ω.1) :
    InternalRecursion.StepTotal M AddSyntax.step ![b, R, Ω] Ω := by
  intro x F
  obtain ⟨y, hy, hstep⟩ := addStep_total_semantic b R Ω hΩ hb x F
  exact ⟨y, hy, (AddSyntax.stepRealize_step b R Ω x F y).mpr hstep⟩

#print axioms AddSyntax.stepRealize_step
#print axioms addStep_extensional
#print axioms addStep_unique
#print axioms addStep_total


/-- Canonical internal parameters for natural addition. -/
noncomputable def omegaParam (M : ZFCTransModel.{u}) : M.carrier :=
  ⟨ZFSet.omega, M.omega_mem⟩

noncomputable def natParam (M : ZFCTransModel.{u}) (k : ℕ) : M.carrier :=
  ⟨natZ k, M.transitive M.omega_mem (natZ_mem_omega k)⟩

@[simp] lemma omegaParam_val (M : ZFCTransModel.{u}) :
    (omegaParam M).1 = ZFSet.omega := rfl

@[simp] lemma natParam_val (M : ZFCTransModel.{u}) (k : ℕ) :
    (natParam M k).1 = natZ k := rfl

noncomputable def membershipParam (M : ZFCTransModel.{u}) : M.carrier :=
  ⟨ChoiceCheck.CheckRecursion.membershipRelation ZFSet.omega,
    ChoiceCheck.CheckRecursion.membershipRelation_mem M (omegaParam M)⟩

/-- The canonical internal graph of addition by `k`. -/
noncomputable def naturalAdditionGraph (M : ZFCTransModel.{u}) (k : ℕ) : ZFSet.{u} :=
  InternalRecursion.recUnion M AddSyntax.step
    ![natParam M k, membershipParam M, omegaParam M]
    (omegaParam M) (omegaParam M) (membershipParam M)

lemma naturalAddition_isFunc (M : ZFCTransModel.{u}) (k : ℕ) :
    ZFSet.IsFunc ZFSet.omega ZFSet.omega (naturalAdditionGraph M k) := by
  exact InternalRecursion.recUnion_isFunc M AddSyntax.step
    ![natParam M k, membershipParam M, omegaParam M]
    (omegaParam M) (omegaParam M) (membershipParam M)
    (ChoiceCheck.CheckRecursion.membershipRelation_wf M (omegaParam M))
    (addStep_extensional M (natParam M k) (membershipParam M) (omegaParam M))
    (addStep_unique (natParam M k) (membershipParam M) (omegaParam M) rfl rfl)
    (addStep_total M (natParam M k) (membershipParam M) (omegaParam M) rfl
      (natZ_mem_omega k))
    (ChoiceCheck.CheckRecursion.membershipRelation_subset M (omegaParam M))

lemma naturalAddition_recSpec (M : ZFCTransModel.{u}) (k : ℕ) (x y : M.carrier) :
    ZFSet.pair x.1 y.1 ∈ naturalAdditionGraph M k ↔
      x.1 ∈ ZFSet.omega ∧ y.1 ∈ ZFSet.omega ∧
        AddStep M (natParam M k) (membershipParam M) (omegaParam M) x
          ⟨naturalAdditionGraph M k, InternalRecursion.recUnion_mem M AddSyntax.step
            ![natParam M k, membershipParam M, omegaParam M]
            (omegaParam M) (omegaParam M) (membershipParam M)⟩ y := by
  have h := InternalRecursion.recUnion_spec M AddSyntax.step
    ![natParam M k, membershipParam M, omegaParam M]
    (omegaParam M) (omegaParam M) (membershipParam M)
    (ChoiceCheck.CheckRecursion.membershipRelation_wf M (omegaParam M))
    (addStep_extensional M (natParam M k) (membershipParam M) (omegaParam M))
    (addStep_unique (natParam M k) (membershipParam M) (omegaParam M) rfl rfl)
    (addStep_total M (natParam M k) (membershipParam M) (omegaParam M) rfl
      (natZ_mem_omega k))
    (ChoiceCheck.CheckRecursion.membershipRelation_subset M (omegaParam M)) x y
  unfold naturalAdditionGraph
  rw [h]
  constructor
  · rintro ⟨hx, hy, hs⟩
    exact ⟨hx, hy, (AddSyntax.stepRealize_step _ _ _ _ _ _).mp hs⟩
  · rintro ⟨hx, hy, hs⟩
    exact ⟨hx, hy, (AddSyntax.stepRealize_step _ _ _ _ _ _).mpr hs⟩

lemma pair_natZ_naturalAdditionGraph (M : ZFCTransModel.{u}) (k n : ℕ) :
    ZFSet.pair (natZ n) (natZ (n + k)) ∈ naturalAdditionGraph M k := by
  induction n with
  | zero =>
      rw [Nat.zero_add]
      apply (naturalAddition_recSpec M k (natParam M 0) (natParam M k)).mpr
      refine ⟨natZ_mem_omega 0, natZ_mem_omega k, Or.inl ⟨?_, rfl⟩⟩
      exact natZ_zero
  | succ n ih =>
      let x : M.carrier := natParam M (n + 1)
      let y : M.carrier := natParam M (n + 1 + k)
      let w : M.carrier := natParam M n
      let v : M.carrier := natParam M (n + k)
      apply (naturalAddition_recSpec M k x y).mpr
      refine ⟨natZ_mem_omega _, natZ_mem_omega _, Or.inr (Or.inl ⟨w, v, ?_, ?_⟩)⟩
      · refine ⟨?_, ?_, ?_, natZ_mem_omega _, ?_⟩
        · exact ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr
            ⟨natZ_mem_omega n, natZ_mem_omega (n + 1),
              natZ_mem_natZ_iff.mpr (Nat.lt_succ_self n)⟩
        · exact ih
        · exact natZ_succ n
        · intro v' hv'
          obtain ⟨a, ha, huniq⟩ := (naturalAddition_isFunc M k).2 (natZ n)
            (natZ_mem_omega n)
          apply Subtype.ext
          exact (huniq v'.1 hv').trans (huniq (natZ (n + k)) ih).symm
      · change natZ (n + 1 + k) = insert (natZ (n + k)) (natZ (n + k))
        rw [show n + 1 + k = (n + k) + 1 by omega, natZ_succ]

lemma naturalAdditionGraph_spec (M : ZFCTransModel.{u}) (k n : ℕ)
    (y : M.carrier) :
    ZFSet.pair (natZ n) y.1 ∈ naturalAdditionGraph M k ↔ y = natParam M (n + k) := by
  constructor
  · intro hy
    obtain ⟨a, ha, huniq⟩ := (naturalAddition_isFunc M k).2 (natZ n)
      (natZ_mem_omega n)
    apply Subtype.ext
    exact (huniq y.1 hy).trans
      (huniq (natZ (n + k)) (pair_natZ_naturalAdditionGraph M k n)).symm
  · rintro rfl
    exact pair_natZ_naturalAdditionGraph M k n

lemma mem_naturalAdditionGraph_iff (M : ZFCTransModel.{u}) (k : ℕ)
    (x y : M.carrier) :
    ZFSet.pair x.1 y.1 ∈ naturalAdditionGraph M k ↔
      ∃ n : ℕ, x.1 = natZ n ∧ y.1 = natZ (n + k) := by
  constructor
  · intro hxy
    have hx : x.1 ∈ ZFSet.omega := ((naturalAddition_recSpec M k x y).mp hxy).1
    obtain ⟨n, hn⟩ := mem_omega_iff.mp hx
    have hy : y = natParam M (n + k) := by
      apply (naturalAdditionGraph_spec M k n y).mp
      rwa [← hn]
    exact ⟨n, hn, congrArg Subtype.val hy⟩
  · rintro ⟨n, hx, hy⟩
    rw [hx, hy]
    exact pair_natZ_naturalAdditionGraph M k n

/-- A genuine fixed-`k` first-order representation of natural addition. -/
noncomputable def naturalAdditionRep (M : ZFCTransModel.{u}) (k : ℕ) :
    FreeRep M 2 (fun args => ∃ n : ℕ,
      (args 0).1 = natZ n ∧ (args 1).1 = natZ (n + k)) where
  m := 6
  formula := recEntryFormula AddSyntax.step
  params := ![natParam M k, membershipParam M, omegaParam M,
    omegaParam M, omegaParam M, membershipParam M]
  spec := by
    intro args
    have hargs : args = ![args 0, args 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    rw [freeRealize_recEntryFormula AddSyntax.step _
      ![natParam M k, membershipParam M, omegaParam M]
      (by intro i; fin_cases i <;> rfl)
      (omegaParam M) (omegaParam M) (membershipParam M)
      (by rfl) (by rfl) (by rfl)]
    change ZFSet.pair (args 0).1 (args 1).1 ∈ naturalAdditionGraph M k ↔ _
    exact mem_naturalAdditionGraph_iff M k (args 0) (args 1)

#print axioms naturalAdditionGraph_spec
#print axioms mem_naturalAdditionGraph_iff
#print axioms naturalAdditionRep


lemma addData_unique {M : ZFCTransModel.{u}} {R Ω x f w₁ w₂ v₁ v₂ : M.carrier}
    (hR : R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1)
    (hΩ : Ω.1 = ZFSet.omega)
    (h₁ : AddData M R Ω x f w₁ v₁) (h₂ : AddData M R Ω x f w₂ v₂) :
    w₁ = w₂ ∧ v₁ = v₂ := by
  have hwΩ {w v : M.carrier} (h : AddData M R Ω x f w v) : w.1 ∈ ZFSet.omega := by
    rw [← hΩ]
    exact addData_R_mem_Ω hR h
  have hw : w₁ = w₂ := by
    apply Subtype.ext
    exact ZFCCohenLevy.Hartogs.vnSucc_injective
      (hwΩ h₁) (hwΩ h₂) (h₁.2.2.1.symm.trans h₂.2.2.1)
  subst w₂
  exact ⟨rfl, (h₁.2.2.2.2 v₂ h₂.2.1).symm⟩

/-- Multiplication recursion: add `k` to the unique previous product. -/
def MulStep (M : ZFCTransModel.{u}) (k : ℕ) (R Ω x f y : M.carrier) : Prop :=
  (x.1 = ∅ ∧ y.1 = ∅) ∨
  (∃ w v : M.carrier, AddData M R Ω x f w v ∧
    ZFSet.pair v.1 y.1 ∈ naturalAdditionGraph M k) ∨
  (x.1 ≠ ∅ ∧ ¬ (∃ w v : M.carrier, AddData M R Ω x f w v) ∧ y.1 = ∅)

lemma mulStep_congr {M : ZFCTransModel.{u}} {k : ℕ} {R Ω x f g y : M.carrier}
    (h : ∀ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 →
      (ZFSet.pair w.1 v.1 ∈ f.1 ↔ ZFSet.pair w.1 v.1 ∈ g.1)) :
    MulStep M k R Ω x f y ↔ MulStep M k R Ω x g y := by
  have hd (w v : M.carrier) : AddData M R Ω x f w v ↔ AddData M R Ω x g w v := by
    constructor
    · intro hf
      exact (addData_congr h hf.1).mp hf
    · intro hg
      exact (addData_congr h hg.1).mpr hg
  unfold MulStep
  simp_rw [hd]

lemma mulStep_unique_semantic {M : ZFCTransModel.{u}} {k : ℕ} {R Ω x f y z : M.carrier}
    (hR : R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1)
    (hΩ : Ω.1 = ZFSet.omega)
    (_hy : y.1 ∈ Ω.1) (_hz : z.1 ∈ Ω.1)
    (hy : MulStep M k R Ω x f y) (hz : MulStep M k R Ω x f z) : y = z := by
  rcases hy with hy | hsy | hy
  · rcases hz with hz | ⟨w₂, v₂, h₂, hz⟩ | hz
    · exact Subtype.ext (hy.2.trans hz.2.symm)
    · have hw := (addData_R_mem hR h₂).1
      rw [hy.1] at hw
      exact (ZFSet.notMem_empty w₂.1 hw).elim
    · exact (hz.1 hy.1).elim
  · obtain ⟨w₁, v₁, h₁, hy⟩ := hsy
    rcases hz with hz | ⟨w₂, v₂, h₂, hz⟩ | hz
    · have hw := (addData_R_mem hR h₁).1
      rw [hz.1] at hw
      exact (ZFSet.notMem_empty w₁.1 hw).elim
    · obtain ⟨rfl, rfl⟩ := addData_unique hR hΩ h₁ h₂
      have hvΩ : v₁.1 ∈ ZFSet.omega := by
        rw [← hΩ]
        exact h₁.2.2.2.1
      obtain ⟨a, ha, huniq⟩ := (naturalAddition_isFunc M k).2 v₁.1 hvΩ
      apply Subtype.ext
      exact (huniq y.1 hy).trans (huniq z.1 hz).symm
    · exact (hz.2.1 ⟨w₁, v₁, h₁⟩).elim
  · rcases hz with hz | ⟨w₂, v₂, h₂, hz⟩ | hz
    · exact (hy.1 hz.1).elim
    · exact (hy.2.1 ⟨w₂, v₂, h₂⟩).elim
    · exact Subtype.ext (hy.2.2.trans hz.2.2.symm)

lemma mulStep_total_semantic {M : ZFCTransModel.{u}} (k : ℕ) (R Ω : M.carrier)
    (hΩ : Ω.1 = ZFSet.omega) (x f : M.carrier) :
    ∃ y : M.carrier, y.1 ∈ Ω.1 ∧ MulStep M k R Ω x f y := by
  have he : (∅ : ZFSet.{u}) ∈ Ω.1 := by
    rw [hΩ]
    exact ZFSet.omega_zero
  by_cases hx : x.1 = ∅
  · exact ⟨⟨∅, M.transitive Ω.2 he⟩, he, Or.inl ⟨hx, rfl⟩⟩
  · by_cases hd : ∃ w v : M.carrier, AddData M R Ω x f w v
    · obtain ⟨w, v, hv⟩ := hd
      have hvΩ : v.1 ∈ ZFSet.omega := by
        rw [← hΩ]
        exact hv.2.2.2.1
      obtain ⟨y, hy, huniq⟩ := (naturalAddition_isFunc M k).2 v.1 hvΩ
      have hyΩ : y ∈ Ω.1 := by
        rw [hΩ]
        exact (ZFSet.pair_mem_prod.mp ((naturalAddition_isFunc M k).1 hy)).2
      exact ⟨⟨y, M.transitive Ω.2 hyΩ⟩, hyΩ, Or.inr (Or.inl ⟨w, v, hv, hy⟩)⟩
    · exact ⟨⟨∅, M.transitive Ω.2 he⟩, he,
        Or.inr (Or.inr ⟨hx, hd, rfl⟩)⟩


namespace MulSyntax

open ZFCForcingHL.SetFormula

/-- Instantiate the addition entry formula at `(previousProduct, output)` in
bounded context `[predecessor,previousProduct]`. -/
def additionVars : Fin 6 ⊕ Fin 2 → AddSyntax.Vars ⊕ Fin 2
  | .inl i => .inl (.inl (![0, 1, 2, 2, 2, 1] i))
  | .inr j => ![Sum.inr (1 : Fin 2),
      Sum.inl (Sum.inr (2 : Fin 3))] j

def additionCall : setLanguage.BoundedFormula AddSyntax.Vars 2 :=
  ZFCForcingTruth.compile 2 (recEntryFormula AddSyntax.step) additionVars

def succBody : setLanguage.BoundedFormula AddSyntax.Vars 2 :=
  AddSyntax.dataBody ⊓ additionCall

def succExists : setLanguage.BoundedFormula AddSyntax.Vars 0 := succBody.ex.ex

/-- Genuine first-order multiplication recursion step. -/
def step : setLanguage.BoundedFormula AddSyntax.Vars 0 :=
  (ZFCCohenLevy.SetFormula.emptyAt AddSyntax.x ⊓
    ZFCCohenLevy.SetFormula.emptyAt AddSyntax.y) ⊔
    (succExists ⊔
      ((ZFCCohenLevy.SetFormula.emptyAt AddSyntax.x).not ⊓
        (AddSyntax.dataExists.not ⊓
          ZFCCohenLevy.SetFormula.emptyAt AddSyntax.y)))

section Semantics

variable {M : ZFCTransModel.{u}} (k : ℕ) (x F y : M.carrier)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

@[simp] theorem realize_additionCall (w v : M.carrier) :
    additionCall.Realize
      (Sum.elim ![natParam M k, membershipParam M, omegaParam M] ![x, F, y]) ![w, v] ↔
      ZFSet.pair v.1 y.1 ∈ naturalAdditionGraph M k := by
  have hc := ZFCForcingTruth.realize_compile (C := M.carrier)
    (recEntryFormula AddSyntax.step) additionVars
    (Sum.elim ![natParam M k, membershipParam M, omegaParam M] ![x, F, y]) ![w, v]
  change (ZFCForcingTruth.compile 2 (recEntryFormula AddSyntax.step) additionVars).Realize
    (Sum.elim ![natParam M k, membershipParam M, omegaParam M] ![x, F, y]) ![w, v] ↔
      (recEntryFormula AddSyntax.step).Realize
        (Sum.elim (Sum.elim ![natParam M k, membershipParam M, omegaParam M] ![x, F, y]) ![w, v] ∘
          additionVars) ![] at hc
  rw [additionCall, hc]
  have hv : Sum.elim (Sum.elim ![natParam M k, membershipParam M, omegaParam M] ![x, F, y]) ![w, v] ∘
      additionVars =
      Sum.elim ![natParam M k, membershipParam M, omegaParam M,
        omegaParam M, omegaParam M, membershipParam M] ![v, y] := by
    funext a
    cases a with
    | inl i => fin_cases i <;> rfl
    | inr j => fin_cases j <;> rfl
  rw [hv]
  change FreeRealize (recEntryFormula AddSyntax.step) _ ![v, y] ↔ _
  exact freeRealize_recEntryFormula AddSyntax.step _
    ![natParam M k, membershipParam M, omegaParam M]
    (by intro i; fin_cases i <;> rfl)
    (omegaParam M) (omegaParam M) (membershipParam M)
    (by rfl) (by rfl) (by rfl) v y

@[simp] theorem realize_succExists :
    succExists.Realize (Sum.elim ![natParam M k, membershipParam M, omegaParam M] ![x, F, y]) ![] ↔
      ∃ w v : M.carrier, AddData M (membershipParam M) (omegaParam M) x F w v ∧
        ZFSet.pair v.1 y.1 ∈ naturalAdditionGraph M k := by
  unfold succExists
  simp only [FirstOrder.Language.BoundedFormula.realize_ex]
  have h₁ (w : M.carrier) : Fin.snoc (![] : Fin 0 → M.carrier) w = ![w] := by
    funext i
    fin_cases i
    rfl
  simp_rw [h₁, ZFCForcingTruth.snoc_single]
  apply exists_congr
  intro w
  apply exists_congr
  intro v
  simp [succBody]

@[simp] theorem stepRealize_step :
    InternalRecursion.StepRealize M.carrier step ![natParam M k, membershipParam M, omegaParam M] x F y ↔
      MulStep M k (membershipParam M) (omegaParam M) x F y := by
  simp [InternalRecursion.StepRealize, step, AddSyntax.x, AddSyntax.y,
    ZFCCohenLevy.realize_emptyAt, emptyOn_iff_eq_empty, MulStep]

end Semantics

end MulSyntax

theorem mulStep_extensional (M : ZFCTransModel.{u}) (k : ℕ) :
    InternalRecursion.StepExtensional M MulSyntax.step
      ![natParam M k, membershipParam M, omegaParam M] (membershipParam M) := by
  intro x F G y h
  rw [MulSyntax.stepRealize_step, MulSyntax.stepRealize_step]
  exact mulStep_congr h

theorem mulStep_unique (M : ZFCTransModel.{u}) (k : ℕ) :
    InternalRecursion.StepUnique M MulSyntax.step
      ![natParam M k, membershipParam M, omegaParam M] (omegaParam M) := by
  intro x F y z hy hz hy' hz'
  rw [MulSyntax.stepRealize_step] at hy' hz'
  exact mulStep_unique_semantic rfl rfl hy hz hy' hz'

theorem mulStep_total (M : ZFCTransModel.{u}) (k : ℕ) :
    InternalRecursion.StepTotal M MulSyntax.step
      ![natParam M k, membershipParam M, omegaParam M] (omegaParam M) := by
  intro x F
  obtain ⟨y, hy, hstep⟩ := mulStep_total_semantic k
    (membershipParam M) (omegaParam M) rfl x F
  exact ⟨y, hy, (MulSyntax.stepRealize_step k x F y).mpr hstep⟩

#print axioms MulSyntax.realize_additionCall
#print axioms MulSyntax.stepRealize_step
#print axioms mulStep_extensional
#print axioms mulStep_unique
#print axioms mulStep_total


/-- The canonical internal graph of multiplication by `k`. -/
noncomputable def naturalMultiplicationGraph (M : ZFCTransModel.{u}) (k : ℕ) : ZFSet.{u} :=
  InternalRecursion.recUnion M MulSyntax.step
    ![natParam M k, membershipParam M, omegaParam M]
    (omegaParam M) (omegaParam M) (membershipParam M)

lemma naturalMultiplication_isFunc (M : ZFCTransModel.{u}) (k : ℕ) :
    ZFSet.IsFunc ZFSet.omega ZFSet.omega (naturalMultiplicationGraph M k) := by
  exact InternalRecursion.recUnion_isFunc M MulSyntax.step
    ![natParam M k, membershipParam M, omegaParam M]
    (omegaParam M) (omegaParam M) (membershipParam M)
    (ChoiceCheck.CheckRecursion.membershipRelation_wf M (omegaParam M))
    (mulStep_extensional M k) (mulStep_unique M k) (mulStep_total M k)
    (ChoiceCheck.CheckRecursion.membershipRelation_subset M (omegaParam M))

lemma naturalMultiplication_recSpec (M : ZFCTransModel.{u}) (k : ℕ)
    (x y : M.carrier) :
    ZFSet.pair x.1 y.1 ∈ naturalMultiplicationGraph M k ↔
      x.1 ∈ ZFSet.omega ∧ y.1 ∈ ZFSet.omega ∧
        MulStep M k (membershipParam M) (omegaParam M) x
          ⟨naturalMultiplicationGraph M k, InternalRecursion.recUnion_mem M MulSyntax.step
            ![natParam M k, membershipParam M, omegaParam M]
            (omegaParam M) (omegaParam M) (membershipParam M)⟩ y := by
  have h := InternalRecursion.recUnion_spec M MulSyntax.step
    ![natParam M k, membershipParam M, omegaParam M]
    (omegaParam M) (omegaParam M) (membershipParam M)
    (ChoiceCheck.CheckRecursion.membershipRelation_wf M (omegaParam M))
    (mulStep_extensional M k) (mulStep_unique M k) (mulStep_total M k)
    (ChoiceCheck.CheckRecursion.membershipRelation_subset M (omegaParam M)) x y
  unfold naturalMultiplicationGraph
  rw [h]
  constructor
  · rintro ⟨hx, hy, hs⟩
    exact ⟨hx, hy, (MulSyntax.stepRealize_step _ _ _ _).mp hs⟩
  · rintro ⟨hx, hy, hs⟩
    exact ⟨hx, hy, (MulSyntax.stepRealize_step _ _ _ _).mpr hs⟩

lemma pair_natZ_naturalMultiplicationGraph (M : ZFCTransModel.{u}) (k n : ℕ) :
    ZFSet.pair (natZ n) (natZ (n * k)) ∈ naturalMultiplicationGraph M k := by
  induction n with
  | zero =>
      rw [Nat.zero_mul]
      apply (naturalMultiplication_recSpec M k (natParam M 0) (natParam M 0)).mpr
      exact ⟨natZ_mem_omega 0, natZ_mem_omega 0, Or.inl ⟨natZ_zero, rfl⟩⟩
  | succ n ih =>
      let x : M.carrier := natParam M (n + 1)
      let y : M.carrier := natParam M ((n + 1) * k)
      let w : M.carrier := natParam M n
      let v : M.carrier := natParam M (n * k)
      apply (naturalMultiplication_recSpec M k x y).mpr
      refine ⟨natZ_mem_omega _, natZ_mem_omega _, Or.inr (Or.inl ⟨w, v, ?_, ?_⟩)⟩
      · refine ⟨?_, ?_, ?_, natZ_mem_omega _, ?_⟩
        · exact ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr
            ⟨natZ_mem_omega n, natZ_mem_omega (n + 1),
              natZ_mem_natZ_iff.mpr (Nat.lt_succ_self n)⟩
        · exact ih
        · exact natZ_succ n
        · intro v' hv'
          obtain ⟨a, ha, huniq⟩ := (naturalMultiplication_isFunc M k).2 (natZ n)
            (natZ_mem_omega n)
          apply Subtype.ext
          exact (huniq v'.1 hv').trans (huniq (natZ (n * k)) ih).symm
      · change ZFSet.pair (natZ (n * k)) (natZ ((n + 1) * k)) ∈
          naturalAdditionGraph M k
        rw [Nat.succ_mul]
        exact pair_natZ_naturalAdditionGraph M k (n * k)

lemma naturalMultiplicationGraph_spec (M : ZFCTransModel.{u}) (k n : ℕ)
    (y : M.carrier) :
    ZFSet.pair (natZ n) y.1 ∈ naturalMultiplicationGraph M k ↔
      y = natParam M (n * k) := by
  constructor
  · intro hy
    obtain ⟨a, ha, huniq⟩ := (naturalMultiplication_isFunc M k).2 (natZ n)
      (natZ_mem_omega n)
    apply Subtype.ext
    exact (huniq y.1 hy).trans
      (huniq (natZ (n * k)) (pair_natZ_naturalMultiplicationGraph M k n)).symm
  · rintro rfl
    exact pair_natZ_naturalMultiplicationGraph M k n

lemma mem_naturalMultiplicationGraph_iff (M : ZFCTransModel.{u}) (k : ℕ)
    (x y : M.carrier) :
    ZFSet.pair x.1 y.1 ∈ naturalMultiplicationGraph M k ↔
      ∃ n : ℕ, x.1 = natZ n ∧ y.1 = natZ (n * k) := by
  constructor
  · intro hxy
    have hx : x.1 ∈ ZFSet.omega := ((naturalMultiplication_recSpec M k x y).mp hxy).1
    obtain ⟨n, hn⟩ := mem_omega_iff.mp hx
    have hy : y = natParam M (n * k) := by
      apply (naturalMultiplicationGraph_spec M k n y).mp
      rwa [← hn]
    exact ⟨n, hn, congrArg Subtype.val hy⟩
  · rintro ⟨n, hx, hy⟩
    rw [hx, hy]
    exact pair_natZ_naturalMultiplicationGraph M k n

/-- A genuine fixed-`k` first-order representation of natural multiplication. -/
noncomputable def naturalMultiplicationRep (M : ZFCTransModel.{u}) (k : ℕ) :
    FreeRep M 2 (fun args => ∃ n : ℕ,
      (args 0).1 = natZ n ∧ (args 1).1 = natZ (n * k)) where
  m := 6
  formula := recEntryFormula MulSyntax.step
  params := ![natParam M k, membershipParam M, omegaParam M,
    omegaParam M, omegaParam M, membershipParam M]
  spec := by
    intro args
    have hargs : args = ![args 0, args 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    rw [freeRealize_recEntryFormula MulSyntax.step _
      ![natParam M k, membershipParam M, omegaParam M]
      (by intro i; fin_cases i <;> rfl)
      (omegaParam M) (omegaParam M) (membershipParam M)
      (by rfl) (by rfl) (by rfl)]
    change ZFSet.pair (args 0).1 (args 1).1 ∈ naturalMultiplicationGraph M k ↔ _
    exact mem_naturalMultiplicationGraph_iff M k (args 0) (args 1)

#print axioms naturalMultiplicationGraph_spec
#print axioms mem_naturalMultiplicationGraph_iff
#print axioms naturalMultiplicationRep


/-- Semantic inductive-set predicate used to define internal `ω`. -/
def InductiveSet (M : ZFCTransModel.{u}) (Ω : M.carrier) : Prop :=
  (∃ z : M.carrier, z.1 = ∅ ∧ z.1 ∈ Ω.1) ∧
    (∀ x : M.carrier, x.1 ∈ Ω.1 → ∃ y : M.carrier,
      y.1 = insert x.1 x.1 ∧ y.1 ∈ Ω.1)

/-- `Ω` is the least inductive set in the carrier. -/
def OmegaSpecification (M : ZFCTransModel.{u}) (Ω : M.carrier) : Prop :=
  InductiveSet M Ω ∧ ∀ I : M.carrier, InductiveSet M I →
    ∀ z : M.carrier, z.1 ∈ Ω.1 → z.1 ∈ I.1

lemma inductiveSet_omega (M : ZFCTransModel.{u}) :
    InductiveSet M (omegaParam M) := by
  constructor
  · exact ⟨⟨∅, empty_mem M⟩, rfl, ZFSet.omega_zero⟩
  · intro x hx
    exact ⟨⟨insert x.1 x.1, M.transitive M.omega_mem (ZFSet.omega_succ hx)⟩,
      rfl, ZFSet.omega_succ hx⟩

lemma omega_subset_of_inductive {M : ZFCTransModel.{u}} {I : M.carrier}
    (hI : InductiveSet M I) : ZFSet.omega ⊆ I.1 := by
  intro z hz
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hz
  clear hz
  induction n with
  | zero =>
      obtain ⟨z, hz, hzI⟩ := hI.1
      rw [natZ_zero, ← hz]
      exact hzI
  | succ n ih =>
      obtain ⟨y, hy, hyI⟩ := hI.2 ⟨natZ n, M.transitive M.omega_mem
        (natZ_mem_omega n)⟩ ih
      rw [natZ_succ, ← hy]
      exact hyI

lemma eq_omegaParam_of_omegaSpecification {M : ZFCTransModel.{u}} {Ω : M.carrier}
    (h : OmegaSpecification M Ω) : Ω = omegaParam M := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact h.2 (omegaParam M) (inductiveSet_omega M)
      ⟨z, M.transitive Ω.2 hz⟩ hz
  · intro hz
    exact omega_subset_of_inductive h.1 hz

namespace CanonicalSyntax

open ZFCForcingHL.SetFormula

def hasZeroAt {α : Type} {n : ℕ} (Ω : Term α n) :
    setLanguage.BoundedFormula α n :=
  (ZFCCohenLevy.SetFormula.emptyAt (newVar n) ⊓ mem (newVar n) (lift Ω)).ex

def closedSuccAt {α : Type} {n : ℕ} (Ω : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift Ω)).imp
    ((ZFCCohenLevy.SetFormula.isVNSucc (newVar (n + 1)) (lift (newVar n)) ⊓
      mem (newVar (n + 1)) (lift (lift Ω))).ex)).all

def inductiveAt {α : Type} {n : ℕ} (Ω : Term α n) :
    setLanguage.BoundedFormula α n := hasZeroAt Ω ⊓ closedSuccAt Ω

def subsetAt {α : Type} {n : ℕ} (A B : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift A)).imp (mem (newVar n) (lift B))).all

def omegaSpecificationAt {α : Type} {n : ℕ} (Ω : Term α n) :
    setLanguage.BoundedFormula α n :=
  inductiveAt Ω ⊓
    ((inductiveAt (newVar n)).imp (subsetAt (lift Ω) (newVar n))).all

/-- Parameterless unary formula specifying internal `ω`. -/
def omegaSpecification : FreeFormula 0 1 :=
  omegaSpecificationAt (param (Sum.inr (0 : Fin 1)))

section Semantics

variable {M : ZFCTransModel.{u}}

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

@[simp] theorem realize_hasZeroAt {α : Type} {n : ℕ}
    {v : α → M.carrier} {xs : Fin n → M.carrier} (Ω : Term α n) :
    (hasZeroAt Ω).Realize v xs ↔ ∃ z : M.carrier,
      z.1 = ∅ ∧ z.1 ∈ (Ω.realize (Sum.elim v xs)).1 := by
  simp [hasZeroAt, ZFCCohenLevy.realize_emptyAt, emptyOn_iff_eq_empty]

@[simp] theorem realize_closedSuccAt {α : Type} {n : ℕ}
    {v : α → M.carrier} {xs : Fin n → M.carrier} (Ω : Term α n) :
    (closedSuccAt Ω).Realize v xs ↔ ∀ x : M.carrier,
      x.1 ∈ (Ω.realize (Sum.elim v xs)).1 → ∃ y : M.carrier,
        y.1 = insert x.1 x.1 ∧ y.1 ∈ (Ω.realize (Sum.elim v xs)).1 := by
  simp [closedSuccAt, ZFCCohenLevy.realize_isVNSucc M.transitive]

@[simp] theorem realize_inductiveAt {α : Type} {n : ℕ}
    {v : α → M.carrier} {xs : Fin n → M.carrier} (Ω : Term α n) :
    (inductiveAt Ω).Realize v xs ↔ InductiveSet M (Ω.realize (Sum.elim v xs)) := by
  simp [inductiveAt, InductiveSet]

@[simp] theorem realize_subsetAt {α : Type} {n : ℕ}
    {v : α → M.carrier} {xs : Fin n → M.carrier} (A B : Term α n) :
    (subsetAt A B).Realize v xs ↔
      ∀ z : M.carrier, z.1 ∈ (A.realize (Sum.elim v xs)).1 →
        z.1 ∈ (B.realize (Sum.elim v xs)).1 := by
  simp [subsetAt]

@[simp] theorem freeRealize_omegaSpecification (Ω : M.carrier) :
    FreeRealize omegaSpecification (fun i => Fin.elim0 i) ![Ω] ↔
      OmegaSpecification M Ω := by
  let _ := carrierStructure M.carrier
  unfold FreeRealize omegaSpecification omegaSpecificationAt
  simp only [FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp, realize_inductiveAt,
    realize_subsetAt, SetFormula.realize_param, SetFormula.realize_lift,
    SetFormula.realize_newVar, Sum.elim_inr, Matrix.cons_val_zero]
  unfold OmegaSpecification
  rfl

end Semantics

end CanonicalSyntax


/-- Semantic specification of the membership relation restricted to `Ω`. -/
def MembershipSpecification (M : ZFCTransModel.{u}) (R Ω : M.carrier) : Prop :=
  ∀ z : M.carrier, z.1 ∈ R.1 ↔ ∃ w x : M.carrier,
    w.1 ∈ Ω.1 ∧ x.1 ∈ Ω.1 ∧ w.1 ∈ x.1 ∧ z.1 = ZFSet.pair w.1 x.1

lemma membershipRelation_eq_of_membershipSpecification {M : ZFCTransModel.{u}}
    {R Ω : M.carrier} (h : MembershipSpecification M R Ω) :
    R.1 = ChoiceCheck.CheckRecursion.membershipRelation Ω.1 := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨w, x, hw, hx, hwx, rfl⟩ := (h ⟨z, M.transitive R.2 hz⟩).mp hz
    exact ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr ⟨hw, hx, hwx⟩
  · intro hz
    rw [ChoiceCheck.CheckRecursion.membershipRelation, ZFSet.mem_pairSep] at hz
    obtain ⟨w, hw, x, hx, he, hwx⟩ := hz
    have hpM : ZFSet.pair w x ∈ M.carrier := kuratowskiPair_mem M
      (M.transitive Ω.2 hw) (M.transitive Ω.2 hx)
    rw [he]
    apply (h ⟨ZFSet.pair w x, hpM⟩).mpr
    exact ⟨⟨w, M.transitive Ω.2 hw⟩, ⟨x, M.transitive Ω.2 hx⟩,
      hw, hx, hwx, rfl⟩

namespace CanonicalSyntax

open ZFCForcingHL.SetFormula

abbrev RelationVars := Fin 0 ⊕ Fin 2

def relationR : Term RelationVars 3 := param (Sum.inr 0)
def relationOmega : Term RelationVars 3 := param (Sum.inr 1)

/-- Exact pair-entry predicate in context `[z,w,x]`. -/
def membershipEntryCore : setLanguage.BoundedFormula RelationVars 3 :=
  mem (bvar 1) relationOmega ⊓
    (mem (bvar 2) relationOmega ⊓
      (mem (bvar 1) (bvar 2) ⊓ isKPair (bvar 0) (bvar 1) (bvar 2)))

/-- Unary body in context `[z]`. -/
def membershipBody : setLanguage.BoundedFormula RelationVars 1 :=
  (mem (bvar 0) (param (Sum.inr 0))).iff membershipEntryCore.ex.ex

/-- Parameterless binary formula specifying the restricted membership graph. -/
def membershipSpecification : FreeFormula 0 2 := membershipBody.all

section Semantics

variable {M : ZFCTransModel.{u}}

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

@[simp] theorem freeRealize_membershipSpecification (R Ω : M.carrier) :
    FreeRealize membershipSpecification (fun i => Fin.elim0 i) ![R, Ω] ↔
      MembershipSpecification M R Ω := by
  let _ := carrierStructure M.carrier
  unfold FreeRealize membershipSpecification membershipBody membershipEntryCore
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
  have h₁ (z : M.carrier) : Fin.snoc (![] : Fin 0 → M.carrier) z = ![z] := by
    funext i
    fin_cases i
    rfl
  simp_rw [h₁, ZFCForcingTruth.snoc_single, ZFCForcingTruth.snoc_double]
  change (∀ z : M.carrier, z.1 ∈ R.1 ↔ ∃ w x : M.carrier,
    w.1 ∈ Ω.1 ∧ x.1 ∈ Ω.1 ∧ w.1 ∈ x.1 ∧ z.1 = ZFSet.pair w.1 x.1) ↔ _
  rfl

end Semantics

end CanonicalSyntax


/-- Addition with all recursion parameters represented as genuine arguments. -/
def additionCanonical : FreeFormula 0 5 :=
  reindexFree ![0, 3, 4, 4, 4, 3, 1, 2]
    (freeAllToArgs (recEntryFormula AddSyntax.step))

/-- Multiplication with all recursion parameters represented as genuine
arguments. -/
def multiplicationCanonical : FreeFormula 0 5 :=
  reindexFree ![0, 3, 4, 4, 4, 3, 1, 2]
    (freeAllToArgs (recEntryFormula MulSyntax.step))

@[simp] theorem freeRealize_additionCanonical (M : ZFCTransModel.{u}) (k : ℕ)
    (x y : M.carrier) :
    FreeRealize additionCanonical (fun i => Fin.elim0 i)
      ![natParam M k, x, y, membershipParam M, omegaParam M] ↔
        ZFSet.pair x.1 y.1 ∈ naturalAdditionGraph M k := by
  rw [additionCanonical, freeRealize_reindexFree, freeRealize_freeAllToArgs]
  have hp : (fun i : Fin 6 =>
      ((![natParam M k, x, y, membershipParam M, omegaParam M] :
        Fin 5 → M.carrier) ∘ ![0, 3, 4, 4, 4, 3, 1, 2])
        (finSumFinEquiv (m := 6) (n := 2) (Sum.inl i))) =
      ![natParam M k, membershipParam M, omegaParam M,
        omegaParam M, omegaParam M, membershipParam M] := by
    funext i
    fin_cases i <;> rfl
  have ha : (fun j : Fin 2 =>
      ((![natParam M k, x, y, membershipParam M, omegaParam M] :
        Fin 5 → M.carrier) ∘ ![0, 3, 4, 4, 4, 3, 1, 2])
        (finSumFinEquiv (m := 6) (n := 2) (Sum.inr j))) = ![x, y] := by
    funext j
    fin_cases j <;> rfl
  rw [hp, ha]
  exact freeRealize_recEntryFormula AddSyntax.step _
    ![natParam M k, membershipParam M, omegaParam M]
    (by intro i; fin_cases i <;> rfl)
    (omegaParam M) (omegaParam M) (membershipParam M)
    (by rfl) (by rfl) (by rfl) x y

@[simp] theorem freeRealize_multiplicationCanonical (M : ZFCTransModel.{u}) (k : ℕ)
    (x y : M.carrier) :
    FreeRealize multiplicationCanonical (fun i => Fin.elim0 i)
      ![natParam M k, x, y, membershipParam M, omegaParam M] ↔
        ZFSet.pair x.1 y.1 ∈ naturalMultiplicationGraph M k := by
  rw [multiplicationCanonical, freeRealize_reindexFree, freeRealize_freeAllToArgs]
  have hp : (fun i : Fin 6 =>
      ((![natParam M k, x, y, membershipParam M, omegaParam M] :
        Fin 5 → M.carrier) ∘ ![0, 3, 4, 4, 4, 3, 1, 2])
        (finSumFinEquiv (m := 6) (n := 2) (Sum.inl i))) =
      ![natParam M k, membershipParam M, omegaParam M,
        omegaParam M, omegaParam M, membershipParam M] := by
    funext i
    fin_cases i <;> rfl
  have ha : (fun j : Fin 2 =>
      ((![natParam M k, x, y, membershipParam M, omegaParam M] :
        Fin 5 → M.carrier) ∘ ![0, 3, 4, 4, 4, 3, 1, 2])
        (finSumFinEquiv (m := 6) (n := 2) (Sum.inr j))) = ![x, y] := by
    funext j
    fin_cases j <;> rfl
  rw [hp, ha]
  exact freeRealize_recEntryFormula MulSyntax.step _
    ![natParam M k, membershipParam M, omegaParam M]
    (by intro i; fin_cases i <;> rfl)
    (omegaParam M) (omegaParam M) (membershipParam M)
    (by rfl) (by rfl) (by rfl) x y

#print axioms freeRealize_additionCanonical
#print axioms freeRealize_multiplicationCanonical


/-- Membership atom between two argument positions. -/
def memArg {r : ℕ} (i j : Fin r) : FreeFormula 0 r :=
  SetFormula.mem (SetFormula.param (Sum.inr i)) (SetFormula.param (Sum.inr j))

@[simp] theorem freeRealize_memArg {C : Set ZFSet.{u}} {r : ℕ}
    (i j : Fin r) (args : Fin r → C) :
    FreeRealize (memArg i j) (fun k => Fin.elim0 k) args ↔
      (args i).1 ∈ (args j).1 := by
  let _ := carrierStructure C
  rfl

@[simp] theorem snoc_six {C : Type*} (a b c d e f g : C) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by
  funext i
  fin_cases i <;> rfl

/-- The `a < b` branch, with square witness appended. -/
def pairLtCase : FreeFormula 0 6 :=
  freeAnd (reindexFree ![1, 1, 5, 3, 4] multiplicationCanonical)
    (reindexFree ![0, 5, 2, 3, 4] additionCanonical)

/-- The `a ≥ b` branch, with square and intermediate sum appended. -/
def pairGeCase : FreeFormula 0 7 :=
  freeAnd (reindexFree ![0, 0, 5, 3, 4] multiplicationCanonical)
    (freeAnd (reindexFree ![0, 5, 6, 3, 4] additionCanonical)
      (reindexFree ![1, 6, 2, 3, 4] additionCanonical))

def pairLtCaseEx : FreeFormula 0 5 := freeExistsLast pairLtCase
def pairGeCaseEx : FreeFormula 0 5 := freeExistsLast (freeExistsLast pairGeCase)

lemma freeRealize_pairLtCaseEx (M : ZFCTransModel.{u}) (a b p : ℕ) :
    FreeRealize pairLtCaseEx (fun i => Fin.elim0 i)
      ![natParam M a, natParam M b, natParam M p, membershipParam M, omegaParam M] ↔
        p = b * b + a := by
  rw [pairLtCaseEx, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨sq, hsq⟩
    rw [ZFCForcingTruth.snoc_quint, pairLtCase, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree] at hsq
    have hm : ((![natParam M a, natParam M b, natParam M p,
        membershipParam M, omegaParam M, sq] : Fin 6 → M.carrier) ∘
        ![1, 1, 5, 3, 4]) = ![natParam M b, natParam M b, sq,
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    have ha : ((![natParam M a, natParam M b, natParam M p,
        membershipParam M, omegaParam M, sq] : Fin 6 → M.carrier) ∘
        ![0, 5, 2, 3, 4]) = ![natParam M a, sq, natParam M p,
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    rw [hm, ha, freeRealize_multiplicationCanonical,
      freeRealize_additionCanonical] at hsq
    have hs : sq = natParam M (b * b) :=
      (naturalMultiplicationGraph_spec M b b sq).mp hsq.1
    subst sq
    exact natZ_injective (congrArg Subtype.val ((naturalAdditionGraph_spec M a (b * b)
      (natParam M p)).mp hsq.2))
  · intro hp
    have hp' : natParam M p = natParam M (b * b + a) := congrArg (natParam M) hp
    rw [hp']
    refine ⟨natParam M (b * b), ?_⟩
    rw [ZFCForcingTruth.snoc_quint, pairLtCase, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have hm : ((![natParam M a, natParam M b, natParam M (b * b + a),
        membershipParam M, omegaParam M, natParam M (b * b)] : Fin 6 → M.carrier) ∘
        ![1, 1, 5, 3, 4]) = ![natParam M b, natParam M b, natParam M (b * b),
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    have ha : ((![natParam M a, natParam M b, natParam M (b * b + a),
        membershipParam M, omegaParam M, natParam M (b * b)] : Fin 6 → M.carrier) ∘
        ![0, 5, 2, 3, 4]) = ![natParam M a, natParam M (b * b),
          natParam M (b * b + a), membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    rw [hm, ha, freeRealize_multiplicationCanonical,
      freeRealize_additionCanonical]
    exact ⟨(naturalMultiplicationGraph_spec M b b _).mpr rfl,
      (naturalAdditionGraph_spec M a (b * b) _).mpr rfl⟩

lemma freeRealize_pairGeCaseEx (M : ZFCTransModel.{u}) (a b p : ℕ) :
    FreeRealize pairGeCaseEx (fun i => Fin.elim0 i)
      ![natParam M a, natParam M b, natParam M p, membershipParam M, omegaParam M] ↔
        p = a * a + a + b := by
  rw [pairGeCaseEx, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨sq, hsq⟩
    rw [freeRealize_freeExistsLast] at hsq
    obtain ⟨t, ht⟩ := hsq
    rw [ZFCForcingTruth.snoc_quint, snoc_six,
      pairGeCase, freeRealize_freeAnd, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree,
      freeRealize_reindexFree] at ht
    have hm : ((![natParam M a, natParam M b, natParam M p,
        membershipParam M, omegaParam M, sq, t] : Fin 7 → M.carrier) ∘
        ![0, 0, 5, 3, 4]) = ![natParam M a, natParam M a, sq,
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    have ha₁ : ((![natParam M a, natParam M b, natParam M p,
        membershipParam M, omegaParam M, sq, t] : Fin 7 → M.carrier) ∘
        ![0, 5, 6, 3, 4]) = ![natParam M a, sq, t,
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    have ha₂ : ((![natParam M a, natParam M b, natParam M p,
        membershipParam M, omegaParam M, sq, t] : Fin 7 → M.carrier) ∘
        ![1, 6, 2, 3, 4]) = ![natParam M b, t, natParam M p,
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    rw [hm, ha₁, ha₂, freeRealize_multiplicationCanonical,
      freeRealize_additionCanonical, freeRealize_additionCanonical] at ht
    have hs : sq = natParam M (a * a) :=
      (naturalMultiplicationGraph_spec M a a sq).mp ht.1
    subst sq
    have ht' : t = natParam M (a * a + a) :=
      (naturalAdditionGraph_spec M a (a * a) t).mp ht.2.1
    subst t
    exact natZ_injective (congrArg Subtype.val ((naturalAdditionGraph_spec M b (a * a + a)
      (natParam M p)).mp ht.2.2))
  · intro hp
    have hp' : natParam M p = natParam M (a * a + a + b) := congrArg (natParam M) hp
    rw [hp']
    refine ⟨natParam M (a * a), ?_⟩
    rw [freeRealize_freeExistsLast]
    refine ⟨natParam M (a * a + a), ?_⟩
    rw [ZFCForcingTruth.snoc_quint, snoc_six,
      pairGeCase, freeRealize_freeAnd, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree,
      freeRealize_reindexFree]
    have hm : ((![natParam M a, natParam M b, natParam M (a * a + a + b),
        membershipParam M, omegaParam M, natParam M (a * a),
        natParam M (a * a + a)] : Fin 7 → M.carrier) ∘
        ![0, 0, 5, 3, 4]) = ![natParam M a, natParam M a, natParam M (a * a),
          membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    have ha₁ : ((![natParam M a, natParam M b, natParam M (a * a + a + b),
        membershipParam M, omegaParam M, natParam M (a * a),
        natParam M (a * a + a)] : Fin 7 → M.carrier) ∘
        ![0, 5, 6, 3, 4]) = ![natParam M a, natParam M (a * a),
          natParam M (a * a + a), membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    have ha₂ : ((![natParam M a, natParam M b, natParam M (a * a + a + b),
        membershipParam M, omegaParam M, natParam M (a * a),
        natParam M (a * a + a)] : Fin 7 → M.carrier) ∘
        ![1, 6, 2, 3, 4]) = ![natParam M b, natParam M (a * a + a),
          natParam M (a * a + a + b), membershipParam M, omegaParam M] := by
      funext i
      fin_cases i <;> rfl
    rw [hm, ha₁, ha₂, freeRealize_multiplicationCanonical,
      freeRealize_additionCanonical, freeRealize_additionCanonical]
    exact ⟨(naturalMultiplicationGraph_spec M a a _).mpr rfl,
      (naturalAdditionGraph_spec M a (a * a) _).mpr rfl,
      (naturalAdditionGraph_spec M b (a * a + a) _).mpr rfl⟩

#print axioms freeRealize_pairLtCaseEx
#print axioms freeRealize_pairGeCaseEx


lemma omegaSpecification_canonical (M : ZFCTransModel.{u}) :
    OmegaSpecification M (omegaParam M) := by
  exact ⟨inductiveSet_omega M, fun _ hI _ hz => omega_subset_of_inductive hI hz⟩

lemma membershipSpecification_canonical (M : ZFCTransModel.{u}) :
    MembershipSpecification M (membershipParam M) (omegaParam M) := by
  intro z
  constructor
  · intro hz
    rw [show (membershipParam M).1 =
      ChoiceCheck.CheckRecursion.membershipRelation ZFSet.omega from rfl,
      ChoiceCheck.CheckRecursion.membershipRelation, ZFSet.mem_pairSep] at hz
    obtain ⟨w, hw, x, hx, he, hwx⟩ := hz
    exact ⟨⟨w, M.transitive M.omega_mem hw⟩, ⟨x, M.transitive M.omega_mem hx⟩,
      hw, hx, hwx, he⟩
  · rintro ⟨w, x, hw, hx, hwx, he⟩
    rw [he]
    exact ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr ⟨hw, hx, hwx⟩

/-- Complete five-argument body for the natural pairing function. -/
def pairBody : FreeFormula 0 5 :=
  freeAnd (reindexFree ![4] CanonicalSyntax.omegaSpecification)
    (freeAnd (reindexFree ![3, 4] CanonicalSyntax.membershipSpecification)
      (freeAnd (memArg 0 4) (freeAnd (memArg 1 4) (freeAnd (memArg 2 4)
        (freeOr (freeAnd (memArg 0 1) pairLtCaseEx)
          (freeAnd (freeNot (memArg 0 1)) pairGeCaseEx))))))

/-- Genuine parameterless ternary formula for `Nat.pair`. -/
def naturalPairFormula : FreeFormula 0 3 := freeExistsLast (freeExistsLast pairBody)

lemma freeRealize_pairBody_components {M : ZFCTransModel.{u}}
    (A B P R Ω : M.carrier) :
    FreeRealize pairBody (fun i => Fin.elim0 i) ![A, B, P, R, Ω] ↔
      OmegaSpecification M Ω ∧ MembershipSpecification M R Ω ∧
        A.1 ∈ Ω.1 ∧ B.1 ∈ Ω.1 ∧ P.1 ∈ Ω.1 ∧
          ((A.1 ∈ B.1 ∧ FreeRealize pairLtCaseEx (fun i => Fin.elim0 i)
              ![A, B, P, R, Ω]) ∨
            ((A.1 ∉ B.1) ∧ FreeRealize pairGeCaseEx (fun i => Fin.elim0 i)
              ![A, B, P, R, Ω])) := by
  unfold pairBody
  simp only [freeRealize_freeAnd, freeRealize_freeOr, freeRealize_freeNot,
    freeRealize_reindexFree, freeRealize_memArg]
  have hΩ : (![A, B, P, R, Ω] : Fin 5 → M.carrier) ∘ ![4] = ![Ω] := by
    funext i
    fin_cases i
    rfl
  have hR : (![A, B, P, R, Ω] : Fin 5 → M.carrier) ∘ ![3, 4] = ![R, Ω] := by
    funext i
    fin_cases i <;> rfl
  rw [hΩ, hR, CanonicalSyntax.freeRealize_omegaSpecification,
    CanonicalSyntax.freeRealize_membershipSpecification]
  rfl

lemma freeRealize_pairBody_canonical (M : ZFCTransModel.{u}) (a b p : ℕ) :
    FreeRealize pairBody (fun i => Fin.elim0 i)
      ![natParam M a, natParam M b, natParam M p, membershipParam M, omegaParam M] ↔
        p = Nat.pair a b := by
  rw [freeRealize_pairBody_components]
  simp only [natParam_val, omegaParam_val, omegaSpecification_canonical,
    membershipSpecification_canonical, natZ_mem_omega, true_and, freeRealize_pairLtCaseEx,
    freeRealize_pairGeCaseEx, natZ_mem_natZ_iff]
  unfold Nat.pair
  by_cases hab : a < b <;> simp [hab]

@[simp] theorem freeRealize_naturalPairFormula {M : ZFCTransModel.{u}}
    (A B P : M.carrier) :
    FreeRealize naturalPairFormula (fun i => Fin.elim0 i) ![A, B, P] ↔
      ∃ a b : ℕ, A.1 = natZ a ∧ B.1 = natZ b ∧ P.1 = natZ (Nat.pair a b) := by
  rw [naturalPairFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨R, hR⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeExistsLast] at hR
    obtain ⟨Ω, hΩ⟩ := hR
    rw [ZFCForcingTruth.snoc_quad, freeRealize_pairBody_components] at hΩ
    obtain ⟨hO, hM, hnA, hnB, hnP, hbranches⟩ := hΩ
    have hΩeq : Ω = omegaParam M := eq_omegaParam_of_omegaSpecification hO
    subst Ω
    have hReq : R = membershipParam M := by
      apply Subtype.ext
      exact membershipRelation_eq_of_membershipSpecification hM
    subst R
    obtain ⟨a, ha⟩ := mem_omega_iff.mp hnA
    obtain ⟨b, hb⟩ := mem_omega_iff.mp hnB
    obtain ⟨p, hp⟩ := mem_omega_iff.mp hnP
    have hA : A = natParam M a := Subtype.ext ha
    have hB : B = natParam M b := Subtype.ext hb
    have hP : P = natParam M p := Subtype.ext hp
    subst A
    subst B
    subst P
    have hfull : FreeRealize pairBody (fun i => Fin.elim0 i)
        ![natParam M a, natParam M b, natParam M p,
          membershipParam M, omegaParam M] := by
      rw [freeRealize_pairBody_components]
      exact ⟨omegaSpecification_canonical M, membershipSpecification_canonical M,
        natZ_mem_omega a, natZ_mem_omega b, natZ_mem_omega p, hbranches⟩
    have hpp : p = Nat.pair a b := (freeRealize_pairBody_canonical M a b p).mp hfull
    exact ⟨a, b, rfl, rfl, congrArg natZ hpp⟩
  · rintro ⟨a, b, ha, hb, hp⟩
    refine ⟨membershipParam M, ?_⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeExistsLast]
    refine ⟨omegaParam M, ?_⟩
    rw [ZFCForcingTruth.snoc_quad]
    have hA : A = natParam M a := Subtype.ext ha
    have hB : B = natParam M b := Subtype.ext hb
    have hP : P = natParam M (Nat.pair a b) := Subtype.ext hp
    rw [hA, hB, hP]
    exact (freeRealize_pairBody_canonical M a b (Nat.pair a b)).mpr rfl

#print axioms freeRealize_pairBody_canonical
#print axioms freeRealize_naturalPairFormula


/-- The S-expression leaf and cons operations used by the derived codes. -/
def sNat (n : ℕ) : ℕ := Nat.pair 0 n
def sCons (a b : ℕ) : ℕ := Nat.pair (a + 1) b

/-- Parameterless formula for von Neumann successor, in argument order `(x,y)`. -/
def successorFormula : FreeFormula 0 2 :=
  ZFCCohenLevy.SetFormula.isVNSucc
    (SetFormula.param (Sum.inr (1 : Fin 2)))
    (SetFormula.param (Sum.inr (0 : Fin 2)))

@[simp] theorem freeRealize_successorFormula {M : ZFCTransModel.{u}}
    (x y : M.carrier) :
    FreeRealize successorFormula (fun i => Fin.elim0 i) ![x, y] ↔
      y.1 = insert x.1 x.1 := by
  let _ := carrierStructure M.carrier
  exact ZFCCohenLevy.realize_isVNSucc M.transitive _ _

/-- Parameterless formula for emptiness. -/
def zeroFormula : FreeFormula 0 1 :=
  ZFCCohenLevy.SetFormula.emptyAt (SetFormula.param (Sum.inr (0 : Fin 1)))

@[simp] theorem freeRealize_zeroFormula {M : ZFCTransModel.{u}} (x : M.carrier) :
    FreeRealize zeroFormula (fun i => Fin.elim0 i) ![x] ↔ x.1 = ∅ := by
  let _ := carrierStructure M.carrier
  unfold FreeRealize zeroFormula
  change (ZFCCohenLevy.SetFormula.emptyAt _).Realize _ ![] ↔ _
  rw [ZFCCohenLevy.realize_emptyAt]
  exact emptyOn_iff_eq_empty x

/-- Body of `sNat`, with the zero witness in the final argument. -/
def sNatBody : FreeFormula 0 3 :=
  freeAnd (reindexFree ![2] zeroFormula) (reindexFree ![2, 0, 1] naturalPairFormula)

def sNatFormula : FreeFormula 0 2 := freeExistsLast sNatBody

/-- Body of `sCons`, with the successor witness in the final argument. -/
def sConsBody : FreeFormula 0 4 :=
  freeAnd (reindexFree ![0, 3] successorFormula)
    (reindexFree ![3, 1, 2] naturalPairFormula)

def sConsFormula : FreeFormula 0 3 := freeExistsLast sConsBody

@[simp] theorem freeRealize_sNatFormula {M : ZFCTransModel.{u}} (N Z : M.carrier) :
    FreeRealize sNatFormula (fun i => Fin.elim0 i) ![N, Z] ↔
      ∃ n : ℕ, N.1 = natZ n ∧ Z.1 = natZ (sNat n) := by
  rw [sNatFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨z, hz⟩
    rw [ZFCForcingTruth.snoc_double, sNatBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree] at hz
    have hz0 : (![N, Z, z] : Fin 3 → M.carrier) ∘ ![2] = ![z] := by
      funext i
      fin_cases i
      rfl
    have hp : (![N, Z, z] : Fin 3 → M.carrier) ∘ ![2, 0, 1] = ![z, N, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [hz0, hp, freeRealize_zeroFormula, freeRealize_naturalPairFormula] at hz
    obtain ⟨a, b, hza, hn, hzcode⟩ := hz.2
    have ha : a = 0 := by
      apply natZ_injective
      rw [← hza, hz.1, ← natZ_zero]
    subst a
    exact ⟨b, hn, by simpa [sNat] using hzcode⟩
  · rintro ⟨n, hN, hZ⟩
    have hN' : N = natParam M n := Subtype.ext hN
    have hZ' : Z = natParam M (sNat n) := Subtype.ext hZ
    rw [hN', hZ']
    refine ⟨natParam M 0, ?_⟩
    rw [ZFCForcingTruth.snoc_double, sNatBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have hz0 : (![natParam M n, natParam M (sNat n), natParam M 0] :
        Fin 3 → M.carrier) ∘ ![2] = ![natParam M 0] := by
      funext i
      fin_cases i
      rfl
    have hp : (![natParam M n, natParam M (sNat n), natParam M 0] :
        Fin 3 → M.carrier) ∘ ![2, 0, 1] =
        ![natParam M 0, natParam M n, natParam M (sNat n)] := by
      funext i
      fin_cases i <;> rfl
    rw [hz0, hp, freeRealize_zeroFormula, freeRealize_naturalPairFormula]
    exact ⟨natZ_zero, 0, n, rfl, rfl, rfl⟩

lemma vnSucc_injective_global {x y : ZFSet.{u}}
    (h : insert x x = insert y y) : x = y := by
  by_contra hne
  have hx : x ∈ insert y y := by
    rw [← h]
    exact ZFSet.mem_insert x x
  have hy : y ∈ insert x x := by
    rw [h]
    exact ZFSet.mem_insert y y
  rcases ZFSet.mem_insert_iff.mp hx with he | hx
  · exact hne he
  rcases ZFSet.mem_insert_iff.mp hy with he | hy
  · exact hne he.symm
  exact (ZFSet.mem_wf.asymmetric x y hx) hy

lemma exists_natZ_of_vnSucc_eq {A : ZFSet.{u}} {a : ℕ}
    (h : insert A A = natZ a) : ∃ k : ℕ, A = natZ k ∧ a = k + 1 := by
  cases a with
  | zero =>
      have hA : A ∈ (∅ : ZFSet.{u}) := by
        rw [← natZ_zero, ← h]
        exact ZFSet.mem_insert A A
      exact (ZFSet.notMem_empty A hA).elim
  | succ k =>
      refine ⟨k, ?_, rfl⟩
      apply vnSucc_injective_global
      rw [h, natZ_succ]

@[simp] theorem freeRealize_sConsFormula {M : ZFCTransModel.{u}}
    (A B Z : M.carrier) :
    FreeRealize sConsFormula (fun i => Fin.elim0 i) ![A, B, Z] ↔
      ∃ a b : ℕ, A.1 = natZ a ∧ B.1 = natZ b ∧ Z.1 = natZ (sCons a b) := by
  rw [sConsFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨t, ht⟩
    rw [ZFCForcingTruth.snoc_triple, sConsBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree] at ht
    have hs : (![A, B, Z, t] : Fin 4 → M.carrier) ∘ ![0, 3] = ![A, t] := by
      funext i
      fin_cases i <;> rfl
    have hp : (![A, B, Z, t] : Fin 4 → M.carrier) ∘ ![3, 1, 2] = ![t, B, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [hs, hp, freeRealize_successorFormula, freeRealize_naturalPairFormula] at ht
    obtain ⟨a, b, hta, hb, hzcode⟩ := ht.2
    have hsucc : insert A.1 A.1 = natZ a := ht.1.symm.trans hta
    obtain ⟨k, hk, rfl⟩ := exists_natZ_of_vnSucc_eq hsucc
    exact ⟨k, b, hk, hb, by simpa [sCons] using hzcode⟩
  · rintro ⟨a, b, hA, hB, hZ⟩
    have hA' : A = natParam M a := Subtype.ext hA
    have hB' : B = natParam M b := Subtype.ext hB
    have hZ' : Z = natParam M (sCons a b) := Subtype.ext hZ
    rw [hA', hB', hZ']
    refine ⟨natParam M (a + 1), ?_⟩
    rw [ZFCForcingTruth.snoc_triple, sConsBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have hs : (![natParam M a, natParam M b, natParam M (sCons a b),
        natParam M (a + 1)] : Fin 4 → M.carrier) ∘ ![0, 3] =
        ![natParam M a, natParam M (a + 1)] := by
      funext i
      fin_cases i <;> rfl
    have hp : (![natParam M a, natParam M b, natParam M (sCons a b),
        natParam M (a + 1)] : Fin 4 → M.carrier) ∘ ![3, 1, 2] =
        ![natParam M (a + 1), natParam M b, natParam M (sCons a b)] := by
      funext i
      fin_cases i <;> rfl
    rw [hs, hp, freeRealize_successorFormula, freeRealize_naturalPairFormula]
    exact ⟨natZ_succ a, a + 1, b, rfl, rfl, rfl⟩

#print axioms freeRealize_sNatFormula
#print axioms freeRealize_sConsFormula


/-- Parameterless formula for both components of `Nat.unpair`. -/
def unpairFormula : FreeFormula 0 3 := reindexFree ![1, 2, 0] naturalPairFormula

@[simp] theorem freeRealize_unpairFormula {M : ZFCTransModel.{u}}
    (N A B : M.carrier) :
    FreeRealize unpairFormula (fun i => Fin.elim0 i) ![N, A, B] ↔
      ∃ n a b : ℕ, N.1 = natZ n ∧ A.1 = natZ a ∧ B.1 = natZ b ∧
        Nat.unpair n = (a, b) := by
  rw [unpairFormula, freeRealize_reindexFree]
  have h : (![N, A, B] : Fin 3 → M.carrier) ∘ ![1, 2, 0] = ![A, B, N] := by
    funext i
    fin_cases i <;> rfl
  rw [h, freeRealize_naturalPairFormula]
  constructor
  · rintro ⟨a, b, ha, hb, hn⟩
    exact ⟨Nat.pair a b, a, b, hn, ha, hb, Nat.unpair_pair a b⟩
  · rintro ⟨n, a, b, hn, ha, hb, hu⟩
    have hp := Nat.pair_unpair n
    rw [hu] at hp
    exact ⟨a, b, ha, hb, by rw [hp]; exact hn⟩

#print axioms freeRealize_unpairFormula


end SatisfactionExtraction.Arithmetic

namespace HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

/-- The static parameter which denotes the assignment graph in the unclosed
body.  The preceding parameters are the formula's own parameters followed by
one parameter for each finite numeral. -/
def graphParam (k n : ℕ) : Fin ((k + n) + 1) := Fin.last (k + n)

/-- An original static parameter, embedded before the numeral parameters and
the final graph parameter. -/
def originalParam {k n : ℕ} (i : Fin k) : Fin ((k + n) + 1) :=
  Fin.castSucc (Fin.castAdd n i)

/-- The parameter denoting `natZ i`. -/
def numeralParam {k n : ℕ} (i : Fin n) : Fin ((k + n) + 1) :=
  Fin.castSucc (Fin.natAdd k i)

/-- Before existentially closing the assignment, the body says that the graph
has every value `xs i` at `natZ i`, and that `χ` holds of `xs`. -/
noncomputable def tupleBody {k n : ℕ}
    (χ : setLanguage.BoundedFormula (Fin k) n) :
    setLanguage.BoundedFormula (Fin ((k + n) + 1)) n :=
  (FirstOrder.Language.BoundedFormula.iInf fun i : Fin n =>
      ZFCForcingHL.Architecture.pairMem
        (SetFormula.param (numeralParam i))
        (SetFormula.bvar i) (SetFormula.param (graphParam k n))) ⊓
    χ.subst (fun i => FirstOrder.Language.Term.var (originalParam i))

/-- A unary formula reading a finite assignment graph.  Existential closure is
performed while the graph is still a static parameter; the final relabeling
turns that parameter back into the sole bounded variable. -/
noncomputable def tupleRealizeFormula {k n : ℕ}
    (χ : setLanguage.BoundedFormula (Fin k) n) :
    setLanguage.BoundedFormula (Fin (k + n)) 1 :=
  FirstOrder.Language.BoundedFormula.relabel
    (Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j : Fin (k + n) => Sum.inl j))
    (tupleBody χ).exs

/-- The internal parameters denoting finite von-Neumann numerals. -/
noncomputable def numeralParams (M : ZFCTransModel.{u}) (n : ℕ) : Fin n → M.carrier :=
  fun i => ⟨natZ i.1, M.transitive M.omega_mem (natZ_mem_omega i.1)⟩

@[simp] theorem numeralParams_val (M : ZFCTransModel.{u}) {n : ℕ} (i : Fin n) :
    (numeralParams M n i).1 = natZ i.1 := rfl

@[simp] theorem snoc_graphParam {k n : ℕ} {α : Type*}
    (params : Fin (k + n) → α) (t : α) :
    (Fin.snoc params t : Fin ((k + n) + 1) → α) (graphParam k n) = t := by
  exact Fin.snoc_last (α := fun _ : Fin ((k + n) + 1) => α) t params

@[simp] theorem snoc_originalParam {k n : ℕ} {α : Type*}
    (params : Fin (k + n) → α) (t : α) (i : Fin k) :
    (Fin.snoc params t : Fin ((k + n) + 1) → α) (originalParam i) =
      params (Fin.castAdd n i) := by
  exact Fin.snoc_castSucc (α := fun _ : Fin ((k + n) + 1) => α)
    t params (Fin.castAdd n i)

@[simp] theorem snoc_numeralParam (M : ZFCTransModel.{u}) {k n : ℕ}
    (v : Fin k → M.carrier) (t : M.carrier) (i : Fin n) :
    (Fin.snoc (Fin.append v (numeralParams M n)) t : Fin ((k + n) + 1) → M.carrier)
      (numeralParam i) = numeralParams M n i := by
  rw [numeralParam, Fin.snoc_castSucc]
  exact Fin.append_right v (numeralParams M n) i

/-- Semantics of `tupleRealizeFormula`: existentially read all graph entries,
then realize the original formula. -/
theorem unaryRealize_tupleRealizeFormula (M : ZFCTransModel.{u})
    {k n : ℕ} (χ : setLanguage.BoundedFormula (Fin k) n)
    (v : Fin k → M.carrier) (t : M.carrier) :
    let _ := carrierStructure M.carrier
    UnaryRealize M.carrier (tupleRealizeFormula χ)
      (Fin.append v (numeralParams M n)) t ↔
      ∃ xs : Fin n → M.carrier,
        (∀ i, ZFSet.pair (natZ i.1) (xs i).1 ∈ t.1) ∧ χ.Realize v xs := by
  let _ := carrierStructure M.carrier
  let params := Fin.append v (numeralParams M n)
  have hparams :
      (Sum.elim params ![t] ∘
        Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j : Fin (k + n) => Sum.inl j)) =
        Fin.snoc params t := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [params]
  change (tupleRealizeFormula χ).Realize params ![t] ↔ _
  rw [tupleRealizeFormula, FirstOrder.Language.BoundedFormula.realize_relabel]
  simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [hparams]
  rw [Matrix.empty_eq (![t] ∘ Fin.natAdd 1)]
  change (tupleBody χ).exs.Realize (Fin.snoc params t) ↔ _
  rw [FirstOrder.Language.BoundedFormula.realize_exs]
  apply exists_congr
  intro xs
  rw [tupleBody, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_iInf]
  have hreads : (∀ i : Fin n,
      (ZFCForcingHL.Architecture.pairMem
        (SetFormula.param (numeralParam i))
        (SetFormula.bvar i) (SetFormula.param (graphParam k n))).Realize
        (Fin.snoc params t) xs) ↔
      ∀ i, ZFSet.pair (natZ i.1) (xs i).1 ∈ t.1 := by
    apply forall_congr'
    intro i
    rw [ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]
    simp only [SetFormula.realize_param, SetFormula.realize_bvar]
    rw [snoc_numeralParam, snoc_graphParam]
    rfl
  rw [hreads]
  apply and_congr_right
  intro _
  rw [FirstOrder.Language.BoundedFormula.realize_subst]
  have hown :
      (fun i => (FirstOrder.Language.Term.var (originalParam i) :
        setLanguage.Term (Fin ((k + n) + 1))).realize
        (Fin.snoc params t : Fin ((k + n) + 1) → M.carrier)) = v := by
    funext i
    simp [params]
  rw [hown]

/-- Extending a finite assignment by its last value is insertion of one ordered
pair into its graph. -/
@[simp] theorem tupleCode_snoc {W : ZFSet.{u}} {n : ℕ}
    (xs : Fin n → W) (a : W) :
    tupleCode (Fin.snoc xs a) =
      insert (ZFSet.pair (natZ n) a.1) (tupleCode xs) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, _hx, y, _hy, rfl, j, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
    refine Fin.lastCases ?_ (fun i => ?_) j
    · apply ZFSet.mem_insert_iff.mpr
      exact Or.inl (by simp)
    · apply ZFSet.mem_insert_iff.mpr
      apply Or.inr
      exact (pair_mem_tupleCode_iff xs).mpr ⟨i, rfl, by simp⟩
  · intro hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact (pair_mem_tupleCode_iff (Fin.snoc xs a)).mpr
        ⟨Fin.last n, rfl, by simp⟩
    · obtain ⟨x, _hx, y, _hy, rfl, j, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
      exact (pair_mem_tupleCode_iff (Fin.snoc xs a)).mpr
        ⟨j.castSucc, rfl, by simp⟩

/-- A power-set bound containing all graphs from `natZ n` to `W`. -/
noncomputable def assignmentBound (M : ZFCTransModel.{u}) {W : ZFSet.{u}}
    (hW : W ∈ M.carrier) (n : ℕ) : ZFSet.{u} :=
  CohenLevy.graphPowerBound M (CohenLevy.natZ_mem_carrier M n) hW

theorem assignmentBound_mem (M : ZFCTransModel.{u}) {W : ZFSet.{u}}
    (hW : W ∈ M.carrier) (n : ℕ) : assignmentBound M hW n ∈ M.carrier :=
  CohenLevy.graphPowerBound_mem M (CohenLevy.natZ_mem_carrier M n) hW

/-- The internal set of all total graphs `natZ n → W`. -/
noncomputable def assignmentSet (M : ZFCTransModel.{u}) {W : ZFSet.{u}}
    (hW : W ∈ M.carrier) (n : ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun t => ZFSet.IsFunc (natZ n) W t) (assignmentBound M hW n)

theorem assignmentSet_mem (M : ZFCTransModel.{u}) {W : ZFSet.{u}}
    (hW : W ∈ M.carrier) (n : ℕ) : assignmentSet M hW n ∈ M.carrier := by
  let _ := carrierStructure M.carrier
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (assignmentBound_mem M hW n) _
    (CohenLevy.SetFormula.isFunc (SetFormula.param 0) (SetFormula.param 1)
      (SetFormula.bvar 0))
    ![⟨natZ n, CohenLevy.natZ_mem_carrier M n⟩, ⟨W, hW⟩]
  intro z _hz
  change (CohenLevy.SetFormula.isFunc (SetFormula.param 0) (SetFormula.param 1)
    (SetFormula.bvar 0)).Realize
      ![⟨natZ n, CohenLevy.natZ_mem_carrier M n⟩, ⟨W, hW⟩] ![z] ↔ _
  rw [CohenLevy.realize_isFunc]
  rfl

@[simp] theorem mem_assignmentSet (M : ZFCTransModel.{u}) {W t : ZFSet.{u}}
    (hW : W ∈ M.carrier) (n : ℕ) :
    t ∈ assignmentSet M hW n ↔
      t ∈ assignmentBound M hW n ∧ ZFSet.IsFunc (natZ n) W t := by
  exact ZFSet.mem_sep

theorem isFunc_of_mem_assignmentSet (M : ZFCTransModel.{u}) {W t : ZFSet.{u}}
    (hW : W ∈ M.carrier) {n : ℕ} (ht : t ∈ assignmentSet M hW n) :
    ZFSet.IsFunc (natZ n) W t :=
  (mem_assignmentSet M hW n).mp ht |>.2

theorem tupleCode_mem_assignmentSet (M : ZFCTransModel.{u}) {W : ZFSet.{u}}
    (hW : W ∈ M.carrier) {n : ℕ} (xs : Fin n → W) :
    tupleCode xs ∈ assignmentSet M hW n := by
  have hf := isFunc_tupleCode xs
  apply (mem_assignmentSet M hW n).mpr
  refine ⟨?_, hf⟩
  exact (CohenLevy.mem_graphPowerBound M (CohenLevy.natZ_mem_carrier M n) hW).mpr
    ⟨tupleCode_mem M hW xs, hf.1⟩

/-- A total graph with the indicated values at all numerals is exactly the
canonical tuple graph. -/
theorem eq_tupleCode_of_isFunc {W t : ZFSet.{u}} {n : ℕ}
    (ht : ZFSet.IsFunc (natZ n) W t) (xs : Fin n → W)
    (hmem : ∀ i, ZFSet.pair (natZ i.1) (xs i).1 ∈ t) : t = tupleCode xs := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, y, _hy, rfl⟩ := ZFSet.mem_prod.mp (ht.1 hz)
    obtain ⟨j, hj, rfl⟩ := mem_natZ_iff.mp hx
    let i : Fin n := ⟨j, hj⟩
    obtain ⟨y₀, _hy₀, hu⟩ := ht.2 (natZ j) (natZ_mem_natZ_iff.mpr hj)
    have hy : y = (xs i).1 :=
      (hu y hz).trans (hu (xs i).1 (hmem i)).symm
    subst y
    exact (pair_mem_tupleCode_iff xs).mpr ⟨i, rfl, rfl⟩
  · intro hz
    obtain ⟨x, _hx, y, _hy, rfl, i, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
    exact hmem i

/-- Reconstruct the finite assignment represented by a total graph. -/
noncomputable def graphAssignment {W t : ZFSet.{u}} {n : ℕ}
    (ht : ZFSet.IsFunc (natZ n) W t) : Fin n → W :=
  fun i =>
    let h := ht.2 (natZ i.1) (natZ_mem_natZ_iff.mpr i.2)
    ⟨Classical.choose h, by
      exact (ZFSet.pair_mem_prod.mp (ht.1 (Classical.choose_spec h).1)).2⟩

@[simp] theorem pair_graphAssignment {W t : ZFSet.{u}} {n : ℕ}
    (ht : ZFSet.IsFunc (natZ n) W t) (i : Fin n) :
    ZFSet.pair (natZ i.1) (graphAssignment ht i).1 ∈ t := by
  exact (Classical.choose_spec (ht.2 (natZ i.1) (natZ_mem_natZ_iff.mpr i.2))).1

theorem eq_tupleCode_graphAssignment {W t : ZFSet.{u}} {n : ℕ}
    (ht : ZFSet.IsFunc (natZ n) W t) : t = tupleCode (graphAssignment ht) := by
  exact eq_tupleCode_of_isFunc ht (graphAssignment ht) (pair_graphAssignment ht)

/-- Members of the assignment universe are precisely the canonical tuple
graphs. -/
theorem mem_assignmentSet_iff_exists_tupleCode (M : ZFCTransModel.{u})
    {W t : ZFSet.{u}} (hW : W ∈ M.carrier) {n : ℕ} :
    t ∈ assignmentSet M hW n ↔ ∃ xs : Fin n → W, t = tupleCode xs := by
  constructor
  · intro ht
    have hf := isFunc_of_mem_assignmentSet M hW ht
    exact ⟨graphAssignment hf, eq_tupleCode_graphAssignment hf⟩
  · rintro ⟨xs, rfl⟩
    exact tupleCode_mem_assignmentSet M hW xs

/-- Semantics on a total graph over `W`, with all quantifiers of `φ`
relativized to `W`. -/
theorem unaryRealize_tupleRealizeFormula_relativize (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (v : Fin m → W.1) (t : M.carrier)
    (ht : ZFSet.IsFunc (natZ n) W.1 t.1) :
    UnaryRealize M.carrier (tupleRealizeFormula (relativize φ))
      (Fin.append (liftParams W v) (numeralParams M n)) t ↔
      ∃ xs : Fin n → W.1, t.1 = tupleCode xs ∧
        let _ := carrierStructure (W.1 : Set ZFSet.{u})
        φ.Realize v xs := by
  let _ := carrierStructure M.carrier
  apply Iff.trans (unaryRealize_tupleRealizeFormula M (relativize φ)
    (liftParams W v) t)
  constructor
  · rintro ⟨xs, hmem, hreal⟩
    have hxW (i : Fin n) : (xs i).1 ∈ W.1 :=
      (ZFSet.pair_mem_prod.mp (ht.1 (hmem i))).2
    let xsW : Fin n → W.1 := fun i => ⟨(xs i).1, hxW i⟩
    have hlift : liftBound W xsW = xs := by
      funext i
      exact Subtype.ext rfl
    refine ⟨xsW, eq_tupleCode_of_isFunc ht xsW hmem, ?_⟩
    apply (realize_relativize W φ v xsW).mp
    rwa [hlift]
  · rintro ⟨xs, htx, hreal⟩
    refine ⟨liftBound W xs, ?_, (realize_relativize W φ v xs).mpr hreal⟩
    intro i
    rw [htx]
    exact (pair_mem_tupleCode_iff xs).mpr ⟨i, rfl, rfl⟩

/-- The external predicate represented by `tupleRealizeFormula` on the
assignment universe. -/
def TupleSatisfaction (W : ZFSet.{u}) {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W) (t : ZFSet.{u}) :
    Prop :=
  ∃ xs : Fin n → W, t = tupleCode xs ∧
    let _ := carrierStructure (W : Set ZFSet.{u})
    φ.Realize v xs

/-- The internal satisfaction set for one fixed formula and parameter tuple. -/
noncomputable def satisfactionSet (M : ZFCTransModel.{u}) (W : M.carrier)
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1) :
    ZFSet.{u} :=
  ZFSet.sep (TupleSatisfaction W.1 φ v) (assignmentSet M W.2 n)

/-- Formula separation produces the satisfaction set; no external separation
or arbitrary `M → Prop` syntax is used. -/
theorem satisfactionSet_mem (M : ZFCTransModel.{u}) (W : M.carrier)
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1) :
    satisfactionSet M W φ v ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (assignmentSet_mem M W.2 n) _
    (tupleRealizeFormula (relativize φ))
    (Fin.append (liftParams W v) (numeralParams M n))
  intro z hz
  exact unaryRealize_tupleRealizeFormula_relativize M W φ v z
    (isFunc_of_mem_assignmentSet M W.2 hz)

@[simp] theorem mem_satisfactionSet (M : ZFCTransModel.{u}) (W : M.carrier)
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1)
    {t : ZFSet.{u}} :
    t ∈ satisfactionSet M W φ v ↔
      t ∈ assignmentSet M W.2 n ∧ TupleSatisfaction W.1 φ v t := by
  exact ZFSet.mem_sep

/-- The defining correctness equation for a fixed satisfaction section. -/
@[simp] theorem tupleCode_mem_satisfactionSet (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (v : Fin m → W.1) (xs : Fin n → W.1) :
    tupleCode xs ∈ satisfactionSet M W φ v ↔
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      φ.Realize v xs := by
  let _ := carrierStructure (W.1 : Set ZFSet.{u})
  rw [mem_satisfactionSet]
  constructor
  · rintro ⟨_ht, ys, heq, hreal⟩
    have hxy : xs = ys := tupleCode_injective heq
    rwa [hxy]
  · intro hreal
    exact ⟨tupleCode_mem_assignmentSet M W.2 xs, xs, rfl, hreal⟩

/-- Extensional uniqueness of a satisfaction section on the assignment
universe.  This is the relevant uniqueness property for a recursion step. -/
theorem satisfactionSet_unique (M : ZFCTransModel.{u}) (W : M.carrier)
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1)
    {S : ZFSet.{u}} (hsub : S ⊆ assignmentSet M W.2 n)
    (hmem : ∀ xs : Fin n → W.1, tupleCode xs ∈ S ↔
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      φ.Realize v xs) :
    S = satisfactionSet M W φ v := by
  let _ := carrierStructure (W.1 : Set ZFSet.{u})
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨xs, rfl⟩ := (mem_assignmentSet_iff_exists_tupleCode M W.2).mp (hsub hz)
    exact (tupleCode_mem_satisfactionSet M W φ v xs).mpr ((hmem xs).mp hz)
  · intro hz
    have hza := (mem_satisfactionSet M W φ v).mp hz |>.1
    obtain ⟨xs, rfl⟩ := (mem_assignmentSet_iff_exists_tupleCode M W.2).mp hza
    exact (hmem xs).mpr ((tupleCode_mem_satisfactionSet M W φ v xs).mp hz)

/-- The canonical satisfaction section attached to a coded assignment. -/
noncomputable def codedSatisfactionSet (M : ZFCTransModel.{u}) (W : M.carrier)
    (a : CodedAssignment W.1) : ZFSet.{u} :=
  satisfactionSet M W a.formula a.params

theorem codedSatisfactionSet_mem (M : ZFCTransModel.{u}) (W : M.carrier)
    (a : CodedAssignment W.1) : codedSatisfactionSet M W a ∈ M.carrier :=
  satisfactionSet_mem M W a.formula a.params

/-- Unary satisfaction is membership of the one-entry assignment graph in the
canonical section. -/
@[simp] theorem tupleCode_single_mem_codedSatisfactionSet
    (M : ZFCTransModel.{u}) (W : M.carrier) (a : CodedAssignment W.1)
    (x : W.1) :
    tupleCode ![x] ∈ codedSatisfactionSet M W a ↔
      UnaryRealize (W.1 : Set ZFSet.{u}) a.formula a.params x := by
  exact tupleCode_mem_satisfactionSet M W a.formula a.params ![x]

/-- On a valid code, `CodedSatisfaction` is exactly a membership statement in
an internal fixed-formula satisfaction section. -/
theorem codedSatisfaction_iff_mem_codedSatisfactionSet
    (M : ZFCTransModel.{u}) (W : M.carrier) (a : CodedAssignment W.1)
    {c t x : ZFSet.{u}} (hc : c = formulaCode a.formula)
    (ht : t = tupleCode a.params) :
    CodedSatisfaction W.1 c t x ↔
      ∀ hx : x ∈ W.1,
        tupleCode ![⟨x, hx⟩] ∈ codedSatisfactionSet M W a := by
  constructor
  · intro h hx
    exact (tupleCode_single_mem_codedSatisfactionSet M W a ⟨x, hx⟩).mpr
      (h.2 a hc ht hx)
  · intro h
    refine ⟨⟨a, hc, ht⟩, ?_⟩
    intro b hbc hbt hbx
    have hreal := (tupleCode_single_mem_codedSatisfactionSet M W a ⟨x, hbx⟩).mp
      (h hbx)
    have hab : a = b := codedAssignment_eq_of_code_eq a b
      (hc.symm.trans hbc) (ht.symm.trans hbt)
    rw [← hab]
    exact hreal

/-- A bounded formula packaged with its bounded arity. -/
abbrev SizedFormula (m : ℕ) := Σ n : ℕ, setLanguage.BoundedFormula (Fin m) n

/-- The finite list of all subformulas, retaining the arity at which each
occurs. -/
def subformulaSections {m : ℕ} : ∀ {n : ℕ},
    setLanguage.BoundedFormula (Fin m) n → List (SizedFormula m)
  | n, .falsum => [⟨n, .falsum⟩]
  | n, .equal s t => [⟨n, .equal s t⟩]
  | n, .rel R ts => [⟨n, .rel R ts⟩]
  | n, .imp φ ψ => ⟨n, .imp φ ψ⟩ :: subformulaSections φ ++ subformulaSections ψ
  | n, .all φ => ⟨n, .all φ⟩ :: subformulaSections φ

/-- The arithmetic key of a section: formula code followed by bounded arity. -/
noncomputable def sectionKey {m : ℕ} (e : SizedFormula m) : ZFSet.{u} :=
  ZFSet.pair (natZ (Encodable.encode (m, rawCode e.2))) (natZ e.1)

/-- One graph entry in a finite satisfaction certificate. -/
noncomputable def sectionEntry (M : ZFCTransModel.{u}) (W : M.carrier)
    {m : ℕ} (v : Fin m → W.1) (e : SizedFormula m) : ZFSet.{u} :=
  ZFSet.pair (sectionKey e) (satisfactionSet M W e.2 v)

/-- The finite graph of all sections in a list. -/
noncomputable def sectionCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m : ℕ} (v : Fin m → W.1) : List (SizedFormula m) → ZFSet.{u}
  | [] => ∅
  | e :: l => insert (sectionEntry M W v e) (sectionCertificate M W v l)

theorem insert_mem_carrier (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : insert a b ∈ M.carrier := by
  have heq : insert a b = ({a} : ZFSet.{u}) ∪ b := by
    ext z
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
  rw [heq]
  exact union_mem' M (singleton_mem M ha) hb

theorem sectionKey_mem (M : ZFCTransModel.{u}) {m : ℕ} (e : SizedFormula m) :
    sectionKey.{u} e ∈ M.carrier := by
  exact pair_mem_pair M (CohenLevy.natZ_mem_carrier M _)
    (CohenLevy.natZ_mem_carrier M _)

theorem sectionEntry_mem (M : ZFCTransModel.{u}) (W : M.carrier)
    {m : ℕ} (v : Fin m → W.1) (e : SizedFormula m) :
    sectionEntry M W v e ∈ M.carrier := by
  exact pair_mem_pair M (sectionKey_mem M e) (satisfactionSet_mem M W e.2 v)

theorem sectionCertificate_mem (M : ZFCTransModel.{u}) (W : M.carrier)
    {m : ℕ} (v : Fin m → W.1) (l : List (SizedFormula m)) :
    sectionCertificate M W v l ∈ M.carrier := by
  induction l with
  | nil => exact empty_mem M
  | cons e l ih =>
      exact insert_mem_carrier M (sectionEntry_mem M W v e) ih

@[simp] theorem mem_sectionCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m : ℕ} (v : Fin m → W.1) (l : List (SizedFormula m)) {z : ZFSet.{u}} :
    z ∈ sectionCertificate M W v l ↔
      ∃ e : SizedFormula m, e ∈ l ∧ z = sectionEntry M W v e := by
  induction l with
  | nil => simp [sectionCertificate]
  | cons e l ih =>
      simp only [sectionCertificate, ZFSet.mem_insert_iff, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h
        · exact ⟨e, Or.inl rfl, rfl⟩
        · obtain ⟨d, hd, rfl⟩ := ih.mp h
          exact ⟨d, Or.inr hd, rfl⟩
      · rintro ⟨d, rfl | hd, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨d, hd, rfl⟩)

@[simp] theorem self_mem_subformulaSections {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n) :
    (⟨n, φ⟩ : SizedFormula m) ∈ subformulaSections φ := by
  cases φ <;> simp [subformulaSections]

theorem imp_left_mem_subformulaSections {m n : ℕ}
    (φ ψ : setLanguage.BoundedFormula (Fin m) n) :
    (⟨n, φ⟩ : SizedFormula m) ∈ subformulaSections (.imp φ ψ) := by
  simp [subformulaSections, self_mem_subformulaSections]

theorem imp_right_mem_subformulaSections {m n : ℕ}
    (φ ψ : setLanguage.BoundedFormula (Fin m) n) :
    (⟨n, ψ⟩ : SizedFormula m) ∈ subformulaSections (.imp φ ψ) := by
  simp [subformulaSections, self_mem_subformulaSections]

theorem all_body_mem_subformulaSections {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) (n + 1)) :
    (⟨n + 1, φ⟩ : SizedFormula m) ∈ subformulaSections (.all φ) := by
  simp [subformulaSections, self_mem_subformulaSections]

theorem mem_imp_of_mem_left {m n : ℕ}
    (φ ψ : setLanguage.BoundedFormula (Fin m) n) {e : SizedFormula m}
    (he : e ∈ subformulaSections φ) : e ∈ subformulaSections (.imp φ ψ) := by
  simp [subformulaSections, he]

theorem mem_imp_of_mem_right {m n : ℕ}
    (φ ψ : setLanguage.BoundedFormula (Fin m) n) {e : SizedFormula m}
    (he : e ∈ subformulaSections ψ) : e ∈ subformulaSections (.imp φ ψ) := by
  simp [subformulaSections, he]

theorem mem_all_of_mem_body {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) (n + 1)) {e : SizedFormula m}
    (he : e ∈ subformulaSections φ) : e ∈ subformulaSections (.all φ) := by
  simp [subformulaSections, he]

/-- Every implication node in a subformula list has its left child there. -/
theorem imp_left_mem_of_mem {m rootN n : ℕ}
    {root : setLanguage.BoundedFormula (Fin m) rootN}
    {φ ψ : setLanguage.BoundedFormula (Fin m) n}
    (h : (⟨n, .imp φ ψ⟩ : SizedFormula m) ∈ subformulaSections root) :
    (⟨n, φ⟩ : SizedFormula m) ∈ subformulaSections root := by
  induction root with
  | falsum =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | equal s t =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | rel R ts =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | imp α β ihα ihβ =>
      simp only [subformulaSections, List.mem_append, List.mem_cons] at h
      rcases h with (h | h) | h
      · cases h
        exact imp_left_mem_subformulaSections _ _
      · exact mem_imp_of_mem_left α β (ihα h)
      · exact mem_imp_of_mem_right α β (ihβ h)
  | all α ih =>
      simp only [subformulaSections, List.mem_cons] at h
      rcases h with h | h
      · cases h
      · exact mem_all_of_mem_body α (ih h)

/-- Every implication node in a subformula list has its right child there. -/
theorem imp_right_mem_of_mem {m rootN n : ℕ}
    {root : setLanguage.BoundedFormula (Fin m) rootN}
    {φ ψ : setLanguage.BoundedFormula (Fin m) n}
    (h : (⟨n, .imp φ ψ⟩ : SizedFormula m) ∈ subformulaSections root) :
    (⟨n, ψ⟩ : SizedFormula m) ∈ subformulaSections root := by
  induction root with
  | falsum =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | equal s t =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | rel R ts =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | imp α β ihα ihβ =>
      simp only [subformulaSections, List.mem_append, List.mem_cons] at h
      rcases h with (h | h) | h
      · cases h
        exact imp_right_mem_subformulaSections _ _
      · exact mem_imp_of_mem_left α β (ihα h)
      · exact mem_imp_of_mem_right α β (ihβ h)
  | all α ih =>
      simp only [subformulaSections, List.mem_cons] at h
      rcases h with h | h
      · cases h
      · exact mem_all_of_mem_body α (ih h)

/-- Every universal-quantifier node has its body at the successor arity. -/
theorem all_body_mem_of_mem {m rootN n : ℕ}
    {root : setLanguage.BoundedFormula (Fin m) rootN}
    {φ : setLanguage.BoundedFormula (Fin m) (n + 1)}
    (h : (⟨n, .all φ⟩ : SizedFormula m) ∈ subformulaSections root) :
    (⟨n + 1, φ⟩ : SizedFormula m) ∈ subformulaSections root := by
  induction root with
  | falsum =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | equal s t =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | rel R ts =>
      simp only [subformulaSections, List.mem_singleton, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
  | imp α β ihα ihβ =>
      simp only [subformulaSections, List.mem_append, List.mem_cons] at h
      rcases h with (h | h) | h
      · cases h
      · exact mem_imp_of_mem_left α β (ihα h)
      · exact mem_imp_of_mem_right α β (ihβ h)
  | all α ih =>
      simp only [subformulaSections, List.mem_cons] at h
      rcases h with h | h
      · cases h
        exact all_body_mem_subformulaSections _
      · exact mem_all_of_mem_body α (ih h)

theorem sectionEntry_mem_certificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m : ℕ} (v : Fin m → W.1) {l : List (SizedFormula m)}
    {e : SizedFormula m} (he : e ∈ l) :
    sectionEntry M W v e ∈ sectionCertificate M W v l := by
  exact (mem_sectionCertificate M W v l).mpr ⟨e, he, rfl⟩

/-- Formula code and arity determine a section key. -/
theorem sectionKey_injective {m : ℕ} :
    Function.Injective (fun e : SizedFormula m => sectionKey.{u} e) := by
  rintro ⟨n, φ⟩ ⟨k, ψ⟩ h
  obtain ⟨hc, hn⟩ := ZFSet.pair_inj.mp h
  have hn' : n = k := natZ_injective hn
  subst k
  have hc' : Encodable.encode (m, rawCode φ) = Encodable.encode (m, rawCode ψ) :=
    natZ_injective hc
  have hp : (m, rawCode φ) = (m, rawCode ψ) := Encodable.encode_injective hc'
  have hr : rawCode φ = rawCode ψ := congrArg Prod.snd hp
  have hφ : φ = ψ := rawCode_injective hr
  subst ψ
  rfl

theorem sizedFormula_mem_of_sectionEntry_mem (M : ZFCTransModel.{u})
    (W : M.carrier) {m : ℕ} (v : Fin m → W.1) {l : List (SizedFormula m)}
    {e : SizedFormula m} (h : sectionEntry M W v e ∈ sectionCertificate M W v l) :
    e ∈ l := by
  obtain ⟨d, hd, heq⟩ := (mem_sectionCertificate M W v l).mp h
  have hed : e = d := sectionKey_injective (ZFSet.pair_inj.mp heq).1
  rwa [hed]

/-- The canonical finite certificate for a root formula. -/
noncomputable def tarskiCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1) :
    ZFSet.{u} :=
  sectionCertificate M W v (subformulaSections φ)

theorem tarskiCertificate_mem (M : ZFCTransModel.{u}) (W : M.carrier)
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1) :
    tarskiCertificate M W φ v ∈ M.carrier :=
  sectionCertificate_mem M W v (subformulaSections φ)

theorem root_sectionEntry_mem_tarskiCertificate (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (v : Fin m → W.1) :
    sectionEntry M W v ⟨n, φ⟩ ∈ tarskiCertificate M W φ v := by
  exact sectionEntry_mem_certificate M W v (self_mem_subformulaSections φ)

/-- Any value attached to the root key in the canonical certificate is the
root's satisfaction section. -/
theorem eq_satisfactionSet_of_root_pair_mem (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (v : Fin m → W.1) {S : ZFSet.{u}}
    (h : ZFSet.pair (sectionKey (⟨n, φ⟩ : SizedFormula m)) S ∈
      tarskiCertificate M W φ v) :
    S = satisfactionSet M W φ v := by
  obtain ⟨e, he, hp⟩ := (mem_sectionCertificate M W v (subformulaSections φ)).mp h
  have hee : (⟨n, φ⟩ : SizedFormula m) = e :=
    sectionKey_injective (ZFSet.pair_inj.mp hp).1
  subst e
  exact (ZFSet.pair_inj.mp hp).2

/-- Closure of arbitrary certificate entries under implication on the left. -/
theorem imp_left_sectionEntry_mem_of_mem (M : ZFCTransModel.{u})
    (W : M.carrier) {m rootN n : ℕ}
    {root : setLanguage.BoundedFormula (Fin m) rootN}
    {φ ψ : setLanguage.BoundedFormula (Fin m) n} (v : Fin m → W.1)
    (h : sectionEntry M W v ⟨n, .imp φ ψ⟩ ∈ tarskiCertificate M W root v) :
    sectionEntry M W v ⟨n, φ⟩ ∈ tarskiCertificate M W root v := by
  apply sectionEntry_mem_certificate M W v
  apply imp_left_mem_of_mem
  exact sizedFormula_mem_of_sectionEntry_mem M W v h

/-- Closure of arbitrary certificate entries under implication on the right. -/
theorem imp_right_sectionEntry_mem_of_mem (M : ZFCTransModel.{u})
    (W : M.carrier) {m rootN n : ℕ}
    {root : setLanguage.BoundedFormula (Fin m) rootN}
    {φ ψ : setLanguage.BoundedFormula (Fin m) n} (v : Fin m → W.1)
    (h : sectionEntry M W v ⟨n, .imp φ ψ⟩ ∈ tarskiCertificate M W root v) :
    sectionEntry M W v ⟨n, ψ⟩ ∈ tarskiCertificate M W root v := by
  apply sectionEntry_mem_certificate M W v
  apply imp_right_mem_of_mem
  exact sizedFormula_mem_of_sectionEntry_mem M W v h

/-- Closure of arbitrary certificate entries under universal quantification. -/
theorem all_body_sectionEntry_mem_of_mem (M : ZFCTransModel.{u})
    (W : M.carrier) {m rootN n : ℕ}
    {root : setLanguage.BoundedFormula (Fin m) rootN}
    {φ : setLanguage.BoundedFormula (Fin m) (n + 1)} (v : Fin m → W.1)
    (h : sectionEntry M W v ⟨n, .all φ⟩ ∈ tarskiCertificate M W root v) :
    sectionEntry M W v ⟨n + 1, φ⟩ ∈ tarskiCertificate M W root v := by
  apply sectionEntry_mem_certificate M W v
  apply all_body_mem_of_mem
  exact sizedFormula_mem_of_sectionEntry_mem M W v h

/-- The false section has no canonical assignment graphs. -/
@[simp] theorem tupleCode_mem_section_falsum (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (v : Fin m → W.1) (xs : Fin n → W.1) :
    tupleCode xs ∈ satisfactionSet M W (.falsum : setLanguage.BoundedFormula (Fin m) n) v ↔
      False := by
  rw [tupleCode_mem_satisfactionSet]
  rfl

/-- The atomic equality clause for canonical sections. -/
@[simp] theorem tupleCode_mem_section_equal (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (s t : SetFormula.Term (Fin m) n)
    (v : Fin m → W.1) (xs : Fin n → W.1) :
    tupleCode xs ∈ satisfactionSet M W (.equal s t) v ↔
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs) := by
  rw [tupleCode_mem_satisfactionSet]
  rfl

/-- The atomic membership clause for canonical sections. -/
@[simp] theorem tupleCode_mem_section_mem (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ} (s t : SetFormula.Term (Fin m) n)
    (v : Fin m → W.1) (xs : Fin n → W.1) :
    tupleCode xs ∈ satisfactionSet M W (SetFormula.mem s t) v ↔
      let _ := carrierStructure (W.1 : Set ZFSet.{u})
      (s.realize (Sum.elim v xs)).1 ∈ (t.realize (Sum.elim v xs)).1 := by
  rw [tupleCode_mem_satisfactionSet]
  exact SetFormula.realize_mem s t

/-- The implication clause for canonical sections. -/
@[simp] theorem tupleCode_mem_section_imp (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ}
    (φ ψ : setLanguage.BoundedFormula (Fin m) n) (v : Fin m → W.1)
    (xs : Fin n → W.1) :
    tupleCode xs ∈ satisfactionSet M W (.imp φ ψ) v ↔
      (tupleCode xs ∈ satisfactionSet M W φ v →
        tupleCode xs ∈ satisfactionSet M W ψ v) := by
  simp only [tupleCode_mem_satisfactionSet,
    FirstOrder.Language.BoundedFormula.realize_imp]

/-- The universal-quantifier clause, including the exact pointwise assignment
update `Fin.snoc`. -/
@[simp] theorem tupleCode_mem_section_all (M : ZFCTransModel.{u})
    (W : M.carrier) {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) (n + 1)) (v : Fin m → W.1)
    (xs : Fin n → W.1) :
    tupleCode xs ∈ satisfactionSet M W (.all φ) v ↔
      ∀ a : W.1, tupleCode (Fin.snoc xs a) ∈ satisfactionSet M W φ v := by
  simp only [tupleCode_mem_satisfactionSet,
    FirstOrder.Language.BoundedFormula.realize_all]

/-- Root formulation of coded satisfaction in the concrete finite Tarski
certificate. -/
theorem codedSatisfaction_iff_tarskiCertificate_root
    (M : ZFCTransModel.{u}) (W : M.carrier) (a : CodedAssignment W.1)
    {c t x : ZFSet.{u}} (hc : c = formulaCode a.formula)
    (ht : t = tupleCode a.params) :
    CodedSatisfaction W.1 c t x ↔
      ∀ hx : x ∈ W.1, ∃ S : ZFSet.{u},
        ZFSet.pair (ZFSet.pair c (natZ 1)) S ∈
          tarskiCertificate M W a.formula a.params ∧
        tupleCode ![⟨x, hx⟩] ∈ S := by
  constructor
  · intro h hx
    refine ⟨satisfactionSet M W a.formula a.params, ?_, ?_⟩
    · simpa only [sectionEntry, sectionKey, formulaCode, hc] using
        root_sectionEntry_mem_tarskiCertificate M W a.formula a.params
    · exact (codedSatisfaction_iff_mem_codedSatisfactionSet M W a hc ht).mp h hx
  · intro h
    apply (codedSatisfaction_iff_mem_codedSatisfactionSet M W a hc ht).mpr
    intro hx
    obtain ⟨S, hS, hmem⟩ := h hx
    have hS' : ZFSet.pair (sectionKey (⟨1, a.formula⟩ : SizedFormula a.m)) S ∈
        tarskiCertificate M W a.formula a.params := by
      simpa only [sectionKey, formulaCode, hc] using hS
    have hEq := eq_satisfactionSet_of_root_pair_mem M W a.formula a.params hS'
    rwa [hEq] at hmem

#print axioms tupleCode_snoc
#print axioms unaryRealize_tupleRealizeFormula
#print axioms assignmentSet_mem
#print axioms satisfactionSet_mem
#print axioms tupleCode_mem_satisfactionSet
#print axioms satisfactionSet_unique
#print axioms codedSatisfaction_iff_mem_codedSatisfactionSet
#print axioms sectionKey_injective
#print axioms tarskiCertificate_mem
#print axioms imp_left_sectionEntry_mem_of_mem
#print axioms imp_right_sectionEntry_mem_of_mem
#print axioms all_body_sectionEntry_mem_of_mem
#print axioms eq_satisfactionSet_of_root_pair_mem
#print axioms tupleCode_mem_section_falsum
#print axioms tupleCode_mem_section_equal
#print axioms tupleCode_mem_section_mem
#print axioms tupleCode_mem_section_imp
#print axioms tupleCode_mem_section_all
#print axioms codedSatisfaction_iff_tarskiCertificate_root

end HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

namespace SatisfactionExtraction.RawSemantics

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility

universe u

/-- Successful term decoding is a partial inverse of `termCode`. -/
theorem termCode_eq_of_decodeTerm_eq_some {m n : ℕ} {s : RawTerm}
    {t : SetFormula.Term (Fin m) n} (h : decodeTerm s = some t) :
    termCode t = s := by
  cases s with
  | param i =>
      by_cases hi : i < m
      · simp only [decodeTerm, dif_pos hi, Option.some.injEq] at h
        cases h
        rfl
      · simp [decodeTerm, hi] at h
  | bvar i =>
      by_cases hi : i < n
      · simp only [decodeTerm, dif_pos hi, Option.some.injEq] at h
        cases h
        rfl
      · simp [decodeTerm, hi] at h

/-- Successful formula decoding is a partial inverse of `rawCode`.  This is
useful for certificates whose entries are arbitrary raw codes, rather than
codes initially known to come from bounded formulas. -/
theorem rawCode_eq_of_decodeFormula_eq_some {m : ℕ} :
    ∀ {n : ℕ} {φ : RawFormula}
      {ψ : setLanguage.BoundedFormula (Fin m) n},
      decodeFormula φ = some ψ → rawCode ψ = φ := by
  intro n φ
  induction φ generalizing n with
  | falsum =>
      intro ψ h
      cases h
      rfl
  | equal s t =>
      intro ψ h
      cases hs : (decodeTerm (m := m) (n := n) s) with
      | none => simp [decodeFormula, hs] at h
      | some s' =>
          cases ht : (decodeTerm (m := m) (n := n) t) with
          | none => simp [decodeFormula, hs, ht] at h
          | some t' =>
              simp [decodeFormula, hs, ht] at h
              cases h
              simp only [rawCode, termCode_eq_of_decodeTerm_eq_some hs,
                termCode_eq_of_decodeTerm_eq_some ht]
  | mem s t =>
      intro ψ h
      cases hs : (decodeTerm (m := m) (n := n) s) with
      | none => simp [decodeFormula, hs] at h
      | some s' =>
          cases ht : (decodeTerm (m := m) (n := n) t) with
          | none => simp [decodeFormula, hs, ht] at h
          | some t' =>
              simp [decodeFormula, hs, ht] at h
              cases h
              change RawFormula.mem (termCode s') (termCode t') = RawFormula.mem s t
              rw [termCode_eq_of_decodeTerm_eq_some hs,
                termCode_eq_of_decodeTerm_eq_some ht]
  | imp φ ψ ihφ ihψ =>
      intro χ h
      cases hφ : (decodeFormula (m := m) (n := n) φ) with
      | none => simp [decodeFormula, hφ] at h
      | some φ' =>
          cases hψ : (decodeFormula (m := m) (n := n) ψ) with
          | none => simp [decodeFormula, hφ, hψ] at h
          | some ψ' =>
              simp [decodeFormula, hφ, hψ] at h
              cases h
              simp only [rawCode, ihφ hφ, ihψ hψ]
  | all φ ih =>
      intro ψ h
      cases hφ : (decodeFormula (m := m) (n := n + 1) φ) with
      | none => simp [decodeFormula, hφ] at h
      | some φ' =>
          simp [decodeFormula, hφ] at h
          cases h
          simp only [rawCode, ih hφ]

@[simp] theorem decodeTerm_eq_some_iff {m n : ℕ} {s : RawTerm}
    {t : SetFormula.Term (Fin m) n} :
    decodeTerm s = some t ↔ termCode t = s := by
  constructor
  · exact termCode_eq_of_decodeTerm_eq_some
  · intro h
    rw [← h, decodeTerm_termCode]

@[simp] theorem decodeFormula_eq_some_iff {m n : ℕ} {φ : RawFormula}
    {ψ : setLanguage.BoundedFormula (Fin m) n} :
    decodeFormula φ = some ψ ↔ rawCode ψ = φ := by
  constructor
  · exact rawCode_eq_of_decodeFormula_eq_some
  · intro h
    rw [← h, decodeFormula_rawCode]

/-- Raw term evaluation agrees with the decoded bounded term. -/
theorem rawTermValue_eq_realize_of_decodeTerm_eq_some
    {C : Set ZFSet.{u}} {m n : ℕ} (v : Fin m → C) (xs : Fin n → C)
    {s : RawTerm} {t : SetFormula.Term (Fin m) n}
    (h : decodeTerm s = some t) :
    let _ := carrierStructure C
    rawTermValue v xs s = some (t.realize (Sum.elim v xs)) := by
  let _ := carrierStructure C
  have hc := termCode_eq_of_decodeTerm_eq_some h
  rw [← hc, rawTermValue_termCode]

/-- Raw formula evaluation agrees with any successful bounded decoding.  No
assumption is made that the raw formula was presented as `rawCode ψ`. -/
theorem rawRealize_iff_of_decodeFormula_eq_some
    {C : Set ZFSet.{u}} {m n : ℕ} (v : Fin m → C) (xs : Fin n → C)
    {φ : RawFormula} {ψ : setLanguage.BoundedFormula (Fin m) n}
    (h : decodeFormula φ = some ψ) :
    let _ := carrierStructure C
    rawRealize φ v xs ↔ ψ.Realize v xs := by
  let _ := carrierStructure C
  have hc := rawCode_eq_of_decodeFormula_eq_some h
  rw [← hc]
  exact rawRealize_rawCode ψ v xs

/-- A transparent-code equality is an equality of raw formulas. -/
theorem rawFormulaCode_injective :
    Function.Injective DirectSatisfaction.rawFormulaCode := by
  intro φ ψ h
  apply Encodable.encode_injective (α := RawFormula)
  simpa only [DirectSatisfaction.rawFormulaCode_eq_encode] using h

/-- Transparent term codes are injective. -/
theorem rawTermCode_injective :
    Function.Injective DirectSatisfaction.rawTermCode := by
  intro s t h
  apply Encodable.encode_injective (α := RawTerm)
  simpa only [DirectSatisfaction.rawTermCode_eq_encode] using h

@[simp] theorem rawTermValue_param_of_lt {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) {i : ℕ} (hi : i < m) :
    rawTermValue v xs (.param i) = some (v ⟨i, hi⟩) := by
  simp [rawTermValue, hi]

@[simp] theorem rawTermValue_bvar_of_lt {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) {i : ℕ} (hi : i < n) :
    rawTermValue v xs (.bvar i) = some (xs ⟨i, hi⟩) := by
  simp [rawTermValue, hi]

@[simp] theorem rawTermValue_param_eq_none_iff {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (i : ℕ) :
    rawTermValue v xs (.param i) = none ↔ ¬ i < m := by
  simp [rawTermValue]

@[simp] theorem rawTermValue_bvar_eq_none_iff {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (i : ℕ) :
    rawTermValue v xs (.bvar i) = none ↔ ¬ i < n := by
  simp [rawTermValue]

/-- The new bounded variable in a universal clause is read by `Fin.snoc` at
index `n`, not at index zero and not by an external `Function.update`. -/
@[simp] theorem rawTermValue_bvar_snoc_last {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (a : C) :
    rawTermValue v (Fin.snoc xs a) (.bvar n) = some a := by
  simp [rawTermValue]
  rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl]
  exact Fin.snoc_last (α := fun _ => C) a xs

/-- Old bounded variables are unchanged by the universal-clause extension. -/
@[simp] theorem rawTermValue_bvar_snoc_castSucc {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (a : C) (i : Fin n) :
    rawTermValue v (Fin.snoc xs a) (.bvar i.1) = some (xs i) := by
  simp [rawTermValue, Nat.lt_succ_of_lt i.2]
  rw [show (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = i.castSucc from rfl]
  exact Fin.snoc_castSucc (α := fun _ => C) a xs i

/-- Static parameters are unchanged by extending the bounded assignment. -/
@[simp] theorem rawTermValue_param_snoc {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (a : C) (i : ℕ) :
    rawTermValue v (Fin.snoc xs a) (.param i) = rawTermValue v xs (.param i) := by
  rfl

/-- Exact atomic equality semantics, including the ill-scoped-term cases. -/
@[simp] theorem rawRealize_equal_iff {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (s t : RawTerm) :
    rawRealize (.equal s t) v xs ↔
      ∃ a b : C, rawTermValue v xs s = some a ∧
        rawTermValue v xs t = some b ∧ a = b := by
  cases hs : rawTermValue v xs s <;> cases ht : rawTermValue v xs t <;>
    simp [rawRealize, hs, ht, eq_comm]

/-- Exact atomic membership semantics, including the ill-scoped-term cases. -/
@[simp] theorem rawRealize_mem_iff {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (s t : RawTerm) :
    rawRealize (.mem s t) v xs ↔
      ∃ a b : C, rawTermValue v xs s = some a ∧
        rawTermValue v xs t = some b ∧ a.1 ∈ b.1 := by
  cases hs : rawTermValue v xs s <;> cases ht : rawTermValue v xs t <;>
    simp [rawRealize, hs, ht]

@[simp] theorem rawRealize_imp_iff {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (φ ψ : RawFormula) :
    rawRealize (.imp φ ψ) v xs ↔ (rawRealize φ v xs → rawRealize ψ v xs) :=
  Iff.rfl

@[simp] theorem rawRealize_all_iff {C : Set ZFSet.{u}} {m n : ℕ}
    (v : Fin m → C) (xs : Fin n → C) (φ : RawFormula) :
    rawRealize (.all φ) v xs ↔ ∀ a : C, rawRealize φ v (Fin.snoc xs a) :=
  Iff.rfl

/-- The unique value attached to a standard index in a canonical tuple graph. -/
theorem eq_value_of_pair_mem_tupleCode {W : ZFSet.{u}} {m : ℕ}
    (v : Fin m → W) (i : Fin m) {y : ZFSet.{u}}
    (h : ZFSet.pair (natZ i.1) y ∈ tupleCode v) : y = (v i).1 := by
  obtain ⟨j, hij, hy⟩ := (pair_mem_tupleCode_iff v).mp h
  have hji : j = i := Fin.ext (natZ_injective hij.symm)
  subst j
  exact hy

/-- The graph decoder already present in `SatisfactionAudit` is genuinely
inverse to `tupleCode`, with no additional functionality hypothesis. -/
@[simp] theorem tupleGraphValue_tupleCode {W : ZFSet.{u}} {m : ℕ}
    (v : Fin m → W) (i : Fin m) :
    SatisfactionAudit.tupleGraphValue (isFunc_tupleCode v) i = v i := by
  apply Subtype.ext
  exact (eq_value_of_pair_mem_tupleCode v i
    (SatisfactionAudit.pair_tupleGraphValue_mem (isFunc_tupleCode v) i))

/-- The later graph decoder agrees with the original tuple pointwise. -/
@[simp] theorem graphAssignment_tupleCode {W : ZFSet.{u}} {m : ℕ}
    (v : Fin m → W) :
    SatisfactionCertificate.graphAssignment (isFunc_tupleCode v) = v := by
  funext i
  apply Subtype.ext
  exact eq_value_of_pair_mem_tupleCode v i
    (SatisfactionCertificate.pair_graphAssignment (isFunc_tupleCode v) i)

#print axioms rawCode_eq_of_decodeFormula_eq_some
#print axioms decodeFormula_eq_some_iff
#print axioms rawRealize_iff_of_decodeFormula_eq_some
#print axioms rawFormulaCode_injective
#print axioms rawTermCode_injective
#print axioms rawTermValue_bvar_snoc_last
#print axioms rawTermValue_bvar_snoc_castSucc
#print axioms rawRealize_equal_iff
#print axioms rawRealize_mem_iff
#print axioms tupleGraphValue_tupleCode
#print axioms graphAssignment_tupleCode

end SatisfactionExtraction.RawSemantics

namespace SatisfactionExtraction.SemanticCertificate

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

universe u

/-- Semantics of the existing parameterless `naturalPairFormula`. -/
def NaturalPair (A B P : ZFSet.{u}) : Prop :=
  ∃ a b : ℕ, A = natZ a ∧ B = natZ b ∧ P = natZ (Nat.pair a b)

/-- Semantics of the existing parameterless `unpairFormula`. -/
def NaturalUnpair (N A B : ZFSet.{u}) : Prop :=
  ∃ n a b : ℕ, N = natZ n ∧ A = natZ a ∧ B = natZ b ∧ Nat.unpair n = (a, b)

theorem naturalUnpair_pair (a b : ℕ) :
    NaturalUnpair.{u} (natZ (Nat.pair a b)) (natZ a) (natZ b) :=
  ⟨Nat.pair a b, a, b, rfl, rfl, rfl, Nat.unpair_pair a b⟩

theorem naturalPair_nat (a b : ℕ) :
    NaturalPair.{u} (natZ a) (natZ b) (natZ (Nat.pair a b)) :=
  ⟨a, b, rfl, rfl, rfl⟩

/-- The raw code of a bounded formula at any bounded arity. -/
noncomputable def boundedFormulaCode {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n) : ZFSet.{u} :=
  natZ (Nat.pair m (rawFormulaArithmeticCode (rawCode φ)))

theorem sectionKey_eq {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n) :
    sectionKey (⟨n, φ⟩ : SizedFormula m) =
      ZFSet.pair (boundedFormulaCode φ) (natZ n) := by
  unfold sectionKey boundedFormulaCode
  rw [Encodable.encode_prod_val, encode_rawFormula_eq_arithmetic]
  simp

theorem boundedFormulaCode_unpair {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n) :
    NaturalUnpair (boundedFormulaCode.{u} φ) (natZ m)
      (natZ (rawFormulaArithmeticCode (rawCode φ))) := by
  exact naturalUnpair_pair _ _

/-- Local numerical shape of falsum. -/
def FalsumCode (R : ZFSet.{u}) : Prop :=
  R = natZ (rawFormulaArithmeticCode .falsum)

/-- Local numerical shape of atomic equality, exposing its two term codes. -/
def EqualCode (R S T : ZFSet.{u}) : Prop :=
  ∃ r s t : ℕ, R = natZ r ∧ S = natZ s ∧ T = natZ t ∧
    r = sConsCode (sNatCode 1)
      (sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0)))

/-- Local numerical shape of atomic membership, exposing its two term codes. -/
def MemCode (R S T : ZFSet.{u}) : Prop :=
  ∃ r s t : ℕ, R = natZ r ∧ S = natZ s ∧ T = natZ t ∧
    r = sConsCode (sNatCode 2)
      (sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0)))

/-- Local numerical shape of implication, exposing both immediate children. -/
def ImpCode (R P Q : ZFSet.{u}) : Prop :=
  ∃ r p q : ℕ, R = natZ r ∧ P = natZ p ∧ Q = natZ q ∧
    r = sConsCode (sNatCode 3) (sConsCode p (sConsCode q (sNatCode 0)))

/-- Local numerical shape of universal quantification, exposing its body. -/
def AllCode (R P : ZFSet.{u}) : Prop :=
  ∃ r p : ℕ, R = natZ r ∧ P = natZ p ∧
    r = sConsCode (sNatCode 4) (sConsCode p (sNatCode 0))

/-- Assignment-independent well-scopedness of a raw term numeral.  This is
essential when `W` is empty, where assignment-guarded clauses are vacuous. -/
def TermScope (M N T : ZFSet.{u}) : Prop :=
  (∃ m n i : ℕ, M = natZ m ∧ N = natZ n ∧
      T = natZ (rawTermArithmeticCode (.param i)) ∧ i < m) ∨
    (∃ m n i : ℕ, M = natZ m ∧ N = natZ n ∧
      T = natZ (rawTermArithmeticCode (.bvar i)) ∧ i < n)

/-- Value of a raw parameter/bound-variable term in the static and bounded
assignment graphs.  Totality of those graphs supplies existence and uniqueness. -/
def TermValue (t s T a : ZFSet.{u}) : Prop :=
  (∃ i : ℕ, T = natZ (rawTermArithmeticCode (.param i)) ∧
      ZFSet.pair (natZ i) a ∈ t) ∨
    (∃ i : ℕ, T = natZ (rawTermArithmeticCode (.bvar i)) ∧
      ZFSet.pair (natZ i) a ∈ s)

/-- A section entry in a finite section graph. -/
def SectionEntry (F C N S : ZFSet.{u}) : Prop :=
  ZFSet.pair (ZFSet.pair C N) S ∈ F

/-- Every member of every section is a total assignment graph of the arity
recorded in its key. -/
def SectionsTotal (W F : ZFSet.{u}) : Prop :=
  ∀ C N S s : ZFSet.{u}, SectionEntry F C N S → s ∈ S →
    ZFSet.IsFunc N W s

/-- Every section key records a standard finite arity.  Together with
`SectionsTotal`, this makes all graphs quantified by the clauses internal in
any transitive model containing `W`. -/
def SectionArities (F : ZFSet.{u}) : Prop :=
  ∀ C N S : ZFSet.{u}, SectionEntry F C N S → ∃ n : ℕ, N = natZ n

/-- The static tuple is total on the parameter arity decoded from the root
formula code. -/
def RootTupleTotal (W c t : ZFSet.{u}) : Prop :=
  ∃ M R : ZFSet.{u}, NaturalUnpair c M R ∧ ZFSet.IsFunc M W t

/-- Local first-order Tarski correctness of one section.  Each composite
section carries its child sections, so no external recursion or global code
predicate is needed. -/
def GoodSection (W t F C N S : ZFSet.{u}) : Prop :=
  ∃ M R : ZFSet.{u}, NaturalUnpair C M R ∧
    ((FalsumCode R ∧ ∀ s : ZFSet.{u}, s ∉ S) ∨
      (∃ T U : ZFSet.{u}, EqualCode R T U ∧
        TermScope M N T ∧ TermScope M N U ∧
        ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
          ∃ a b : ZFSet.{u}, TermValue t s T a ∧ TermValue t s U b ∧
            (s ∈ S ↔ a = b)) ∨
      (∃ T U : ZFSet.{u}, MemCode R T U ∧
        TermScope M N T ∧ TermScope M N U ∧
        ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
          ∃ a b : ZFSet.{u}, TermValue t s T a ∧ TermValue t s U b ∧
            (s ∈ S ↔ a ∈ b)) ∨
      (∃ P Q CP CQ SP SQ : ZFSet.{u}, ImpCode R P Q ∧
        NaturalPair M P CP ∧ NaturalPair M Q CQ ∧
        SectionEntry F CP N SP ∧ SectionEntry F CQ N SQ ∧
        ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
          (s ∈ S ↔ (s ∈ SP → s ∈ SQ))) ∨
      (∃ P CP N' SP : ZFSet.{u}, AllCode R P ∧
        NaturalPair M P CP ∧ N' = insert N N ∧ SectionEntry F CP N' SP ∧
        ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
          (s ∈ S ↔ ∀ a : ZFSet.{u}, a ∈ W →
            insert (ZFSet.pair N a) s ∈ SP)))

/-- A finite internal object satisfying this predicate is a local Tarski
certificate.  Finiteness of its section list is supplied by the canonical
construction; the semantic clauses themselves quantify only over entries. -/
def GoodCertificate (W c t F : ZFSet.{u}) : Prop :=
  RootTupleTotal W c t ∧ SectionArities F ∧ SectionsTotal W F ∧
    ∀ C N S : ZFSet.{u}, SectionEntry F C N S → GoodSection W t F C N S

/-- Existence of a section certificate with the unary root entry and the
requested root value.  No satisfaction demand is made outside `W`, exactly as
in `ExistsCodedRawRealize`. -/
def ExistsSectionCertificate (W c t x : ZFSet.{u}) : Prop :=
  ∃ F S : ZFSet.{u}, GoodCertificate W c t F ∧
    SectionEntry F c (natZ 1) S ∧
      ∀ hx : x ∈ W, tupleCode ![⟨x, hx⟩] ∈ S

@[simp] theorem equalCode_raw (s t : RawTerm) :
    EqualCode.{u} (natZ (rawFormulaArithmeticCode (.equal s t)))
      (natZ (rawTermArithmeticCode s)) (natZ (rawTermArithmeticCode t)) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl⟩

@[simp] theorem memCode_raw (s t : RawTerm) :
    MemCode.{u} (natZ (rawFormulaArithmeticCode (.mem s t)))
      (natZ (rawTermArithmeticCode s)) (natZ (rawTermArithmeticCode t)) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl⟩

@[simp] theorem impCode_raw (φ ψ : RawFormula) :
    ImpCode.{u} (natZ (rawFormulaArithmeticCode (.imp φ ψ)))
      (natZ (rawFormulaArithmeticCode φ)) (natZ (rawFormulaArithmeticCode ψ)) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl⟩

@[simp] theorem allCode_raw (φ : RawFormula) :
    AllCode.{u} (natZ (rawFormulaArithmeticCode (.all φ)))
      (natZ (rawFormulaArithmeticCode φ)) :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- Every bounded term has the assignment-independent scope certificate. -/
theorem termScope_termCode {m n : ℕ} (q : SetFormula.Term (Fin m) n) :
    TermScope.{u} (natZ m) (natZ n)
      (natZ (rawTermArithmeticCode (termCode q))) := by
  induction q with
  | var i =>
      cases i with
      | inl i => exact Or.inl ⟨m, n, i.1, rfl, rfl, rfl, i.2⟩
      | inr i => exact Or.inr ⟨m, n, i.1, rfl, rfl, rfl, i.2⟩
  | func f ts ih => exact Empty.elim f

/-- A total graph has exactly the value selected by `graphAssignment` at each
standard numeral in its domain. -/
theorem pair_mem_iff_eq_graphAssignment {W t : ZFSet.{u}} {n : ℕ}
    (ht : ZFSet.IsFunc (natZ n) W t) (i : Fin n) {a : ZFSet.{u}} :
    ZFSet.pair (natZ i.1) a ∈ t ↔ a = (graphAssignment ht i).1 := by
  constructor
  · intro ha
    obtain ⟨y, _hy, hu⟩ := ht.2 (natZ i.1) (natZ_mem_natZ_iff.mpr i.2)
    exact (hu a ha).trans (hu _ (pair_graphAssignment ht i)).symm
  · rintro rfl
    exact pair_graphAssignment ht i

/-- On total graphs, the code-level term relation is exactly bounded-term
semantics.  In particular, both term values needed by an atomic clause exist. -/
theorem termValue_iff {W t s : ZFSet.{u}} {m n : ℕ}
    (ht : ZFSet.IsFunc (natZ m) W t) (hs : ZFSet.IsFunc (natZ n) W s)
    (q : SetFormula.Term (Fin m) n) {a : ZFSet.{u}} :
    let _ := carrierStructure (W : Set ZFSet.{u})
    TermValue t s (natZ (rawTermArithmeticCode (termCode q))) a ↔
      a = (q.realize (Sum.elim (graphAssignment ht) (graphAssignment hs))).1 := by
  let _ := carrierStructure (W : Set ZFSet.{u})
  induction q with
  | var i =>
      cases i with
      | inl i =>
          constructor
          · rintro (⟨j, hj, ha⟩ | ⟨j, hj, ha⟩)
            · have hcode : RawTerm.param i.1 = RawTerm.param j :=
                rawTermArithmeticCode_injective (natZ_injective hj)
              cases hcode
              exact (pair_mem_iff_eq_graphAssignment ht i).mp ha
            · have hcode : RawTerm.param i.1 = RawTerm.bvar j :=
                rawTermArithmeticCode_injective (natZ_injective hj)
              cases hcode
          · intro ha
            left
            refine ⟨i.1, rfl, ?_⟩
            have hp := (pair_mem_iff_eq_graphAssignment ht i).mpr ha
            exact hp
      | inr i =>
          constructor
          · rintro (⟨j, hj, ha⟩ | ⟨j, hj, ha⟩)
            · have hcode : RawTerm.bvar i.1 = RawTerm.param j :=
                rawTermArithmeticCode_injective (natZ_injective hj)
              cases hcode
            · have hcode : RawTerm.bvar i.1 = RawTerm.bvar j :=
                rawTermArithmeticCode_injective (natZ_injective hj)
              cases hcode
              exact (pair_mem_iff_eq_graphAssignment hs i).mp ha
          · intro ha
            right
            refine ⟨i.1, rfl, ?_⟩
            exact (pair_mem_iff_eq_graphAssignment hs i).mpr ha
  | func f ts ih => exact Empty.elim f

/-- Decompose an arbitrary entry of the canonical finite section graph. -/
theorem canonical_entry_decompose (M : ZFCTransModel.{u}) (W : M.carrier)
    {m rootN : ℕ} (root : setLanguage.BoundedFormula (Fin m) rootN)
    (v : Fin m → W.1) {C N S : ZFSet.{u}}
    (h : SectionEntry (tarskiCertificate M W root v) C N S) :
    ∃ (n : ℕ) (φ : setLanguage.BoundedFormula (Fin m) n),
      C = boundedFormulaCode φ ∧ N = natZ n ∧
        S = satisfactionSet M W φ v ∧
        (⟨n, φ⟩ : SizedFormula m) ∈ subformulaSections root := by
  obtain ⟨⟨n, φ⟩, he, hz⟩ :=
    (mem_sectionCertificate M W v (subformulaSections root)).mp h
  have hp := ZFSet.pair_inj.mp hz
  have hkey : ZFSet.pair C N =
      ZFSet.pair (boundedFormulaCode φ) (natZ n) := by
    calc
      ZFSet.pair C N = sectionKey (⟨n, φ⟩ : SizedFormula m) := hp.1
      _ = ZFSet.pair (boundedFormulaCode φ) (natZ n) := sectionKey_eq φ
  have hCN := ZFSet.pair_inj.mp hkey
  exact ⟨n, φ, hCN.1, hCN.2, hp.2, he⟩

/-- Every canonical section key has a standard finite arity. -/
theorem sectionArities_tarskiCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m rootN : ℕ} (root : setLanguage.BoundedFormula (Fin m) rootN)
    (v : Fin m → W.1) :
    SectionArities (tarskiCertificate M W root v) := by
  intro C N S hEntry
  obtain ⟨n, _φ, _hC, hN, _hS, _he⟩ :=
    canonical_entry_decompose M W root v hEntry
  exact ⟨n, hN⟩

/-- Canonical sections contain only total graphs of their declared arity. -/
theorem sectionsTotal_tarskiCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m rootN : ℕ} (root : setLanguage.BoundedFormula (Fin m) rootN)
    (v : Fin m → W.1) :
    SectionsTotal W.1 (tarskiCertificate M W root v) := by
  intro C N S s hEntry hs
  obtain ⟨n, φ, rfl, rfl, rfl, _he⟩ :=
    canonical_entry_decompose M W root v hEntry
  exact isFunc_of_mem_assignmentSet M W.2
    ((mem_satisfactionSet M W φ v).mp hs).1

/-- The parameter graph of a coded assignment satisfies the root-domain
obligation for its canonical certificate. -/
theorem rootTupleTotal_codedAssignment (M : ZFCTransModel.{u}) (W : M.carrier)
    (a : CodedAssignment W.1) :
    RootTupleTotal W.1 (formulaCode a.formula) (tupleCode a.params) := by
  refine ⟨natZ a.m, natZ (rawFormulaArithmeticCode (rawCode a.formula)), ?_,
    isFunc_tupleCode a.params⟩
  rw [formulaCode_eq_arithmetic]
  exact boundedFormulaCode_unpair a.formula

/-- Reconstructing a canonical tuple graph returns the original tuple. -/
theorem graphAssignment_tupleCode {W : ZFSet.{u}} {m : ℕ} (v : Fin m → W) :
    graphAssignment (isFunc_tupleCode v) = v := by
  exact (tupleCode_injective (eq_tupleCode_graphAssignment (isFunc_tupleCode v))).symm

/-- Every entry of the canonical certificate satisfies its code-level local
Tarski clause. -/
theorem goodSection_tarskiCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    {m rootN : ℕ} (root : setLanguage.BoundedFormula (Fin m) rootN)
    (v : Fin m → W.1) {C N S : ZFSet.{u}}
    (h : SectionEntry (tarskiCertificate M W root v) C N S) :
    GoodSection W.1 (tupleCode v) (tarskiCertificate M W root v) C N S := by
  let _ := carrierStructure (W.1 : Set ZFSet.{u})
  obtain ⟨n, φ, rfl, rfl, rfl, he⟩ := canonical_entry_decompose M W root v h
  refine ⟨natZ m, natZ (rawFormulaArithmeticCode (rawCode φ)),
    boundedFormulaCode_unpair φ, ?_⟩
  cases φ with
  | falsum =>
      refine Or.inl ⟨rfl, ?_⟩
      intro s hs
      obtain ⟨_, xs, _, hfalse⟩ := (mem_satisfactionSet M W .falsum v).mp hs
      exact hfalse
  | equal s q =>
      refine Or.inr (Or.inl ⟨natZ (rawTermArithmeticCode (termCode s)),
        natZ (rawTermArithmeticCode (termCode q)), equalCode_raw _ _,
        termScope_termCode _, termScope_termCode _, ?_⟩)
      intro g hg
      let xs := graphAssignment hg
      refine ⟨(s.realize (Sum.elim v xs)).1, (q.realize (Sum.elim v xs)).1,
        (termValue_iff (isFunc_tupleCode v) hg s).mpr
          (by simp only [graphAssignment_tupleCode, xs]),
        (termValue_iff (isFunc_tupleCode v) hg q).mpr
          (by simp only [graphAssignment_tupleCode, xs]), ?_⟩
      have hgcode : g = tupleCode xs := eq_tupleCode_graphAssignment hg
      rw [hgcode]
      simpa only [Subtype.ext_iff] using
        (tupleCode_mem_section_equal M W s q v xs)
  | rel R ts =>
      cases R
      refine Or.inr (Or.inr (Or.inl ⟨natZ (rawTermArithmeticCode (termCode (ts 0))),
        natZ (rawTermArithmeticCode (termCode (ts 1))), memCode_raw _ _,
        termScope_termCode _, termScope_termCode _, ?_⟩))
      intro g hg
      let xs := graphAssignment hg
      refine ⟨((ts 0).realize (Sum.elim v xs)).1, ((ts 1).realize (Sum.elim v xs)).1,
        (termValue_iff (isFunc_tupleCode v) hg (ts 0)).mpr
          (by simp only [graphAssignment_tupleCode, xs]),
        (termValue_iff (isFunc_tupleCode v) hg (ts 1)).mpr
          (by simp only [graphAssignment_tupleCode, xs]), ?_⟩
      have hgcode : g = tupleCode xs := eq_tupleCode_graphAssignment hg
      rw [hgcode]
      exact tupleCode_mem_section_mem M W (ts 0) (ts 1) v xs
  | imp φ ψ =>
      refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨natZ (rawFormulaArithmeticCode (rawCode φ)),
          natZ (rawFormulaArithmeticCode (rawCode ψ)),
          boundedFormulaCode φ, boundedFormulaCode ψ,
          satisfactionSet M W φ v, satisfactionSet M W ψ v,
          impCode_raw _ _, naturalPair_nat _ _, naturalPair_nat _ _, ?_, ?_, ?_⟩)))
      · have hleft := sectionEntry_mem_certificate M W v (imp_left_mem_of_mem he)
        simpa only [sectionEntry, SectionEntry, sectionKey_eq, tarskiCertificate] using hleft
      · have hright := sectionEntry_mem_certificate M W v (imp_right_mem_of_mem he)
        simpa only [sectionEntry, SectionEntry, sectionKey_eq, tarskiCertificate] using hright
      · intro g hg
        rw [eq_tupleCode_graphAssignment hg]
        exact tupleCode_mem_section_imp M W φ ψ v (graphAssignment hg)
  | all φ =>
      refine Or.inr (Or.inr (Or.inr (Or.inr
        ⟨natZ (rawFormulaArithmeticCode (rawCode φ)), boundedFormulaCode φ,
          natZ (n + 1), satisfactionSet M W φ v, allCode_raw _,
          naturalPair_nat _ _, natZ_succ n, ?_, ?_⟩)))
      · have hbody := sectionEntry_mem_certificate M W v (all_body_mem_of_mem he)
        simpa only [sectionEntry, SectionEntry, sectionKey_eq, tarskiCertificate] using hbody
      · intro g hg
        rw [eq_tupleCode_graphAssignment hg]
        rw [tupleCode_mem_section_all]
        constructor
        · intro hall a ha
          simpa only [tupleCode_snoc] using hall ⟨a, ha⟩
        · intro hall a
          rw [tupleCode_snoc]
          exact hall a.1 a.2

/-- The canonical finite graph is a good certificate for every coded
assignment. -/
theorem goodCertificate_tarskiCertificate (M : ZFCTransModel.{u}) (W : M.carrier)
    (a : CodedAssignment W.1) :
    GoodCertificate W.1 (formulaCode a.formula) (tupleCode a.params)
      (tarskiCertificate M W a.formula a.params) := by
  refine ⟨rootTupleTotal_codedAssignment M W a,
    sectionArities_tarskiCertificate M W a.formula a.params,
    sectionsTotal_tarskiCertificate M W a.formula a.params, ?_⟩
  intro C N S h
  exact goodSection_tarskiCertificate M W a.formula a.params h

/-- Every total graph on a standard finite arity is internal. -/
theorem isFunc_natZ_mem_carrier (M : ZFCTransModel.{u}) {W s : ZFSet.{u}}
    (hW : W ∈ M.carrier) {n : ℕ} (hs : ZFSet.IsFunc (natZ n) W s) :
    s ∈ M.carrier := by
  rw [eq_tupleCode_graphAssignment hs]
  exact tupleCode_mem M hW _

/-- All components of an entry of an internal section graph are internal. -/
theorem sectionEntry_components_mem (M : ZFCTransModel.{u}) {F C N S : ZFSet.{u}}
    (hF : F ∈ M.carrier) (h : SectionEntry F C N S) :
    C ∈ M.carrier ∧ N ∈ M.carrier ∧ S ∈ M.carrier := by
  have hp := mem_carrier_of_pair_mem hF h
  exact ⟨ZFCCohenLevyAudit.fst_mem_of_pair_eq_mem M hp.1 rfl,
    ZFCCohenLevyAudit.snd_mem_of_pair_eq_mem M hp.1 rfl, hp.2⟩

/-- A term value read from an internal assignment graph is internal. -/
theorem termValue_mem (M : ZFCTransModel.{u}) {t s T a : ZFSet.{u}}
    (ht : t ∈ M.carrier) (hs : s ∈ M.carrier) (h : TermValue t s T a) :
    a ∈ M.carrier := by
  rcases h with ⟨_, _, ha⟩ | ⟨_, _, ha⟩
  · exact (mem_carrier_of_pair_mem ht ha).2
  · exact (mem_carrier_of_pair_mem hs ha).2

/-- The exact internal semantic relation intended for a four-variable root
formula: both the finite section graph and its selected root section are
quantified inside the model. -/
def ExistsInternalSectionCertificate (M : ZFCTransModel.{u})
    (W c t x : M.carrier) : Prop :=
  ∃ F S : M.carrier, GoodCertificate W.1 c.1 t.1 F.1 ∧
    SectionEntry F.1 c.1 (natZ 1) S.1 ∧
      ∀ hx : x.1 ∈ W.1, tupleCode ![⟨x.1, hx⟩] ∈ S.1

/-- Forward direction: raw realization supplies the canonical finite internal
Tarski certificate, with the correct root value and no requirement outside
`W`. -/
theorem existsInternalSectionCertificate_of_existsCodedRawRealize
    (M : ZFCTransModel.{u}) (W c t x : M.carrier)
    (h : ExistsCodedRawRealize W.1 c.1 t.1 x.1) :
    ExistsInternalSectionCertificate M W c t x := by
  obtain ⟨a, hc, ht, _ha⟩ := h
  have hcoded : CodedSatisfaction W.1 c.1 t.1 x.1 :=
    codedSatisfaction_iff_exists_codedRawRealize_direct.mpr
      ⟨a, hc, ht, _ha⟩
  have hgood : GoodCertificate W.1 c.1 t.1
      (tarskiCertificate M W a.formula a.params) := by
    rw [hc, ht]
    exact goodCertificate_tarskiCertificate M W a
  have hroot : SectionEntry (tarskiCertificate M W a.formula a.params)
      c.1 (natZ 1) (satisfactionSet M W a.formula a.params) := by
    unfold SectionEntry
    simpa only [sectionEntry, sectionKey, formulaCode, hc] using
      root_sectionEntry_mem_tarskiCertificate M W a.formula a.params
  refine ⟨⟨tarskiCertificate M W a.formula a.params,
      tarskiCertificate_mem M W a.formula a.params⟩,
    ⟨satisfactionSet M W a.formula a.params,
      satisfactionSet_mem M W a.formula a.params⟩, hgood, hroot, ?_⟩
  intro hx
  exact (tupleCode_single_mem_codedSatisfactionSet M W a ⟨x.1, hx⟩).mpr
    (hcoded.2 a hc ht hx)

#print axioms termValue_iff
#print axioms goodSection_tarskiCertificate
#print axioms goodCertificate_tarskiCertificate
#print axioms existsInternalSectionCertificate_of_existsCodedRawRealize

end SatisfactionExtraction.SemanticCertificate

namespace SatisfactionDownstream

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.CollapseButtons

universe u

/-- The single binary `DefinableOver` syntax determined by a uniform
satisfaction formula.  Keeping this choice explicit ensures that all canonical
levels below use the same syntax and the same correctness proof. -/
noncomputable def definableOverSyntaxOfSatisfaction
    (hS : UniformSatisfactionFormula.{u}) :
    setLanguage.BoundedFormula (Fin 0) 2 :=
  Classical.choose (uniformDefinableOverFormula_of_uniformSatisfactionFormula hS)

/-- Uniform correctness of the chosen `DefinableOver` syntax. -/
theorem definableOverSyntaxOfSatisfaction_spec
    (hS : UniformSatisfactionFormula.{u}) :
    ∀ (M : ZFCTransModel.{u}) (W z : M.carrier),
      BinaryRealize M.carrier (definableOverSyntaxOfSatisfaction hS) ![] W z ↔
        DefinableOver W.1 z.1 :=
  Classical.choose_spec (uniformDefinableOverFormula_of_uniformSatisfactionFormula hS)

/-- Existence and uniqueness of every finite hierarchy approximant, with no
input beyond uniform satisfaction, the ambient model, and the ordinal. -/
theorem lHierarchyApprox_exists_unique_of_satisfaction
    (hS : UniformSatisfactionFormula.{u}) {M : ZFCTransModel.{u}}
    (δ : M.carrier) (hδord : ZFSet.IsOrdinal δ.1) :
    ∃! f : M.carrier, IsLHierarchyApprox M δ f :=
  lHierarchyApprox_exists_unique (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS) δ hδord

/-- Canonical `L_α`, using the fixed syntax extracted from uniform
satisfaction. -/
noncomputable def canonicalLLevelOfSatisfaction
    (hS : UniformSatisfactionFormula.{u}) {M : ZFCTransModel.{u}}
    (α : M.carrier) (hαord : ZFSet.IsOrdinal α.1) : ZFSet.{u} :=
  canonicalLLevel (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS) α hαord

/-- Canonical levels belong to the ambient transitive model. -/
theorem canonicalLLevelOfSatisfaction_mem
    (hS : UniformSatisfactionFormula.{u}) {M : ZFCTransModel.{u}}
    (α : M.carrier) (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevelOfSatisfaction hS α hαord ∈ M.carrier :=
  canonicalLLevel_mem (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS) α hαord

/-- Any recursive level on any hierarchy approximant is the canonical level. -/
theorem eq_canonicalLLevelOfSatisfaction
    (hS : UniformSatisfactionFormula.{u}) {M : ZFCTransModel.{u}}
    {α f : M.carrier} (hαord : ZFSet.IsOrdinal α.1) {V : ZFSet.{u}}
    (hf : IsLHierarchyApprox M α f) (hV : LLevelStep M α.1 f.1 V) :
    V = canonicalLLevelOfSatisfaction hS α hαord :=
  eq_canonicalLLevel (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS) hαord hf hV

/-- Semantic constructibility is membership in a canonical level. -/
theorem isConstructible_iff_mem_canonicalLLevelOfSatisfaction
    (hS : UniformSatisfactionFormula.{u}) {M : ZFCTransModel.{u}}
    {x : ZFSet.{u}} :
    IsConstructible M x ↔ ∃ α : M.carrier, ∃ hαord : ZFSet.IsOrdinal α.1,
      x ∈ canonicalLLevelOfSatisfaction hS α hαord :=
  isConstructible_iff_mem_canonicalLLevel (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS)

/-- Semantic `V = L`, characterized by the canonical levels determined by the
same uniform satisfaction formula. -/
theorem vEqualsL_iff_mem_canonicalLLevelOfSatisfaction
    (hS : UniformSatisfactionFormula.{u}) {M : ZFCTransModel.{u}} :
    VEqualsL M ↔ ∀ x : M.carrier, ∃ α : M.carrier,
      ∃ hαord : ZFSet.IsOrdinal α.1,
        x.1 ∈ canonicalLLevelOfSatisfaction hS α hαord :=
  vEqualsL_iff_mem_canonicalLLevel (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS)

/-- The actual closed `V = L` sentence is true in a CTM exactly when every
internal set lies in one of these canonical levels. -/
theorem ctmRealize_V_eq_L_of_satisfaction_iff_levels
    (hS : UniformSatisfactionFormula.{u}) (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M (ZFCConstructibility.V_eq_L_of_satisfaction hS) ↔
      ∀ x : M.1.carrier, ∃ α : M.1.carrier,
        ∃ hαord : ZFSet.IsOrdinal α.1,
          x.1 ∈ canonicalLLevelOfSatisfaction hS α hαord :=
  (ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction hS M).trans
    (vEqualsL_iff_mem_canonicalLLevelOfSatisfaction hS)

/-- Canonical-level absoluteness between nested transitive ZFC models. -/
theorem canonicalLLevelOfSatisfaction_eq_of_subset
    (hS : UniformSatisfactionFormula.{u}) {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevelOfSatisfaction (M := M) hS α hαord =
      canonicalLLevelOfSatisfaction (M := N) hS
        ⟨α.1, hMN α.2⟩ hαord :=
  canonicalLLevel_eq_of_subset hMN (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS) α hαord

/-- Canonical-level absoluteness in every forcing extension. -/
theorem canonicalLLevelOfSatisfaction_forcingExtends_eq
    (hS : UniformSatisfactionFormula.{u}) {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevelOfSatisfaction (M := M) hS α hαord =
      canonicalLLevelOfSatisfaction (M := N) hS
        ⟨α.1, h.carrier_subset α.2⟩ hαord :=
  canonicalLLevel_forcingExtends_eq h (definableOverSyntaxOfSatisfaction hS)
    (definableOverSyntaxOfSatisfaction_spec hS) α hαord

/-- Every positive iterated Hartogs stage is internally regular.  This theorem
has no satisfaction, `V = L`, square-code, or model-specific premise. -/
theorem isInternallyRegular_internalHartogsBase_positive
    (M : ZFCTransModel.{u}) (n : ℕ) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M (n + 1)).1 :=
  ZFCConstructibility.HessenbergRecursion.isInternallyRegular_internalHartogsBase_succ M n

/-- Regularity at an arbitrary nonzero stage, without exposing its predecessor. -/
theorem isInternallyRegular_internalHartogsBase_of_ne_zero
    (M : ZFCTransModel.{u}) {n : ℕ} (hn : n ≠ 0) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M n).1 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact isInternallyRegular_internalHartogsBase_positive M n

/-- Internal regularity of `ω`: the range of a graph with standard finite
domain is bounded by one plus the supremum of its finitely many value indices. -/
theorem isInternallyRegular_omega_aux (M : ZFCTransModel.{u}) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M ZFSet.omega where
  ordinal := ⟨M.omega_mem, isOrdinal_omega⟩
  infinite := ZFCCohenLevy.Hartogs.internalInj_omega_self M
  bounded := by
    classical
    intro μ f hμ hf hμomega hfun hunion
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hμomega
    let value : Fin n → ZFSet.{u} := fun i =>
      Classical.choose (hfun.2 (natZ i.1) (natZ_mem_natZ_iff.mpr i.2))
    have value_pair (i : Fin n) : ZFSet.pair (natZ i.1) (value i) ∈ f := by
      exact (Classical.choose_spec
        (hfun.2 (natZ i.1) (natZ_mem_natZ_iff.mpr i.2))).1
    have value_mem_omega (i : Fin n) : value i ∈ ZFSet.omega := by
      exact isFunc_mem_cod hfun (value_pair i)
    let index : Fin n → ℕ := fun i =>
      Classical.choose (mem_omega_iff.mp (value_mem_omega i))
    have index_eq (i : Fin n) : value i = natZ (index i) := by
      exact Classical.choose_spec (mem_omega_iff.mp (value_mem_omega i))
    let N : ℕ := Finset.univ.sup index + 1
    have index_lt_N (i : Fin n) : index i < N := by
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
    have hN : natZ N ∈ (ZFCCohenLevy.graphRange M hμ hf hfun).sUnion := by
      rw [hunion]
      exact natZ_mem_omega N
    obtain ⟨y, hyrange, hNy⟩ := ZFSet.mem_sUnion.mp hN
    have hyM : y ∈ M.carrier :=
      M.transitive (ZFCCohenLevy.graphRange_mem M hμ hf hfun) hyrange
    obtain ⟨x, hxdom, hxy⟩ :=
      (ZFCCohenLevy.mem_graphRange M hμ hf hfun ⟨y, hyM⟩).mp hyrange
    obtain ⟨i, hi, hxi⟩ := mem_natZ_iff.mp hxdom
    rw [hxi] at hxy
    let i' : Fin n := ⟨i, hi⟩
    have hyval : value i' = y := by
      apply isFunc_value_unique hfun (value_pair i')
      simpa only [i'] using hxy
    have hNindex : natZ N ∈ natZ (index i') := by
      rw [← index_eq i', hyval]
      exact hNy
    have hbad : N < index i' := natZ_mem_natZ_iff.mp hNindex
    have hgood := index_lt_N i'
    omega

/-- Regularity at the zeroth Hartogs stage. -/
theorem isInternallyRegular_internalHartogsBase_zero
    (M : ZFCTransModel.{u}) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M 0).1 := by
  rw [ZFCConstructibility.internalHartogsBase_zero_val]
  exact isInternallyRegular_omega_aux M

/-- Full finite-index Hartogs regularity, including the base stage. -/
theorem isInternallyRegular_internalHartogsBase
    (M : ZFCTransModel.{u}) (n : ℕ) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M n).1 := by
  cases n with
  | zero => exact isInternallyRegular_internalHartogsBase_zero M
  | succ n => exact isInternallyRegular_internalHartogsBase_positive M n

/-- Once the closed sentence from satisfaction is realized, regularity of
`ω₁^L` needs only its faithful `L`-cardinal specification. -/
theorem isInternallyRegular_LOmega1_of_V_eq_L_sentence
    (hS : UniformSatisfactionFormula.{u}) (M : HamkinsLoweComplete.CTM.{u})
    (hreal : HamkinsLoweComplete.CTMRealizeIn M
      (ZFCConstructibility.V_eq_L_of_satisfaction hS)) {w : ZFSet.{u}}
    (hL : ZFCConstructibility.IsLOmega1 M.1
      ((ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction hS M).mp hreal) w) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      (ZFCConstructibility.LModelOfVEqualsL M.1
        ((ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction hS M).mp hreal)) w :=
  ZFCConstructibility.Regularity.isInternallyRegular_LOmega1 _ hL

/-- The corresponding `ω₂^L` regularity wrapper. -/
theorem isInternallyRegular_LOmega2_of_V_eq_L_sentence
    (hS : UniformSatisfactionFormula.{u}) (M : HamkinsLoweComplete.CTM.{u})
    (hreal : HamkinsLoweComplete.CTMRealizeIn M
      (ZFCConstructibility.V_eq_L_of_satisfaction hS)) {w₁ w₂ : ZFSet.{u}}
    (hL : ZFCConstructibility.IsLOmega2 M.1
      ((ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction hS M).mp hreal) w₁ w₂) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      (ZFCConstructibility.LModelOfVEqualsL M.1
        ((ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction hS M).mp hreal)) w₂ :=
  ZFCConstructibility.Regularity.isInternallyRegular_LOmega2 _ hL

#print axioms definableOverSyntaxOfSatisfaction
#print axioms definableOverSyntaxOfSatisfaction_spec
#print axioms lHierarchyApprox_exists_unique_of_satisfaction
#print axioms canonicalLLevelOfSatisfaction
#print axioms canonicalLLevelOfSatisfaction_mem
#print axioms eq_canonicalLLevelOfSatisfaction
#print axioms isConstructible_iff_mem_canonicalLLevelOfSatisfaction
#print axioms vEqualsL_iff_mem_canonicalLLevelOfSatisfaction
#print axioms ctmRealize_V_eq_L_of_satisfaction_iff_levels
#print axioms canonicalLLevelOfSatisfaction_eq_of_subset
#print axioms canonicalLLevelOfSatisfaction_forcingExtends_eq
#print axioms isInternallyRegular_internalHartogsBase_positive
#print axioms isInternallyRegular_internalHartogsBase_of_ne_zero
#print axioms isInternallyRegular_omega_aux
#print axioms isInternallyRegular_internalHartogsBase_zero
#print axioms isInternallyRegular_internalHartogsBase
#print axioms isInternallyRegular_LOmega1_of_V_eq_L_sentence
#print axioms isInternallyRegular_LOmega2_of_V_eq_L_sentence

end SatisfactionDownstream


/- Backward decoding of finite section certificates, independently rechecked
from Ultramath smy7mh2d2/m5. -/

namespace SatisfactionExtraction.SemanticCertificate

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

universe u

/-- Decode the components of a standard natural unpairing. -/
theorem naturalUnpair_pair_inv {m r : ℕ} {M R : ZFSet.{u}}
    (h : NaturalUnpair (natZ (Nat.pair m r)) M R) :
    M = natZ m ∧ R = natZ r := by
  obtain ⟨n, a, b, hN, hM, hR, hun⟩ := h
  have hn : Nat.pair m r = n := natZ_injective hN
  subst n
  simp only [Nat.unpair_pair, Prod.mk.injEq] at hun
  obtain ⟨ha, hb⟩ := hun
  subst a
  subst b
  exact ⟨hM, hR⟩

/-- Decode a standard natural pairing. -/
theorem naturalPair_pair_inv {m r : ℕ} {P : ZFSet.{u}}
    (h : NaturalPair (natZ m) (natZ r) P) : P = natZ (Nat.pair m r) := by
  obtain ⟨a, b, hM, hR, hP⟩ := h
  have ha : m = a := natZ_injective hM
  have hb : r = b := natZ_injective hR
  subst a
  subst b
  exact hP

/-- Constructor tag of an S-expression of the shape used by raw formulas. -/
def codeTag (r : ℕ) : ℕ := (Nat.unpair ((Nat.unpair r).1 - 1)).2

@[simp] theorem codeTag_shape (tag rest : ℕ) :
    codeTag (sConsCode (sNatCode tag) rest) = tag := by
  simp [codeTag, sConsCode, sNatCode]

@[simp] theorem codeTag_raw (φ : RawFormula) :
    codeTag (rawFormulaArithmeticCode φ) = match φ with
      | .falsum => 0 | .equal _ _ => 1 | .mem _ _ => 2 | .imp _ _ => 3 | .all _ => 4 := by
  cases φ <;> exact codeTag_shape _ _

@[simp] theorem falsumCode_tag {R : ZFSet.{u}} (h : FalsumCode R) :
    ∃ r : ℕ, R = natZ r ∧ codeTag r = 0 := by
  refine ⟨rawFormulaArithmeticCode .falsum, h, ?_⟩
  exact codeTag_shape _ _

@[simp] theorem equalCode_tag {R T U : ZFSet.{u}} (h : EqualCode R T U) :
    ∃ r : ℕ, R = natZ r ∧ codeTag r = 1 := by
  obtain ⟨r, s, t, hR, hS, hT, hr⟩ := h
  exact ⟨r, hR, by rw [hr]; exact codeTag_shape _ _⟩

@[simp] theorem memCode_tag {R T U : ZFSet.{u}} (h : MemCode R T U) :
    ∃ r : ℕ, R = natZ r ∧ codeTag r = 2 := by
  obtain ⟨r, s, t, hR, hS, hT, hr⟩ := h
  exact ⟨r, hR, by rw [hr]; exact codeTag_shape _ _⟩

@[simp] theorem impCode_tag {R P Q : ZFSet.{u}} (h : ImpCode R P Q) :
    ∃ r : ℕ, R = natZ r ∧ codeTag r = 3 := by
  obtain ⟨r, p, q, hR, hP, hQ, hr⟩ := h
  exact ⟨r, hR, by rw [hr]; exact codeTag_shape _ _⟩

@[simp] theorem allCode_tag {R P : ZFSet.{u}} (h : AllCode R P) :
    ∃ r : ℕ, R = natZ r ∧ codeTag r = 4 := by
  obtain ⟨r, p, hR, hP, hr⟩ := h
  exact ⟨r, hR, by rw [hr]; exact codeTag_shape _ _⟩

@[simp] theorem falsumCode_tag_raw {φ : RawFormula}
    (h : FalsumCode (natZ (rawFormulaArithmeticCode φ))) :
    codeTag (rawFormulaArithmeticCode φ) = 0 := by
  obtain ⟨r, hr, htag⟩ := falsumCode_tag h
  have hrr : rawFormulaArithmeticCode φ = r := natZ_injective hr
  rwa [← hrr] at htag

@[simp] theorem equalCode_tag_raw {φ : RawFormula} {T U : ZFSet.{u}}
    (h : EqualCode (natZ (rawFormulaArithmeticCode φ)) T U) :
    codeTag (rawFormulaArithmeticCode φ) = 1 := by
  obtain ⟨r, hr, htag⟩ := equalCode_tag h
  have hrr : rawFormulaArithmeticCode φ = r := natZ_injective hr
  rwa [← hrr] at htag

@[simp] theorem memCode_tag_raw {φ : RawFormula} {T U : ZFSet.{u}}
    (h : MemCode (natZ (rawFormulaArithmeticCode φ)) T U) :
    codeTag (rawFormulaArithmeticCode φ) = 2 := by
  obtain ⟨r, hr, htag⟩ := memCode_tag h
  have hrr : rawFormulaArithmeticCode φ = r := natZ_injective hr
  rwa [← hrr] at htag

@[simp] theorem impCode_tag_raw {φ : RawFormula} {P Q : ZFSet.{u}}
    (h : ImpCode (natZ (rawFormulaArithmeticCode φ)) P Q) :
    codeTag (rawFormulaArithmeticCode φ) = 3 := by
  obtain ⟨r, hr, htag⟩ := impCode_tag h
  have hrr : rawFormulaArithmeticCode φ = r := natZ_injective hr
  rwa [← hrr] at htag

@[simp] theorem allCode_tag_raw {φ : RawFormula} {P : ZFSet.{u}}
    (h : AllCode (natZ (rawFormulaArithmeticCode φ)) P) :
    codeTag (rawFormulaArithmeticCode φ) = 4 := by
  obtain ⟨r, hr, htag⟩ := allCode_tag h
  have hrr : rawFormulaArithmeticCode φ = r := natZ_injective hr
  rwa [← hrr] at htag

/-- Equal-code inversion at a genuine raw equality code. -/
theorem equalCode_raw_inv {s t : RawTerm} {R T U : ZFSet.{u}}
    (hR : R = natZ (rawFormulaArithmeticCode (.equal s t)))
    (h : EqualCode R T U) :
    T = natZ (rawTermArithmeticCode s) ∧ U = natZ (rawTermArithmeticCode t) := by
  obtain ⟨r, s', t', hR', hT, hU, hr⟩ := h
  have hrr : r = rawFormulaArithmeticCode (.equal s t) :=
    natZ_injective (hR'.symm.trans hR)
  rw [hrr] at hr
  have heq := hr.symm
  simp only [rawFormulaArithmeticCode, sConsCode, sNatCode,
    Nat.pair_eq_pair] at heq
  rcases heq with ⟨_, hs, ht, _⟩
  have hs0 := Nat.pair_eq_pair.mp (Nat.add_right_cancel hs)
  have ht0 := Nat.pair_eq_pair.mp (Nat.add_right_cancel ht)
  constructor
  · rw [hT, hs0.2]
  · rw [hU, ht0.2]

/-- Membership-code inversion at a genuine raw membership code. -/
theorem memCode_raw_inv {s t : RawTerm} {R T U : ZFSet.{u}}
    (hR : R = natZ (rawFormulaArithmeticCode (.mem s t)))
    (h : MemCode R T U) :
    T = natZ (rawTermArithmeticCode s) ∧ U = natZ (rawTermArithmeticCode t) := by
  obtain ⟨r, s', t', hR', hT, hU, hr⟩ := h
  have hrr : r = rawFormulaArithmeticCode (.mem s t) :=
    natZ_injective (hR'.symm.trans hR)
  rw [hrr] at hr
  have heq := hr.symm
  simp only [rawFormulaArithmeticCode, sConsCode, sNatCode,
    Nat.pair_eq_pair] at heq
  rcases heq with ⟨_, hs, ht, _⟩
  have hs0 := Nat.pair_eq_pair.mp (Nat.add_right_cancel hs)
  have ht0 := Nat.pair_eq_pair.mp (Nat.add_right_cancel ht)
  constructor
  · rw [hT, hs0.2]
  · rw [hU, ht0.2]

/-- Implication-code inversion at a genuine raw implication code. -/
theorem impCode_raw_inv {φ ψ : RawFormula} {R P Q : ZFSet.{u}}
    (hR : R = natZ (rawFormulaArithmeticCode (.imp φ ψ)))
    (h : ImpCode R P Q) :
    P = natZ (rawFormulaArithmeticCode φ) ∧ Q = natZ (rawFormulaArithmeticCode ψ) := by
  obtain ⟨r, p, q, hR', hP, hQ, hr⟩ := h
  have hrr : r = rawFormulaArithmeticCode (.imp φ ψ) :=
    natZ_injective (hR'.symm.trans hR)
  rw [hrr] at hr
  have heq := hr.symm
  simp only [rawFormulaArithmeticCode, sConsCode, sNatCode,
    Nat.pair_eq_pair] at heq
  rcases heq with ⟨_, hp, hq, _⟩
  have hp' : p = rawFormulaArithmeticCode φ := Nat.add_right_cancel hp
  have hq' : q = rawFormulaArithmeticCode ψ := Nat.add_right_cancel hq
  constructor
  · rw [hP, hp']
  · rw [hQ, hq']

/-- Universal-code inversion at a genuine raw universal code. -/
theorem allCode_raw_inv {φ : RawFormula} {R P : ZFSet.{u}}
    (hR : R = natZ (rawFormulaArithmeticCode (.all φ)))
    (h : AllCode R P) :
    P = natZ (rawFormulaArithmeticCode φ) := by
  obtain ⟨r, p, hR', hP, hr⟩ := h
  have hrr : r = rawFormulaArithmeticCode (.all φ) :=
    natZ_injective (hR'.symm.trans hR)
  rw [hrr] at hr
  have heq := hr.symm
  simp only [rawFormulaArithmeticCode, sConsCode, sNatCode,
    Nat.pair_eq_pair] at heq
  have hp : p = rawFormulaArithmeticCode φ := by omega
  rw [hP, hp]

/-- The left child in an implication-shaped code is strictly smaller. -/
theorem code_imp_left_lt (p q : ℕ) :
    p < sConsCode (sNatCode 3)
      (sConsCode p (sConsCode q (sNatCode 0))) := by
  change p < Nat.pair (Nat.pair 0 3 + 1)
    (Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0)))
  have h₁ : p + 1 ≤ Nat.pair (p + 1)
      (Nat.pair (q + 1) (Nat.pair 0 0)) := Nat.left_le_pair _ _
  have h₂ : Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0)) ≤
      Nat.pair (Nat.pair 0 3 + 1)
        (Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0))) :=
    Nat.right_le_pair _ _
  exact (Nat.lt_succ_self _).trans_le (h₁.trans h₂)

/-- The right child in an implication-shaped code is strictly smaller. -/
theorem code_imp_right_lt (p q : ℕ) :
    q < sConsCode (sNatCode 3)
      (sConsCode p (sConsCode q (sNatCode 0))) := by
  change q < Nat.pair (Nat.pair 0 3 + 1)
    (Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0)))
  have h₀ : q + 1 ≤ Nat.pair (q + 1) (Nat.pair 0 0) := Nat.left_le_pair _ _
  have h₁ : Nat.pair (q + 1) (Nat.pair 0 0) ≤
      Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0)) :=
    Nat.right_le_pair _ _
  have h₂ : Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0)) ≤
      Nat.pair (Nat.pair 0 3 + 1)
        (Nat.pair (p + 1) (Nat.pair (q + 1) (Nat.pair 0 0))) :=
    Nat.right_le_pair _ _
  exact (Nat.lt_succ_self _).trans_le (h₀.trans (h₁.trans h₂))

/-- The body in a universal-shaped code is strictly smaller. -/
theorem code_all_body_lt (p : ℕ) :
    p < sConsCode (sNatCode 4) (sConsCode p (sNatCode 0)) := by
  change p < Nat.pair (Nat.pair 0 4 + 1)
    (Nat.pair (p + 1) (Nat.pair 0 0))
  have h₁ : p + 1 ≤ Nat.pair (p + 1) (Nat.pair 0 0) := Nat.left_le_pair _ _
  have h₂ : Nat.pair (p + 1) (Nat.pair 0 0) ≤
      Nat.pair (Nat.pair 0 4 + 1) (Nat.pair (p + 1) (Nat.pair 0 0)) :=
    Nat.right_le_pair _ _
  exact (Nat.lt_succ_self _).trans_le (h₁.trans h₂)

#print axioms equalCode_raw_inv
#print axioms memCode_raw_inv
#print axioms impCode_raw_inv
#print axioms allCode_raw_inv

end SatisfactionExtraction.SemanticCertificate

namespace SatisfactionExtraction.SemanticCertificate

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

universe u

/-- The local scope certificate is exactly the existing numerical term-scope
predicate at standard arities. -/
theorem scopedTermCode_of_termScope {m n s : ℕ}
    (h : TermScope.{u} (natZ m) (natZ n) (natZ s)) :
    ScopedTermCode m n s := by
  rcases h with ⟨m', n', i, hM, hN, hT, hi⟩ |
    ⟨m', n', i, hM, hN, hT, hi⟩
  · have hm : m = m' := natZ_injective hM
    have hn : n = n' := natZ_injective hN
    have hs : s = rawTermArithmeticCode (.param i) := natZ_injective hT
    subst m'
    subst n'
    subst s
    exact ScopedTermCode.param hi
  · have hm : m = m' := natZ_injective hM
    have hn : n = n' := natZ_injective hN
    have hs : s = rawTermArithmeticCode (.bvar i) := natZ_injective hT
    subst m'
    subst n'
    subst s
    exact ScopedTermCode.bvar hi

/-- Every entry of a good certificate has a well-scoped raw formula code.
The induction is on the ordinary natural-number code, so malformed cyclic
entries cannot be used to justify themselves. -/
theorem scopedFormulaCode_of_goodSection {W t F : ZFSet.{u}}
    (hgood : ∀ C N S : ZFSet.{u}, SectionEntry F C N S →
      GoodSection W t F C N S) :
    ∀ r : ℕ, ∀ {m n : ℕ} (S : ZFSet.{u}),
      SectionEntry F (natZ (Nat.pair m r)) (natZ n) S →
      ScopedFormulaCode m n r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro m n S hentry
      obtain ⟨M, R, hun, hbranches⟩ := hgood _ _ _ hentry
      rcases naturalUnpair_pair_inv hun with ⟨rfl, rfl⟩
      rcases hbranches with hf | he | hm | hi | ha
      · have hr : r = rawFormulaArithmeticCode .falsum := natZ_injective hf.1
        rw [hr]
        exact ScopedFormulaCode.falsum
      · obtain ⟨T, U, hcode, hs, ht, _⟩ := he
        obtain ⟨r', s, q, hR, hS, hQ, hr⟩ := hcode
        have hrr : r = r' := natZ_injective hR
        rw [← hrr] at hr
        rw [hS] at hs
        rw [hQ] at ht
        rw [hr]
        exact ScopedFormulaCode.equal
          (scopedTermCode_of_termScope hs) (scopedTermCode_of_termScope ht)
      · obtain ⟨T, U, hcode, hs, ht, _⟩ := hm
        obtain ⟨r', s, q, hR, hS, hQ, hr⟩ := hcode
        have hrr : r = r' := natZ_injective hR
        rw [← hrr] at hr
        rw [hS] at hs
        rw [hQ] at ht
        rw [hr]
        exact ScopedFormulaCode.mem
          (scopedTermCode_of_termScope hs) (scopedTermCode_of_termScope ht)
      · obtain ⟨P, Q, CP, CQ, SP, SQ, hcode, hCP, hCQ, hSP, hSQ, _⟩ := hi
        obtain ⟨r', p, q, hR, hP, hQ, hr⟩ := hcode
        have hrr : r = r' := natZ_injective hR
        rw [← hrr] at hr
        rw [hP] at hCP
        rw [hQ] at hCQ
        rw [naturalPair_pair_inv hCP] at hSP
        rw [naturalPair_pair_inv hCQ] at hSQ
        have hp : p < r := by rw [hr]; exact code_imp_left_lt p q
        have hq : q < r := by rw [hr]; exact code_imp_right_lt p q
        have hps := ih p hp SP hSP
        have hqs := ih q hq SQ hSQ
        rw [hr]
        exact ScopedFormulaCode.imp hps hqs
      · obtain ⟨P, CP, N', SP, hcode, hCP, hN, hSP, _⟩ := ha
        obtain ⟨r', p, hR, hP, hr⟩ := hcode
        have hrr : r = r' := natZ_injective hR
        rw [← hrr] at hr
        rw [hP] at hCP
        rw [naturalPair_pair_inv hCP] at hSP
        have hN' : N' = natZ (n + 1) := hN.trans (natZ_succ n).symm
        rw [hN'] at hSP
        have hp : p < r := by rw [hr]; exact code_all_body_lt p
        have hps := ih p hp SP hSP
        rw [hr]
        exact ScopedFormulaCode.all hps

#print axioms scopedTermCode_of_termScope
#print axioms scopedFormulaCode_of_goodSection

end SatisfactionExtraction.SemanticCertificate

namespace SatisfactionExtraction.SemanticCertificate

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate
open SatisfactionExtraction

universe u

/-- Backward Tarski correctness of every decoded bounded-formula entry.
Only entries reachable from the root are used. Malformed duplicate or cyclic
junk entries are irrelevant because the induction is on bounded syntax. -/
theorem mem_goodSection_iff_realize {W t F : ZFSet.{u}} {m : ℕ}
    (ht : ZFSet.IsFunc (natZ m) W t)
    (hgood : ∀ C N S : ZFSet.{u}, SectionEntry F C N S →
      GoodSection W t F C N S) :
    ∀ {n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n) (S : ZFSet.{u}),
      SectionEntry F (boundedFormulaCode φ) (natZ n) S →
      let _ := carrierStructure (W : Set ZFSet.{u})
      ∀ (s : ZFSet.{u}) (hs : ZFSet.IsFunc (natZ n) W s),
        (s ∈ S ↔ φ.Realize (graphAssignment ht) (graphAssignment hs)) := by
  intro n φ
  induction φ with
  | falsum =>
      intro S hentry _ s hs
      obtain ⟨M, R, hun, hbranches⟩ := hgood _ _ _ hentry
      rcases naturalUnpair_pair_inv hun with ⟨rfl, rfl⟩
      rcases hbranches with hf | he | hm | hi | ha
      · change s ∈ S ↔ False
        exact iff_of_false (hf.2 s) id
      · obtain ⟨T, U, hcode, _, _, _⟩ := he
        have htag' := equalCode_tag_raw (φ := rawCode .falsum) hcode
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, _⟩ := hm
        have htag' := memCode_tag_raw (φ := rawCode .falsum) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, Q, CP, CQ, SP, SQ, hcode, _⟩ := hi
        have htag' := impCode_tag_raw (φ := rawCode .falsum) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, CP, N', SP, hcode, _⟩ := ha
        have htag' := allCode_tag_raw (φ := rawCode .falsum) hcode
        simp [rawCode] at htag'
  | equal s q =>
      intro S hentry _ g hg
      obtain ⟨M, R, hun, hbranches⟩ := hgood _ _ _ hentry
      rcases naturalUnpair_pair_inv hun with ⟨rfl, rfl⟩
      rcases hbranches with hf | he | hm | hi | ha
      · have htag' := falsumCode_tag_raw
          (φ := rawCode (.equal s q)) hf.1
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, hclause⟩ := he
        obtain ⟨rfl, rfl⟩ := equalCode_raw_inv
          (s := termCode s) (t := termCode q) rfl hcode
        obtain ⟨a, b, ha, hb, hsat⟩ := hclause g hg
        have ha' := (termValue_iff ht hg s).mp ha
        have hb' := (termValue_iff ht hg q).mp hb
        rw [ha', hb'] at hsat
        change g ∈ S ↔
          s.realize (Sum.elim (graphAssignment ht) (graphAssignment hg)) =
            q.realize (Sum.elim (graphAssignment ht) (graphAssignment hg))
        rw [Subtype.ext_iff]
        exact hsat
      · obtain ⟨T, U, hcode, _, _, _⟩ := hm
        have htag' := memCode_tag_raw (φ := rawCode (.equal s q)) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, Q, CP, CQ, SP, SQ, hcode, _⟩ := hi
        have htag' := impCode_tag_raw (φ := rawCode (.equal s q)) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, CP, N', SP, hcode, _⟩ := ha
        have htag' := allCode_tag_raw (φ := rawCode (.equal s q)) hcode
        simp [rawCode] at htag'
  | rel R ts =>
      cases R
      intro S hentry _ g hg
      obtain ⟨M, R, hun, hbranches⟩ := hgood _ _ _ hentry
      rcases naturalUnpair_pair_inv hun with ⟨rfl, rfl⟩
      rcases hbranches with hf | he | hm | hi | ha
      · have htag' := falsumCode_tag_raw
          (φ := rawCode (FirstOrder.Language.BoundedFormula.rel SetRelation.mem ts)) hf.1
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, _⟩ := he
        have htag' := equalCode_tag_raw
          (φ := rawCode (FirstOrder.Language.BoundedFormula.rel SetRelation.mem ts)) hcode
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, hclause⟩ := hm
        obtain ⟨rfl, rfl⟩ := memCode_raw_inv
          (s := termCode (ts 0)) (t := termCode (ts 1)) rfl hcode
        obtain ⟨a, b, ha, hb, hsat⟩ := hclause g hg
        have ha' := (termValue_iff ht hg (ts 0)).mp ha
        have hb' := (termValue_iff ht hg (ts 1)).mp hb
        rw [ha', hb'] at hsat
        exact hsat
      · obtain ⟨P, Q, CP, CQ, SP, SQ, hcode, _⟩ := hi
        have htag' := impCode_tag_raw
          (φ := rawCode (FirstOrder.Language.BoundedFormula.rel SetRelation.mem ts)) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, CP, N', SP, hcode, _⟩ := ha
        have htag' := allCode_tag_raw
          (φ := rawCode (FirstOrder.Language.BoundedFormula.rel SetRelation.mem ts)) hcode
        simp [rawCode] at htag'
  | imp φ ψ ihφ ihψ =>
      intro S hentry _ g hg
      obtain ⟨M, R, hun, hbranches⟩ := hgood _ _ _ hentry
      rcases naturalUnpair_pair_inv hun with ⟨rfl, rfl⟩
      rcases hbranches with hf | he | hm | hi | ha
      · have htag' := falsumCode_tag_raw (φ := rawCode (.imp φ ψ)) hf.1
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, _⟩ := he
        have htag' := equalCode_tag_raw (φ := rawCode (.imp φ ψ)) hcode
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, _⟩ := hm
        have htag' := memCode_tag_raw (φ := rawCode (.imp φ ψ)) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, Q, CP, CQ, SP, SQ, hcode, hCP, hCQ, hSP, hSQ, hclause⟩ := hi
        obtain ⟨rfl, rfl⟩ := impCode_raw_inv
          (φ := rawCode φ) (ψ := rawCode ψ) rfl hcode
        rw [naturalPair_pair_inv hCP] at hSP
        rw [naturalPair_pair_inv hCQ] at hSQ
        rw [hclause g hg, ihφ SP hSP g hg, ihψ SQ hSQ g hg]
        rfl
      · obtain ⟨P, CP, N', SP, hcode, _⟩ := ha
        have htag' := allCode_tag_raw (φ := rawCode (.imp φ ψ)) hcode
        simp [rawCode] at htag'
  | @all n φ ih =>
      intro S hentry _ g hg
      obtain ⟨M, R, hun, hbranches⟩ := hgood _ _ _ hentry
      rcases naturalUnpair_pair_inv hun with ⟨rfl, rfl⟩
      rcases hbranches with hf | he | hm | hi | ha
      · have htag' := falsumCode_tag_raw (φ := rawCode (.all φ)) hf.1
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, _⟩ := he
        have htag' := equalCode_tag_raw (φ := rawCode (.all φ)) hcode
        simp [rawCode] at htag'
      · obtain ⟨T, U, hcode, _, _, _⟩ := hm
        have htag' := memCode_tag_raw (φ := rawCode (.all φ)) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, Q, CP, CQ, SP, SQ, hcode, _⟩ := hi
        have htag' := impCode_tag_raw (φ := rawCode (.all φ)) hcode
        simp [rawCode] at htag'
      · obtain ⟨P, CP, N', SP, hcode, hCP, hN, hSP, hclause⟩ := ha
        obtain ⟨rfl⟩ := allCode_raw_inv (φ := rawCode φ) rfl hcode
        rw [naturalPair_pair_inv hCP] at hSP
        have hN' : N' = natZ (n + 1) := hN.trans (natZ_succ n).symm
        rw [hN'] at hSP
        have heq (a : W) :
            insert (ZFSet.pair (natZ n) a.1) g =
              tupleCode (Fin.snoc (graphAssignment hg) a) := by
          calc
            insert (ZFSet.pair (natZ n) a.1) g =
                insert (ZFSet.pair (natZ n) a.1)
                  (tupleCode (graphAssignment hg)) :=
              congrArg (fun z : ZFSet.{u} => insert (ZFSet.pair (natZ n) a.1) z)
                (eq_tupleCode_graphAssignment hg)
            _ = tupleCode (Fin.snoc (graphAssignment hg) a) :=
              (tupleCode_snoc (graphAssignment hg) a).symm
        have hfunc (a : W) : ZFSet.IsFunc (natZ (n + 1)) W
            (insert (ZFSet.pair (natZ n) a.1) g) := by
          rw [heq a]
          exact isFunc_tupleCode _
        have hassign (a : W) : graphAssignment (hfunc a) =
            Fin.snoc (graphAssignment hg) a := by
          exact tupleCode_injective
            ((eq_tupleCode_graphAssignment (hfunc a)).symm.trans (heq a))
        simp only [FirstOrder.Language.BoundedFormula.realize_all]
        rw [hclause g hg]
        constructor
        · intro h a
          have hreal := (ih SP hSP _ (hfunc a)).mp (h a.1 a.2)
          rwa [hassign a] at hreal
        · intro h a ha
          let aW : W := ⟨a, ha⟩
          apply (ih SP hSP _ (hfunc aW)).mpr
          rw [hassign aW]
          exact h aW

/-- Any good root section certificate gives a genuine coded assignment and
correct raw root realization. This includes the outside-`W` case: the static
assignment is decoded independently of the vacuous root-membership demand. -/
theorem existsCodedRawRealize_of_existsSectionCertificate
    {W c t x : ZFSet.{u}} (h : ExistsSectionCertificate W c t x) :
    ExistsCodedRawRealize W c t x := by
  let _ := carrierStructure (W : Set ZFSet.{u})
  obtain ⟨F, S, hcert, hentry, hroot⟩ := h
  obtain ⟨M, R, hun, ht⟩ := hcert.1
  obtain ⟨k, m, r, hc, hM, hR, hk⟩ := hun
  subst M
  have hc' : c = natZ (Nat.pair m r) := by
    calc
      c = natZ k := hc
      _ = natZ (Nat.pair (Nat.unpair k).1 (Nat.unpair k).2) := by
        rw [Nat.pair_unpair]
      _ = natZ (Nat.pair m r) := by rw [hk]
  have hentry' : SectionEntry F (natZ (Nat.pair m r)) (natZ 1) S := by
    rw [← hc']
    exact hentry
  have hscoped := scopedFormulaCode_of_goodSection hcert.2.2.2 r S hentry'
  obtain ⟨φ, hφ⟩ := scopedFormulaCode_iff_exists.mp hscoped
  let v : Fin m → W := graphAssignment ht
  let a : CodedAssignment W := ⟨m, φ, v⟩
  have hca : c = formulaCode a.formula := by
    change c = formulaCode φ
    rw [hc', formulaCode_eq_arithmetic, hφ]
  have hta : t = tupleCode a.params := eq_tupleCode_graphAssignment ht
  have hentryφ : SectionEntry F (boundedFormulaCode φ) (natZ 1) S := by
    change ZFSet.pair
      (ZFSet.pair (natZ (Nat.pair m (rawFormulaArithmeticCode (rawCode φ))))
        (natZ 1)) S ∈ F
    rw [← hφ]
    exact hentry'
  refine ⟨a, hca, hta, fun hx => ?_⟩
  have hreal := (mem_goodSection_iff_realize ht hcert.2.2.2 φ S hentryφ
    (tupleCode ![⟨x, hx⟩]) (isFunc_tupleCode _)).mp (hroot hx)
  have hxs : graphAssignment (isFunc_tupleCode ![⟨x, hx⟩]) = ![⟨x, hx⟩] :=
    (tupleCode_injective
      (eq_tupleCode_graphAssignment (isFunc_tupleCode ![⟨x, hx⟩]))).symm
  apply (rawRealize_rawCode a.formula a.params ![⟨x, hx⟩]).mpr
  change φ.Realize (graphAssignment ht) ![⟨x, hx⟩]
  rwa [← hxs]

/-- Carrier-internal form of the backward extraction. -/
theorem existsCodedRawRealize_of_existsInternalSectionCertificate
    (M : ZFCTransModel.{u}) (W c t x : M.carrier)
    (h : ExistsInternalSectionCertificate M W c t x) :
    ExistsCodedRawRealize W.1 c.1 t.1 x.1 := by
  obtain ⟨F, S, hgood, hentry, hroot⟩ := h
  exact existsCodedRawRealize_of_existsSectionCertificate
    ⟨F.1, S.1, hgood, hentry, hroot⟩

/-- Exact semantic equivalence between the genuine internal finite-section
certificate and the one-witness raw satisfaction relation. -/
theorem existsInternalSectionCertificate_iff_existsCodedRawRealize
    (M : ZFCTransModel.{u}) (W c t x : M.carrier) :
    ExistsInternalSectionCertificate M W c t x ↔
      ExistsCodedRawRealize W.1 c.1 t.1 x.1 := by
  constructor
  · exact existsCodedRawRealize_of_existsInternalSectionCertificate M W c t x
  · exact existsInternalSectionCertificate_of_existsCodedRawRealize M W c t x

#print axioms mem_goodSection_iff_realize
#print axioms existsCodedRawRealize_of_existsInternalSectionCertificate
#print axioms existsInternalSectionCertificate_iff_existsCodedRawRealize
#print axioms existsCodedRawRealize_of_existsSectionCertificate

end SatisfactionExtraction.SemanticCertificate

/- Genuine first-order syntax for the complete GoodCertificate predicate,
from independently reviewed m7 snapshot 2d017011. -/

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic

universe u

/-- Biconditional of genuine free formulas. -/
def freeIff {m r : ℕ} (ψ χ : FreeFormula m r) : FreeFormula m r := ψ.iff χ

@[simp] theorem freeRealize_freeIff {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ χ : FreeFormula m r) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeIff ψ χ) params args ↔
      (FreeRealize ψ params args ↔ FreeRealize χ params args) := by
  let _ := carrierStructure C
  unfold FreeRealize freeIff
  simp only [FirstOrder.Language.BoundedFormula.realize_iff]

/-- Universally quantify the last relation argument. -/
def freeForAllLast {m r : ℕ} (ψ : FreeFormula m (r + 1)) : FreeFormula m r :=
  (ψ.relabel existLastVars).all

@[simp] theorem freeRealize_freeForAllLast {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ : FreeFormula m (r + 1)) (params : Fin m → C) (args : Fin r → C) :
    FreeRealize (freeForAllLast ψ) params args ↔
      ∀ a : C, FreeRealize ψ params (Fin.snoc args a) := by
  let _ := carrierStructure C
  unfold FreeRealize freeForAllLast
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_relabel]
  apply forall_congr'
  intro a
  simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [Matrix.empty_eq ((Fin.snoc (![] : Fin 0 → C) a) ∘ Fin.natAdd 1)]
  have hsnoc : Fin.snoc (![] : Fin 0 → C) a = ![a] := by
    funext i
    fin_cases i
    rfl
  rw [hsnoc]
  have hvars : Sum.elim (Sum.elim params args) ![a] ∘ existLastVars =
      Sum.elim params (Fin.snoc args a) := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [existLastVars]
        · simp [existLastVars]
  rw [hvars]

/-- Equality between two argument positions. -/
def eqArg {r : ℕ} (i j : Fin r) : FreeFormula 0 r :=
  SetFormula.eq (SetFormula.param (Sum.inr i)) (SetFormula.param (Sum.inr j))

@[simp] theorem freeRealize_eqArg {C : Set ZFSet.{u}} {r : ℕ}
    (i j : Fin r) (args : Fin r → C) :
    FreeRealize (eqArg i j) (fun k => Fin.elim0 k) args ↔ args i = args j := by
  let _ := carrierStructure C
  rfl

/-- The Kuratowski ordered-pair predicate between three argument positions. -/
def kPairArg {r : ℕ} (z x y : Fin r) : FreeFormula 0 r :=
  SetFormula.isKPair (SetFormula.param (Sum.inr z))
    (SetFormula.param (Sum.inr x)) (SetFormula.param (Sum.inr y))

@[simp] theorem freeRealize_kPairArg {M : ZFCTransModel.{u}} {r : ℕ}
    (z x y : Fin r) (args : Fin r → M.carrier) :
    FreeRealize (kPairArg z x y) (fun k => Fin.elim0 k) args ↔
      (args z).1 = ZFSet.pair (args x).1 (args y).1 := by
  let _ := carrierStructure M.carrier
  unfold FreeRealize kPairArg
  exact SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem

@[simp] theorem snoc_five {C : Type*} (a b c d e f : C) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by
  funext i
  fin_cases i <;> rfl

/-- In context `(N,A,T,U,P,z)`, say that `P = ⟨N,A⟩` and that `U` has
precisely the elements of `T`, together with `P`. -/
def tupleExtendExtBody : FreeFormula 0 6 :=
  freeIff (memArg 5 3) (freeOr (eqArg 5 4) (memArg 5 2))

def tupleExtendBody : FreeFormula 0 5 :=
  freeAnd (kPairArg 4 0 1) (freeForAllLast tupleExtendExtBody)

@[simp] theorem freeRealize_tupleExtendBody {M : ZFCTransModel.{u}}
    (N A T U P : M.carrier) :
    FreeRealize tupleExtendBody (fun i => Fin.elim0 i) ![N, A, T, U, P] ↔
      P.1 = ZFSet.pair N.1 A.1 ∧
        ∀ Z : M.carrier, Z.1 ∈ U.1 ↔ Z.1 = P.1 ∨ Z.1 ∈ T.1 := by
  rw [tupleExtendBody, freeRealize_freeAnd, freeRealize_kPairArg,
    freeRealize_freeForAllLast]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro Z
  rw [snoc_five, tupleExtendExtBody, freeRealize_freeIff,
    freeRealize_memArg, freeRealize_freeOr, freeRealize_eqArg,
    freeRealize_memArg]
  simp
  simp only [Subtype.ext_iff]

/-- Genuine syntax for `U = insert ⟨N,A⟩ T`. -/
def tupleExtendFormula : FreeFormula 0 4 := freeExistsLast tupleExtendBody

@[simp] theorem freeRealize_tupleExtendFormula {M : ZFCTransModel.{u}}
    (N A T U : M.carrier) :
    FreeRealize tupleExtendFormula (fun i => Fin.elim0 i) ![N, A, T, U] ↔
      U.1 = insert (ZFSet.pair N.1 A.1) T.1 := by
  rw [tupleExtendFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨P, hP⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_tupleExtendBody] at hP
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ M.carrier
    · let Z : M.carrier := ⟨z, hz⟩
      rw [ZFSet.mem_insert_iff]
      exact (hP.2 Z).trans (or_congr_left (by rw [hP.1]))
    · have hU : z ∉ U.1 := fun h => hz (M.transitive U.2 h)
      have hT : z ∉ T.1 := fun h => hz (M.transitive T.2 h)
      have hPpair : z ≠ ZFSet.pair N.1 A.1 := by
        intro h
        apply hz
        rw [h]
        exact kuratowskiPair_mem M N.2 A.2
      simp [hU, hT, hPpair]
  · intro hU
    let P : M.carrier := ⟨ZFSet.pair N.1 A.1, kuratowskiPair_mem M N.2 A.2⟩
    refine ⟨P, ?_⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_tupleExtendBody]
    refine ⟨rfl, fun Z => ?_⟩
    rw [hU, ZFSet.mem_insert_iff]

#print axioms freeRealize_freeForAllLast
#print axioms freeRealize_kPairArg
#print axioms freeRealize_tupleExtendFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic

universe u

/-- Ordered-pair membership between three argument positions. -/
def pairMemArg {r : ℕ} (x y f : Fin r) : FreeFormula 0 r :=
  ZFCForcingHL.Architecture.pairMem (SetFormula.param (Sum.inr x))
    (SetFormula.param (Sum.inr y)) (SetFormula.param (Sum.inr f))

@[simp] theorem freeRealize_pairMemArg {M : ZFCTransModel.{u}} {r : ℕ}
    (x y f : Fin r) (args : Fin r → M.carrier) :
    FreeRealize (pairMemArg x y f) (fun k => Fin.elim0 k) args ↔
      ZFSet.pair (args x).1 (args y).1 ∈ (args f).1 := by
  let _ := carrierStructure M.carrier
  unfold FreeRealize pairMemArg
  exact ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem _ _ _

/-- Total single-valued graphs between three argument positions. -/
def isFuncArg {r : ℕ} (a b f : Fin r) : FreeFormula 0 r :=
  ZFCForcingHL.CohenLevy.SetFormula.isFunc (SetFormula.param (Sum.inr a))
    (SetFormula.param (Sum.inr b)) (SetFormula.param (Sum.inr f))

@[simp] theorem freeRealize_isFuncArg {M : ZFCTransModel.{u}} {r : ℕ}
    (a b f : Fin r) (args : Fin r → M.carrier) :
    FreeRealize (isFuncArg a b f) (fun k => Fin.elim0 k) args ↔
      ZFSet.IsFunc (args a).1 (args b).1 (args f).1 := by
  let _ := carrierStructure M.carrier
  unfold FreeRealize isFuncArg
  exact ZFCForcingHL.CohenLevy.realize_isFunc M _ _ _

/-- Closed syntax for the `n`-th von Neumann numeral. -/
def numeralFormula : ℕ → FreeFormula 0 1
  | 0 => zeroFormula
  | n + 1 => freeExistsLast (freeAnd
      (reindexFree ![1] (numeralFormula n))
      (reindexFree ![1, 0] successorFormula))

@[simp] theorem freeRealize_numeralFormula {M : ZFCTransModel.{u}}
    (n : ℕ) (N : M.carrier) :
    FreeRealize (numeralFormula n) (fun i => Fin.elim0 i) ![N] ↔ N.1 = natZ n := by
  induction n generalizing N with
  | zero =>
      rw [numeralFormula, freeRealize_zeroFormula]
      exact Iff.rfl
  | succ n ih =>
      rw [numeralFormula, freeRealize_freeExistsLast]
      constructor
      · rintro ⟨A, hA⟩
        rw [ZFCForcingTruth.snoc_single, freeRealize_freeAnd,
          freeRealize_reindexFree, freeRealize_reindexFree] at hA
        have hp : (![N, A] : Fin 2 → M.carrier) ∘ ![1] = ![A] := by
          funext i
          fin_cases i
          rfl
        have hs : (![N, A] : Fin 2 → M.carrier) ∘ ![1, 0] = ![A, N] := by
          funext i
          fin_cases i <;> rfl
        rw [hp, hs, ih, freeRealize_successorFormula] at hA
        rw [hA.2, hA.1, natZ_succ]
      · intro hN
        let A : M.carrier := ⟨natZ n, M.transitive M.omega_mem (natZ_mem_omega n)⟩
        refine ⟨A, ?_⟩
        rw [ZFCForcingTruth.snoc_single, freeRealize_freeAnd,
          freeRealize_reindexFree, freeRealize_reindexFree]
        have hp : (![N, A] : Fin 2 → M.carrier) ∘ ![1] = ![A] := by
          funext i
          fin_cases i
          rfl
        have hs : (![N, A] : Fin 2 → M.carrier) ∘ ![1, 0] = ![A, N] := by
          funext i
          fin_cases i <;> rfl
        rw [hp, hs, ih, freeRealize_successorFormula]
        exact ⟨rfl, by rw [hN, natZ_succ]⟩

/-- In context `(C,N,S,F,K)`, identify `K` as the section key `⟨C,N⟩`
and require its section entry `⟨K,S⟩` in `F`. -/
def sectionBody : FreeFormula 0 5 :=
  freeAnd (kPairArg 4 0 1) (pairMemArg 4 2 3)

/-- Genuine syntax for `⟨⟨C,N⟩,S⟩ ∈ F`. -/
def sectionFormula : FreeFormula 0 4 := freeExistsLast sectionBody

@[simp] theorem freeRealize_sectionBody {M : ZFCTransModel.{u}}
    (C N S F K : M.carrier) :
    FreeRealize sectionBody (fun i => Fin.elim0 i) ![C, N, S, F, K] ↔
      K.1 = ZFSet.pair C.1 N.1 ∧ ZFSet.pair K.1 S.1 ∈ F.1 := by
  rw [sectionBody, freeRealize_freeAnd, freeRealize_kPairArg,
    freeRealize_pairMemArg]
  simp

@[simp] theorem freeRealize_sectionFormula {M : ZFCTransModel.{u}}
    (C N S F : M.carrier) :
    FreeRealize sectionFormula (fun i => Fin.elim0 i) ![C, N, S, F] ↔
      ZFSet.pair (ZFSet.pair C.1 N.1) S.1 ∈ F.1 := by
  rw [sectionFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨K, hK⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_sectionBody] at hK
    rw [← hK.1]
    exact hK.2
  · intro h
    let K : M.carrier := ⟨ZFSet.pair C.1 N.1, kuratowskiPair_mem M C.2 N.2⟩
    refine ⟨K, ?_⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_sectionBody]
    exact ⟨rfl, h⟩

/-- In context `(C,N,T,F,S)`, require the section `S` at `(C,N)` and
membership of the assignment graph `T` in it. -/
def holdsBody : FreeFormula 0 5 :=
  freeAnd (reindexFree ![0, 1, 4, 3] sectionFormula) (memArg 2 4)

/-- Genuine syntax for membership in a section of `F`. -/
def holdsFormula : FreeFormula 0 4 := freeExistsLast holdsBody

@[simp] theorem freeRealize_holdsBody {M : ZFCTransModel.{u}}
    (C N T F S : M.carrier) :
    FreeRealize holdsBody (fun i => Fin.elim0 i) ![C, N, T, F, S] ↔
      ZFSet.pair (ZFSet.pair C.1 N.1) S.1 ∈ F.1 ∧ T.1 ∈ S.1 := by
  rw [holdsBody, freeRealize_freeAnd, freeRealize_reindexFree,
    freeRealize_memArg]
  have h : (![C, N, T, F, S] : Fin 5 → M.carrier) ∘ ![0, 1, 4, 3] =
      ![C, N, S, F] := by
    funext i
    fin_cases i <;> rfl
  rw [h, freeRealize_sectionFormula]
  simp

@[simp] theorem freeRealize_holdsFormula {M : ZFCTransModel.{u}}
    (C N T F : M.carrier) :
    FreeRealize holdsFormula (fun i => Fin.elim0 i) ![C, N, T, F] ↔
      ∃ S : M.carrier,
        ZFSet.pair (ZFSet.pair C.1 N.1) S.1 ∈ F.1 ∧ T.1 ∈ S.1 := by
  rw [holdsFormula, freeRealize_freeExistsLast]
  apply exists_congr
  intro S
  rw [ZFCForcingTruth.snoc_quad, freeRealize_holdsBody]

/-- Key functionality of a section graph. -/
def sectionFunctionalBody : FreeFormula 0 4 :=
  freeImp (pairMemArg 1 2 0)
    (freeImp (pairMemArg 1 3 0) (eqArg 2 3))

def sectionFunctionalFormula : FreeFormula 0 1 :=
  freeForAllLast (freeForAllLast (freeForAllLast sectionFunctionalBody))

@[simp] theorem freeRealize_sectionFunctionalBody {M : ZFCTransModel.{u}}
    (F K S T : M.carrier) :
    FreeRealize sectionFunctionalBody (fun i => Fin.elim0 i) ![F, K, S, T] ↔
      (ZFSet.pair K.1 S.1 ∈ F.1 → ZFSet.pair K.1 T.1 ∈ F.1 → S = T) := by
  rw [sectionFunctionalBody, freeRealize_freeImp, freeRealize_freeImp,
    freeRealize_pairMemArg, freeRealize_pairMemArg, freeRealize_eqArg]
  simp

@[simp] theorem freeRealize_sectionFunctionalFormula {M : ZFCTransModel.{u}}
    (F : M.carrier) :
    FreeRealize sectionFunctionalFormula (fun i => Fin.elim0 i) ![F] ↔
      ∀ K S T : M.carrier,
        ZFSet.pair K.1 S.1 ∈ F.1 → ZFSet.pair K.1 T.1 ∈ F.1 → S = T := by
  rw [sectionFunctionalFormula, freeRealize_freeForAllLast]
  apply forall_congr'
  intro K
  rw [ZFCForcingTruth.snoc_single, freeRealize_freeForAllLast]
  apply forall_congr'
  intro S
  rw [ZFCForcingTruth.snoc_double, freeRealize_freeForAllLast]
  apply forall_congr'
  intro T
  rw [ZFCForcingTruth.snoc_triple, freeRealize_sectionFunctionalBody]

#print axioms freeRealize_numeralFormula
#print axioms freeRealize_sectionFormula
#print axioms freeRealize_holdsFormula
#print axioms freeRealize_sectionFunctionalFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Body for `Z = sCons A (sNat 0)`, with the nil code appended. -/
def nilConsBody : FreeFormula 0 3 :=
  freeAnd (reindexFree ![2] (numeralFormula (sNatCode 0)))
    (reindexFree ![0, 2, 1] sConsFormula)

/-- Genuine syntax for a one-item S-expression tail. -/
def nilConsFormula : FreeFormula 0 2 := freeExistsLast nilConsBody

@[simp] theorem freeRealize_nilConsFormula {M : ZFCTransModel.{u}}
    (A Z : M.carrier) :
    FreeRealize nilConsFormula (fun i => Fin.elim0 i) ![A, Z] ↔
      ∃ a : ℕ, A.1 = natZ a ∧ Z.1 = natZ (sConsCode a (sNatCode 0)) := by
  rw [nilConsFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨N, hN⟩
    rw [ZFCForcingTruth.snoc_double, nilConsBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree] at hN
    have hn : (![A, Z, N] : Fin 3 → M.carrier) ∘ ![2] = ![N] := by
      funext i
      fin_cases i
      rfl
    have hc : (![A, Z, N] : Fin 3 → M.carrier) ∘ ![0, 2, 1] = ![A, N, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [hn, hc, freeRealize_numeralFormula, freeRealize_sConsFormula] at hN
    obtain ⟨a, b, hA, hNb, hZ⟩ := hN.2
    have hb : b = sNatCode 0 := natZ_injective (hNb.symm.trans hN.1)
    subst b
    exact ⟨a, hA, by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hZ⟩
  · rintro ⟨a, hA, hZ⟩
    let N : M.carrier := natParam M (sNatCode 0)
    refine ⟨N, ?_⟩
    rw [ZFCForcingTruth.snoc_double, nilConsBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have hn : (![A, Z, N] : Fin 3 → M.carrier) ∘ ![2] = ![N] := by
      funext i
      fin_cases i
      rfl
    have hc : (![A, Z, N] : Fin 3 → M.carrier) ∘ ![0, 2, 1] = ![A, N, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [hn, hc, freeRealize_numeralFormula, freeRealize_sConsFormula]
    exact ⟨rfl, a, sNatCode 0, hA, rfl,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hZ⟩

/-- Body for `Z = sCons (sNat tag) P`, with the constructor tag appended. -/
def taggedBody (tag : ℕ) : FreeFormula 0 3 :=
  freeAnd (reindexFree ![2] (numeralFormula (sNatCode tag)))
    (reindexFree ![2, 0, 1] sConsFormula)

/-- Genuine syntax for tagging an S-expression payload. -/
def taggedFormula (tag : ℕ) : FreeFormula 0 2 := freeExistsLast (taggedBody tag)

@[simp] theorem freeRealize_taggedFormula {M : ZFCTransModel.{u}}
    (tag : ℕ) (P Z : M.carrier) :
    FreeRealize (taggedFormula tag) (fun i => Fin.elim0 i) ![P, Z] ↔
      ∃ p : ℕ, P.1 = natZ p ∧ Z.1 = natZ (sConsCode (sNatCode tag) p) := by
  rw [taggedFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨T, hT⟩
    rw [ZFCForcingTruth.snoc_double, taggedBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree] at hT
    have ht : (![P, Z, T] : Fin 3 → M.carrier) ∘ ![2] = ![T] := by
      funext i
      fin_cases i
      rfl
    have hc : (![P, Z, T] : Fin 3 → M.carrier) ∘ ![2, 0, 1] = ![T, P, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [ht, hc, freeRealize_numeralFormula, freeRealize_sConsFormula] at hT
    obtain ⟨a, p, hTa, hP, hZ⟩ := hT.2
    have ha : a = sNatCode tag := natZ_injective (hTa.symm.trans hT.1)
    subst a
    exact ⟨p, hP, by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hZ⟩
  · rintro ⟨p, hP, hZ⟩
    let T : M.carrier := natParam M (sNatCode tag)
    refine ⟨T, ?_⟩
    rw [ZFCForcingTruth.snoc_double, taggedBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have ht : (![P, Z, T] : Fin 3 → M.carrier) ∘ ![2] = ![T] := by
      funext i
      fin_cases i
      rfl
    have hc : (![P, Z, T] : Fin 3 → M.carrier) ∘ ![2, 0, 1] = ![T, P, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [ht, hc, freeRealize_numeralFormula, freeRealize_sConsFormula]
    exact ⟨rfl, sNatCode tag, p, rfl, hP,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hZ⟩

/-- Body for a two-item S-expression tail, with its one-item tail appended. -/
def doubleConsBody : FreeFormula 0 4 :=
  freeAnd (reindexFree ![1, 3] nilConsFormula)
    (reindexFree ![0, 3, 2] sConsFormula)

/-- Genuine syntax for `Z = sCons A (sCons B (sNat 0))`. -/
def doubleConsFormula : FreeFormula 0 3 := freeExistsLast doubleConsBody

@[simp] theorem freeRealize_doubleConsFormula {M : ZFCTransModel.{u}}
    (A B Z : M.carrier) :
    FreeRealize doubleConsFormula (fun i => Fin.elim0 i) ![A, B, Z] ↔
      ∃ a b : ℕ, A.1 = natZ a ∧ B.1 = natZ b ∧
        Z.1 = natZ (sConsCode a (sConsCode b (sNatCode 0))) := by
  rw [doubleConsFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨T, hT⟩
    rw [ZFCForcingTruth.snoc_triple, doubleConsBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree] at hT
    have ht : (![A, B, Z, T] : Fin 4 → M.carrier) ∘ ![1, 3] = ![B, T] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![A, B, Z, T] : Fin 4 → M.carrier) ∘ ![0, 3, 2] = ![A, T, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [ht, hc, freeRealize_nilConsFormula, freeRealize_sConsFormula] at hT
    obtain ⟨b, hB, hTnil⟩ := hT.1
    obtain ⟨a, q, hA, hTq, hZ⟩ := hT.2
    have hq : q = sConsCode b (sNatCode 0) := natZ_injective (hTq.symm.trans hTnil)
    subst q
    exact ⟨a, b, hA, hB,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hZ⟩
  · rintro ⟨a, b, hA, hB, hZ⟩
    let T : M.carrier := natParam M (sConsCode b (sNatCode 0))
    refine ⟨T, ?_⟩
    rw [ZFCForcingTruth.snoc_triple, doubleConsBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have ht : (![A, B, Z, T] : Fin 4 → M.carrier) ∘ ![1, 3] = ![B, T] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![A, B, Z, T] : Fin 4 → M.carrier) ∘ ![0, 3, 2] = ![A, T, Z] := by
      funext i
      fin_cases i <;> rfl
    rw [ht, hc, freeRealize_nilConsFormula, freeRealize_sConsFormula]
    refine ⟨⟨b, hB, rfl⟩, a, sConsCode b (sNatCode 0), hA, rfl, ?_⟩
    simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hZ

#print axioms freeRealize_nilConsFormula
#print axioms freeRealize_taggedFormula
#print axioms freeRealize_doubleConsFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Full body of a raw parameter/bound-variable code. -/
def termCodeBody (tag : ℕ) : FreeFormula 0 4 :=
  freeAnd (reindexFree ![0, 2] sNatFormula)
    (freeAnd (reindexFree ![2, 3] nilConsFormula)
      (reindexFree ![3, 1] (taggedFormula tag)))

/-- In `(I,T)`, identify `T` as the raw code of the variable indexed by `I`,
using tag zero for parameters and tag one for bound variables. -/
def termCodeFormula (tag : ℕ) : FreeFormula 0 2 :=
  freeExistsLast (freeExistsLast (termCodeBody tag))

@[simp] theorem freeRealize_termCodeFormula {M : ZFCTransModel.{u}}
    (tag : ℕ) (I T : M.carrier) :
    FreeRealize (termCodeFormula tag) (fun i => Fin.elim0 i) ![I, T] ↔
      ∃ i : ℕ, I.1 = natZ i ∧ T.1 = natZ
        (sConsCode (sNatCode tag) (sConsCode (sNatCode i) (sNatCode 0))) := by
  rw [termCodeFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨SI, hSI⟩
    rw [ZFCForcingTruth.snoc_double, freeRealize_freeExistsLast] at hSI
    obtain ⟨P, hP⟩ := hSI
    rw [ZFCForcingTruth.snoc_triple] at hP
    rw [termCodeBody, freeRealize_freeAnd, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree,
      freeRealize_reindexFree] at hP
    have h0 : (![I, T, SI, P] : Fin 4 → M.carrier) ∘ ![0, 2] = ![I, SI] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![I, T, SI, P] : Fin 4 → M.carrier) ∘ ![2, 3] = ![SI, P] := by
      funext i; fin_cases i <;> rfl
    have h2 : (![I, T, SI, P] : Fin 4 → M.carrier) ∘ ![3, 1] = ![P, T] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, freeRealize_sNatFormula, freeRealize_nilConsFormula,
      freeRealize_taggedFormula] at hP
    obtain ⟨⟨i, hI, hSIi⟩, ⟨a, hSIa, hPt⟩, ⟨p, hPp, hT⟩⟩ := hP
    have ha : a = sNatCode i := by
      apply natZ_injective
      exact hSIa.symm.trans (by simpa [sNatCode, SatisfactionExtraction.Arithmetic.sNat] using hSIi)
    have hp : p = sConsCode a (sNatCode 0) := natZ_injective (hPp.symm.trans hPt)
    subst a
    subst p
    exact ⟨i, hI, by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hT⟩
  · rintro ⟨i, hI, hT⟩
    let SI : M.carrier := natParam M (sNatCode i)
    let P : M.carrier := natParam M (sConsCode (sNatCode i) (sNatCode 0))
    refine ⟨SI, ?_⟩
    rw [ZFCForcingTruth.snoc_double, freeRealize_freeExistsLast]
    refine ⟨P, ?_⟩
    rw [ZFCForcingTruth.snoc_triple]
    rw [termCodeBody, freeRealize_freeAnd, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_reindexFree,
      freeRealize_reindexFree]
    have h0 : (![I, T, SI, P] : Fin 4 → M.carrier) ∘ ![0, 2] = ![I, SI] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![I, T, SI, P] : Fin 4 → M.carrier) ∘ ![2, 3] = ![SI, P] := by
      funext i; fin_cases i <;> rfl
    have h2 : (![I, T, SI, P] : Fin 4 → M.carrier) ∘ ![3, 1] = ![P, T] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, freeRealize_sNatFormula, freeRealize_nilConsFormula,
      freeRealize_taggedFormula]
    refine ⟨⟨i, hI, rfl⟩, ⟨sNatCode i, rfl, rfl⟩, ?_⟩
    exact ⟨sConsCode (sNatCode i) (sNatCode 0), rfl,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hT⟩

/-- Body of the universal-quantifier code shape. -/
def allCodeBody : FreeFormula 0 3 :=
  freeAnd (reindexFree ![1, 2] nilConsFormula)
    (reindexFree ![2, 0] (taggedFormula 4))

/-- Genuine syntax exposing the body code `P` of a universal code `R`. -/
def allCodeFormula : FreeFormula 0 2 := freeExistsLast allCodeBody

@[simp] theorem freeRealize_allCodeFormula {M : ZFCTransModel.{u}}
    (R P : M.carrier) :
    FreeRealize allCodeFormula (fun i => Fin.elim0 i) ![R, P] ↔
      ∃ r p : ℕ, R.1 = natZ r ∧ P.1 = natZ p ∧
        r = sConsCode (sNatCode 4) (sConsCode p (sNatCode 0)) := by
  rw [allCodeFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨Q, hQ⟩
    rw [ZFCForcingTruth.snoc_double] at hQ
    rw [allCodeBody, freeRealize_freeAnd, freeRealize_reindexFree,
      freeRealize_reindexFree] at hQ
    have h0 : (![R, P, Q] : Fin 3 → M.carrier) ∘ ![1, 2] = ![P, Q] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![R, P, Q] : Fin 3 → M.carrier) ∘ ![2, 0] = ![Q, R] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, freeRealize_nilConsFormula, freeRealize_taggedFormula] at hQ
    obtain ⟨⟨p, hP, hQp⟩, ⟨q, hQq, hR⟩⟩ := hQ
    have hq : q = sConsCode p (sNatCode 0) := natZ_injective (hQq.symm.trans hQp)
    subst q
    exact ⟨_, p, by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hR,
      hP, rfl⟩
  · rintro ⟨r, p, hR, hP, rfl⟩
    let Q : M.carrier := natParam M (sConsCode p (sNatCode 0))
    refine ⟨Q, ?_⟩
    rw [ZFCForcingTruth.snoc_double]
    rw [allCodeBody, freeRealize_freeAnd, freeRealize_reindexFree,
      freeRealize_reindexFree]
    have h0 : (![R, P, Q] : Fin 3 → M.carrier) ∘ ![1, 2] = ![P, Q] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![R, P, Q] : Fin 3 → M.carrier) ∘ ![2, 0] = ![Q, R] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, freeRealize_nilConsFormula, freeRealize_taggedFormula]
    exact ⟨⟨p, hP, rfl⟩, sConsCode p (sNatCode 0), rfl,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hR⟩

/-- Body of the implication code shape. -/
def impCodeBody : FreeFormula 0 4 :=
  freeAnd (reindexFree ![1, 2, 3] doubleConsFormula)
    (reindexFree ![3, 0] (taggedFormula 3))

/-- Genuine syntax exposing both immediate children of an implication code. -/
def impCodeFormula : FreeFormula 0 3 := freeExistsLast impCodeBody

@[simp] theorem freeRealize_impCodeFormula {M : ZFCTransModel.{u}}
    (R P Q : M.carrier) :
    FreeRealize impCodeFormula (fun i => Fin.elim0 i) ![R, P, Q] ↔
      ∃ r p q : ℕ, R.1 = natZ r ∧ P.1 = natZ p ∧ Q.1 = natZ q ∧
        r = sConsCode (sNatCode 3) (sConsCode p (sConsCode q (sNatCode 0))) := by
  rw [impCodeFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨D, hD⟩
    rw [ZFCForcingTruth.snoc_triple] at hD
    rw [impCodeBody, freeRealize_freeAnd, freeRealize_reindexFree,
      freeRealize_reindexFree] at hD
    have h0 : (![R, P, Q, D] : Fin 4 → M.carrier) ∘ ![1, 2, 3] = ![P, Q, D] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![R, P, Q, D] : Fin 4 → M.carrier) ∘ ![3, 0] = ![D, R] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, freeRealize_doubleConsFormula, freeRealize_taggedFormula] at hD
    obtain ⟨⟨p, q, hP, hQ, hDpq⟩, ⟨d, hDd, hR⟩⟩ := hD
    have hd : d = sConsCode p (sConsCode q (sNatCode 0)) :=
      natZ_injective (hDd.symm.trans hDpq)
    subst d
    exact ⟨_, p, q, by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hR,
      hP, hQ, rfl⟩
  · rintro ⟨r, p, q, hR, hP, hQ, rfl⟩
    let D : M.carrier := natParam M (sConsCode p (sConsCode q (sNatCode 0)))
    refine ⟨D, ?_⟩
    rw [ZFCForcingTruth.snoc_triple]
    rw [impCodeBody, freeRealize_freeAnd, freeRealize_reindexFree,
      freeRealize_reindexFree]
    have h0 : (![R, P, Q, D] : Fin 4 → M.carrier) ∘ ![1, 2, 3] = ![P, Q, D] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![R, P, Q, D] : Fin 4 → M.carrier) ∘ ![3, 0] = ![D, R] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, freeRealize_doubleConsFormula, freeRealize_taggedFormula]
    exact ⟨⟨p, q, hP, hQ, rfl⟩,
      sConsCode p (sConsCode q (sNatCode 0)), rfl,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hR⟩

/-- Body of an atomic equality/membership code, exposing its two term codes. -/
def atomicCodeBody (tag : ℕ) : FreeFormula 0 6 :=
  freeAnd (reindexFree ![1, 3] sNatFormula)
    (freeAnd (reindexFree ![2, 4] sNatFormula)
      (freeAnd (reindexFree ![3, 4, 5] doubleConsFormula)
        (reindexFree ![5, 0] (taggedFormula tag))))

/-- Genuine syntax for the common equality/membership code shape. -/
def atomicCodeFormula (tag : ℕ) : FreeFormula 0 3 :=
  freeExistsLast (freeExistsLast (freeExistsLast (atomicCodeBody tag)))

@[simp] theorem freeRealize_atomicCodeFormula {M : ZFCTransModel.{u}}
    (tag : ℕ) (R S T : M.carrier) :
    FreeRealize (atomicCodeFormula tag) (fun i => Fin.elim0 i) ![R, S, T] ↔
      ∃ r s t : ℕ, R.1 = natZ r ∧ S.1 = natZ s ∧ T.1 = natZ t ∧
        r = sConsCode (sNatCode tag)
          (sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0))) := by
  rw [atomicCodeFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨SS, hSS⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeExistsLast] at hSS
    obtain ⟨TT, hTT⟩ := hSS
    rw [ZFCForcingTruth.snoc_quad, freeRealize_freeExistsLast] at hTT
    obtain ⟨D, hD⟩ := hTT
    rw [show Fin.snoc ![R, S, T, SS, TT] D = ![R, S, T, SS, TT, D] from snoc_five _ _ _ _ _ _] at hD
    rw [atomicCodeBody, freeRealize_freeAnd, freeRealize_freeAnd,
      freeRealize_freeAnd, freeRealize_reindexFree, freeRealize_reindexFree,
      freeRealize_reindexFree, freeRealize_reindexFree] at hD
    have h0 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![1, 3] = ![S, SS] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![2, 4] = ![T, TT] := by
      funext i; fin_cases i <;> rfl
    have h2 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![3, 4, 5] = ![SS, TT, D] := by
      funext i; fin_cases i <;> rfl
    have h3 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![5, 0] = ![D, R] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3] at hD
    simp only [freeRealize_sNatFormula, freeRealize_doubleConsFormula,
      freeRealize_taggedFormula] at hD
    obtain ⟨⟨s, hS, hSSs⟩, ⟨t, hT, hTTt⟩, ⟨a, b, hSSa, hTTb, hDab⟩, ⟨d, hDd, hR⟩⟩ := hD
    have ha : a = sNatCode s := by
      apply natZ_injective
      exact hSSa.symm.trans (by simpa [sNatCode, SatisfactionExtraction.Arithmetic.sNat] using hSSs)
    have hb : b = sNatCode t := by
      apply natZ_injective
      exact hTTb.symm.trans (by simpa [sNatCode, SatisfactionExtraction.Arithmetic.sNat] using hTTt)
    have hd : d = sConsCode a (sConsCode b (sNatCode 0)) :=
      natZ_injective (hDd.symm.trans hDab)
    subst a
    subst b
    subst d
    exact ⟨_, s, t, by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hR,
      hS, hT, rfl⟩
  · rintro ⟨r, s, t, hR, hS, hT, rfl⟩
    let SS : M.carrier := natParam M (sNatCode s)
    let TT : M.carrier := natParam M (sNatCode t)
    let D : M.carrier := natParam M
      (sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0)))
    refine ⟨SS, ?_⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeExistsLast]
    refine ⟨TT, ?_⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_freeExistsLast]
    refine ⟨D, ?_⟩
    rw [show Fin.snoc ![R, S, T, SS, TT] D = ![R, S, T, SS, TT, D] from snoc_five _ _ _ _ _ _]
    rw [atomicCodeBody, freeRealize_freeAnd, freeRealize_freeAnd,
      freeRealize_freeAnd, freeRealize_reindexFree, freeRealize_reindexFree,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have h0 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![1, 3] = ![S, SS] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![2, 4] = ![T, TT] := by
      funext i; fin_cases i <;> rfl
    have h2 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![3, 4, 5] = ![SS, TT, D] := by
      funext i; fin_cases i <;> rfl
    have h3 : (![R, S, T, SS, TT, D] : Fin 6 → M.carrier) ∘ ![5, 0] = ![D, R] := by
      funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3]
    simp only [freeRealize_sNatFormula, freeRealize_doubleConsFormula,
      freeRealize_taggedFormula]
    refine ⟨⟨s, hS, rfl⟩, ⟨t, hT, rfl⟩, ⟨sNatCode s, sNatCode t, rfl, rfl, rfl⟩, ?_⟩
    exact ⟨sConsCode (sNatCode s) (sConsCode (sNatCode t) (sNatCode 0)), rfl,
      by simpa [sConsCode, SatisfactionExtraction.Arithmetic.sCons] using hR⟩

/-- Raw falsum code recognizer. -/
def falsumCodeFormula : FreeFormula 0 1 :=
  numeralFormula (rawFormulaArithmeticCode .falsum)

@[simp] theorem freeRealize_falsumCodeFormula {M : ZFCTransModel.{u}}
    (R : M.carrier) :
    FreeRealize falsumCodeFormula (fun i => Fin.elim0 i) ![R] ↔
      R.1 = natZ (rawFormulaArithmeticCode .falsum) := by
  exact freeRealize_numeralFormula _ _

#print axioms freeRealize_termCodeFormula
#print axioms freeRealize_allCodeFormula
#print axioms freeRealize_impCodeFormula
#print axioms freeRealize_atomicCodeFormula
#print axioms freeRealize_falsumCodeFormula

end SatisfactionExtraction.RootSyntax

/- Semantic certificate definitions are imported from the canonical target. -/

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Equality raw-code shape. -/
def equalCodeFormula : FreeFormula 0 3 := atomicCodeFormula 1

/-- Membership raw-code shape. -/
def memCodeFormula : FreeFormula 0 3 := atomicCodeFormula 2

@[simp] theorem freeRealize_equalCodeFormula {M : ZFCTransModel.{u}}
    (R S T : M.carrier) :
    FreeRealize equalCodeFormula (fun i => Fin.elim0 i) ![R, S, T] ↔
      EqualCode R.1 S.1 T.1 := by
  exact freeRealize_atomicCodeFormula 1 R S T

@[simp] theorem freeRealize_memCodeFormula {M : ZFCTransModel.{u}}
    (R S T : M.carrier) :
    FreeRealize memCodeFormula (fun i => Fin.elim0 i) ![R, S, T] ↔
      MemCode R.1 S.1 T.1 := by
  exact freeRealize_atomicCodeFormula 2 R S T

@[simp] theorem freeRealize_impCodeFormula_semantic {M : ZFCTransModel.{u}}
    (R P Q : M.carrier) :
    FreeRealize impCodeFormula (fun i => Fin.elim0 i) ![R, P, Q] ↔
      ImpCode R.1 P.1 Q.1 := by
  exact freeRealize_impCodeFormula R P Q

@[simp] theorem freeRealize_allCodeFormula_semantic {M : ZFCTransModel.{u}}
    (R P : M.carrier) :
    FreeRealize allCodeFormula (fun i => Fin.elim0 i) ![R, P] ↔
      AllCode R.1 P.1 := by
  exact freeRealize_allCodeFormula R P

@[simp] theorem freeRealize_falsumCodeFormula_semantic {M : ZFCTransModel.{u}}
    (R : M.carrier) :
    FreeRealize falsumCodeFormula (fun i => Fin.elim0 i) ![R] ↔ FalsumCode R.1 := by
  exact freeRealize_falsumCodeFormula R

/-- Internal `ω` membership, used only as a standard-numeral recognizer. -/
def naturalNumberBody : FreeFormula 0 2 :=
  freeAnd (reindexFree ![1] CanonicalSyntax.omegaSpecification) (memArg 0 1)

def naturalNumberFormula : FreeFormula 0 1 := freeExistsLast naturalNumberBody

@[simp] theorem freeRealize_naturalNumberFormula {M : ZFCTransModel.{u}}
    (N : M.carrier) :
    FreeRealize naturalNumberFormula (fun i => Fin.elim0 i) ![N] ↔
      ∃ n : ℕ, N.1 = natZ n := by
  rw [naturalNumberFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨O, hO⟩
    rw [ZFCForcingTruth.snoc_single, naturalNumberBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_memArg] at hO
    have h : (![N, O] : Fin 2 → M.carrier) ∘ ![1] = ![O] := by
      funext i; fin_cases i; rfl
    rw [h, CanonicalSyntax.freeRealize_omegaSpecification] at hO
    have hOeq : O = omegaParam M := eq_omegaParam_of_omegaSpecification hO.1
    subst O
    exact mem_omega_iff.mp hO.2
  · rintro ⟨n, hN⟩
    refine ⟨omegaParam M, ?_⟩
    rw [ZFCForcingTruth.snoc_single, naturalNumberBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_memArg]
    have h : (![N, omegaParam M] : Fin 2 → M.carrier) ∘ ![1] = ![omegaParam M] := by
      funext i; fin_cases i; rfl
    rw [h, CanonicalSyntax.freeRealize_omegaSpecification]
    exact ⟨omegaSpecification_canonical M, by simpa [hN] using natZ_mem_omega n⟩

/-- Parameter raw-term code, exposing its index. -/
def paramTermCodeFormula : FreeFormula 0 2 := termCodeFormula 0

/-- Bound-variable raw-term code, exposing its index. -/
def bvarTermCodeFormula : FreeFormula 0 2 := termCodeFormula 1

@[simp] theorem freeRealize_paramTermCodeFormula {M : ZFCTransModel.{u}}
    (I T : M.carrier) :
    FreeRealize paramTermCodeFormula (fun i => Fin.elim0 i) ![I, T] ↔
      ∃ i : ℕ, I.1 = natZ i ∧ T.1 = natZ (rawTermArithmeticCode (.param i)) := by
  exact freeRealize_termCodeFormula 0 I T

@[simp] theorem freeRealize_bvarTermCodeFormula {M : ZFCTransModel.{u}}
    (I T : M.carrier) :
    FreeRealize bvarTermCodeFormula (fun i => Fin.elim0 i) ![I, T] ↔
      ∃ i : ℕ, I.1 = natZ i ∧ T.1 = natZ (rawTermArithmeticCode (.bvar i)) := by
  exact freeRealize_termCodeFormula 1 I T

#print axioms freeRealize_equalCodeFormula
#print axioms freeRealize_memCodeFormula
#print axioms freeRealize_naturalNumberFormula
#print axioms freeRealize_paramTermCodeFormula
#print axioms freeRealize_bvarTermCodeFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Body of the raw-term evaluation relation, with its index appended. -/
def termValueBody : FreeFormula 0 5 :=
  freeOr
    (freeAnd (reindexFree ![4, 2] paramTermCodeFormula) (pairMemArg 4 3 0))
    (freeAnd (reindexFree ![4, 2] bvarTermCodeFormula) (pairMemArg 4 3 1))

/-- Genuine syntax for `TermValue t s T a`. -/
def termValueFormula : FreeFormula 0 4 := freeExistsLast termValueBody

@[simp] theorem freeRealize_termValueBody {M : ZFCTransModel.{u}}
    (t s T a I : M.carrier) :
    FreeRealize termValueBody (fun i => Fin.elim0 i) ![t, s, T, a, I] ↔
      (((∃ i : ℕ, I.1 = natZ i ∧ T.1 = natZ (rawTermArithmeticCode (.param i))) ∧
          ZFSet.pair I.1 a.1 ∈ t.1) ∨
        ((∃ i : ℕ, I.1 = natZ i ∧ T.1 = natZ (rawTermArithmeticCode (.bvar i))) ∧
          ZFSet.pair I.1 a.1 ∈ s.1)) := by
  rw [termValueBody, freeRealize_freeOr, freeRealize_freeAnd,
    freeRealize_freeAnd, freeRealize_reindexFree, freeRealize_reindexFree,
    freeRealize_pairMemArg, freeRealize_pairMemArg]
  have hp : (![t, s, T, a, I] : Fin 5 → M.carrier) ∘ ![4, 2] = ![I, T] := by
    funext i; fin_cases i <;> rfl
  rw [hp, freeRealize_paramTermCodeFormula, freeRealize_bvarTermCodeFormula]
  simp

@[simp] theorem freeRealize_termValueFormula {M : ZFCTransModel.{u}}
    (t s T a : M.carrier) :
    FreeRealize termValueFormula (fun i => Fin.elim0 i) ![t, s, T, a] ↔
      TermValue t.1 s.1 T.1 a.1 := by
  rw [termValueFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨I, hI⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_termValueBody] at hI
    rcases hI with ⟨⟨i, hI, hT⟩, hp⟩ | ⟨⟨i, hI, hT⟩, hp⟩
    · exact Or.inl ⟨i, hT, by rwa [hI] at hp⟩
    · exact Or.inr ⟨i, hT, by rwa [hI] at hp⟩
  · rintro (⟨i, hT, hp⟩ | ⟨i, hT, hp⟩)
    · let I : M.carrier := natParam M i
      refine ⟨I, ?_⟩
      rw [ZFCForcingTruth.snoc_quad, freeRealize_termValueBody]
      exact Or.inl ⟨⟨i, rfl, hT⟩, hp⟩
    · let I : M.carrier := natParam M i
      refine ⟨I, ?_⟩
      rw [ZFCForcingTruth.snoc_quad, freeRealize_termValueBody]
      exact Or.inr ⟨⟨i, rfl, hT⟩, hp⟩

/-- Body of assignment-independent term scope, with the variable index appended. -/
def termScopeBody : FreeFormula 0 4 :=
  freeOr
    (freeAnd (reindexFree ![3, 2] paramTermCodeFormula) (memArg 3 0))
    (freeAnd (reindexFree ![3, 2] bvarTermCodeFormula) (memArg 3 1))

/-- The scope disjunction before the two numeral-validity conjuncts. -/
def termScopePreFormula : FreeFormula 0 3 := freeExistsLast termScopeBody

/-- Genuine syntax for `TermScope M N T`. -/
def termScopeFormula : FreeFormula 0 3 :=
  freeAnd (reindexFree ![0] naturalNumberFormula)
    (freeAnd (reindexFree ![1] naturalNumberFormula) termScopePreFormula)

@[simp] theorem freeRealize_termScopePreFormula {M : ZFCTransModel.{u}}
    (A B T : M.carrier) :
    FreeRealize termScopePreFormula (fun i => Fin.elim0 i) ![A, B, T] ↔
      ((∃ i : ℕ, T.1 = natZ (rawTermArithmeticCode (.param i)) ∧ natZ i ∈ A.1) ∨
        (∃ i : ℕ, T.1 = natZ (rawTermArithmeticCode (.bvar i)) ∧ natZ i ∈ B.1)) := by
  rw [termScopePreFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨I, hI⟩
    rw [ZFCForcingTruth.snoc_triple, termScopeBody, freeRealize_freeOr,
      freeRealize_freeAnd, freeRealize_freeAnd, freeRealize_reindexFree,
      freeRealize_reindexFree, freeRealize_memArg, freeRealize_memArg] at hI
    have h : (![A, B, T, I] : Fin 4 → M.carrier) ∘ ![3, 2] = ![I, T] := by
      funext i; fin_cases i <;> rfl
    rw [h, freeRealize_paramTermCodeFormula, freeRealize_bvarTermCodeFormula] at hI
    rcases hI with ⟨⟨i, hI, hT⟩, hm⟩ | ⟨⟨i, hI, hT⟩, hm⟩
    · exact Or.inl ⟨i, hT, by simp at hm; rwa [hI] at hm⟩
    · exact Or.inr ⟨i, hT, by simp at hm; rwa [hI] at hm⟩
  · rintro (⟨i, hT, hm⟩ | ⟨i, hT, hm⟩)
    · let I : M.carrier := natParam M i
      refine ⟨I, ?_⟩
      rw [ZFCForcingTruth.snoc_triple, termScopeBody, freeRealize_freeOr,
        freeRealize_freeAnd, freeRealize_freeAnd, freeRealize_reindexFree,
        freeRealize_reindexFree, freeRealize_memArg, freeRealize_memArg]
      have h : (![A, B, T, I] : Fin 4 → M.carrier) ∘ ![3, 2] = ![I, T] := by
        funext i; fin_cases i <;> rfl
      rw [h, freeRealize_paramTermCodeFormula, freeRealize_bvarTermCodeFormula]
      exact Or.inl ⟨⟨i, rfl, hT⟩, hm⟩
    · let I : M.carrier := natParam M i
      refine ⟨I, ?_⟩
      rw [ZFCForcingTruth.snoc_triple, termScopeBody, freeRealize_freeOr,
        freeRealize_freeAnd, freeRealize_freeAnd, freeRealize_reindexFree,
        freeRealize_reindexFree, freeRealize_memArg, freeRealize_memArg]
      have h : (![A, B, T, I] : Fin 4 → M.carrier) ∘ ![3, 2] = ![I, T] := by
        funext i; fin_cases i <;> rfl
      rw [h, freeRealize_paramTermCodeFormula, freeRealize_bvarTermCodeFormula]
      exact Or.inr ⟨⟨i, rfl, hT⟩, hm⟩

@[simp] theorem freeRealize_termScopeFormula {M : ZFCTransModel.{u}}
    (A B T : M.carrier) :
    FreeRealize termScopeFormula (fun i => Fin.elim0 i) ![A, B, T] ↔
      TermScope A.1 B.1 T.1 := by
  rw [termScopeFormula, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_reindexFree, freeRealize_reindexFree]
  have hA : (![A, B, T] : Fin 3 → M.carrier) ∘ ![0] = ![A] := by
    funext i; fin_cases i; rfl
  have hB : (![A, B, T] : Fin 3 → M.carrier) ∘ ![1] = ![B] := by
    funext i; fin_cases i; rfl
  rw [hA, hB, freeRealize_naturalNumberFormula, freeRealize_naturalNumberFormula,
    freeRealize_termScopePreFormula]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, h⟩
    rcases h with ⟨i, hT, hi⟩ | ⟨i, hT, hi⟩
    · left
      exact ⟨m, n, i, hm, hn, hT, natZ_mem_natZ_iff.mp (by simpa [hm] using hi)⟩
    · right
      exact ⟨m, n, i, hm, hn, hT, natZ_mem_natZ_iff.mp (by simpa [hn] using hi)⟩
  · rintro (⟨m, n, i, hm, hn, hT, hi⟩ | ⟨m, n, i, hm, hn, hT, hi⟩)
    · exact ⟨⟨m, hm⟩, ⟨n, hn⟩, Or.inl ⟨i, hT, by simpa [hm] using
        (natZ_mem_natZ_iff.mpr hi : natZ i ∈ natZ m)⟩⟩
    · exact ⟨⟨m, hm⟩, ⟨n, hn⟩, Or.inr ⟨i, hT, by simpa [hn] using
        (natZ_mem_natZ_iff.mpr hi : natZ i ∈ natZ n)⟩⟩

#print axioms freeRealize_termValueFormula
#print axioms freeRealize_termScopeFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

universe u

/-- Components of an entry of an internal section graph are internal. -/
theorem sectionEntry_components_mem (M : ZFCTransModel.{u}) {F C N S : ZFSet.{u}}
    (hF : F ∈ M.carrier) (h : SectionEntry F C N S) :
    C ∈ M.carrier ∧ N ∈ M.carrier ∧ S ∈ M.carrier := by
  have hp := mem_carrier_of_pair_mem hF h
  exact ⟨ZFCCohenLevyAudit.fst_mem_of_pair_eq_mem M hp.1 rfl,
    ZFCCohenLevyAudit.snd_mem_of_pair_eq_mem M hp.1 rfl, hp.2⟩

/-- Every total graph on a standard finite arity is internal. -/
theorem isFunc_natZ_mem_carrier (M : ZFCTransModel.{u}) {W s : ZFSet.{u}}
    (hW : W ∈ M.carrier) {n : ℕ} (hs : ZFSet.IsFunc (natZ n) W s) :
    s ∈ M.carrier := by
  rw [eq_tupleCode_graphAssignment hs]
  exact tupleCode_mem M hW _

/-- A term value read from internal graphs is internal. -/
theorem termValue_mem (M : ZFCTransModel.{u}) {t s T a : ZFSet.{u}}
    (ht : t ∈ M.carrier) (hs : s ∈ M.carrier) (h : TermValue t s T a) :
    a ∈ M.carrier := by
  rcases h with ⟨_, _, ha⟩ | ⟨_, _, ha⟩
  · exact (mem_carrier_of_pair_mem ht ha).2
  · exact (mem_carrier_of_pair_mem hs ha).2

/-- Body of root static-tuple totality, with `M,R` appended. -/
def rootTupleTotalBody : FreeFormula 0 5 :=
  freeAnd (reindexFree ![1, 3, 4] unpairFormula) (isFuncArg 3 0 2)

/-- Genuine syntax for `RootTupleTotal W c t`. -/
def rootTupleTotalFormula : FreeFormula 0 3 :=
  freeExistsLast (freeExistsLast rootTupleTotalBody)

@[simp] theorem freeRealize_rootTupleTotalBody {M : ZFCTransModel.{u}}
    (W c t A R : M.carrier) :
    FreeRealize rootTupleTotalBody (fun i => Fin.elim0 i) ![W, c, t, A, R] ↔
      NaturalUnpair c.1 A.1 R.1 ∧ ZFSet.IsFunc A.1 W.1 t.1 := by
  rw [rootTupleTotalBody, freeRealize_freeAnd, freeRealize_reindexFree,
    freeRealize_isFuncArg]
  have h : (![W, c, t, A, R] : Fin 5 → M.carrier) ∘ ![1, 3, 4] = ![c, A, R] := by
    funext i; fin_cases i <;> rfl
  rw [h, freeRealize_unpairFormula]
  rfl

@[simp] theorem freeRealize_rootTupleTotalFormula {M : ZFCTransModel.{u}}
    (W c t : M.carrier) :
    FreeRealize rootTupleTotalFormula (fun i => Fin.elim0 i) ![W, c, t] ↔
      RootTupleTotal W.1 c.1 t.1 := by
  rw [rootTupleTotalFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨A, hA⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeExistsLast] at hA
    obtain ⟨R, hR⟩ := hA
    rw [ZFCForcingTruth.snoc_quad, freeRealize_rootTupleTotalBody] at hR
    exact ⟨A.1, R.1, hR⟩
  · rintro ⟨A, R, h⟩
    obtain ⟨n, a, r, hc, hA, hR, hu⟩ := h.1
    let A' : M.carrier := ⟨A, by rw [hA]; exact natParam M a |>.2⟩
    let R' : M.carrier := ⟨R, by rw [hR]; exact natParam M r |>.2⟩
    refine ⟨A', ?_⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeExistsLast]
    refine ⟨R', ?_⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_rootTupleTotalBody]
    exact h

/-- Body of the standard-arity invariant. -/
def sectionAritiesBody : FreeFormula 0 4 :=
  freeImp (reindexFree ![1, 2, 3, 0] sectionFormula)
    (reindexFree ![2] naturalNumberFormula)

/-- Genuine syntax for `SectionArities F`. -/
def sectionAritiesFormula : FreeFormula 0 1 :=
  freeForAllLast (freeForAllLast (freeForAllLast sectionAritiesBody))

@[simp] theorem freeRealize_sectionAritiesFormula {M : ZFCTransModel.{u}}
    (F : M.carrier) :
    FreeRealize sectionAritiesFormula (fun i => Fin.elim0 i) ![F] ↔
      SectionArities F.1 := by
  rw [sectionAritiesFormula, freeRealize_freeForAllLast]
  constructor
  · intro h C N S hEntry
    obtain ⟨hC, hN, hS⟩ := sectionEntry_components_mem M F.2 hEntry
    have h' := h ⟨C, hC⟩
    rw [ZFCForcingTruth.snoc_single, freeRealize_freeForAllLast] at h'
    have h'' := h' ⟨N, hN⟩
    rw [ZFCForcingTruth.snoc_double, freeRealize_freeForAllLast] at h''
    have h''' := h'' ⟨S, hS⟩
    rw [ZFCForcingTruth.snoc_triple, sectionAritiesBody, freeRealize_freeImp,
      freeRealize_reindexFree, freeRealize_reindexFree] at h'''
    have he : (![F, ⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩] : Fin 4 → M.carrier) ∘
        ![1, 2, 3, 0] = ![⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩, F] := by
      funext i; fin_cases i <;> rfl
    have hn : (![F, ⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩] : Fin 4 → M.carrier) ∘
        ![2] = ![⟨N, hN⟩] := by
      funext i; fin_cases i; rfl
    rw [he, hn, freeRealize_sectionFormula, freeRealize_naturalNumberFormula] at h'''
    exact h''' hEntry
  · intro h C
    rw [ZFCForcingTruth.snoc_single, freeRealize_freeForAllLast]
    intro N
    rw [ZFCForcingTruth.snoc_double, freeRealize_freeForAllLast]
    intro S
    rw [ZFCForcingTruth.snoc_triple, sectionAritiesBody, freeRealize_freeImp,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have he : (![F, C, N, S] : Fin 4 → M.carrier) ∘ ![1, 2, 3, 0] = ![C, N, S, F] := by
      funext i; fin_cases i <;> rfl
    have hn : (![F, C, N, S] : Fin 4 → M.carrier) ∘ ![2] = ![N] := by
      funext i; fin_cases i; rfl
    rw [he, hn, freeRealize_sectionFormula, freeRealize_naturalNumberFormula]
    exact h C.1 N.1 S.1

/-- Body of the section-totality invariant. -/
def sectionsTotalBody : FreeFormula 0 6 :=
  freeImp (reindexFree ![2, 3, 4, 1] sectionFormula)
    (freeImp (memArg 5 4) (isFuncArg 3 0 5))

/-- Genuine syntax for `SectionsTotal W F`. -/
def sectionsTotalFormula : FreeFormula 0 2 :=
  freeForAllLast (freeForAllLast (freeForAllLast (freeForAllLast sectionsTotalBody)))

@[simp] theorem freeRealize_sectionsTotalBody {M : ZFCTransModel.{u}}
    (W F C N S s : M.carrier) :
    FreeRealize sectionsTotalBody (fun i => Fin.elim0 i) ![W, F, C, N, S, s] ↔
      (SectionEntry F.1 C.1 N.1 S.1 → s.1 ∈ S.1 → ZFSet.IsFunc N.1 W.1 s.1) := by
  rw [sectionsTotalBody, freeRealize_freeImp, freeRealize_freeImp,
    freeRealize_reindexFree, freeRealize_memArg, freeRealize_isFuncArg]
  have h : (![W, F, C, N, S, s] : Fin 6 → M.carrier) ∘ ![2, 3, 4, 1] =
      ![C, N, S, F] := by
    funext i; fin_cases i <;> rfl
  rw [h, freeRealize_sectionFormula]
  rfl

@[simp] theorem freeRealize_sectionsTotalFormula {M : ZFCTransModel.{u}}
    (W F : M.carrier) :
    FreeRealize sectionsTotalFormula (fun i => Fin.elim0 i) ![W, F] ↔
      SectionsTotal W.1 F.1 := by
  rw [sectionsTotalFormula, freeRealize_freeForAllLast]
  constructor
  · intro h C N S s hEntry hs
    obtain ⟨hC, hN, hS⟩ := sectionEntry_components_mem M F.2 hEntry
    have hsM : s ∈ M.carrier := M.transitive hS hs
    have h' := h ⟨C, hC⟩
    rw [ZFCForcingTruth.snoc_double, freeRealize_freeForAllLast] at h'
    have h'' := h' ⟨N, hN⟩
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeForAllLast] at h''
    have h''' := h'' ⟨S, hS⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_freeForAllLast] at h'''
    have h'''' := h''' ⟨s, hsM⟩
    rw [snoc_five, freeRealize_sectionsTotalBody] at h''''
    exact h'''' hEntry hs
  · intro h C
    rw [ZFCForcingTruth.snoc_double, freeRealize_freeForAllLast]
    intro N
    rw [ZFCForcingTruth.snoc_triple, freeRealize_freeForAllLast]
    intro S
    rw [ZFCForcingTruth.snoc_quad, freeRealize_freeForAllLast]
    intro s
    rw [snoc_five, freeRealize_sectionsTotalBody]
    exact h C.1 N.1 S.1 s.1

#print axioms freeRealize_rootTupleTotalFormula
#print axioms freeRealize_sectionAritiesFormula
#print axioms freeRealize_sectionsTotalFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- The falsum disjunct of `GoodSection`. -/
def FalsumCase (R S : ZFSet.{u}) : Prop :=
  FalsumCode R ∧ ∀ s : ZFSet.{u}, s ∉ S

/-- The atomic equality disjunct of `GoodSection`. -/
def EqualCase (W t M N S R : ZFSet.{u}) : Prop :=
  ∃ T U : ZFSet.{u}, EqualCode R T U ∧
    TermScope M N T ∧ TermScope M N U ∧
    ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
      ∃ a b : ZFSet.{u}, TermValue t s T a ∧ TermValue t s U b ∧
        (s ∈ S ↔ a = b)

/-- The atomic membership disjunct of `GoodSection`. -/
def MemCase (W t M N S R : ZFSet.{u}) : Prop :=
  ∃ T U : ZFSet.{u}, MemCode R T U ∧
    TermScope M N T ∧ TermScope M N U ∧
    ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
      ∃ a b : ZFSet.{u}, TermValue t s T a ∧ TermValue t s U b ∧
        (s ∈ S ↔ a ∈ b)

/-- The implication disjunct of `GoodSection`. -/
def ImpCase (W F M N S R : ZFSet.{u}) : Prop :=
  ∃ P Q CP CQ SP SQ : ZFSet.{u}, ImpCode R P Q ∧
    NaturalPair M P CP ∧ NaturalPair M Q CQ ∧
    SectionEntry F CP N SP ∧ SectionEntry F CQ N SQ ∧
    ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
      (s ∈ S ↔ (s ∈ SP → s ∈ SQ))

/-- The universal-quantifier disjunct of `GoodSection`. -/
def AllCase (W F M N S R : ZFSet.{u}) : Prop :=
  ∃ P CP N' SP : ZFSet.{u}, AllCode R P ∧
    NaturalPair M P CP ∧ N' = insert N N ∧ SectionEntry F CP N' SP ∧
    ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
      (s ∈ S ↔ ∀ a : ZFSet.{u}, a ∈ W →
        insert (ZFSet.pair N a) s ∈ SP)

@[simp] theorem snoc_seven {C : Type*} (a b c d e f g h : C) :
    Fin.snoc ![a, b, c, d, e, f, g] h = ![a, b, c, d, e, f, g, h] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_eight {C : Type*} (a b c d e f g h i : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h] i = ![a, b, c, d, e, f, g, h, i] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_nine {C : Type*} (a b c d e f g h i j : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i] j = ![a, b, c, d, e, f, g, h, i, j] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_ten {C : Type*} (a b c d e f g h i j k : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j] k =
      ![a, b, c, d, e, f, g, h, i, j, k] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_eleven {C : Type*} (a b c d e f g h i j k l : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j, k] l =
      ![a, b, c, d, e, f, g, h, i, j, k, l] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_twelve {C : Type*} (a b c d e f g h i j k l m : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j, k, l] m =
      ![a, b, c, d, e, f, g, h, i, j, k, l, m] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_thirteen {C : Type*} (a b c d e f g h i j k l m n : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j, k, l, m] n =
      ![a, b, c, d, e, f, g, h, i, j, k, l, m, n] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem snoc_fourteen {C : Type*} (a b c d e f g h i j k l m n o : C) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j, k, l, m, n] o =
      ![a, b, c, d, e, f, g, h, i, j, k, l, m, n, o] := by
  funext i; fin_cases i <;> rfl

/-- Falsum case in the common context `(W,t,F,C,N,S,M,R)`. -/
def falsumCaseFormula : FreeFormula 0 8 :=
  freeAnd (reindexFree ![7] falsumCodeFormula)
    (freeForAllLast (freeNot (memArg 8 5)))

@[simp] theorem freeRealize_falsumCaseFormula {M : ZFCTransModel.{u}}
    (W t F C N S A R : M.carrier) :
    FreeRealize falsumCaseFormula (fun i => Fin.elim0 i) ![W, t, F, C, N, S, A, R] ↔
      FalsumCase R.1 S.1 := by
  rw [falsumCaseFormula, freeRealize_freeAnd, freeRealize_reindexFree,
    freeRealize_freeForAllLast]
  have h : (![W, t, F, C, N, S, A, R] : Fin 8 → M.carrier) ∘ ![7] = ![R] := by
    funext i; fin_cases i; rfl
  rw [h, freeRealize_falsumCodeFormula_semantic]
  constructor
  · rintro ⟨hR, hEmpty⟩
    refine ⟨hR, fun s hs => ?_⟩
    have hsM : s ∈ M.carrier := M.transitive S.2 hs
    have h := hEmpty ⟨s, hsM⟩
    rw [snoc_eight, freeRealize_freeNot, freeRealize_memArg] at h
    exact h hs
  · rintro ⟨hR, hEmpty⟩
    refine ⟨hR, fun s => ?_⟩
    rw [snoc_eight, freeRealize_freeNot, freeRealize_memArg]
    exact hEmpty s.1

#print axioms freeRealize_falsumCaseFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Generic atomic case, used only as the semantic specification of syntax. -/
def AtomicCase (P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (Q : ZFSet.{u} → ZFSet.{u} → Prop)
    (W t A N S R : ZFSet.{u}) : Prop :=
  ∃ T U : ZFSet.{u}, P R T U ∧
    TermScope A N T ∧ TermScope A N U ∧
    ∀ s : ZFSet.{u}, ZFSet.IsFunc N W s →
      ∃ a b : ZFSet.{u}, TermValue t s T a ∧ TermValue t s U b ∧
        (s ∈ S ↔ Q a b)

/-- Two term values and the atomic relation at one assignment site. -/
def atomicValueBody (atom : FreeFormula 0 2) : FreeFormula 0 13 :=
  freeAnd (reindexFree ![1, 10, 8, 11] termValueFormula)
    (freeAnd (reindexFree ![1, 10, 9, 12] termValueFormula)
      (freeIff (memArg 10 5) (reindexFree ![11, 12] atom)))

/-- Existentially obtain both values at one assignment site. -/
def atomicValuesAtSite (atom : FreeFormula 0 2) : FreeFormula 0 11 :=
  freeExistsLast (freeExistsLast (atomicValueBody atom))

/-- The total-graph guarded atomic clause, before its final universal. -/
def atomicClauseBody (atom : FreeFormula 0 2) : FreeFormula 0 11 :=
  freeImp (isFuncArg 4 0 10) (atomicValuesAtSite atom)

/-- Universal atomic clause in the context with `T,U` appended. -/
def atomicClause (atom : FreeFormula 0 2) : FreeFormula 0 10 :=
  freeForAllLast (atomicClauseBody atom)

/-- Full body of an atomic case, with the two term codes appended. -/
def atomicCaseBody (code : FreeFormula 0 3) (atom : FreeFormula 0 2) :
    FreeFormula 0 10 :=
  freeAnd (reindexFree ![7, 8, 9] code)
    (freeAnd (reindexFree ![6, 4, 8] termScopeFormula)
      (freeAnd (reindexFree ![6, 4, 9] termScopeFormula) (atomicClause atom)))

/-- Genuine syntax shared by the equality and membership cases. -/
def atomicCaseFormula (code : FreeFormula 0 3) (atom : FreeFormula 0 2) :
    FreeFormula 0 8 :=
  freeExistsLast (freeExistsLast (atomicCaseBody code atom))

@[simp] theorem freeRealize_atomicValueBody {M : ZFCTransModel.{u}}
    (atom : FreeFormula 0 2) (W t F C N S A R T U s a b : M.carrier) :
    FreeRealize (atomicValueBody atom) (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, T, U, s, a, b] ↔
      TermValue t.1 s.1 T.1 a.1 ∧ TermValue t.1 s.1 U.1 b.1 ∧
        (s.1 ∈ S.1 ↔ FreeRealize atom (fun i => Fin.elim0 i) ![a, b]) := by
  rw [atomicValueBody, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_reindexFree, freeRealize_reindexFree, freeRealize_freeIff,
    freeRealize_reindexFree, freeRealize_memArg]
  have hT : (![W, t, F, C, N, S, A, R, T, U, s, a, b] : Fin 13 → M.carrier) ∘
      ![1, 10, 8, 11] = ![t, s, T, a] := by
    funext i; fin_cases i <;> rfl
  have hU : (![W, t, F, C, N, S, A, R, T, U, s, a, b] : Fin 13 → M.carrier) ∘
      ![1, 10, 9, 12] = ![t, s, U, b] := by
    funext i; fin_cases i <;> rfl
  have ha : (![W, t, F, C, N, S, A, R, T, U, s, a, b] : Fin 13 → M.carrier) ∘
      ![11, 12] = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [hT, hU, ha, freeRealize_termValueFormula, freeRealize_termValueFormula]
  simp

@[simp] theorem freeRealize_atomicValuesAtSite {M : ZFCTransModel.{u}}
    (atom : FreeFormula 0 2) (W t F C N S A R T U s : M.carrier) :
    FreeRealize (atomicValuesAtSite atom) (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, T, U, s] ↔
      ∃ a b : M.carrier, TermValue t.1 s.1 T.1 a.1 ∧ TermValue t.1 s.1 U.1 b.1 ∧
        (s.1 ∈ S.1 ↔ FreeRealize atom (fun i => Fin.elim0 i) ![a, b]) := by
  rw [atomicValuesAtSite, freeRealize_freeExistsLast]
  apply exists_congr
  intro a
  rw [snoc_eleven, freeRealize_freeExistsLast]
  apply exists_congr
  intro b
  rw [snoc_twelve, freeRealize_atomicValueBody]

@[simp] theorem freeRealize_atomicClauseBody {M : ZFCTransModel.{u}}
    (atom : FreeFormula 0 2) (W t F C N S A R T U s : M.carrier) :
    FreeRealize (atomicClauseBody atom) (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, T, U, s] ↔
      (ZFSet.IsFunc N.1 W.1 s.1 →
        ∃ a b : M.carrier, TermValue t.1 s.1 T.1 a.1 ∧ TermValue t.1 s.1 U.1 b.1 ∧
          (s.1 ∈ S.1 ↔ FreeRealize atom (fun i => Fin.elim0 i) ![a, b])) := by
  rw [atomicClauseBody, freeRealize_freeImp, freeRealize_isFuncArg,
    freeRealize_atomicValuesAtSite]
  simp

@[simp] theorem freeRealize_atomicCaseBody {M : ZFCTransModel.{u}}
    (code : FreeFormula 0 3) (atom : FreeFormula 0 2)
    (W t F C N S A R T U : M.carrier) :
    FreeRealize (atomicCaseBody code atom) (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, T, U] ↔
      FreeRealize code (fun i => Fin.elim0 i) ![R, T, U] ∧
        TermScope A.1 N.1 T.1 ∧ TermScope A.1 N.1 U.1 ∧
        ∀ s : M.carrier, ZFSet.IsFunc N.1 W.1 s.1 →
          ∃ a b : M.carrier, TermValue t.1 s.1 T.1 a.1 ∧ TermValue t.1 s.1 U.1 b.1 ∧
            (s.1 ∈ S.1 ↔ FreeRealize atom (fun i => Fin.elim0 i) ![a, b]) := by
  rw [atomicCaseBody, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_freeAnd, freeRealize_reindexFree, freeRealize_reindexFree,
    freeRealize_reindexFree]
  have hc : (![W, t, F, C, N, S, A, R, T, U] : Fin 10 → M.carrier) ∘
      ![7, 8, 9] = ![R, T, U] := by
    funext i; fin_cases i <;> rfl
  have hT : (![W, t, F, C, N, S, A, R, T, U] : Fin 10 → M.carrier) ∘
      ![6, 4, 8] = ![A, N, T] := by
    funext i; fin_cases i <;> rfl
  have hU : (![W, t, F, C, N, S, A, R, T, U] : Fin 10 → M.carrier) ∘
      ![6, 4, 9] = ![A, N, U] := by
    funext i; fin_cases i <;> rfl
  rw [hc, hT, hU, freeRealize_termScopeFormula, freeRealize_termScopeFormula]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [atomicClause, freeRealize_freeForAllLast]
  apply forall_congr'
  intro s
  rw [snoc_ten, freeRealize_atomicClauseBody]

/-- Exact semantics of the generic atomic case.  Standard arity makes the
external total-graph quantifier range only over internal canonical graphs. -/
theorem freeRealize_atomicCaseFormula {M : ZFCTransModel.{u}}
    (code : FreeFormula 0 3) (atom : FreeFormula 0 2)
    (P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (Q : ZFSet.{u} → ZFSet.{u} → Prop)
    (W t F C N S A R : M.carrier)
    (hcode : ∀ T U : M.carrier,
      FreeRealize code (fun i => Fin.elim0 i) ![R, T, U] ↔ P R.1 T.1 U.1)
    (hatom : ∀ a b : M.carrier,
      FreeRealize atom (fun i => Fin.elim0 i) ![a, b] ↔ Q a.1 b.1)
    (hcodeMem : ∀ {T U : ZFSet.{u}}, P R.1 T U →
      T ∈ M.carrier ∧ U ∈ M.carrier)
    (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize (atomicCaseFormula code atom) (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R] ↔ AtomicCase P Q W.1 t.1 A.1 N.1 S.1 R.1 := by
  rw [atomicCaseFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨T, hT⟩
    rw [snoc_eight, freeRealize_freeExistsLast] at hT
    obtain ⟨U, hU⟩ := hT
    rw [snoc_nine, freeRealize_atomicCaseBody] at hU
    refine ⟨T.1, U.1, (hcode T U).mp hU.1, hU.2.1, hU.2.2.1, ?_⟩
    intro s hs
    obtain ⟨n, hN⟩ := hN
    have hsM : s ∈ M.carrier := by
      rw [hN] at hs
      exact isFunc_natZ_mem_carrier M W.2 hs
    obtain ⟨a, b, ha, hb, hrel⟩ := hU.2.2.2 ⟨s, hsM⟩ (by simpa [hN] using hs)
    exact ⟨a.1, b.1, ha, hb, hrel.trans (hatom a b)⟩
  · rintro ⟨T, U, hP, hTscope, hUscope, hclause⟩
    obtain ⟨hT, hU⟩ := hcodeMem hP
    let T' : M.carrier := ⟨T, hT⟩
    let U' : M.carrier := ⟨U, hU⟩
    refine ⟨T', ?_⟩
    rw [snoc_eight, freeRealize_freeExistsLast]
    refine ⟨U', ?_⟩
    rw [snoc_nine, freeRealize_atomicCaseBody]
    refine ⟨(hcode T' U').mpr hP, hTscope, hUscope, ?_⟩
    intro s hs
    obtain ⟨a, b, ha, hb, hrel⟩ := hclause s.1 hs
    have haM : a ∈ M.carrier := termValue_mem M t.2 s.2 ha
    have hbM : b ∈ M.carrier := termValue_mem M t.2 s.2 hb
    exact ⟨⟨a, haM⟩, ⟨b, hbM⟩, ha, hb, hrel.trans (hatom ⟨a, haM⟩ ⟨b, hbM⟩).symm⟩

/-- Equality atomic case. -/
def equalCaseFormula : FreeFormula 0 8 :=
  atomicCaseFormula equalCodeFormula (eqArg 0 1)

/-- Membership atomic case. -/
def memCaseFormula : FreeFormula 0 8 :=
  atomicCaseFormula memCodeFormula (memArg 0 1)

/-- Numeral code arguments of an equality code are internal. -/
theorem equalCode_components_mem {M : ZFCTransModel.{u}} {R T U : ZFSet.{u}}
    (h : EqualCode R T U) : T ∈ M.carrier ∧ U ∈ M.carrier := by
  obtain ⟨r, s, t, _hR, hT, hU, _⟩ := h
  exact ⟨by rw [hT]; exact (natParam M s).2, by rw [hU]; exact (natParam M t).2⟩

/-- Numeral code arguments of a membership code are internal. -/
theorem memCode_components_mem {M : ZFCTransModel.{u}} {R T U : ZFSet.{u}}
    (h : MemCode R T U) : T ∈ M.carrier ∧ U ∈ M.carrier := by
  obtain ⟨r, s, t, _hR, hT, hU, _⟩ := h
  exact ⟨by rw [hT]; exact (natParam M s).2, by rw [hU]; exact (natParam M t).2⟩

@[simp] theorem freeRealize_equalCaseFormula {M : ZFCTransModel.{u}}
    (W t F C N S A R : M.carrier) (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize equalCaseFormula (fun i => Fin.elim0 i) ![W, t, F, C, N, S, A, R] ↔
      EqualCase W.1 t.1 A.1 N.1 S.1 R.1 := by
  let P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun R T U => EqualCode R T U
  let Q : ZFSet.{u} → ZFSet.{u} → Prop := fun a b => a = b
  have h := freeRealize_atomicCaseFormula equalCodeFormula (eqArg (r := 2) 0 1)
    P Q W t F C N S A R (fun T U => freeRealize_equalCodeFormula R T U)
    (fun a b => by rw [freeRealize_eqArg]; exact Subtype.ext_iff)
    (fun h => equalCode_components_mem h) hN
  exact h

@[simp] theorem freeRealize_memCaseFormula {M : ZFCTransModel.{u}}
    (W t F C N S A R : M.carrier) (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize memCaseFormula (fun i => Fin.elim0 i) ![W, t, F, C, N, S, A, R] ↔
      MemCase W.1 t.1 A.1 N.1 S.1 R.1 := by
  let P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun R T U => MemCode R T U
  let Q : ZFSet.{u} → ZFSet.{u} → Prop := fun a b => a ∈ b
  have h := freeRealize_atomicCaseFormula memCodeFormula (memArg (r := 2) 0 1)
    P Q W t F C N S A R (fun T U => freeRealize_memCodeFormula R T U)
    (fun a b => freeRealize_memArg 0 1 ![a, b])
    (fun h => memCode_components_mem h) hN
  exact h

#print axioms freeRealize_atomicCaseFormula
#print axioms freeRealize_equalCaseFormula
#print axioms freeRealize_memCaseFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Pointwise implication clause, with the assignment graph appended. -/
def impClauseBody : FreeFormula 0 15 :=
  freeImp (isFuncArg 4 0 14)
    (freeIff (memArg 14 5) (freeImp (memArg 14 12) (memArg 14 13)))

/-- Universal implication clause in the context with all six witnesses. -/
def impClause : FreeFormula 0 14 := freeForAllLast impClauseBody

/-- Full implication-case body in witness order `(P,Q,CP,CQ,SP,SQ)`. -/
def impCaseBody : FreeFormula 0 14 :=
  freeAnd (reindexFree ![7, 8, 9] impCodeFormula)
    (freeAnd (reindexFree ![6, 8, 10] naturalPairFormula)
      (freeAnd (reindexFree ![6, 9, 11] naturalPairFormula)
        (freeAnd (reindexFree ![10, 4, 12, 2] sectionFormula)
          (freeAnd (reindexFree ![11, 4, 13, 2] sectionFormula) impClause))))

/-- Genuine syntax for `ImpCase`. -/
def impCaseFormula : FreeFormula 0 8 :=
  freeExistsLast (freeExistsLast (freeExistsLast
    (freeExistsLast (freeExistsLast (freeExistsLast impCaseBody)))))

@[simp] theorem freeRealize_impClauseBody {M : ZFCTransModel.{u}}
    (W t F C N S A R P Q CP CQ SP SQ s : M.carrier) :
    FreeRealize impClauseBody (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ, s] ↔
      (ZFSet.IsFunc N.1 W.1 s.1 →
        (s.1 ∈ S.1 ↔ (s.1 ∈ SP.1 → s.1 ∈ SQ.1))) := by
  rw [impClauseBody, freeRealize_freeImp, freeRealize_isFuncArg,
    freeRealize_freeIff, freeRealize_freeImp, freeRealize_memArg,
    freeRealize_memArg, freeRealize_memArg]
  simp

@[simp] theorem freeRealize_impCaseBody {M : ZFCTransModel.{u}}
    (W t F C N S A R P Q CP CQ SP SQ : M.carrier) :
    FreeRealize impCaseBody (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ] ↔
      ImpCode R.1 P.1 Q.1 ∧ NaturalPair A.1 P.1 CP.1 ∧
        NaturalPair A.1 Q.1 CQ.1 ∧ SectionEntry F.1 CP.1 N.1 SP.1 ∧
        SectionEntry F.1 CQ.1 N.1 SQ.1 ∧
        ∀ s : M.carrier, ZFSet.IsFunc N.1 W.1 s.1 →
          (s.1 ∈ S.1 ↔ (s.1 ∈ SP.1 → s.1 ∈ SQ.1)) := by
  rw [impCaseBody, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_freeAnd, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_reindexFree,
    freeRealize_reindexFree, freeRealize_reindexFree, freeRealize_reindexFree,
    freeRealize_reindexFree]
  have h0 : (![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ] :
      Fin 14 → M.carrier) ∘ ![7, 8, 9] = ![R, P, Q] := by
    funext i; fin_cases i <;> rfl
  have h1 : (![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ] :
      Fin 14 → M.carrier) ∘ ![6, 8, 10] = ![A, P, CP] := by
    funext i; fin_cases i <;> rfl
  have h2 : (![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ] :
      Fin 14 → M.carrier) ∘ ![6, 9, 11] = ![A, Q, CQ] := by
    funext i; fin_cases i <;> rfl
  have h3 : (![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ] :
      Fin 14 → M.carrier) ∘ ![10, 4, 12, 2] = ![CP, N, SP, F] := by
    funext i; fin_cases i <;> rfl
  have h4 : (![W, t, F, C, N, S, A, R, P, Q, CP, CQ, SP, SQ] :
      Fin 14 → M.carrier) ∘ ![11, 4, 13, 2] = ![CQ, N, SQ, F] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3, h4, freeRealize_impCodeFormula_semantic,
    freeRealize_naturalPairFormula, freeRealize_naturalPairFormula,
    freeRealize_sectionFormula, freeRealize_sectionFormula]
  simp only [impClause, freeRealize_freeForAllLast, snoc_fourteen,
    freeRealize_impClauseBody, NaturalPair, SectionEntry]

/-- Code children of an implication code are internal numerals. -/
theorem impCode_components_mem {M : ZFCTransModel.{u}} {R P Q : ZFSet.{u}}
    (h : ImpCode R P Q) : P ∈ M.carrier ∧ Q ∈ M.carrier := by
  obtain ⟨r, p, q, _hR, hP, hQ, _⟩ := h
  exact ⟨by rw [hP]; exact (natParam M p).2, by rw [hQ]; exact (natParam M q).2⟩

@[simp] theorem freeRealize_impCaseFormula {M : ZFCTransModel.{u}}
    (W t F C N S A R : M.carrier) (hF : F.1 ∈ M.carrier)
    (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize impCaseFormula (fun i => Fin.elim0 i) ![W, t, F, C, N, S, A, R] ↔
      ImpCase W.1 F.1 A.1 N.1 S.1 R.1 := by
  simp only [impCaseFormula, freeRealize_freeExistsLast, snoc_eight,
    snoc_nine, snoc_ten, snoc_eleven, snoc_twelve, snoc_thirteen,
    freeRealize_impCaseBody]
  constructor
  · rintro ⟨P, Q, CP, CQ, SP, SQ, hCode, hP, hQ, hSP, hSQ, hClause⟩
    refine ⟨P.1, Q.1, CP.1, CQ.1, SP.1, SQ.1,
      hCode, hP, hQ, hSP, hSQ, ?_⟩
    intro s hs
    obtain ⟨n, hN⟩ := hN
    have hsM : s ∈ M.carrier := by
      rw [hN] at hs
      exact isFunc_natZ_mem_carrier M W.2 hs
    exact hClause ⟨s, hsM⟩ (by simpa [hN] using hs)
  · rintro ⟨P, Q, CP, CQ, SP, SQ, hCode, hP, hQ, hSP, hSQ, hClause⟩
    obtain ⟨hPm, hQm⟩ := impCode_components_mem (M := M) hCode
    obtain ⟨hCPm, _hN', hSPm⟩ := sectionEntry_components_mem M hF hSP
    obtain ⟨hCQm, _hN'', hSQm⟩ := sectionEntry_components_mem M hF hSQ
    exact ⟨⟨P, hPm⟩, ⟨Q, hQm⟩, ⟨CP, hCPm⟩, ⟨CQ, hCQm⟩,
      ⟨SP, hSPm⟩, ⟨SQ, hSQm⟩, hCode, hP, hQ, hSP, hSQ,
      fun s hs => hClause s.1 hs⟩

#print axioms freeRealize_impCaseFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

universe u

/-- Membership of the extended assignment in the body section. -/
def allExtensionBody : FreeFormula 0 15 :=
  freeAnd (reindexFree ![4, 13, 12, 14] tupleExtendFormula) (memArg 14 11)

/-- Existentially name the extended assignment graph. -/
def allExtensionFormula : FreeFormula 0 14 := freeExistsLast allExtensionBody

/-- One `a ∈ W` implication in the universal clause. -/
def allPointClauseBody : FreeFormula 0 14 :=
  freeImp (memArg 13 0) allExtensionFormula

/-- Quantify all extension points in `W`. -/
def allForallA : FreeFormula 0 13 := freeForAllLast allPointClauseBody

/-- The total-graph guarded universal clause at one assignment. -/
def allClauseBody : FreeFormula 0 13 :=
  freeImp (isFuncArg 4 0 12) (freeIff (memArg 12 5) allForallA)

/-- Universal clause in the context with all four witnesses. -/
def allClause : FreeFormula 0 12 := freeForAllLast allClauseBody

/-- Full universal-case body in witness order `(P,CP,N',SP)`. -/
def allCaseBody : FreeFormula 0 12 :=
  freeAnd (reindexFree ![7, 8] allCodeFormula)
    (freeAnd (reindexFree ![6, 8, 9] naturalPairFormula)
      (freeAnd (reindexFree ![4, 10] successorFormula)
        (freeAnd (reindexFree ![9, 10, 11, 2] sectionFormula) allClause)))

/-- Genuine syntax for `AllCase`. -/
def allCaseFormula : FreeFormula 0 8 :=
  freeExistsLast (freeExistsLast (freeExistsLast (freeExistsLast allCaseBody)))

@[simp] theorem freeRealize_allExtensionBody {M : ZFCTransModel.{u}}
    (W t F C N S A R P CP N' SP s a U : M.carrier) :
    FreeRealize allExtensionBody (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, CP, N', SP, s, a, U] ↔
      U.1 = insert (ZFSet.pair N.1 a.1) s.1 ∧ U.1 ∈ SP.1 := by
  rw [allExtensionBody, freeRealize_freeAnd, freeRealize_reindexFree,
    freeRealize_memArg]
  have h : (![W, t, F, C, N, S, A, R, P, CP, N', SP, s, a, U] :
      Fin 15 → M.carrier) ∘ ![4, 13, 12, 14] = ![N, a, s, U] := by
    funext i; fin_cases i <;> rfl
  rw [h, freeRealize_tupleExtendFormula]
  simp

@[simp] theorem freeRealize_allExtensionFormula {M : ZFCTransModel.{u}}
    (W t F C N S A R P CP N' SP s a : M.carrier) :
    FreeRealize allExtensionFormula (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, CP, N', SP, s, a] ↔
      insert (ZFSet.pair N.1 a.1) s.1 ∈ SP.1 := by
  rw [allExtensionFormula, freeRealize_freeExistsLast]
  constructor
  · rintro ⟨U, hU⟩
    rw [snoc_fourteen, freeRealize_allExtensionBody] at hU
    rw [← hU.1]
    exact hU.2
  · intro h
    let U : M.carrier := ⟨insert (ZFSet.pair N.1 a.1) s.1,
      insert_mem_carrier M (kuratowskiPair_mem M N.2 a.2) s.2⟩
    refine ⟨U, ?_⟩
    rw [snoc_fourteen, freeRealize_allExtensionBody]
    exact ⟨rfl, h⟩

@[simp] theorem freeRealize_allPointClauseBody {M : ZFCTransModel.{u}}
    (W t F C N S A R P CP N' SP s a : M.carrier) :
    FreeRealize allPointClauseBody (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, CP, N', SP, s, a] ↔
      (a.1 ∈ W.1 → insert (ZFSet.pair N.1 a.1) s.1 ∈ SP.1) := by
  rw [allPointClauseBody, freeRealize_freeImp, freeRealize_memArg,
    freeRealize_allExtensionFormula]
  simp

@[simp] theorem freeRealize_allForallA {M : ZFCTransModel.{u}}
    (W t F C N S A R P CP N' SP s : M.carrier) :
    FreeRealize allForallA (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, CP, N', SP, s] ↔
      ∀ a : M.carrier, a.1 ∈ W.1 → insert (ZFSet.pair N.1 a.1) s.1 ∈ SP.1 := by
  rw [allForallA, freeRealize_freeForAllLast]
  apply forall_congr'
  intro a
  rw [snoc_thirteen, freeRealize_allPointClauseBody]

@[simp] theorem freeRealize_allClauseBody {M : ZFCTransModel.{u}}
    (W t F C N S A R P CP N' SP s : M.carrier) :
    FreeRealize allClauseBody (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, CP, N', SP, s] ↔
      (ZFSet.IsFunc N.1 W.1 s.1 →
        (s.1 ∈ S.1 ↔ ∀ a : M.carrier, a.1 ∈ W.1 →
          insert (ZFSet.pair N.1 a.1) s.1 ∈ SP.1)) := by
  rw [allClauseBody, freeRealize_freeImp, freeRealize_isFuncArg,
    freeRealize_freeIff, freeRealize_memArg, freeRealize_allForallA]
  simp

@[simp] theorem freeRealize_allCaseBody {M : ZFCTransModel.{u}}
    (W t F C N S A R P CP N' SP : M.carrier) :
    FreeRealize allCaseBody (fun i => Fin.elim0 i)
      ![W, t, F, C, N, S, A, R, P, CP, N', SP] ↔
      AllCode R.1 P.1 ∧ NaturalPair A.1 P.1 CP.1 ∧ N'.1 = insert N.1 N.1 ∧
        SectionEntry F.1 CP.1 N'.1 SP.1 ∧
        ∀ s : M.carrier, ZFSet.IsFunc N.1 W.1 s.1 →
          (s.1 ∈ S.1 ↔ ∀ a : M.carrier, a.1 ∈ W.1 →
            insert (ZFSet.pair N.1 a.1) s.1 ∈ SP.1) := by
  rw [allCaseBody, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_freeAnd, freeRealize_freeAnd, freeRealize_reindexFree,
    freeRealize_reindexFree, freeRealize_reindexFree, freeRealize_reindexFree]
  have h0 : (![W, t, F, C, N, S, A, R, P, CP, N', SP] : Fin 12 → M.carrier) ∘
      ![7, 8] = ![R, P] := by
    funext i; fin_cases i <;> rfl
  have h1 : (![W, t, F, C, N, S, A, R, P, CP, N', SP] : Fin 12 → M.carrier) ∘
      ![6, 8, 9] = ![A, P, CP] := by
    funext i; fin_cases i <;> rfl
  have h2 : (![W, t, F, C, N, S, A, R, P, CP, N', SP] : Fin 12 → M.carrier) ∘
      ![4, 10] = ![N, N'] := by
    funext i; fin_cases i <;> rfl
  have h3 : (![W, t, F, C, N, S, A, R, P, CP, N', SP] : Fin 12 → M.carrier) ∘
      ![9, 10, 11, 2] = ![CP, N', SP, F] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3, freeRealize_allCodeFormula_semantic,
    freeRealize_naturalPairFormula, freeRealize_successorFormula,
    freeRealize_sectionFormula]
  simp only [allClause, freeRealize_freeForAllLast, snoc_twelve,
    freeRealize_allClauseBody, NaturalPair, SectionEntry]

/-- The body code of a universal code is an internal numeral. -/
theorem allCode_component_mem {M : ZFCTransModel.{u}} {R P : ZFSet.{u}}
    (h : AllCode R P) : P ∈ M.carrier := by
  obtain ⟨r, p, _hR, hP, _⟩ := h
  rw [hP]
  exact (natParam M p).2

@[simp] theorem freeRealize_allCaseFormula {M : ZFCTransModel.{u}}
    (W t F C N S A R : M.carrier) (hF : F.1 ∈ M.carrier)
    (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize allCaseFormula (fun i => Fin.elim0 i) ![W, t, F, C, N, S, A, R] ↔
      AllCase W.1 F.1 A.1 N.1 S.1 R.1 := by
  simp only [allCaseFormula, freeRealize_freeExistsLast, snoc_eight,
    snoc_nine, snoc_ten, snoc_eleven, freeRealize_allCaseBody]
  constructor
  · rintro ⟨P, CP, N', SP, hCode, hPair, hN', hSP, hClause⟩
    refine ⟨P.1, CP.1, N'.1, SP.1, hCode, hPair, hN', hSP, ?_⟩
    intro s hs
    obtain ⟨n, hN⟩ := hN
    have hsM : s ∈ M.carrier := by
      rw [hN] at hs
      exact isFunc_natZ_mem_carrier M W.2 hs
    rw [hClause ⟨s, hsM⟩ (by simpa [hN] using hs)]
    constructor
    · intro h a ha
      exact h ⟨a, M.transitive W.2 ha⟩ ha
    · intro h a ha
      exact h a.1 ha
  · rintro ⟨P, CP, N', SP, hCode, hPair, hN', hSP, hClause⟩
    have hPm := allCode_component_mem (M := M) hCode
    obtain ⟨hCPm, hN'm, hSPm⟩ := sectionEntry_components_mem M hF hSP
    refine ⟨⟨P, hPm⟩, ⟨CP, hCPm⟩, ⟨N', hN'm⟩, ⟨SP, hSPm⟩,
      hCode, hPair, hN', hSP, ?_⟩
    intro s hs
    rw [hClause s.1 hs]
    constructor
    · intro h a ha
      exact h a.1 ha
    · intro h a ha
      exact h ⟨a, M.transitive W.2 ha⟩ ha

#print axioms freeRealize_allCaseFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit

universe u

/-- Full good-section body, with the decoded static arity and raw code appended. -/
def goodSectionBody : FreeFormula 0 8 :=
  freeAnd (reindexFree ![3, 6, 7] unpairFormula)
    (freeOr falsumCaseFormula (freeOr equalCaseFormula
      (freeOr memCaseFormula (freeOr impCaseFormula allCaseFormula))))

/-- Genuine syntax for `GoodSection W t F C N S`. -/
def goodSectionFormula : FreeFormula 0 6 :=
  freeExistsLast (freeExistsLast goodSectionBody)

@[simp] theorem freeRealize_goodSectionBody {M : ZFCTransModel.{u}}
    (W t F C N S A R : M.carrier) (hF : F.1 ∈ M.carrier)
    (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize goodSectionBody (fun i => Fin.elim0 i) ![W, t, F, C, N, S, A, R] ↔
      NaturalUnpair C.1 A.1 R.1 ∧
        (FalsumCase R.1 S.1 ∨ EqualCase W.1 t.1 A.1 N.1 S.1 R.1 ∨
          MemCase W.1 t.1 A.1 N.1 S.1 R.1 ∨ ImpCase W.1 F.1 A.1 N.1 S.1 R.1 ∨
            AllCase W.1 F.1 A.1 N.1 S.1 R.1) := by
  rw [goodSectionBody, freeRealize_freeAnd, freeRealize_reindexFree,
    freeRealize_freeOr, freeRealize_freeOr, freeRealize_freeOr,
    freeRealize_freeOr, freeRealize_falsumCaseFormula,
    freeRealize_equalCaseFormula _ _ _ _ _ _ _ _ hN,
    freeRealize_memCaseFormula _ _ _ _ _ _ _ _ hN,
    freeRealize_impCaseFormula _ _ _ _ _ _ _ _ hF hN,
    freeRealize_allCaseFormula _ _ _ _ _ _ _ _ hF hN]
  have h : (![W, t, F, C, N, S, A, R] : Fin 8 → M.carrier) ∘ ![3, 6, 7] =
      ![C, A, R] := by
    funext i; fin_cases i <;> rfl
  rw [h, freeRealize_unpairFormula]
  rfl

@[simp] theorem freeRealize_goodSectionFormula {M : ZFCTransModel.{u}}
    (W t F C N S : M.carrier) (hF : F.1 ∈ M.carrier)
    (hN : ∃ n : ℕ, N.1 = natZ n) :
    FreeRealize goodSectionFormula (fun i => Fin.elim0 i) ![W, t, F, C, N, S] ↔
      GoodSection W.1 t.1 F.1 C.1 N.1 S.1 := by
  simp only [goodSectionFormula, freeRealize_freeExistsLast, snoc_six,
    snoc_seven, freeRealize_goodSectionBody _ _ _ _ _ _ _ _ hF hN]
  constructor
  · rintro ⟨A, R, h⟩
    exact ⟨A.1, R.1, h⟩
  · rintro ⟨A, R, h⟩
    obtain ⟨c, a, r, _hC, hA, hR, _hu⟩ := h.1
    exact ⟨⟨A, by rw [hA]; exact (natParam M a).2⟩,
      ⟨R, by rw [hR]; exact (natParam M r).2⟩, h⟩

/-- The universal good-section condition, in context `(W,c,t,F)`. -/
def goodSectionsBody : FreeFormula 0 7 :=
  freeImp (reindexFree ![4, 5, 6, 3] sectionFormula)
    (reindexFree ![0, 2, 3, 4, 5, 6] goodSectionFormula)

/-- Universal closure over every entry of the section graph. -/
def goodSectionsFormula : FreeFormula 0 4 :=
  freeForAllLast (freeForAllLast (freeForAllLast goodSectionsBody))

@[simp] theorem freeRealize_goodSectionsFormula {M : ZFCTransModel.{u}}
    (W c t F : M.carrier) (hArities : SectionArities F.1) :
    FreeRealize goodSectionsFormula (fun i => Fin.elim0 i) ![W, c, t, F] ↔
      ∀ C N S : ZFSet.{u}, SectionEntry F.1 C N S → GoodSection W.1 t.1 F.1 C N S := by
  rw [goodSectionsFormula, freeRealize_freeForAllLast]
  constructor
  · intro h C N S hEntry
    obtain ⟨hC, hN, hS⟩ := sectionEntry_components_mem M F.2 hEntry
    have h' := h ⟨C, hC⟩
    rw [ZFCForcingTruth.snoc_quad, freeRealize_freeForAllLast] at h'
    have h'' := h' ⟨N, hN⟩
    rw [snoc_five, freeRealize_freeForAllLast] at h''
    have h''' := h'' ⟨S, hS⟩
    rw [snoc_six, goodSectionsBody, freeRealize_freeImp,
      freeRealize_reindexFree, freeRealize_reindexFree] at h'''
    have he : (![W, c, t, F, ⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩] : Fin 7 → M.carrier) ∘
        ![4, 5, 6, 3] = ![⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩, F] := by
      funext i; fin_cases i <;> rfl
    have hg : (![W, c, t, F, ⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩] : Fin 7 → M.carrier) ∘
        ![0, 2, 3, 4, 5, 6] = ![W, t, F, ⟨C, hC⟩, ⟨N, hN⟩, ⟨S, hS⟩] := by
      funext i; fin_cases i <;> rfl
    rw [he, hg, freeRealize_sectionFormula,
      freeRealize_goodSectionFormula _ _ _ _ _ _ F.2 (hArities C N S hEntry)] at h'''
    exact h''' hEntry
  · intro h C
    rw [ZFCForcingTruth.snoc_quad, freeRealize_freeForAllLast]
    intro N
    rw [snoc_five, freeRealize_freeForAllLast]
    intro S
    rw [snoc_six, goodSectionsBody, freeRealize_freeImp,
      freeRealize_reindexFree, freeRealize_reindexFree]
    have he : (![W, c, t, F, C, N, S] : Fin 7 → M.carrier) ∘ ![4, 5, 6, 3] =
        ![C, N, S, F] := by
      funext i; fin_cases i <;> rfl
    have hg : (![W, c, t, F, C, N, S] : Fin 7 → M.carrier) ∘
        ![0, 2, 3, 4, 5, 6] = ![W, t, F, C, N, S] := by
      funext i; fin_cases i <;> rfl
    rw [he, hg, freeRealize_sectionFormula]
    intro hEntry
    rw [freeRealize_goodSectionFormula _ _ _ _ _ _ F.2 (hArities C.1 N.1 S.1 hEntry)]
    exact h C.1 N.1 S.1 hEntry

/-- Genuine syntax for the complete finite section-certificate predicate. -/
def goodCertificateFormula : FreeFormula 0 4 :=
  freeAnd (reindexFree ![0, 1, 2] rootTupleTotalFormula)
    (freeAnd (reindexFree ![3] sectionAritiesFormula)
      (freeAnd (reindexFree ![0, 3] sectionsTotalFormula) goodSectionsFormula))

@[simp] theorem freeRealize_goodCertificateFormula {M : ZFCTransModel.{u}}
    (W c t F : M.carrier) :
    FreeRealize goodCertificateFormula (fun i => Fin.elim0 i) ![W, c, t, F] ↔
      GoodCertificate W.1 c.1 t.1 F.1 := by
  rw [goodCertificateFormula, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_freeAnd, freeRealize_reindexFree, freeRealize_reindexFree,
    freeRealize_reindexFree]
  have hr : (![W, c, t, F] : Fin 4 → M.carrier) ∘ ![0, 1, 2] = ![W, c, t] := by
    funext i; fin_cases i <;> rfl
  have ha : (![W, c, t, F] : Fin 4 → M.carrier) ∘ ![3] = ![F] := by
    funext i; fin_cases i; rfl
  have ht : (![W, c, t, F] : Fin 4 → M.carrier) ∘ ![0, 3] = ![W, F] := by
    funext i; fin_cases i <;> rfl
  rw [hr, ha, ht, freeRealize_rootTupleTotalFormula,
    freeRealize_sectionAritiesFormula, freeRealize_sectionsTotalFormula]
  constructor
  · rintro ⟨hr, ha, ht⟩
    exact ⟨hr, ha, ht.1, (freeRealize_goodSectionsFormula W c t F ha).mp ht.2⟩
  · rintro ⟨hr, ha, ht, hg⟩
    exact ⟨hr, ha, ht, (freeRealize_goodSectionsFormula W c t F ha).mpr hg⟩

#print axioms freeRealize_goodSectionFormula
#print axioms freeRealize_goodSectionsFormula
#print axioms freeRealize_goodCertificateFormula

end SatisfactionExtraction.RootSyntax

namespace SatisfactionExtraction

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility

universe u

/-- A genuine FO realizer of the internal section certificate immediately
supplies uniform satisfaction, by the checked backward/forward equivalence. -/
theorem uniformSatisfactionFormula_of_internalCertificateRoot
    (root : FreeFormula 0 4)
    (hroot : ∀ (M : ZFCTransModel.{u}) (W c t x : M.carrier),
      FreeRealize root (fun i => Fin.elim0 i) ![W, c, t, x] ↔
        ExistsInternalSectionCertificate M W c t x) :
    UniformSatisfactionFormula.{u} := by
  apply uniformSatisfactionFormula_of_root root
  intro M W c t x
  exact (hroot M W c t x).trans
    (existsInternalSectionCertificate_iff_existsCodedRawRealize M W c t x)

#print axioms uniformSatisfactionFormula_of_internalCertificateRoot

end SatisfactionExtraction


/- Uniform root assignment and complete genuine root formula, independently
recompiled from the final m7 section against the canonical target. -/

namespace SatisfactionExtraction.RootSyntax

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction
open SatisfactionExtraction.Arithmetic
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Constructibility.EncodingAudit
open HamkinsLoweUnconditional.Constructibility.SatisfactionCertificate

universe u

/-- The empty assignment has the empty graph. -/
theorem tupleCode_empty {W : ZFSet.{u}} :
    tupleCode (![] : Fin 0 → W) = ∅ := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, _hx, y, _hy, _hp, j, _hjx, _hjy⟩ := ZFSet.mem_pairSep.mp hz
    exact Fin.elim0 j
  · intro hz
    exact (ZFSet.notMem_empty z hz).elim

/-- The one-entry assignment is insertion into the empty graph. -/
theorem tupleCode_single_insert {W : ZFSet.{u}} (x : W) :
    tupleCode ![x] = insert (ZFSet.pair (natZ 0) x.1) ∅ := by
  have h := tupleCode_snoc (W := W) (n := 0) (![] : Fin 0 → W) x
  have hs : Fin.snoc (![] : Fin 0 → W) x = ![x] := by
    funext i
    fin_cases i
    rfl
  rw [hs, tupleCode_empty] at h
  exact h

/-- Body of the canonical one-entry assignment, with zero and empty witnesses. -/
def rootAssignmentBody : FreeFormula 0 4 :=
  freeAnd (reindexFree ![2] zeroFormula)
    (freeAnd (reindexFree ![3] zeroFormula)
      (reindexFree ![2, 1, 3, 0] tupleExtendFormula))

/-- Genuine syntax for the graph of a one-entry assignment. -/
def rootAssignmentFormula : FreeFormula 0 2 :=
  freeExistsLast (freeExistsLast rootAssignmentBody)

@[simp] theorem freeRealize_rootAssignmentBody {M : ZFCTransModel.{u}}
    (U x Z E : M.carrier) :
    FreeRealize rootAssignmentBody (fun i => Fin.elim0 i) ![U, x, Z, E] ↔
      Z.1 = ∅ ∧ E.1 = ∅ ∧ U.1 = insert (ZFSet.pair Z.1 x.1) E.1 := by
  rw [rootAssignmentBody, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_reindexFree, freeRealize_reindexFree, freeRealize_reindexFree]
  have hZ : (![U, x, Z, E] : Fin 4 → M.carrier) ∘ ![2] = ![Z] := by
    funext i; fin_cases i; rfl
  have hE : (![U, x, Z, E] : Fin 4 → M.carrier) ∘ ![3] = ![E] := by
    funext i; fin_cases i; rfl
  have hU : (![U, x, Z, E] : Fin 4 → M.carrier) ∘ ![2, 1, 3, 0] = ![Z, x, E, U] := by
    funext i; fin_cases i <;> rfl
  rw [hZ, hE, hU, freeRealize_zeroFormula, freeRealize_zeroFormula,
    freeRealize_tupleExtendFormula]

@[simp] theorem freeRealize_rootAssignmentFormula {M : ZFCTransModel.{u}}
    (U x : M.carrier) :
    FreeRealize rootAssignmentFormula (fun i => Fin.elim0 i) ![U, x] ↔
      U.1 = insert (ZFSet.pair (natZ 0) x.1) ∅ := by
  simp only [rootAssignmentFormula, freeRealize_freeExistsLast,
    ZFCForcingTruth.snoc_double, ZFCForcingTruth.snoc_triple,
    freeRealize_rootAssignmentBody]
  constructor
  · rintro ⟨Z, E, hZ, hE, hU⟩
    rw [hU, hZ, hE, natZ_zero]
  · intro hU
    let Z : M.carrier := natParam M 0
    let E : M.carrier := ⟨∅, empty_mem M⟩
    refine ⟨Z, E, natZ_zero, rfl, ?_⟩
    change U.1 = insert (ZFSet.pair (natZ 0) x.1) ∅
    exact hU

/-- Root membership body, with the one-entry assignment graph appended. -/
def rootMembershipBody : FreeFormula 0 4 :=
  freeAnd (reindexFree ![3, 1] rootAssignmentFormula) (memArg 3 2)

/-- Existence of the root assignment in the selected section. -/
def rootMembershipFormula : FreeFormula 0 3 := freeExistsLast rootMembershipBody

/-- Truth is demanded only at points of `W`. -/
def rootGuardFormula : FreeFormula 0 3 :=
  freeImp (memArg 1 0) rootMembershipFormula

@[simp] theorem freeRealize_rootGuardFormula {M : ZFCTransModel.{u}}
    (W x S : M.carrier) :
    FreeRealize rootGuardFormula (fun i => Fin.elim0 i) ![W, x, S] ↔
      ∀ hx : x.1 ∈ W.1, tupleCode ![⟨x.1, hx⟩] ∈ S.1 := by
  rw [rootGuardFormula, freeRealize_freeImp, freeRealize_memArg]
  constructor
  · intro h hx
    have h' := h hx
    rw [rootMembershipFormula, freeRealize_freeExistsLast] at h'
    obtain ⟨U, hU⟩ := h'
    rw [ZFCForcingTruth.snoc_triple, rootMembershipBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_memArg] at hU
    have hargs : (![W, x, S, U] : Fin 4 → M.carrier) ∘ ![3, 1] = ![U, x] := by
      funext i; fin_cases i <;> rfl
    rw [hargs, freeRealize_rootAssignmentFormula] at hU
    rw [tupleCode_single_insert ⟨x.1, hx⟩, ← hU.1]
    exact hU.2
  · intro h hx
    rw [rootMembershipFormula, freeRealize_freeExistsLast]
    let U : M.carrier := ⟨tupleCode ![⟨x.1, hx⟩], tupleCode_mem M W.2 _⟩
    refine ⟨U, ?_⟩
    rw [ZFCForcingTruth.snoc_triple, rootMembershipBody, freeRealize_freeAnd,
      freeRealize_reindexFree, freeRealize_memArg]
    have hargs : (![W, x, S, U] : Fin 4 → M.carrier) ∘ ![3, 1] = ![U, x] := by
      funext i; fin_cases i <;> rfl
    rw [hargs, freeRealize_rootAssignmentFormula]
    exact ⟨tupleCode_single_insert ⟨x.1, hx⟩, h hx⟩

/-- Complete root body, with `F,S` and the unary numeral appended. -/
def tarskiCertificateRootBody : FreeFormula 0 7 :=
  freeAnd (reindexFree ![0, 1, 2, 4] goodCertificateFormula)
    (freeAnd (reindexFree ![6] (numeralFormula 1))
      (freeAnd (reindexFree ![1, 6, 5, 4] sectionFormula)
        (reindexFree ![0, 3, 5] rootGuardFormula)))

/-- The genuine uniform root formula for coded raw realization. -/
def tarskiCertificateRootFormula : FreeFormula 0 4 :=
  freeExistsLast (freeExistsLast (freeExistsLast tarskiCertificateRootBody))

/-- Exact internal-certificate semantics of the root body. -/
@[simp] theorem freeRealize_tarskiCertificateRootBody {M : ZFCTransModel.{u}}
    (W c t x F S O : M.carrier) :
    FreeRealize tarskiCertificateRootBody (fun i => Fin.elim0 i)
      ![W, c, t, x, F, S, O] ↔
      GoodCertificate W.1 c.1 t.1 F.1 ∧ O.1 = natZ 1 ∧
        SectionEntry F.1 c.1 O.1 S.1 ∧
        ∀ hx : x.1 ∈ W.1, tupleCode ![⟨x.1, hx⟩] ∈ S.1 := by
  rw [tarskiCertificateRootBody, freeRealize_freeAnd, freeRealize_freeAnd,
    freeRealize_freeAnd, freeRealize_reindexFree, freeRealize_reindexFree,
    freeRealize_reindexFree, freeRealize_reindexFree]
  have hg : (![W, c, t, x, F, S, O] : Fin 7 → M.carrier) ∘ ![0, 1, 2, 4] =
      ![W, c, t, F] := by
    funext i; fin_cases i <;> rfl
  have ho : (![W, c, t, x, F, S, O] : Fin 7 → M.carrier) ∘ ![6] = ![O] := by
    funext i; fin_cases i; rfl
  have hs : (![W, c, t, x, F, S, O] : Fin 7 → M.carrier) ∘ ![1, 6, 5, 4] =
      ![c, O, S, F] := by
    funext i; fin_cases i <;> rfl
  have hr : (![W, c, t, x, F, S, O] : Fin 7 → M.carrier) ∘ ![0, 3, 5] =
      ![W, x, S] := by
    funext i; fin_cases i <;> rfl
  rw [hg, ho, hs, hr, freeRealize_goodCertificateFormula,
    freeRealize_numeralFormula, freeRealize_sectionFormula,
    freeRealize_rootGuardFormula]
  rfl

/-- Exact semantics: an internal good finite section graph, a unary root
section, and the guarded root value. -/
@[simp] theorem freeRealize_tarskiCertificateRootFormula {M : ZFCTransModel.{u}}
    (W c t x : M.carrier) :
    FreeRealize tarskiCertificateRootFormula (fun i => Fin.elim0 i) ![W, c, t, x] ↔
      ∃ F S : M.carrier, GoodCertificate W.1 c.1 t.1 F.1 ∧
        SectionEntry F.1 c.1 (natZ 1) S.1 ∧
        ∀ hx : x.1 ∈ W.1, tupleCode ![⟨x.1, hx⟩] ∈ S.1 := by
  simp only [tarskiCertificateRootFormula, freeRealize_freeExistsLast,
    ZFCForcingTruth.snoc_quad, snoc_five, snoc_six,
    freeRealize_tarskiCertificateRootBody]
  constructor
  · rintro ⟨F, S, O, hG, hO, hS, hRoot⟩
    exact ⟨F, S, hG, by rwa [hO] at hS, hRoot⟩
  · rintro ⟨F, S, hG, hS, hRoot⟩
    exact ⟨F, S, natParam M 1, hG, rfl, hS, hRoot⟩

#print axioms freeRealize_rootAssignmentFormula
#print axioms freeRealize_rootGuardFormula
#print axioms freeRealize_tarskiCertificateRootBody
#print axioms freeRealize_tarskiCertificateRootFormula

end SatisfactionExtraction.RootSyntax


/- Unconditional satisfaction, V=L, and constructible-hierarchy exports,
independently recompiled in work/Unconditional.lean. -/

namespace SatisfactionExtraction

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth
open SatisfactionExtraction.SemanticCertificate
open HamkinsLoweUnconditional.Constructibility

universe u

/-- Uniform first-order coded satisfaction, with no satisfaction premise. -/
theorem uniformSatisfactionFormula : UniformSatisfactionFormula.{u} := by
  apply uniformSatisfactionFormula_of_internalCertificateRoot
    RootSyntax.tarskiCertificateRootFormula
  intro M W c t x
  exact RootSyntax.freeRealize_tarskiCertificateRootFormula W c t x

/-- The actual closed `V = L` sentence, now unconditional. -/
noncomputable def V_eq_L_sentence : ForcingModalHL.SetSentence :=
  ZFCConstructibility.V_eq_L_of_satisfaction uniformSatisfactionFormula.{u}

/-- Its exact realization theorem in every countable transitive model. -/
theorem ctmRealize_V_eq_L_sentence (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M V_eq_L_sentence.{u} ↔ VEqualsL M.1 := by
  unfold V_eq_L_sentence
  exact ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction
    uniformSatisfactionFormula.{u} M

/-- Direct representation of the finite `L`-hierarchy approximants. -/
theorem lHierarchyApproxRepresentable :
    HamkinsLoweUnconditional.Audit.LHierarchyApproxRepresentable.{u} :=
  ZFCConstructibility.lHierarchyApproxRepresentable_of_satisfaction
    uniformSatisfactionFormula.{u}

/-- Fixed genuine `DefinableOver` syntax extracted from the root formula. -/
noncomputable def definableOverSyntax : setLanguage.BoundedFormula (Fin 0) 2 :=
  SatisfactionDownstream.definableOverSyntaxOfSatisfaction uniformSatisfactionFormula.{u}

theorem definableOverSyntax_spec :
    ∀ (M : ZFCTransModel.{u}) (W z : M.carrier),
      BinaryRealize M.carrier definableOverSyntax.{u} ![] W z ↔ DefinableOver W.1 z.1 := by
  unfold definableOverSyntax
  exact SatisfactionDownstream.definableOverSyntaxOfSatisfaction_spec
    uniformSatisfactionFormula.{u}

/-- Every internal ordinal has a unique canonical hierarchy approximant. -/
theorem lHierarchyApprox_exists_unique {M : ZFCTransModel.{u}}
    (δ : M.carrier) (hδord : ZFSet.IsOrdinal δ.1) :
    ∃! f : M.carrier, IsLHierarchyApprox M δ f :=
  SatisfactionDownstream.lHierarchyApprox_exists_unique_of_satisfaction
    uniformSatisfactionFormula.{u} δ hδord

/-- Canonical levels of the constructible hierarchy. -/
noncomputable def canonicalLLevel {M : ZFCTransModel.{u}}
    (α : M.carrier) (hαord : ZFSet.IsOrdinal α.1) : ZFSet.{u} :=
  SatisfactionDownstream.canonicalLLevelOfSatisfaction
    uniformSatisfactionFormula.{u} α hαord

theorem canonicalLLevel_mem {M : ZFCTransModel.{u}}
    (α : M.carrier) (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevel α hαord ∈ M.carrier :=
  SatisfactionDownstream.canonicalLLevelOfSatisfaction_mem
    uniformSatisfactionFormula.{u} α hαord

theorem eq_canonicalLLevel {M : ZFCTransModel.{u}}
    {α f : M.carrier} (hαord : ZFSet.IsOrdinal α.1) {V : ZFSet.{u}}
    (hf : IsLHierarchyApprox M α f) (hV : LLevelStep M α.1 f.1 V) :
    V = canonicalLLevel α hαord :=
  SatisfactionDownstream.eq_canonicalLLevelOfSatisfaction
    uniformSatisfactionFormula.{u} hαord hf hV

theorem isConstructible_iff_mem_canonicalLLevel {M : ZFCTransModel.{u}}
    {x : ZFSet.{u}} :
    IsConstructible M x ↔ ∃ α : M.carrier, ∃ hαord : ZFSet.IsOrdinal α.1,
      x ∈ canonicalLLevel α hαord :=
  SatisfactionDownstream.isConstructible_iff_mem_canonicalLLevelOfSatisfaction
    uniformSatisfactionFormula.{u}

theorem vEqualsL_iff_mem_canonicalLLevel {M : ZFCTransModel.{u}} :
    VEqualsL M ↔ ∀ x : M.carrier, ∃ α : M.carrier,
      ∃ hαord : ZFSet.IsOrdinal α.1, x.1 ∈ canonicalLLevel α hαord :=
  SatisfactionDownstream.vEqualsL_iff_mem_canonicalLLevelOfSatisfaction
    uniformSatisfactionFormula.{u}

theorem ctmRealize_V_eq_L_sentence_iff_levels (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M V_eq_L_sentence.{u} ↔
      ∀ x : M.1.carrier, ∃ α : M.1.carrier,
        ∃ hαord : ZFSet.IsOrdinal α.1, x.1 ∈ canonicalLLevel α hαord := by
  exact (ctmRealize_V_eq_L_sentence M).trans vEqualsL_iff_mem_canonicalLLevel

/-- Canonical-level absoluteness between nested transitive models. -/
theorem canonicalLLevel_eq_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevel (M := M) α hαord =
      canonicalLLevel (M := N) ⟨α.1, hMN α.2⟩ hαord := by
  unfold canonicalLLevel
  exact SatisfactionDownstream.canonicalLLevelOfSatisfaction_eq_of_subset
    uniformSatisfactionFormula.{u} hMN α hαord

/-- Canonical-level absoluteness in every forcing extension. -/
theorem canonicalLLevel_forcingExtends_eq {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevel (M := M) α hαord =
      canonicalLLevel (M := N) ⟨α.1, h.carrier_subset α.2⟩ hαord := by
  unfold canonicalLLevel
  exact SatisfactionDownstream.canonicalLLevelOfSatisfaction_forcingExtends_eq
    uniformSatisfactionFormula.{u} h α hαord

#print axioms RootSyntax.tarskiCertificateRootFormula
#print axioms RootSyntax.freeRealize_tarskiCertificateRootFormula
#print axioms uniformSatisfactionFormula
#print axioms V_eq_L_sentence
#print axioms ctmRealize_V_eq_L_sentence
#print axioms lHierarchyApproxRepresentable
#print axioms definableOverSyntax
#print axioms definableOverSyntax_spec
#print axioms lHierarchyApprox_exists_unique
#print axioms canonicalLLevel
#print axioms canonicalLLevel_mem
#print axioms eq_canonicalLLevel
#print axioms isConstructible_iff_mem_canonicalLLevel
#print axioms vEqualsL_iff_mem_canonicalLLevel
#print axioms ctmRealize_V_eq_L_sentence_iff_levels
#print axioms canonicalLLevel_eq_of_subset
#print axioms canonicalLLevel_forcingExtends_eq

end SatisfactionExtraction
