import Standalone.HL.ZFCForcingHL

set_option warningAsError true

/-!
# Semantic infrastructure and positive controls for the ZFC forcing theorem

This isolated module contains only verified constructions.  The general
uniform definability and generic-extension closures are assembled separately
from the same components; conditional lemmas keep every premise explicit.
-/

namespace ZFCForcingTheorem

open FirstOrder
open ZFCForcingHL

universe u

/-- Values of an internal-name assignment, as elements of the generic carrier. -/
noncomputable def valueAssignment {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {n : ℕ} {xs : Fin n → ZFSet.{u}}
    (hxs : InternalNames ℙ xs) : Fin n → mgCarrier ℙ G :=
  fun i => ⟨valG G (xs i), val_mem_mgCarrier (hxs i).1 (hxs i).2⟩

/-- Extending an internal-name assignment by one internal name. -/
theorem internalNames_snoc {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {n : ℕ} {xs : Fin n → ZFSet.{u}} (hxs : InternalNames ℙ xs)
    {τ : ZFSet.{u}} (hτM : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    InternalNames ℙ (Fin.snoc xs τ) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using And.intro hτM hτN
  · simpa using hxs j

/-- The function-free term semantics on `mgCarrier` computes exactly `valG`. -/
theorem realize_term_valueAssignment {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {k n : ℕ} {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs)
    (t : setLanguage.Term (Fin k ⊕ Fin n)) :
    let _ := carrierStructure (mgCarrier ℙ G)
    t.realize (Sum.elim (valueAssignment ℙ G hπ) (valueAssignment ℙ G hxs)) =
      ⟨valG G (nameOfTerm π xs t),
        val_mem_mgCarrier (nameOfTerm_internal ℙ hπ hxs t).1
          (nameOfTerm_internal ℙ hπ hxs t).2⟩ := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact Empty.elim f

/-- Valued assignments commute with extension by one bounded variable. -/
theorem valueAssignment_snoc {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {n : ℕ} {xs : Fin n → ZFSet.{u}}
    (hxs : InternalNames ℙ xs) {τ : ZFSet.{u}}
    (hτM : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    valueAssignment ℙ G (internalNames_snoc hxs hτM hτN) =
      Fin.snoc (valueAssignment ℙ G hxs)
        ⟨valG G τ, val_mem_mgCarrier hτM hτN⟩ := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · apply Subtype.ext
    simp [valueAssignment]
  · apply Subtype.ext
    simp [valueAssignment]

/-- Every valuation in the generic carrier arises from internal names. -/
theorem exists_valueAssignment {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {n : ℕ} (v : Fin n → mgCarrier ℙ G) :
    ∃ (xs : Fin n → ZFSet.{u}) (hxs : InternalNames ℙ xs),
      valueAssignment ℙ G hxs = v := by
  let xs : Fin n → ZFSet.{u} := fun i => Classical.choose (v i).property
  have hspec : ∀ i, xs i ∈ M.carrier ∧ IsPName ℙ (xs i) ∧
      valG G (xs i) = (v i).1 := by
    intro i
    exact Classical.choose_spec (v i).property
  have hxs : InternalNames ℙ xs := fun i => ⟨(hspec i).1, (hspec i).2.1⟩
  refine ⟨xs, hxs, ?_⟩
  funext i
  exact Subtype.ext (hspec i).2.2

/-- `RealizeVal` is literally bounded-formula realization in the generic carrier,
once internal names are replaced by their values. -/
theorem realizeVal_iff_realize {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs) :
    RealizeVal ℙ G φ π xs ↔
      let _ := carrierStructure (mgCarrier ℙ G)
      φ.Realize (valueAssignment ℙ G hπ) (valueAssignment ℙ G hxs) := by
  induction φ with
  | falsum =>
      simp only [RealizeVal, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
      simp only [RealizeVal, FirstOrder.Language.BoundedFormula.Realize]
      rw [realize_term_valueAssignment, realize_term_valueAssignment]
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val h
  | rel R ts =>
      cases R with
      | mem =>
          simp only [RealizeVal, FirstOrder.Language.BoundedFormula.Realize]
          let _ := carrierStructure (mgCarrier ℙ G)
          change valG G (nameOfTerm π xs (ts 0)) ∈ valG G (nameOfTerm π xs (ts 1)) ↔
            ((ts 0).realize
              (Sum.elim (valueAssignment ℙ G hπ) (valueAssignment ℙ G hxs)) :
                mgCarrier ℙ G).1 ∈
            ((ts 1).realize
              (Sum.elim (valueAssignment ℙ G hπ) (valueAssignment ℙ G hxs)) :
                mgCarrier ℙ G).1
          rw [realize_term_valueAssignment, realize_term_valueAssignment]
  | imp φ ψ ihφ ihψ =>
      simp only [RealizeVal, FirstOrder.Language.BoundedFormula.Realize]
      rw [ihφ hxs, ihψ hxs]
  | all φ ih =>
      simp only [RealizeVal, FirstOrder.Language.BoundedFormula.Realize]
      constructor
      · intro h a
        obtain ⟨τ, hτM, hτN, hτval⟩ := a.property
        have hsnoc := internalNames_snoc hxs hτM hτN
        have hr := (ih hsnoc).mp (h τ hτM hτN)
        have ha : (⟨valG G τ, val_mem_mgCarrier hτM hτN⟩ : mgCarrier ℙ G) = a :=
          Subtype.ext hτval
        rw [valueAssignment_snoc ℙ G hxs hτM hτN, ha] at hr
        exact hr
      · intro h τ hτM hτN
        have hsnoc := internalNames_snoc hxs hτM hτN
        apply (ih hsnoc).mpr
        have hr := h ⟨valG G τ, val_mem_mgCarrier hτM hτN⟩
        rwa [← valueAssignment_snoc ℙ G hxs hτM hτN] at hr

/-- Unary realization in `mgCarrier` is `RealizeVal` on one distinguished name. -/
theorem realizeVal_unaryRealize {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 1)
    {π : Fin k → ZFSet.{u}} (hπ : InternalNames ℙ π) {τ : ZFSet.{u}}
    (hτM : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    RealizeVal ℙ G φ π ![τ] ↔
      UnaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ)
        ⟨valG G τ, val_mem_mgCarrier hτM hτN⟩ := by
  have hxs : InternalNames ℙ (![τ] : Fin 1 → ZFSet.{u}) := by
    intro i
    fin_cases i
    exact ⟨hτM, hτN⟩
  have h := realizeVal_iff_realize ℙ G φ hπ hxs
  have hv : valueAssignment ℙ G hxs =
      ![⟨valG G τ, val_mem_mgCarrier hτM hτN⟩] := by
    funext i
    fin_cases i
    rfl
  simpa only [UnaryRealize, hv] using h

/-- Binary realization in `mgCarrier` is `RealizeVal` on input/output names. -/
theorem realizeVal_binaryRealize {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    {π : Fin k → ZFSet.{u}} (hπ : InternalNames ℙ π)
    {σ τ : ZFSet.{u}} (hσM : σ ∈ M.carrier) (hσN : IsPName ℙ σ)
    (hτM : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    RealizeVal ℙ G φ π ![σ, τ] ↔
      BinaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ)
        ⟨valG G σ, val_mem_mgCarrier hσM hσN⟩
        ⟨valG G τ, val_mem_mgCarrier hτM hτN⟩ := by
  have hxs : InternalNames ℙ (![σ, τ] : Fin 2 → ZFSet.{u}) := by
    intro i
    fin_cases i
    · exact ⟨hσM, hσN⟩
    · exact ⟨hτM, hτN⟩
  have h := realizeVal_iff_realize ℙ G φ hπ hxs
  have hv : valueAssignment ℙ G hxs =
      ![⟨valG G σ, val_mem_mgCarrier hσM hσN⟩,
        ⟨valG G τ, val_mem_mgCarrier hτM hτN⟩] := by
    funext i
    fin_cases i
    · rfl
    · rfl
  simpa only [BinaryRealize, hv] using h

/-- A first-order representation of every fixed forcing fibre.  This is the
representational obligation behind `ForcingTheoremHolds.definability`, not an
assumption of the present development. -/
def ForcesRepresentable {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
    InternalNames ℙ π → InternalNames ℙ xs →
    ∃ (m : ℕ) (ψ : setLanguage.BoundedFormula (Fin m) 1)
      (params : Fin m → M.carrier),
      ∀ p : M.carrier, p.1 ∈ ℙ.P →
        (UnaryRealize M.carrier ψ params p ↔ Forces ℙ p.1 φ π xs)

/-- Internal separation proves membership of an externally described separated
set as soon as one bounded formula represents its predicate on `a`. -/
theorem sep_mem_of_unaryRealize {M : ZFCTransModel.{u}} {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) (pred : ZFSet.{u} → Prop) {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 1) (params : Fin n → M.carrier)
    (hrep : ∀ z : M.carrier, z.1 ∈ a →
      (UnaryRealize M.carrier φ params z ↔ pred z.1)) :
    ZFSet.sep pred a ∈ M.carrier := by
  obtain ⟨b, hb, spec⟩ := M.sep_mem φ params ha
  have heq : b = ZFSet.sep pred a := by
    apply ZFSet.ext
    intro z
    rw [mem_of_separation_ambient M hb spec, ZFSet.mem_sep]
    constructor
    · rintro ⟨hzM, hza, hφ⟩
      exact ⟨hza, (hrep ⟨z, hzM⟩ hza).mp hφ⟩
    · rintro ⟨hza, hpred⟩
      have hzM : z ∈ M.carrier := M.transitive ha hza
      exact ⟨hzM, hza, (hrep ⟨z, hzM⟩ hza).mpr hpred⟩
  rw [← heq]
  exact hb

/-- Formula representation of forcing yields exactly the required definability
field, with no external-separation hypothesis. -/
theorem definability_of_forcesRepresentable {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (hrep : ForcesRepresentable ℙ) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier := by
  intro k n φ π xs hπ hxs
  obtain ⟨m, ψ, params, hψ⟩ := hrep φ π xs hπ hxs
  exact sep_mem_of_unaryRealize ℙ.P_mem _ ψ params hψ

end ZFCForcingTheorem


namespace ZFCForcingHL

open FirstOrder

universe u

namespace Architecture

open SetFormula

/-- First-order formula saying that `⟨x,y⟩ ∈ a`. -/
def pairMem {α : Type} {n : ℕ} (x y a : Term α n) :
    setLanguage.BoundedFormula α n :=
  (isKPair (newVar n) (lift x) (lift y) ⊓
    mem (newVar n) (lift a)).ex

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_pairMem
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (x y a : Term α n) :
    (pairMem x y a).Realize v xs ↔
      ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 ∈
        (a.realize (Sum.elim v xs)).1 := by
  have hx := (x.realize (Sum.elim v xs)).2
  have hy := (y.realize (Sum.elim v xs)).2
  have hs : ({(x.realize (Sum.elim v xs)).1} : ZFSet.{u}) ∈ C := by
    simpa using hpair hx hx
  have hp : ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 ∈ C := by
    simpa [ZFSet.pair] using hpair hs (hpair hx hy)
  simp [pairMem, SetFormula.realize_isKPair_carrier _ _ _ htrans hpair, hp]

end Semantics

/-- `r` has no common extension with the parameter `p`. Parameters are
`(leGraph,p)`; the distinguished bounded variable is `r`. -/
def incompatiblePredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  (pairMem (newVar 1) (lift (bvar 0)) (lift (param 0)) ⊓
    pairMem (newVar 1) (lift (param 1)) (lift (param 0))).not.all

theorem unaryRealize_incompatiblePredicate (M : ZFCTransModel.{u})
    (ℙ : ForcingPoset M) {p r : ZFSet.{u}} (hp : p ∈ M.carrier) (hr : r ∈ M.carrier) :
    UnaryRealize M.carrier incompatiblePredicate
      ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, hp⟩] ⟨r, hr⟩ ↔
      ∀ s : M.carrier, ¬ (ℙ.le s.1 r ∧ ℙ.le s.1 p) := by
  unfold UnaryRealize
  simp only [incompatiblePredicate, FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_inf]
  apply forall_congr'
  intro s
  apply not_congr
  rw [realize_pairMem M.transitive M.pair_mem,
    realize_pairMem M.transitive M.pair_mem]
  rfl

/-- The internally separated set of conditions having no common extension
with `p`. -/
noncomputable def incompatSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p : ZFSet.{u}} (hp : p ∈ ℙ.P) : ZFSet.{u} :=
  Classical.choose (M.sep_mem incompatiblePredicate
    ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, ℙ.mem_carrier hp⟩] ℙ.P_mem)

theorem incompatSet_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} (hp : p ∈ ℙ.P) : incompatSet ℙ hp ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem incompatiblePredicate
    ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, ℙ.mem_carrier hp⟩] ℙ.P_mem)).1

theorem incompatSet_spec {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} (hp : p ∈ ℙ.P) (z : M.carrier) :
    z.1 ∈ incompatSet ℙ hp ↔ z.1 ∈ ℙ.P ∧
      UnaryRealize M.carrier incompatiblePredicate
        ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, ℙ.mem_carrier hp⟩] z :=
  (Classical.choose_spec (M.sep_mem incompatiblePredicate
    ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, ℙ.mem_carrier hp⟩] ℙ.P_mem)).2 z

@[simp] theorem mem_incompatSet {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} (hp : p ∈ ℙ.P) {r : ZFSet.{u}} :
    r ∈ incompatSet ℙ hp ↔ r ∈ ℙ.P ∧
      ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False := by
  have hrM_of : r ∈ incompatSet ℙ hp → r ∈ M.carrier := fun hr =>
    M.transitive (incompatSet_mem hp) hr
  constructor
  · intro hr
    have hrM := hrM_of hr
    obtain ⟨hrP, hf⟩ := (incompatSet_spec hp ⟨r, hrM⟩).mp hr
    refine ⟨hrP, ?_⟩
    intro s hsP hsr hsp
    have hsM := ℙ.mem_carrier hsP
    exact (unaryRealize_incompatiblePredicate M ℙ (ℙ.mem_carrier hp) hrM).mp hf
      ⟨s, hsM⟩ ⟨hsr, hsp⟩
  · rintro ⟨hrP, hf⟩
    have hrM := ℙ.mem_carrier hrP
    apply (incompatSet_spec hp ⟨r, hrM⟩).mpr
    refine ⟨hrP, (unaryRealize_incompatiblePredicate M ℙ
      (ℙ.mem_carrier hp) hrM).mpr ?_⟩
    intro s hs
    exact hf s.1 (ℙ.le_left hs.1) hs.1 hs.2

/-- Neeman's Claim 1.19, with internal rather than external separation.
If an internal set `D` is dense below a condition `p` of the generic filter,
then `D` meets the filter. -/
theorem exists_mem_of_denseBelow_internal {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {p : ZFSet.{u}} (hpG : p ∈ G) {D : ZFSet.{u}} (hDM : D ∈ M.carrier)
    (hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
      ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ r ∈ D) :
    ∃ r : ZFSet.{u}, r ∈ G ∧ r ∈ D := by
  have hpP : p ∈ ℙ.P := hG.subset hpG
  let E : ZFSet.{u} := D ∪ incompatSet ℙ hpP
  have hEM : E ∈ M.carrier := union_pair_mem M hDM (incompatSet_mem hpP)
  have hEdense : IsDenseIn ℙ E := by
    intro q hqP
    by_cases hc : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s q ∧ ℙ.le s p
    · obtain ⟨s, hsP, hsq, hsp⟩ := hc
      obtain ⟨r, hrP, hrs, hrD⟩ := hD s hsP hsp
      refine ⟨r, hrP, ?_, ℙ.le_trans' hrP hsP hqP hrs hsq⟩
      exact ZFSet.mem_union.mpr (Or.inl hrD)
    · refine ⟨q, hqP, ?_, ℙ.le_refl' hqP⟩
      apply ZFSet.mem_union.mpr
      exact Or.inr ((mem_incompatSet hpP).mpr ⟨hqP, fun s hsP hsq hsp =>
        hc ⟨s, hsP, hsq, hsp⟩⟩)
  obtain ⟨r, hrE, hrG⟩ := hG.dense E hEM hEdense
  rcases ZFSet.mem_union.mp hrE with hrD | hrI
  · exact ⟨r, hrG, hrD⟩
  · exfalso
    obtain ⟨s, hsG, hsr, hsp⟩ := hG.compatible hrG hpG
    exact ((mem_incompatSet hpP).mp hrI).2 s (hG.subset hsG) hsr hsp

/-- The internal set of conditions deciding `φ`, positively or negatively. -/
noncomputable def decisionSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∪
    ZFSet.sep (fun p => Forces ℙ p φ.not π xs) ℙ.P

theorem decisionSet_mem_of_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier)
    (hn : ZFSet.sep (fun p => Forces ℙ p φ.not π xs) ℙ.P ∈ M.carrier) :
    decisionSet ℙ φ π xs ∈ M.carrier :=
  union_pair_mem M hφ hn

theorem decisionSet_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (H : ForcingTheoremHolds ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs) :
    decisionSet ℙ φ π xs ∈ M.carrier :=
  decisionSet_mem_of_mem φ π xs (H.definability φ π xs hπ hxs)
    (H.definability φ.not π xs hπ hxs)

theorem decisionSet_dense {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    IsDenseIn ℙ (decisionSet ℙ φ π xs) := by
  intro p hpP
  by_cases hn : Forces ℙ p φ.not π xs
  · refine ⟨p, hpP, ?_, ℙ.le_refl' hpP⟩
    apply ZFSet.mem_union.mpr
    exact Or.inr (ZFSet.mem_sep.mpr ⟨hpP, hn⟩)
  · simp only [FirstOrder.Language.BoundedFormula.not, Forces] at hn
    push Not at hn
    obtain ⟨q, hqP, hqp, hqφ⟩ := hn
    refine ⟨q, hqP, ?_, hqp⟩
    apply ZFSet.mem_union.mpr
    exact Or.inl (ZFSet.mem_sep.mpr ⟨hqP, hqφ.1⟩)

/-- A generic filter decides every fixed formula whose positive and negative
forcing fibres are internal. There is no Truth hypothesis, so this lemma can
be used while the Truth Lemma itself is being proved. -/
theorem exists_decision_mem_generic_of_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier)
    (hn : ZFSet.sep (fun p => Forces ℙ p φ.not π xs) ℙ.P ∈ M.carrier) :
    ∃ p : ZFSet.{u}, p ∈ G ∧ (Forces ℙ p φ π xs ∨ Forces ℙ p φ.not π xs) := by
  obtain ⟨p, hpD, hpG⟩ := hG.dense (decisionSet ℙ φ π xs)
    (decisionSet_mem_of_mem φ π xs hφ hn) (decisionSet_dense ℙ φ π xs)
  refine ⟨p, hpG, ?_⟩
  rcases ZFSet.mem_union.mp hpD with hp | hp
  · exact Or.inl (ZFSet.mem_sep.mp hp).2
  · exact Or.inr (ZFSet.mem_sep.mp hp).2

/-- The fixed-fibre Definability field is sufficient for generic decision. -/
theorem exists_decision_mem_generic {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (H : ForcingTheoremHolds ℙ) {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs) :
    ∃ p : ZFSet.{u}, p ∈ G ∧ (Forces ℙ p φ π xs ∨ Forces ℙ p φ.not π xs) :=
  exists_decision_mem_generic_of_mem hG φ π xs
    (H.definability φ π xs hπ hxs) (H.definability φ.not π xs hπ hxs)

end Architecture

end ZFCForcingHL

#print axioms ZFCForcingHL.Architecture.realize_pairMem
#print axioms ZFCForcingHL.Architecture.mem_incompatSet
#print axioms ZFCForcingHL.Architecture.exists_mem_of_denseBelow_internal
#print axioms ZFCForcingHL.Architecture.exists_decision_mem_generic
#print axioms ZFCForcingHL.Architecture.exists_decision_mem_generic_of_mem


namespace ZFCForcingHL
namespace AtomicTruth

open FirstOrder

universe u

/-!
Atomic Truth Lemma, adapted from the older `DeltaLog` development.

Unlike that older development, `ZFCTransModel` has only formula separation.
We therefore make the required internality of external dense subsets of the
poset an explicit premise `hsep`; no such premise is claimed to follow from
`NameClosed`.  Everything else, including the simultaneous lexicographic-rank
induction, is checked by Lean.
-/

/-- `DenseBelow ℙ p S` says that the predicate `S` is dense below the condition `p`. -/
def DenseBelow {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (p : ZFSet.{u})
    (S : ZFSet.{u} → Prop) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p → ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ S r

/-- **Density lemma for membership forcing**: if the conditions below `p` that
force `τ₁ ∈ τ₂` are dense below `p`, then `p ⊩ τ₁ ∈ τ₂`. -/
theorem forcesMem_of_dense {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p τ₁ τ₂ : ZFSet.{u}}
    (h : DenseBelow ℙ p (fun q => forcesMem ℙ q τ₁ τ₂)) : forcesMem ℙ p τ₁ τ₂ := by
  intro q hqP hqp
  obtain ⟨r, hrP, hrq, hrMem⟩ := h q hqP hqp
  obtain ⟨σ', q', hpair, s, hsP, hsr, hsq', hE⟩ := hrMem r hrP (ℙ.le_refl' hrP)
  exact ⟨σ', q', hpair, s, hsP, ℙ.le_trans' hsP hrP hqP hsr hrq, hsq', hE⟩

/-- **Density lemma for equality forcing**: if the conditions below `p` that
force `τ₁ = τ₂` are dense below `p`, then `p ⊩ τ₁ = τ₂`. -/
theorem forcesEq_of_dense {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p τ₁ τ₂ : ZFSet.{u}} (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂)
    (h : DenseBelow ℙ p (fun q => forcesEq ℙ q τ₁ τ₂)) : forcesEq ℙ p τ₁ τ₂ := by
  rw [forcesEq_def]
  constructor
  · intro σ q hσq r hrP hrp hrq
    obtain ⟨t, htP, htr, htEq⟩ := h r hrP hrp
    rw [forcesEq_def] at htEq
    have hqP : q ∈ ℙ.P := isPName_cond_mem hN₁ hσq
    obtain ⟨σ', q', hpair', s, hsP, hst, hsq', hE⟩ :=
      htEq.1 σ q hσq t htP (ℙ.le_refl' htP) (ℙ.le_trans' htP hrP hqP htr hrq)
    exact ⟨σ', q', hpair', s, hsP, ℙ.le_trans' hsP htP hrP hst htr, hsq', hE⟩
  · intro σ' q' hσ'q' r hrP hrp hrq'
    obtain ⟨t, htP, htr, htEq⟩ := h r hrP hrp
    rw [forcesEq_def] at htEq
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hσ'q'
    obtain ⟨σ, q, hσq, s, hsP, hst, hsq, hE⟩ :=
      htEq.2 σ' q' hσ'q' t htP (ℙ.le_refl' htP) (ℙ.le_trans' htP hrP hq'P htr hrq')
    exact ⟨σ, q, hσq, s, hsP, ℙ.le_trans' hsP htP hrP hst htr, hsq, hE⟩

/-- If `D` is dense below a condition `p` belonging to a generic filter `G`, then
some condition in `G` satisfies `D`. -/
theorem exists_mem_of_denseBelow {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hsep : ∀ D : ZFSet.{u} → Prop, ZFSet.sep D ℙ.P ∈ M.carrier)
    {p : ZFSet.{u}} (hpG : p ∈ G) {D : ZFSet.{u} → Prop}
    (hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p → ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r) :
    ∃ r : ZFSet.{u}, r ∈ G ∧ D r := by
  let E : ZFSet.{u} :=
    ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P
  have hE_mem : E ∈ M.carrier := hsep _
  have hE_dense : IsDenseIn ℙ E := by
    intro q hqP
    by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s q ∧ ℙ.le s p
    · obtain ⟨s, hsP, hsq, hsp⟩ := hcompat
      obtain ⟨r, hrP, hrs, hDr⟩ := hD s hsP hsp
      refine ⟨r, hrP, ?_, ?_⟩
      · rw [show E = ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P from rfl,
          ZFSet.mem_sep]
        exact ⟨hrP, Or.inl hDr⟩
      · exact ℙ.le_trans' hrP hsP hqP hrs hsq
    · refine ⟨q, hqP, ?_, ℙ.le_refl' hqP⟩
      rw [show E = ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P from rfl,
        ZFSet.mem_sep]
      refine ⟨hqP, Or.inr ?_⟩
      intro s hsP hsq hsp
      exact hcompat ⟨s, hsP, hsq, hsp⟩
  obtain ⟨r, hrE, hrG⟩ := hG.dense E hE_mem hE_dense
  rw [show E = ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P from rfl,
    ZFSet.mem_sep] at hrE
  rcases hrE.2 with hDr | hincompat
  · exact ⟨r, hrG, hDr⟩
  · exfalso
    obtain ⟨t, htG, htr, htp⟩ := hG.compatible hrG hpG
    exact hincompat t (hG.subset htG) htr htp

/-- Simultaneous well-founded induction on the lexicographic rank of the pair
`(τ₁, τ₂)`, proving the Atomic Truth Lemma for equality and membership. -/
theorem atomic_truth_aux {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hsep : ∀ D : ZFSet.{u} → Prop, ZFSet.sep D ℙ.P ∈ M.carrier) :
    ∀ x : ZFSet.{u} × ZFSet.{u},
      x.1 ∈ M.carrier → x.2 ∈ M.carrier →
      IsPName ℙ x.1 → IsPName ℙ x.2 →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p x.1 x.2) ↔ valG G x.1 = valG G x.2) ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p x.1 x.2) ↔ valG G x.1 ∈ valG G x.2) := by
  intro x
  refine (wf_rankLt.prod_lex wf_rankLt).induction
    (C := fun x : ZFSet.{u} × ZFSet.{u} =>
      x.1 ∈ M.carrier → x.2 ∈ M.carrier →
      IsPName ℙ x.1 → IsPName ℙ x.2 →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p x.1 x.2) ↔ valG G x.1 = valG G x.2) ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p x.1 x.2) ↔ valG G x.1 ∈ valG G x.2)) x ?_
  rintro ⟨τ₁, τ₂⟩ ih hM₁ hM₂ hN₁ hN₂
  -- induction hypothesis for pairs (σ, σ') with rank σ < rank τ₁
  have ih_pair : ∀ (σ σ' : ZFSet.{u}), ZFSet.rank σ < ZFSet.rank τ₁ →
      σ ∈ M.carrier → σ' ∈ M.carrier → IsPName ℙ σ → IsPName ℙ σ' →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p σ σ') ↔ valG G σ = valG G σ') ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p σ σ') ↔ valG G σ ∈ valG G σ') := by
    intro σ σ' hrank hσM hσ'M hσN hσ'N
    exact ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) hrank) hσM hσ'M hσN hσ'N
  -- induction hypothesis for pairs (τ₁, σ') with rank σ' < rank τ₂
  have ih_snd : ∀ (σ' : ZFSet.{u}), ZFSet.rank σ' < ZFSet.rank τ₂ →
      σ' ∈ M.carrier → IsPName ℙ σ' →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ σ') ↔ valG G τ₁ = valG G σ') := by
    intro σ' hrank hσ'M hσ'N
    exact (ih (τ₁, σ') (Prod.Lex.right (a := τ₁) (b₁ := σ') (b₂ := τ₂) hrank) hM₁ hσ'M hN₁ hσ'N).1

  -- membership forward
  have mem_forward : (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) → valG G τ₁ ∈ valG G τ₂ := by
    rintro ⟨p, hpG, hp⟩
    have hpP : p ∈ ℙ.P := hG.subset hpG
    let D : ZFSet.{u} → Prop := fun r =>
      ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧ ℙ.le r q' ∧ forcesEq ℙ r τ₁ σ'
    have hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r := by
      intro q hqP hqp
      obtain ⟨σ', q', hpair2, r, hrP, hrq, hrq', hEq⟩ := hp q hqP hqp
      exact ⟨r, hrP, hrq, ⟨σ', q', hpair2, hrq', hEq⟩⟩
    obtain ⟨r, hrG, σ', q', hpair2, hrq', hEq⟩ := exists_mem_of_denseBelow hG hsep hpG hD
    have hrP : r ∈ ℙ.P := hG.subset hrG
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
    have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
    have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
    have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hpair2
    have hrank : ZFSet.rank σ' < ZFSet.rank τ₂ := rank_lt_of_pair_mem hpair2
    have heqval : valG G τ₁ = valG G σ' := (ih_snd σ' hrank hσ'M hσ'N).mp ⟨r, hrG, hEq⟩
    rw [mem_valG]
    exact ⟨σ', q', hpair2, hq'G, heqval⟩

  -- membership backward
  have mem_backward : valG G τ₁ ∈ valG G τ₂ → (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) := by
    intro hmem
    rw [mem_valG] at hmem
    obtain ⟨σ', q', hpair2, hq'G, hval⟩ := hmem
    have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
    have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hpair2
    have hrank : ZFSet.rank σ' < ZFSet.rank τ₂ := rank_lt_of_pair_mem hpair2
    obtain ⟨q, hqG, hEq⟩ := (ih_snd σ' hrank hσ'M hσ'N).mpr hval
    have hqP : q ∈ ℙ.P := hG.subset hqG
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
    obtain ⟨r, hrG, hrq, hrq'⟩ := hG.compatible hqG hq'G
    have hrP : r ∈ ℙ.P := hG.subset hrG
    refine ⟨r, hrG, ?_⟩
    intro s hsP hsr
    have hsq : ℙ.le s q := ℙ.le_trans' hsP hrP hqP hsr hrq
    have hsq' : ℙ.le s q' := ℙ.le_trans' hsP hrP hq'P hsr hrq'
    have hEqs : forcesEq ℙ s τ₁ σ' := forcesEq_mono ℙ hqP hEq hsP hsq
    exact ⟨σ', q', hpair2, s, hsP, ℙ.le_refl' hsP, hsq', hEqs⟩

  -- equality forward
  have eq_forward : (∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ τ₂) → valG G τ₁ = valG G τ₂ := by
    rintro ⟨p, hpG, hp⟩
    have hpP : p ∈ ℙ.P := hG.subset hpG
    have hpdef := (forcesEq_def ℙ p τ₁ τ₂).mp hp
    apply ZFSet.ext
    intro x
    constructor
    · -- x ∈ valG τ₁ → x ∈ valG τ₂
      intro hx
      rw [mem_valG] at hx ⊢
      obtain ⟨σ, q, hσq, hqG, rfl⟩ := hx
      let D : ZFSet.{u} → Prop := fun r =>
        (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧ ℙ.le r q' ∧ forcesEq ℙ r σ σ'
      have hD : ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
          ∃ t : ZFSet.{u}, t ∈ ℙ.P ∧ ℙ.le t r ∧ D t := by
        intro r hrP hrp
        by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q
        · obtain ⟨s, hsP, hsr, hsq⟩ := hcompat
          have hsp : ℙ.le s p := ℙ.le_trans' hsP hrP hpP hsr hrp
          obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ := hpdef.1 σ q hσq s hsP hsp hsq
          refine ⟨t, htP, ℙ.le_trans' htP hsP hrP hts hsr, Or.inr ?_⟩
          exact ⟨σ', q', hσ'q', htq', htEq⟩
        · refine ⟨r, hrP, ℙ.le_refl' hrP, Or.inl ?_⟩
          intro s hsP hsr hsq
          exact hcompat ⟨s, hsP, hsr, hsq⟩
      obtain ⟨r, hrG, hDr⟩ := exists_mem_of_denseBelow hG hsep hpG hD
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hqP : q ∈ ℙ.P := isPName_cond_mem hN₁ hσq
      rcases hDr with hincompat | ⟨σ', q', hσ'q', hrq', hrEq⟩
      · exfalso
        obtain ⟨t, htG, htr, htq⟩ := hG.compatible hrG hqG
        exact hincompat t (hG.subset htG) htr htq
      · have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hσq).1
        have hσN : IsPName ℙ σ := IsPName.of_pair_mem hN₁ hσq
        have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hσ'q').1
        have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hσ'q'
        have hrank : ZFSet.rank σ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hσq
        have hvalσσ' : valG G σ = valG G σ' :=
          (ih_pair σ σ' hrank hσM hσ'M hσN hσ'N).1.mp ⟨r, hrG, hrEq⟩
        have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hσ'q'
        have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
        exact ⟨σ', q', hσ'q', hq'G, hvalσσ'⟩
    · -- x ∈ valG τ₂ → x ∈ valG τ₁
      intro hx
      rw [mem_valG] at hx ⊢
      obtain ⟨σ, q, hσq, hqG, rfl⟩ := hx
      let D : ZFSet.{u} → Prop := fun r =>
        (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₁ ∧ ℙ.le r q' ∧ forcesEq ℙ r σ' σ
      have hD : ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
          ∃ t : ZFSet.{u}, t ∈ ℙ.P ∧ ℙ.le t r ∧ D t := by
        intro r hrP hrp
        by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q
        · obtain ⟨s, hsP, hsr, hsq⟩ := hcompat
          have hsp : ℙ.le s p := ℙ.le_trans' hsP hrP hpP hsr hrp
          obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ := hpdef.2 σ q hσq s hsP hsp hsq
          refine ⟨t, htP, ℙ.le_trans' htP hsP hrP hts hsr, Or.inr ?_⟩
          exact ⟨σ', q', hσ'q', htq', htEq⟩
        · refine ⟨r, hrP, ℙ.le_refl' hrP, Or.inl ?_⟩
          intro s hsP hsr hsq
          exact hcompat ⟨s, hsP, hsr, hsq⟩
      obtain ⟨r, hrG, hDr⟩ := exists_mem_of_denseBelow hG hsep hpG hD
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hqP : q ∈ ℙ.P := isPName_cond_mem hN₂ hσq
      rcases hDr with hincompat | ⟨σ', q', hσ'q', hrq', hrEq⟩
      · exfalso
        obtain ⟨t, htG, htr, htq⟩ := hG.compatible hrG hqG
        exact hincompat t (hG.subset htG) htr htq
      · have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hσq).1
        have hσN : IsPName ℙ σ := IsPName.of_pair_mem hN₂ hσq
        have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hσ'q').1
        have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₁ hσ'q'
        have hrank : ZFSet.rank σ' < ZFSet.rank τ₁ := rank_lt_of_pair_mem hσ'q'
        have hval : valG G σ' = valG G σ :=
          (ih_pair σ' σ hrank hσ'M hσM hσ'N hσN).1.mp ⟨r, hrG, hrEq⟩
        have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₁ hσ'q'
        have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
        exact ⟨σ', q', hσ'q', hq'G, hval.symm⟩

  constructor
  · constructor
    · exact eq_forward
    · -- equality backward
      intro hval
      let D : ZFSet.{u} → Prop := fun r =>
        forcesEq ℙ r τ₁ τ₂ ∨
        (∃ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁ ∧ ℙ.le r q₁ ∧
          ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂ →
              ¬ (ℙ.le t q₂ ∧ forcesEq ℙ t σ₁ σ₂)) ∨
        (∃ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂ ∧ ℙ.le r q₂ ∧
          ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁ →
              ¬ (ℙ.le t q₁ ∧ forcesEq ℙ t σ₁ σ₂))
      have hDense : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q ℙ.one →
          ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r := by
        intro q hqP _
        by_cases hEq : forcesEq ℙ q τ₁ τ₂
        · exact ⟨q, hqP, ℙ.le_refl' hqP, Or.inl hEq⟩
        · have hnot : ¬ ((∀ σ q₁ : ZFSet.{u}, ZFSet.pair σ q₁ ∈ τ₁ →
              ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → ℙ.le r q₁ →
                ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
                  ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧ forcesEq ℙ s σ σ') ∧
            (∀ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ →
              ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → ℙ.le r q' →
                ∃ σ q₁ : ZFSet.{u}, ∃ (_ : ZFSet.pair σ q₁ ∈ τ₁),
                  ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q₁ ∧ forcesEq ℙ s σ σ')) :=
            fun h => hEq ((forcesEq_def ℙ q τ₁ τ₂).mpr h)
          rw [not_and_or] at hnot
          rcases hnot with hC1 | hC2
          · push Not at hC1
            obtain ⟨σ₁, q₁, hpair1, r, hrP, hrq, hrq₁, hno⟩ := hC1
            refine ⟨r, hrP, hrq, Or.inr (Or.inl ?_)⟩
            refine ⟨σ₁, q₁, hpair1, hrq₁, ?_⟩
            intro t htP htr σ₂ q₂ hpair2 hconj
            exact hno σ₂ q₂ hpair2 t htP htr hconj.1 hconj.2
          · push Not at hC2
            obtain ⟨σ₂, q₂, hpair2, r, hrP, hrq, hrq₂, hno⟩ := hC2
            refine ⟨r, hrP, hrq, Or.inr (Or.inr ?_)⟩
            refine ⟨σ₂, q₂, hpair2, hrq₂, ?_⟩
            intro t htP htr σ₁ q₁ hpair1 hconj
            exact hno σ₁ q₁ hpair1 t htP htr hconj.1 hconj.2
      obtain ⟨p, hpG, hDp⟩ := exists_mem_of_denseBelow hG hsep hG.one_mem hDense
      have hpP : p ∈ ℙ.P := hG.subset hpG
      rcases hDp with hEq | hleft | hright
      · exact ⟨p, hpG, hEq⟩
      · obtain ⟨σ₁, q₁, hpair1, hpq₁, hno⟩ := hleft
        have hq₁P : q₁ ∈ ℙ.P := isPName_cond_mem hN₁ hpair1
        have hq₁G : q₁ ∈ G := hG.upward hpG hq₁P hpq₁
        have hmem1 : valG G σ₁ ∈ valG G τ₁ := by
          rw [mem_valG]; exact ⟨σ₁, q₁, hpair1, hq₁G, rfl⟩
        rw [hval] at hmem1
        rw [mem_valG] at hmem1
        obtain ⟨σ₂, q₂, hpair2, hq₂G, hval12⟩ := hmem1
        have hσ₁M : σ₁ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hpair1).1
        have hσ₁N : IsPName ℙ σ₁ := IsPName.of_pair_mem hN₁ hpair1
        have hσ₂M : σ₂ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
        have hσ₂N : IsPName ℙ σ₂ := IsPName.of_pair_mem hN₂ hpair2
        have hrank : ZFSet.rank σ₁ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hpair1
        obtain ⟨q, hqG, hqEq⟩ := (ih_pair σ₁ σ₂ hrank hσ₁M hσ₂M hσ₁N hσ₂N).1.mpr hval12
        have hqP : q ∈ ℙ.P := hG.subset hqG
        have hq₂P : q₂ ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
        obtain ⟨r₁, hr₁G, hr₁p, hr₁q⟩ := hG.compatible hpG hqG
        obtain ⟨r, hrG, hr₁, hrq₂⟩ := hG.compatible hr₁G hq₂G
        have hr₁P : r₁ ∈ ℙ.P := hG.subset hr₁G
        have hrP : r ∈ ℙ.P := hG.subset hrG
        have hrp : ℙ.le r p := ℙ.le_trans' hrP hr₁P hpP hr₁ hr₁p
        have hrq : ℙ.le r q := ℙ.le_trans' hrP hr₁P hqP hr₁ hr₁q
        have hrEq : forcesEq ℙ r σ₁ σ₂ := forcesEq_mono ℙ hqP hqEq hrP hrq
        exact absurd ⟨hrq₂, hrEq⟩ (hno r hrP hrp σ₂ q₂ hpair2)
      · obtain ⟨σ₂, q₂, hpair2, hpq₂, hno⟩ := hright
        have hq₂P : q₂ ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
        have hq₂G : q₂ ∈ G := hG.upward hpG hq₂P hpq₂
        have hmem2 : valG G σ₂ ∈ valG G τ₂ := by
          rw [mem_valG]; exact ⟨σ₂, q₂, hpair2, hq₂G, rfl⟩
        rw [← hval] at hmem2
        rw [mem_valG] at hmem2
        obtain ⟨σ₁, q₁, hpair1, hq₁G, hval12⟩ := hmem2
        have hσ₁M : σ₁ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hpair1).1
        have hσ₁N : IsPName ℙ σ₁ := IsPName.of_pair_mem hN₁ hpair1
        have hσ₂M : σ₂ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
        have hσ₂N : IsPName ℙ σ₂ := IsPName.of_pair_mem hN₂ hpair2
        have hrank : ZFSet.rank σ₁ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hpair1
        obtain ⟨q, hqG, hqEq⟩ := (ih_pair σ₁ σ₂ hrank hσ₁M hσ₂M hσ₁N hσ₂N).1.mpr hval12.symm
        have hqP : q ∈ ℙ.P := hG.subset hqG
        have hq₁P : q₁ ∈ ℙ.P := isPName_cond_mem hN₁ hpair1
        obtain ⟨r₁, hr₁G, hr₁p, hr₁q⟩ := hG.compatible hpG hqG
        obtain ⟨r, hrG, hr₁, hrq₁⟩ := hG.compatible hr₁G hq₁G
        have hr₁P : r₁ ∈ ℙ.P := hG.subset hr₁G
        have hrP : r ∈ ℙ.P := hG.subset hrG
        have hrp : ℙ.le r p := ℙ.le_trans' hrP hr₁P hpP hr₁ hr₁p
        have hrq : ℙ.le r q := ℙ.le_trans' hrP hr₁P hqP hr₁ hr₁q
        have hrEq : forcesEq ℙ r σ₁ σ₂ := forcesEq_mono ℙ hqP hqEq hrP hrq
        exact absurd ⟨hrq₁, hrEq⟩ (hno r hrP hrp σ₁ q₁ hpair1)
  · constructor
    · exact mem_forward
    · exact mem_backward

/-- **Atomic Truth Lemma for equality**: for an `M`-generic filter `G` and
`ℙ`-names `τ₁, τ₂ ∈ M.carrier`, some condition in `G` forces `τ₁ = τ₂` if and
only if `τ₁` and `τ₂` have the same valuation under `G`. -/
theorem atomic_truth_eq {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hsep : ∀ D : ZFSet.{u} → Prop, ZFSet.sep D ℙ.P ∈ M.carrier)
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ τ₂) ↔ valG G τ₁ = valG G τ₂ :=
  (atomic_truth_aux hG hsep (τ₁, τ₂) hM₁ hM₂ hN₁ hN₂).1

/-- **Atomic Truth Lemma for membership**: for an `M`-generic filter `G` and
`ℙ`-names `τ₁, τ₂ ∈ M.carrier`, some condition in `G` forces `τ₁ ∈ τ₂` if and
only if `valG G τ₁ ∈ valG G τ₂`. -/
theorem atomic_truth_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hsep : ∀ D : ZFSet.{u} → Prop, ZFSet.sep D ℙ.P ∈ M.carrier)
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) ↔ valG G τ₁ ∈ valG G τ₂ :=
  (atomic_truth_aux hG hsep (τ₁, τ₂) hM₁ hM₂ hN₁ hN₂).2



/-- The auxiliary `hsep` premise is strong: it internalizes every ambient
subset of the poset.  It is not a consequence of `NameClosed` that we assume. -/
theorem subset_poset_mem_of_hsep {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hsep : ∀ D : ZFSet.{u} → Prop, ZFSet.sep D ℙ.P ∈ M.carrier)
    {z : ZFSet.{u}} (hz : z ⊆ ℙ.P) : z ∈ M.carrier := by
  have hmem := hsep (fun p => p ∈ z)
  have heq : ZFSet.sep (fun p => p ∈ z) ℙ.P = z := by
    apply ZFSet.ext
    intro p
    rw [ZFSet.mem_sep]
    exact ⟨fun h => h.2, fun h => ⟨hz h, h⟩⟩
  rwa [heq] at hmem

/-- External separation on the singleton trivial poset is internal, by cases. -/
theorem sep_trivialPoset_mem (M : ZFCTransModel.{u}) (D : ZFSet.{u} → Prop) :
    ZFSet.sep D (trivialPoset M).P ∈ M.carrier := by
  by_cases hD : D ZFSet.omega
  · have heq : ZFSet.sep D (trivialPoset M).P = {ZFSet.omega} := by
      apply ZFSet.ext
      intro z
      simp [trivialPoset]
      intro hz
      subst z
      exact hD
    rw [heq]
    simpa using M.pair_mem M.omega_mem M.omega_mem
  · have heq : ZFSet.sep D (trivialPoset M).P = ∅ := by
      apply ZFSet.ext
      intro z
      simp [trivialPoset]
      intro hz
      subst z
      exact hD
    rw [heq]
    exact empty_mem M

/-- Atomic equality Truth on the trivial poset, with its genuine generic filter. -/
theorem atomic_truth_eq_trivial (M : ZFCTransModel.{u})
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName (trivialPoset M) τ₁) (hN₂ : IsPName (trivialPoset M) τ₂) :
    (∃ p : ZFSet.{u}, p ∈ ({ZFSet.omega} : Set ZFSet.{u}) ∧
        forcesEq (trivialPoset M) p τ₁ τ₂) ↔
      valG ({ZFSet.omega} : Set ZFSet.{u}) τ₁ =
        valG ({ZFSet.omega} : Set ZFSet.{u}) τ₂ :=
  atomic_truth_eq (trivialPoset_generic M) (sep_trivialPoset_mem M) hM₁ hM₂ hN₁ hN₂

/-- Atomic membership Truth on the trivial poset, with its genuine generic filter. -/
theorem atomic_truth_mem_trivial (M : ZFCTransModel.{u})
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName (trivialPoset M) τ₁) (hN₂ : IsPName (trivialPoset M) τ₂) :
    (∃ p : ZFSet.{u}, p ∈ ({ZFSet.omega} : Set ZFSet.{u}) ∧
        forcesMem (trivialPoset M) p τ₁ τ₂) ↔
      valG ({ZFSet.omega} : Set ZFSet.{u}) τ₁ ∈
        valG ({ZFSet.omega} : Set ZFSet.{u}) τ₂ :=
  atomic_truth_mem (trivialPoset_generic M) (sep_trivialPoset_mem M) hM₁ hM₂ hN₁ hN₂

/-- Over the full ambient model, every external dense set is internal. -/
theorem atomic_truth_eq_full (ℙ : ForcingPoset fullZFCTransModel.{u})
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ₁ τ₂ : ZFSet.{u}} (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ τ₂) ↔ valG G τ₁ = valG G τ₂ :=
  atomic_truth_eq hG (fun _ => mem_fullZFCTransModel _)
    (mem_fullZFCTransModel _) (mem_fullZFCTransModel _) hN₁ hN₂

/-- Over the full ambient model, every external dense set is internal. -/
theorem atomic_truth_mem_full (ℙ : ForcingPoset fullZFCTransModel.{u})
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ₁ τ₂ : ZFSet.{u}} (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) ↔
      valG G τ₁ ∈ valG G τ₂ :=
  atomic_truth_mem hG (fun _ => mem_fullZFCTransModel _)
    (mem_fullZFCTransModel _) (mem_fullZFCTransModel _) hN₁ hN₂

end AtomicTruth
end ZFCForcingHL

namespace ZFCForcingHL
namespace AtomicTruth

open FirstOrder

universe u

/-- Internal names remain internal when a new bound name is appended. -/
theorem internalNames_snoc {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {n : ℕ} {xs : Fin n → ZFSet.{u}} {τ : ZFSet.{u}}
    (hxs : InternalNames ℙ xs) (hτM : τ ∈ M.carrier) (hN : IsPName ℙ τ) :
    InternalNames ℙ (Fin.snoc xs τ) := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa using And.intro hτM hN
  | cast j => simpa using hxs j

/-- Every generic filter on the one-condition poset is its singleton filter. -/
theorem generic_trivial_eq {M : ZFCTransModel.{u}} {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (trivialPoset M) G) :
    G = ({ZFSet.omega} : Set ZFSet.{u}) := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    have hpP := hG.subset hp
    have he : p = ZFSet.omega := by simpa [trivialPoset] using hpP
    simp [he]
  · intro hp
    have he : p = ZFSet.omega := by simpa using hp
    subst p
    exact hG.one_mem

/-- Truth on the genuine singleton generic of the trivial poset. -/
theorem truth_trivial (M : ZFCTransModel.{u}) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames (trivialPoset M) π → InternalNames (trivialPoset M) xs →
      ((∃ p : ZFSet.{u}, p ∈ ({ZFSet.omega} : Set ZFSet.{u}) ∧
        Forces (trivialPoset M) p φ π xs) ↔
        RealizeVal (trivialPoset M) ({ZFSet.omega} : Set ZFSet.{u}) φ π xs) := by
  intro k n φ
  induction φ with
  | falsum =>
      intro π xs _hπ _hxs
      simp [Forces, RealizeVal]
  | equal t₁ t₂ =>
      intro π xs hπ hxs
      unfold Forces RealizeVal
      exact atomic_truth_eq_trivial M
        (nameOfTerm_internal (trivialPoset M) hπ hxs t₁).1
        (nameOfTerm_internal (trivialPoset M) hπ hxs t₂).1
        (nameOfTerm_internal (trivialPoset M) hπ hxs t₁).2
        (nameOfTerm_internal (trivialPoset M) hπ hxs t₂).2
  | rel R ts =>
      cases R with
      | mem =>
          intro π xs hπ hxs
          unfold Forces RealizeVal
          exact atomic_truth_mem_trivial M
            (nameOfTerm_internal (trivialPoset M) hπ hxs (ts 0)).1
            (nameOfTerm_internal (trivialPoset M) hπ hxs (ts 1)).1
            (nameOfTerm_internal (trivialPoset M) hπ hxs (ts 0)).2
            (nameOfTerm_internal (trivialPoset M) hπ hxs (ts 1)).2
  | imp φ ψ ihφ ihψ =>
      intro π xs hπ hxs
      unfold Forces RealizeVal
      constructor
      · rintro ⟨p, hp, himp⟩ hφ
        obtain ⟨q, hq, hqφ⟩ := (ihφ π xs hπ hxs).mpr hφ
        have hpP : p ∈ (trivialPoset M).P := by
          have : p = ZFSet.omega := by simpa using hp
          subst p
          exact (trivialPoset M).one_mem
        have hqP : q ∈ (trivialPoset M).P := by
          have : q = ZFSet.omega := by simpa using hq
          subst q
          exact (trivialPoset M).one_mem
        have hqp : (trivialPoset M).le q p := by
          have hqe : q = ZFSet.omega := by simpa using hq
          have hpe : p = ZFSet.omega := by simpa using hp
          subst q
          subst p
          exact (trivialPoset M).le_refl' (trivialPoset M).one_mem
        exact (ihψ π xs hπ hxs).mp
          ⟨q, hq, himp q hqP hqp hqφ⟩
      · intro hsem
        refine ⟨ZFSet.omega, by simp, ?_⟩
        intro q hqP _hqp hqφ
        have hqG : q ∈ ({ZFSet.omega} : Set ZFSet.{u}) := by
          have hqe : q = ZFSet.omega := by simpa [trivialPoset] using hqP
          simp [hqe]
        have hφ : RealizeVal (trivialPoset M) ({ZFSet.omega} : Set ZFSet.{u}) φ π xs :=
          (ihφ π xs hπ hxs).mp ⟨q, hqG, hqφ⟩
        obtain ⟨r, hrG, hrψ⟩ := (ihψ π xs hπ hxs).mpr (hsem hφ)
        have hre : r = ZFSet.omega := by simpa using hrG
        have hqe : q = ZFSet.omega := by simpa [trivialPoset] using hqP
        simpa [hre, hqe] using hrψ
  | all φ ih =>
      intro π xs hπ hxs
      unfold Forces RealizeVal
      constructor
      · rintro ⟨p, hp, hall⟩ τ hτM hτN
        exact (ih π (Fin.snoc xs τ) hπ (internalNames_snoc hxs hτM hτN)).mp
          ⟨p, hp, hall τ hτM hτN⟩
      · intro hsem
        refine ⟨ZFSet.omega, by simp, ?_⟩
        intro τ hτM hτN
        have hval := hsem τ hτM hτN
        obtain ⟨q, hqG, hqφ⟩ :=
          (ih π (Fin.snoc xs τ) hπ (internalNames_snoc hxs hτM hτN)).mpr hval
        have hqe : q = ZFSet.omega := by simpa using hqG
        simpa [hqe] using hqφ

/-- A fully non-vacuous positive control for the Forcing Theorem interface. -/
theorem forcingTheoremHolds_trivial (M : ZFCTransModel.{u}) :
    ForcingTheoremHolds (trivialPoset M) where
  truth := by
    intro G hG k n φ π xs hπ hxs
    rw [generic_trivial_eq hG]
    exact truth_trivial M φ π xs hπ hxs
  definability := by
    intro _k n φ π xs _hπ _hxs
    exact sep_trivialPoset_mem M _

#print axioms forcingTheoremHolds_trivial

end AtomicTruth
end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- Joint positive control for A and B with an actual generic filter. -/
theorem joint_trivialFull_positive_control :
    ForcingTheoremHolds (trivialPoset fullZFCTransModel.{u}) ∧
      PNameGenericExtension (trivialPoset fullZFCTransModel.{u})
        ({ZFSet.omega} : Set ZFSet.{u}) :=
  ⟨AtomicTruth.forcingTheoremHolds_trivial fullZFCTransModel,
    trivialFullPNameGenericExtension⟩

#print axioms joint_trivialFull_positive_control

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- The bounded input variable is an ordered pair whose first coordinate is
the bounded output variable. -/
def firstCoordinate : setLanguage.BoundedFormula (Fin 0) 2 :=
  (isKPair (lift (bvar (0 : Fin 2))) (lift (bvar (1 : Fin 2)))
    (newVar 2)).ex

end SetFormula

section FirstCoordinate

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem binaryRealize_firstCoordinate (e x : M.carrier) :
    BinaryRealize M.carrier SetFormula.firstCoordinate (fun i => Fin.elim0 i) e x ↔
      ∃ p : M.carrier, e.1 = ZFSet.pair x.1 p.1 := by
  change (SetFormula.firstCoordinate.Realize (fun i => Fin.elim0 i) ![e, x] ↔ _)
  rw [SetFormula.firstCoordinate, FirstOrder.Language.BoundedFormula.realize_ex]
  constructor
  · rintro ⟨p, hp⟩
    rw [SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem] at hp
    refine ⟨p, ?_⟩
    simpa only [SetFormula.realize_lift, SetFormula.realize_bvar,
      SetFormula.realize_newVar, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hp
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rw [SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
    simpa only [SetFormula.realize_lift, SetFormula.realize_bvar,
      SetFormula.realize_newVar, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hp

end FirstCoordinate

theorem pName_firstCoordinate_functional {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) (e : M.carrier) (he : e.1 ∈ τ) :
    ∃! y : M.carrier,
      BinaryRealize M.carrier SetFormula.firstCoordinate (fun i => Fin.elim0 i) e y := by
  obtain ⟨σ, p, _hpP, heq, _hσ⟩ := IsPName.iff.mp hN e.1 he
  have hσp : σ ∈ M.carrier ∧ p ∈ M.carrier :=
    mem_carrier_of_pair_mem hτ (heq ▸ he)
  refine ⟨⟨σ, hσp.1⟩, ?_, ?_⟩
  · apply (binaryRealize_firstCoordinate M e ⟨σ, hσp.1⟩).mpr
    exact ⟨⟨p, hσp.2⟩, heq⟩
  · intro y hy
    obtain ⟨q, hq⟩ := (binaryRealize_firstCoordinate M e y).mp hy
    apply Subtype.ext
    have hpairs : ZFSet.pair y.1 q.1 = ZFSet.pair σ p := hq.symm.trans heq
    exact (ZFSet.pair_inj.mp hpairs).1

/-- The internal set of first coordinates of entries of a hereditary name. -/
noncomputable def pNameDomain {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (τ : ZFSet.{u}) (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ) : ZFSet.{u} :=
  Classical.choose (M.replacement SetFormula.firstCoordinate (fun i => Fin.elim0 i) hτ
    (pName_firstCoordinate_functional hτ hN))

theorem pNameDomain_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ) :
    pNameDomain τ hτ hN ∈ M.carrier :=
  (Classical.choose_spec (M.replacement SetFormula.firstCoordinate (fun i => Fin.elim0 i) hτ
    (pName_firstCoordinate_functional hτ hN))).1

theorem mem_pNameDomain {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ) (x : M.carrier) :
    x.1 ∈ pNameDomain τ hτ hN ↔ ∃ p : M.carrier, ZFSet.pair x.1 p.1 ∈ τ := by
  let spec := (Classical.choose_spec (M.replacement SetFormula.firstCoordinate
    (fun i => Fin.elim0 i) hτ (pName_firstCoordinate_functional hτ hN))).2 x
  change x.1 ∈ Classical.choose (M.replacement SetFormula.firstCoordinate
    (fun i => Fin.elim0 i) hτ (pName_firstCoordinate_functional hτ hN)) ↔ _
  rw [spec]
  constructor
  · rintro ⟨e, he, hex⟩
    obtain ⟨p, hp⟩ := (binaryRealize_firstCoordinate M e x).mp hex
    exact ⟨p, hp ▸ he⟩
  · rintro ⟨p, hp⟩
    have hpairM : ZFSet.pair x.1 p.1 ∈ M.carrier := M.transitive hτ hp
    refine ⟨⟨ZFSet.pair x.1 p.1, hpairM⟩, hp, ?_⟩
    exact (binaryRealize_firstCoordinate M _ x).mpr ⟨p, rfl⟩

theorem isPName_of_mem_pNameDomain {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ σ : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ)
    (hσM : σ ∈ M.carrier) (hσ : σ ∈ pNameDomain τ hτ hN) : IsPName ℙ σ := by
  obtain ⟨p, hp⟩ := (mem_pNameDomain hτ hN ⟨σ, hσM⟩).mp hσ
  exact IsPName.of_pair_mem hN hp

theorem mem_pNameDomain_of_pair_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ σ p : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ)
    (hp : ZFSet.pair σ p ∈ τ) : σ ∈ pNameDomain τ hτ hN := by
  have hσp := mem_carrier_of_pair_mem hτ hp
  exact (mem_pNameDomain hτ hN ⟨σ, hσp.1⟩).mpr ⟨⟨p, hσp.2⟩, hp⟩

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- `z` is an ordered pair with first component in parameter `0` and second
component in parameter `1`. -/
def productPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  (((mem (bvar (1 : Fin 3)) (param (0 : Fin 2))) ⊓
    (mem (bvar (2 : Fin 3)) (param (1 : Fin 2)))) ⊓
    isKPair (bvar (0 : Fin 3)) (bvar 1) (bvar 2)).ex.ex

end SetFormula

section InternalProduct

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem unaryRealize_productPredicate {a c : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hc : c ∈ M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier SetFormula.productPredicate ![⟨a, ha⟩, ⟨c, hc⟩] z ↔
      ∃ x : M.carrier, ∃ y : M.carrier,
        x.1 ∈ a ∧ y.1 ∈ c ∧ z.1 = ZFSet.pair x.1 y.1 := by
  change (SetFormula.productPredicate.Realize ![⟨a, ha⟩, ⟨c, hc⟩] ![z] ↔ _)
  rw [SetFormula.productPredicate]
  simp_rw [FirstOrder.Language.BoundedFormula.realize_ex]
  constructor
  · rintro ⟨x, y, hxy⟩
    rw [FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_inf,
      SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem] at hxy
    refine ⟨x, y, ?_, ?_, ?_⟩
    · have h := (SetFormula.realize_mem _ _).mp hxy.1.1
      simpa using h
    · have h := (SetFormula.realize_mem _ _).mp hxy.1.2
      simpa using h
    · simpa using hxy.2
  · rintro ⟨x, y, hxa, hyc, hz⟩
    refine ⟨x, y, ?_⟩
    rw [FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_inf,
      SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply (SetFormula.realize_mem _ _).mpr
      simpa using hxa
    · apply (SetFormula.realize_mem _ _).mpr
      simpa using hyc
    · simpa using hz

/-- An internal cartesian product, obtained by separation from `pairBound`. -/
noncomputable def internalProd {a c : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hc : c ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.productPredicate ![⟨a, ha⟩, ⟨c, hc⟩]
    (pairBound_mem M ha hc))

theorem internalProd_mem {a c : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hc : c ∈ M.carrier) : internalProd M ha hc ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem SetFormula.productPredicate ![⟨a, ha⟩, ⟨c, hc⟩]
    (pairBound_mem M ha hc))).1

theorem mem_internalProd {a c z : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hc : c ∈ M.carrier) : z ∈ internalProd M ha hc ↔ z ∈ ZFSet.prod a c := by
  let spec := (Classical.choose_spec (M.sep_mem SetFormula.productPredicate
    ![⟨a, ha⟩, ⟨c, hc⟩] (pairBound_mem M ha hc))).2
  have hmem := mem_of_separation_ambient M (internalProd_mem M ha hc) spec z
  rw [hmem]
  constructor
  · rintro ⟨hzM, _hzBound, hz⟩
    obtain ⟨x, y, hxa, hyc, heq⟩ := (unaryRealize_productPredicate M ha hc ⟨z, hzM⟩).mp hz
    exact ZFSet.mem_prod.mpr ⟨x.1, hxa, y.1, hyc, heq⟩
  · intro hz
    obtain ⟨x, hxa, y, hyc, rfl⟩ := ZFSet.mem_prod.mp hz
    have hxM : x ∈ M.carrier := M.transitive ha hxa
    have hyM : y ∈ M.carrier := M.transitive hc hyc
    have hpairM : ZFSet.pair x y ∈ M.carrier := pair_mem_pair M hxM hyM
    refine ⟨hpairM, pair_mem_pairBound M ha hc hxa hyc, ?_⟩
    exact (unaryRealize_productPredicate M ha hc ⟨ZFSet.pair x y, hpairM⟩).mpr
      ⟨⟨x, hxM⟩, ⟨y, hyM⟩, hxa, hyc, rfl⟩

end InternalProduct

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- The distinguished bounded name belongs to parameter `j`. -/
def memBoundParam {k : ℕ} (j : Fin k) : setLanguage.BoundedFormula (Fin k) 1 :=
  mem (bvar (0 : Fin 1)) (param j)

/-- The distinguished bounded name is a subset of parameter `j`. -/
def subsetBoundParam {k : ℕ} (j : Fin k) : setLanguage.BoundedFormula (Fin k) 1 :=
  ((mem (newVar 1) (lift (bvar (0 : Fin 1)))).imp
    (mem (newVar 1) (lift (param (n := 1) j)))).all

end SetFormula

/-- Pairs `⟨σ,p⟩` where `σ` ranges over `D` and `p` forces the formula at `σ`. -/
def forcingPairs {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) {k : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) 1) (π : Fin k → ZFSet.{u})
    (D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ σ p : ZFSet.{u}, σ ∈ D ∧ p ∈ ℙ.P ∧
    z = ZFSet.pair σ p ∧ Forces ℙ p φ π ![σ]) (ZFSet.prod D ℙ.P)

@[simp] theorem pair_mem_forcingPairs {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 1} {π : Fin k → ZFSet.{u}}
    {D σ p : ZFSet.{u}} :
    ZFSet.pair σ p ∈ forcingPairs ℙ φ π D ↔
      σ ∈ D ∧ p ∈ ℙ.P ∧ Forces ℙ p φ π ![σ] := by
  rw [forcingPairs, ZFSet.mem_sep]
  constructor
  · rintro ⟨_hz, σ', p', hσ', hp', heq, hF⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hσ', hp', hF⟩
  · rintro ⟨hσ, hp, hF⟩
    exact ⟨ZFSet.mem_prod.mpr ⟨σ, hσ, p, hp, rfl⟩, σ, p, hσ, hp, rfl, hF⟩

theorem isPName_forcingPairs {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 1} {π : Fin k → ZFSet.{u}}
    {D : ZFSet.{u}} (hD : ∀ σ ∈ D, IsPName ℙ σ) :
    IsPName ℙ (forcingPairs ℙ φ π D) := by
  apply IsPName.intro
  intro z hz
  rw [forcingPairs, ZFSet.mem_sep] at hz
  obtain ⟨hzprod, σ, p, hσ, hp, rfl, _hF⟩ := hz
  exact ⟨σ, p, hp, rfl, hD σ hσ⟩

theorem mem_valG_forcingPairs {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) {k : ℕ}
    {φ : setLanguage.BoundedFormula (Fin k) 1} {π : Fin k → ZFSet.{u}}
    {D x : ZFSet.{u}} :
    x ∈ valG G (forcingPairs ℙ φ π D) ↔
      ∃ σ p : ZFSet.{u}, σ ∈ D ∧ p ∈ G ∧ Forces ℙ p φ π ![σ] ∧ x = valG G σ := by
  rw [mem_valG]
  constructor
  · rintro ⟨σ, p, hp, hpG, rfl⟩
    obtain ⟨hσ, _hpP, hF⟩ := pair_mem_forcingPairs.mp hp
    exact ⟨σ, p, hσ, hpG, hF, rfl⟩
  · rintro ⟨σ, p, hσ, hpG, hF, rfl⟩
    exact ⟨σ, p, pair_mem_forcingPairs.mpr ⟨hσ, hG.subset hpG, hF⟩, hpG, rfl⟩

/-- Uniform internality of forcing pairs, the strengthening of fibre-wise
`ForcingTheoremHolds.definability` needed by the standard name constructions. -/
def UniformForcingDefinability {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 1) (π : Fin k → ZFSet.{u})
    (D : ZFSet.{u}), InternalNames ℙ π → D ∈ M.carrier →
    (∀ σ ∈ D, σ ∈ M.carrier ∧ IsPName ℙ σ) → forcingPairs ℙ φ π D ∈ M.carrier

section ForcingPairSemantics

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

@[simp] theorem realizeVal_memBoundParam {k : ℕ} (j : Fin k)
    (π : Fin k → ZFSet.{u}) (σ : ZFSet.{u}) :
    RealizeVal ℙ G (SetFormula.memBoundParam j) π ![σ] ↔
      valG G σ ∈ valG G (π j) := by
  simp [RealizeVal, SetFormula.memBoundParam, SetFormula.mem, SetFormula.param,
    SetFormula.bvar, nameOfTerm, FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula]

@[simp] theorem realizeVal_subsetBoundParam {k : ℕ} (j : Fin k)
    (π : Fin k → ZFSet.{u}) (σ : ZFSet.{u}) :
    RealizeVal ℙ G (SetFormula.subsetBoundParam j) π ![σ] ↔
      ∀ ρ : ZFSet.{u}, ρ ∈ M.carrier → IsPName ℙ ρ →
        (valG G ρ ∈ valG G σ → valG G ρ ∈ valG G (π j)) := by
  simp [RealizeVal, SetFormula.subsetBoundParam, SetFormula.mem, SetFormula.param,
    SetFormula.newVar, SetFormula.lift, SetFormula.bvar, nameOfTerm,
    FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula]

end ForcingPairSemantics

/-- A nice name for the intersection of the value of `η` with elements named by `D`. -/
def niceMemName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (η D : ZFSet.{u}) : ZFSet.{u} :=
  forcingPairs ℙ (SetFormula.memBoundParam (0 : Fin 1)) ![η] D

/-- A name for all candidate subsets of `τ` in `S`. -/
def powerName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (τ S : ZFSet.{u}) : ZFSet.{u} :=
  forcingPairs ℙ (SetFormula.subsetBoundParam (0 : Fin 1)) ![τ] S

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

section NiceNames

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

theorem pNameDomain_names {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) :
    ∀ σ ∈ pNameDomain τ hτ hN, σ ∈ M.carrier ∧ IsPName ℙ σ := by
  intro σ hσ
  have hσM : σ ∈ M.carrier := M.transitive (pNameDomain_mem hτ hN) hσ
  exact ⟨hσM, isPName_of_mem_pNameDomain hτ hN hσM hσ⟩

theorem pNameDomain_covers_val {τ z : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) (hz : z ∈ valG G τ) :
    ∃ σ ∈ pNameDomain τ hτ hN, z = valG G σ := by
  obtain ⟨σ, p, hp, _hpG, rfl⟩ := mem_valG.mp hz
  exact ⟨σ, mem_pNameDomain_of_pair_mem hτ hN hp, rfl⟩

theorem valG_niceMemName (H : ForcingTheoremHolds ℙ) (hG : IsMGenericFilter ℙ G)
    {τ η D : ZFSet.{u}} (hηM : η ∈ M.carrier) (hηN : IsPName ℙ η)
    (hD : ∀ σ ∈ D, σ ∈ M.carrier ∧ IsPName ℙ σ)
    (hsub : valG G η ⊆ valG G τ)
    (hcover : ∀ z ∈ valG G τ, ∃ σ ∈ D, z = valG G σ) :
    valG G (niceMemName ℙ η D) = valG G η := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨σ, p, hσ, hpG, hF, rfl⟩ := (mem_valG_forcingPairs hG).mp hz
    have hπ : InternalNames ℙ ![η] := by
      intro i
      fin_cases i
      exact ⟨hηM, hηN⟩
    have hxs : InternalNames ℙ ![σ] := by
      intro i
      fin_cases i
      exact hD σ hσ
    have hr := (H.truth hG (SetFormula.memBoundParam (0 : Fin 1)) ![η] ![σ] hπ hxs).mp
      ⟨p, hpG, hF⟩
    exact (realizeVal_memBoundParam (0 : Fin 1) ![η] σ).mp hr
  · intro hz
    obtain ⟨σ, hσ, hzσ⟩ := hcover z (hsub hz)
    have hπ : InternalNames ℙ ![η] := by
      intro i
      fin_cases i
      exact ⟨hηM, hηN⟩
    have hxs : InternalNames ℙ ![σ] := by
      intro i
      fin_cases i
      exact hD σ hσ
    have hr : RealizeVal ℙ G (SetFormula.memBoundParam (0 : Fin 1)) ![η] ![σ] :=
      (realizeVal_memBoundParam (0 : Fin 1) ![η] σ).mpr (by rwa [← hzσ])
    obtain ⟨p, hpG, hF⟩ :=
      (H.truth hG (SetFormula.memBoundParam (0 : Fin 1)) ![η] ![σ] hπ hxs).mpr hr
    exact (mem_valG_forcingPairs hG).mpr ⟨σ, p, hσ, hpG, hF, hzσ⟩

theorem niceMemName_mem (U : UniformForcingDefinability ℙ) {η D : ZFSet.{u}}
    (hηM : η ∈ M.carrier) (hηN : IsPName ℙ η) (hDM : D ∈ M.carrier)
    (hD : ∀ σ ∈ D, σ ∈ M.carrier ∧ IsPName ℙ σ) :
    niceMemName ℙ η D ∈ M.carrier := by
  apply U (SetFormula.memBoundParam (0 : Fin 1)) ![η] D
  · intro i
    fin_cases i
    exact ⟨hηM, hηN⟩
  · exact hDM
  · exact hD

/-- Internal names which are subsets of `dom τ × ℙ`. -/
noncomputable def candidateSubsets {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) : ZFSet.{u} :=
  internalPowerset M
    (internalProd M (pNameDomain_mem hτ hN) ℙ.P_mem)
    (internalProd_mem M (pNameDomain_mem hτ hN) ℙ.P_mem)

theorem mem_candidateSubsets {τ σ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) :
    σ ∈ candidateSubsets hτ hN ↔ σ ∈ M.carrier ∧
      σ ⊆ ZFSet.prod (pNameDomain τ hτ hN) ℙ.P := by
  rw [candidateSubsets, mem_internalPowerset]
  constructor
  · rintro ⟨hσM, hσ⟩
    refine ⟨hσM, ?_⟩
    intro z hz
    exact (mem_internalProd M (pNameDomain_mem hτ hN) ℙ.P_mem).mp (hσ hz)
  · rintro ⟨hσM, hσ⟩
    refine ⟨hσM, ?_⟩
    intro z hz
    exact (mem_internalProd M (pNameDomain_mem hτ hN) ℙ.P_mem).mpr (hσ hz)

theorem candidateSubsets_mem {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) : candidateSubsets hτ hN ∈ M.carrier :=
  internalPowerset_mem M (internalProd_mem M (pNameDomain_mem hτ hN) ℙ.P_mem)

theorem candidateSubsets_names {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) :
    ∀ σ ∈ candidateSubsets hτ hN, σ ∈ M.carrier ∧ IsPName ℙ σ := by
  intro σ hσ
  obtain ⟨hσM, hσsub⟩ := (mem_candidateSubsets hτ hN).mp hσ
  refine ⟨hσM, IsPName.intro ?_⟩
  intro z hz
  obtain ⟨ρ, hρ, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hσsub hz)
  have hρM : ρ ∈ M.carrier := M.transitive (pNameDomain_mem hτ hN) hρ
  exact ⟨ρ, p, hp, rfl, isPName_of_mem_pNameDomain hτ hN hρM hρ⟩

theorem niceMemName_mem_candidateSubsets (U : UniformForcingDefinability ℙ)
    {τ η : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ)
    (hηM : η ∈ M.carrier) (hηN : IsPName ℙ η) :
    niceMemName ℙ η (pNameDomain τ hτ hN) ∈ candidateSubsets hτ hN := by
  apply (mem_candidateSubsets hτ hN).mpr
  refine ⟨niceMemName_mem U hηM hηN (pNameDomain_mem hτ hN)
    (pNameDomain_names hτ hN), ?_⟩
  intro z hz
  rw [niceMemName, forcingPairs, ZFSet.mem_sep] at hz
  exact hz.1

theorem powerName_mem (U : UniformForcingDefinability ℙ) {τ : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) (hN : IsPName ℙ τ) :
    powerName ℙ τ (candidateSubsets hτ hN) ∈ M.carrier := by
  apply U (SetFormula.subsetBoundParam (0 : Fin 1)) ![τ] (candidateSubsets hτ hN)
  · intro i
    fin_cases i
    exact ⟨hτ, hN⟩
  · exact candidateSubsets_mem hτ hN
  · exact candidateSubsets_names hτ hN

end NiceNames

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- The power-set field of a generic extension, from Truth and uniform ground
internality of the two relevant forcing-pair sets. -/
theorem powerset_mem_mgCarrier_of_uniform {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (U : UniformForcingDefinability ℙ) (hG : IsMGenericFilter ℙ G)
    {x : ZFSet.{u}} (hx : x ∈ mgCarrier ℙ G) :
    ∃ p ∈ mgCarrier ℙ G, ∀ z : ZFSet.{u},
      z ∈ p ↔ z ∈ mgCarrier ℙ G ∧ z ⊆ x := by
  obtain ⟨τ, hτ, hN, rfl⟩ := hx
  have hpowerN : IsPName ℙ (powerName ℙ τ (candidateSubsets hτ hN)) :=
    isPName_forcingPairs (fun σ hσ => (candidateSubsets_names hτ hN σ hσ).2)
  refine ⟨valG G (powerName ℙ τ (candidateSubsets hτ hN)),
    val_mem_mgCarrier (powerName_mem U hτ hN) hpowerN, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨σ, p, hσ, hpG, hF, rfl⟩ := (mem_valG_forcingPairs hG).mp hz
    have hσdata := candidateSubsets_names hτ hN σ hσ
    have hσMG : valG G σ ∈ mgCarrier ℙ G := val_mem_mgCarrier hσdata.1 hσdata.2
    refine ⟨hσMG, ?_⟩
    intro y hy
    have hyMG : y ∈ mgCarrier ℙ G := mgCarrier_transitive hσMG hy
    obtain ⟨ρ, hρM, hρN, rfl⟩ := hyMG
    have hπ : InternalNames ℙ ![τ] := by
      intro i
      fin_cases i
      exact ⟨hτ, hN⟩
    have hxs : InternalNames ℙ ![σ] := by
      intro i
      fin_cases i
      exact hσdata
    have hr := (H.truth hG (SetFormula.subsetBoundParam (0 : Fin 1)) ![τ] ![σ]
      hπ hxs).mp ⟨p, hpG, hF⟩
    exact (realizeVal_subsetBoundParam (0 : Fin 1) ![τ] σ).mp hr ρ hρM hρN hy
  · rintro ⟨hzMG, hzsub⟩
    obtain ⟨η, hηM, hηN, rfl⟩ := hzMG
    let nice := niceMemName ℙ η (pNameDomain τ hτ hN)
    have hniceval : valG G nice = valG G η := by
      apply valG_niceMemName H hG hηM hηN (pNameDomain_names hτ hN) hzsub
      intro y hy
      exact pNameDomain_covers_val hτ hN hy
    have hniceS : nice ∈ candidateSubsets hτ hN :=
      niceMemName_mem_candidateSubsets U hτ hN hηM hηN
    have hniceData := candidateSubsets_names hτ hN nice hniceS
    have hπ : InternalNames ℙ ![τ] := by
      intro i
      fin_cases i
      exact ⟨hτ, hN⟩
    have hxs : InternalNames ℙ ![nice] := by
      intro i
      fin_cases i
      exact hniceData
    have hr : RealizeVal ℙ G (SetFormula.subsetBoundParam (0 : Fin 1)) ![τ] ![nice] :=
      (realizeVal_subsetBoundParam (0 : Fin 1) ![τ] nice).mpr (by
        intro ρ hρM hρN hρ
        rw [hniceval] at hρ
        exact hzsub hρ)
    obtain ⟨p, hpG, hF⟩ :=
      (H.truth hG (SetFormula.subsetBoundParam (0 : Fin 1)) ![τ] ![nice]
        hπ hxs).mpr hr
    exact (mem_valG_forcingPairs hG).mpr ⟨nice, p, hniceS, hpG, hF, hniceval.symm⟩

end ZFCForcingHL

#print axioms ZFCForcingHL.powerset_mem_mgCarrier_of_uniform

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Auxiliary formula for the union name.  The parameters are `τ` and the
order graph.  Besides the distinguished variable `z`, the variables are
`ρ,r,σ,p,q,w₁,w₂,w₃,w₄`. -/
def unionBody : setLanguage.BoundedFormula (Fin 2) 10 :=
  isKPair (bvar 0) (bvar 1) (bvar 2) ⊓
    (isKPair (bvar 6) (bvar 3) (bvar 4) ⊓ mem (bvar 6) (param 0) ⊓
      (isKPair (bvar 7) (bvar 1) (bvar 5) ⊓ mem (bvar 7) (bvar 3) ⊓
        (isKPair (bvar 8) (bvar 2) (bvar 4) ⊓ mem (bvar 8) (param 1) ⊓
          (isKPair (bvar 9) (bvar 2) (bvar 5) ⊓ mem (bvar 9) (param 1)))))

/-- `z = ⟨ρ,r⟩`, where `r` simultaneously refines an outer condition `p`
and an inner condition `q`. -/
def unionPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  unionBody.ex.ex.ex.ex.ex.ex.ex.ex.ex

end SetFormula

/-- Five iterated unions contain every first component of a name nested
below a first component of `τ`. -/
def unionNameBound (τ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion τ))))

theorem unionNameBound_mem (M : ZFCTransModel.{u}) {τ : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) : unionNameBound τ ∈ M.carrier := by
  exact M.union_mem (M.union_mem (M.union_mem (M.union_mem (M.union_mem hτ))))

theorem mem_unionNameBound {τ σ p ρ q : ZFSet.{u}}
    (houter : ZFSet.pair σ p ∈ τ) (hinner : ZFSet.pair ρ q ∈ σ) :
    ρ ∈ unionNameBound τ := by
  have h1 : ({σ} : ZFSet.{u}) ∈ ZFSet.sUnion τ :=
    ZFSet.mem_sUnion.mpr ⟨ZFSet.pair σ p, houter, by simp [ZFSet.pair]⟩
  have h2 : σ ∈ ZFSet.sUnion (ZFSet.sUnion τ) :=
    ZFSet.mem_sUnion.mpr ⟨{σ}, h1, by simp⟩
  have h3 : ZFSet.pair ρ q ∈ ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion τ)) :=
    ZFSet.mem_sUnion.mpr ⟨σ, h2, hinner⟩
  have h4 : ({ρ} : ZFSet.{u}) ∈
      ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion τ))) :=
    ZFSet.mem_sUnion.mpr ⟨ZFSet.pair ρ q, h3, by simp [ZFSet.pair]⟩
  exact ZFSet.mem_sUnion.mpr ⟨{ρ}, h4, by simp⟩

/-- The standard union name, bounded by pairs from the fifth iterated union
and the poset. -/
noncomputable def unionName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (τ : ZFSet.{u}) (hτ : τ ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.unionPredicate
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
    (pairBound_mem M (a := unionNameBound τ) (unionNameBound_mem M hτ) ℙ.P_mem))

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem unaryRealize_unionPredicate (M : ZFCTransModel.{u})
    (params : Fin 2 → M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier unionPredicate params z ↔
      ∃ ρ r σ p q w₁ w₂ w₃ w₄ : M.carrier,
        z.1 = ZFSet.pair ρ.1 r.1 ∧
        w₁.1 = ZFSet.pair σ.1 p.1 ∧ w₁.1 ∈ (params 0).1 ∧
        w₂.1 = ZFSet.pair ρ.1 q.1 ∧ w₂.1 ∈ σ.1 ∧
        w₃.1 = ZFSet.pair r.1 p.1 ∧ w₃.1 ∈ (params 1).1 ∧
        w₄.1 = ZFSet.pair r.1 q.1 ∧ w₄.1 ∈ (params 1).1 := by
  let _ := carrierStructure M.carrier
  change (unionPredicate.Realize params ![z] ↔ _)
  simp [unionPredicate, unionBody, FirstOrder.Language.BoundedFormula.realize_ex,
    realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
      (hpair := M.pair_mem)]
  all_goals aesop (config := { maxRuleApplications := 1000 })

end SetFormula

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

theorem unionName_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (τ : ZFSet.{u}) (hτ : τ ∈ M.carrier) : unionName ℙ τ hτ ∈ M.carrier := by
  unfold unionName
  exact (Classical.choose_spec (M.sep_mem SetFormula.unionPredicate
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
    (pairBound_mem M (a := unionNameBound τ) (unionNameBound_mem M hτ) ℙ.P_mem))).1

set_option maxHeartbeats 1000000 in
theorem mem_unionName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) {z : ZFSet.{u}} :
    z ∈ unionName ℙ τ hτ ↔
      ∃ ρ r σ p q : ZFSet.{u}, z = ZFSet.pair ρ r ∧
        ZFSet.pair σ p ∈ τ ∧ ZFSet.pair ρ q ∈ σ ∧ ℙ.le r p ∧ ℙ.le r q := by
  let params : Fin 2 → M.carrier := ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
  let B := pairBound M (unionNameBound τ) ℙ.P (unionNameBound_mem M hτ) ℙ.P_mem
  have hB : B ∈ M.carrier := pairBound_mem M (unionNameBound_mem M hτ) ℙ.P_mem
  have hspec : ∀ w : M.carrier, w.1 ∈ unionName ℙ τ hτ ↔
      w.1 ∈ B ∧ UnaryRealize M.carrier SetFormula.unionPredicate params w := by
    exact (Classical.choose_spec (M.sep_mem SetFormula.unionPredicate params hB)).2
  constructor
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive (unionName_mem ℙ τ hτ) hz
    obtain ⟨hzB, hform⟩ := (hspec ⟨z, hzM⟩).mp hz
    rw [SetFormula.unaryRealize_unionPredicate] at hform
    obtain ⟨ρ, r, σ, p, q, w₁, w₂, w₃, w₄, hzpair, hw₁, hw₁τ,
      hw₂, hw₂σ, hw₃, hw₃le, hw₄, hw₄le⟩ := hform
    refine ⟨ρ.1, r.1, σ.1, p.1, q.1, hzpair, ?_, ?_, ?_, ?_⟩
    · rwa [← hw₁]
    · rwa [← hw₂]
    · change ZFSet.pair r.1 p.1 ∈ ℙ.leGraph
      rw [← hw₃]
      exact hw₃le
    · change ZFSet.pair r.1 q.1 ∈ ℙ.leGraph
      rw [← hw₄]
      exact hw₄le
  · rintro ⟨ρ, r, σ, p, q, rfl, houter, hinner, hrp, hrq⟩
    have hσpM := mem_carrier_of_pair_mem (M := M) hτ houter
    have hρqM := mem_carrier_of_pair_mem (M := M) hσpM.1 hinner
    have hrP : r ∈ ℙ.P := ℙ.le_left hrp
    have hrM : r ∈ M.carrier := ℙ.mem_carrier hrP
    have hpairM : ZFSet.pair ρ r ∈ M.carrier := pair_mem_pair M hρqM.1 hrM
    have hρA : ρ ∈ unionNameBound τ := mem_unionNameBound houter hinner
    have hzB : ZFSet.pair ρ r ∈ B :=
      pair_mem_pairBound M (unionNameBound_mem M hτ) ℙ.P_mem hρA hrP
    apply (hspec ⟨ZFSet.pair ρ r, hpairM⟩).mpr
    refine ⟨hzB, ?_⟩
    rw [SetFormula.unaryRealize_unionPredicate]
    refine ⟨⟨ρ, hρqM.1⟩, ⟨r, hrM⟩, ⟨σ, hσpM.1⟩, ⟨p, hσpM.2⟩,
      ⟨q, hρqM.2⟩, ⟨ZFSet.pair σ p, pair_mem_pair M hσpM.1 hσpM.2⟩,
      ⟨ZFSet.pair ρ q, pair_mem_pair M hρqM.1 hρqM.2⟩,
      ⟨ZFSet.pair r p, pair_mem_pair M hrM hσpM.2⟩,
      ⟨ZFSet.pair r q, pair_mem_pair M hrM hρqM.2⟩, rfl, rfl, ?_,
      rfl, hinner, rfl, hrp, rfl, hrq⟩
    simpa [params] using houter

end ZFCForcingHL

namespace ZFCForcingHL

universe u

theorem isPName_unionName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    IsPName ℙ (unionName ℙ τ hτ) := by
  apply IsPName.intro
  intro z hz
  obtain ⟨ρ, r, σ, p, q, rfl, houter, hinner, hrp, _hrq⟩ :=
    (mem_unionName hτ).mp hz
  exact ⟨ρ, r, ℙ.le_left hrp, rfl,
    IsPName.of_pair_mem (IsPName.of_pair_mem hτN houter) hinner⟩

/-- The standard union name evaluates to the union of the value of `τ`. -/
theorem valG_unionName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) :
    valG G (unionName ℙ τ hτ) = ZFSet.sUnion (valG G τ) := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ, r, hρr, hrG, rfl⟩ := mem_valG.mp hx
    obtain ⟨ρ', r', σ, p, q, he, houter, hinner, hrp, hrq⟩ :=
      (mem_unionName hτ).mp hρr
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    apply ZFSet.mem_sUnion.mpr
    refine ⟨valG G σ, ?_, ?_⟩
    · exact mem_valG.mpr ⟨σ, p, houter,
        hG.upward hrG (ℙ.le_right hrp) hrp, rfl⟩
    · exact mem_valG.mpr ⟨ρ, q, hinner,
        hG.upward hrG (ℙ.le_right hrq) hrq, rfl⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨σ, p, houter, hpG, rfl⟩ := mem_valG.mp ha
    obtain ⟨ρ, q, hinner, hqG, rfl⟩ := mem_valG.mp hxa
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    exact mem_valG.mpr ⟨ρ, r, (mem_unionName hτ).mpr
      ⟨ρ, r, σ, p, q, rfl, houter, hinner, hrp, hrq⟩, hrG, rfl⟩

/-- Union closure of every generic name extension. -/
theorem union_mem_mgCarrier {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {a : ZFSet.{u}} (ha : a ∈ mgCarrier ℙ G) :
    ZFSet.sUnion a ∈ mgCarrier ℙ G := by
  obtain ⟨τ, hτ, hτN, rfl⟩ := ha
  rw [← valG_unionName hG hτ]
  exact val_mem_mgCarrier (unionName_mem ℙ τ hτ) (isPName_unionName hτ hτN)

end ZFCForcingHL

namespace ZFCForcingTheorem

open FirstOrder
open ZFCForcingHL

universe u

/-- The second iterated union bounds every first component of a pair in `τ`. -/
def nameFirstBound (τ : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.sUnion τ)

theorem nameFirstBound_mem (M : ZFCTransModel.{u}) {τ : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) : nameFirstBound τ ∈ M.carrier :=
  M.union_mem (M.union_mem hτ)

theorem mem_nameFirstBound {τ σ p : ZFSet.{u}}
    (h : ZFSet.pair σ p ∈ τ) : σ ∈ nameFirstBound τ := by
  have h1 : ({σ} : ZFSet.{u}) ∈ ZFSet.sUnion τ :=
    ZFSet.mem_sUnion.mpr ⟨ZFSet.pair σ p, h, by simp [ZFSet.pair]⟩
  exact ZFSet.mem_sUnion.mpr ⟨{σ}, h1, by simp⟩

/-- Uniform forcing graphs, unlike the fixed-name fibres in
`ForcingTheoremHolds.definability`. -/
def UniformUnaryForcing {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 1)
    (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
    ∀ {a : ZFSet.{u}}, a ∈ M.carrier →
      ZFSet.pairSep (fun σ p => Forces ℙ p φ π ![σ]) a ℙ.P ∈ M.carrier

open ZFCForcingHL.SetFormula

/-- Auxiliary formula for the standard separation name.  Its parameters are
`τ`, the order graph, and a uniform forcing graph `F`. -/
def separationBody : setLanguage.BoundedFormula (Fin 3) 6 :=
  SetFormula.isKPair (SetFormula.bvar 0) (SetFormula.bvar 1) (SetFormula.bvar 2) ⊓
    (SetFormula.mem (SetFormula.bvar 0) (SetFormula.param 2) ⊓
      (SetFormula.isKPair (SetFormula.bvar 4) (SetFormula.bvar 1) (SetFormula.bvar 3) ⊓
        SetFormula.mem (SetFormula.bvar 4) (SetFormula.param 0) ⊓
        (SetFormula.isKPair (SetFormula.bvar 5) (SetFormula.bvar 2) (SetFormula.bvar 3) ⊓
          SetFormula.mem (SetFormula.bvar 5) (SetFormula.param 1))))

def separationPredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  separationBody.ex.ex.ex.ex.ex

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem unaryRealize_separationPredicate (M : ZFCTransModel.{u})
    (params : Fin 3 → M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier separationPredicate params z ↔
      ∃ σ r p w v : M.carrier,
        z.1 = ZFSet.pair σ.1 r.1 ∧ z.1 ∈ (params 2).1 ∧
        w.1 = ZFSet.pair σ.1 p.1 ∧ w.1 ∈ (params 0).1 ∧
        v.1 = ZFSet.pair r.1 p.1 ∧ v.1 ∈ (params 1).1 := by
  let _ := carrierStructure M.carrier
  change (separationPredicate.Realize params ![z] ↔ _)
  simp [separationPredicate, separationBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
      (hpair := M.pair_mem)]
  all_goals aesop (config := { maxRuleApplications := 600 })

/-- The uniform forcing graph used by the separation-name construction. -/
def separationForcingSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 1)
    (π : Fin k → ZFSet.{u}) (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun σ p => Forces ℙ p φ π ![σ]) a ℙ.P

/-- Standard name for separation, obtained by internal formula separation
from a uniform forcing graph. -/
noncomputable def separationName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 1)
    (π : Fin k → ZFSet.{u}) {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hF : separationForcingSet ℙ φ π (nameFirstBound τ) ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem separationPredicate
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨separationForcingSet ℙ φ π (nameFirstBound τ), hF⟩]
    (pairBound_mem M (a := nameFirstBound τ) (nameFirstBound_mem M hτ) ℙ.P_mem))

end ZFCForcingTheorem

namespace ZFCForcingTheorem

open FirstOrder
open ZFCForcingHL

universe u

theorem separationName_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 1)
    (π : Fin k → ZFSet.{u}) {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hF : separationForcingSet ℙ φ π (nameFirstBound τ) ∈ M.carrier) :
    separationName ℙ φ π hτ hF ∈ M.carrier := by
  unfold separationName
  exact (Classical.choose_spec (M.sep_mem separationPredicate
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨separationForcingSet ℙ φ π (nameFirstBound τ), hF⟩]
    (pairBound_mem M (a := nameFirstBound τ) (nameFirstBound_mem M hτ) ℙ.P_mem))).1

set_option maxHeartbeats 600000 in
theorem mem_separationName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 1}
    {π : Fin k → ZFSet.{u}} {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hF : separationForcingSet ℙ φ π (nameFirstBound τ) ∈ M.carrier)
    {z : ZFSet.{u}} :
    z ∈ separationName ℙ φ π hτ hF ↔
      ∃ σ r p : ZFSet.{u}, z = ZFSet.pair σ r ∧
        ZFSet.pair σ p ∈ τ ∧ ℙ.le r p ∧ Forces ℙ r φ π ![σ] := by
  let F := separationForcingSet ℙ φ π (nameFirstBound τ)
  let params : Fin 3 → M.carrier :=
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨F, hF⟩]
  let B := pairBound M (nameFirstBound τ) ℙ.P (nameFirstBound_mem M hτ) ℙ.P_mem
  have hB : B ∈ M.carrier := pairBound_mem M (nameFirstBound_mem M hτ) ℙ.P_mem
  have hspec : ∀ w : M.carrier, w.1 ∈ separationName ℙ φ π hτ hF ↔
      w.1 ∈ B ∧ UnaryRealize M.carrier separationPredicate params w := by
    exact (Classical.choose_spec (M.sep_mem separationPredicate params hB)).2
  constructor
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive (separationName_mem ℙ φ π hτ hF) hz
    obtain ⟨_hzB, hform⟩ := (hspec ⟨z, hzM⟩).mp hz
    rw [unaryRealize_separationPredicate] at hform
    obtain ⟨σ, r, p, w, v, hzpair, hzF, hw, hwτ, hv, hvle⟩ := hform
    have hpairF : ZFSet.pair σ.1 r.1 ∈ F := by
      rw [← hzpair]
      simpa [params] using hzF
    rw [show F = ZFSet.pairSep (fun σ p => Forces ℙ p φ π ![σ])
      (nameFirstBound τ) ℙ.P from rfl, ZFSet.mem_pairSep] at hpairF
    obtain ⟨σ', hσA, r', hrP, he, hforce⟩ := hpairF
    obtain ⟨hσ, hr⟩ := ZFSet.pair_inj.mp he
    subst σ'
    subst r'
    refine ⟨σ.1, r.1, p.1, hzpair, ?_, ?_, hforce⟩
    · rw [← hw]
      simpa [params] using hwτ
    · change ZFSet.pair r.1 p.1 ∈ ℙ.leGraph
      rw [← hv]
      simpa [params] using hvle
  · rintro ⟨σ, r, p, rfl, houter, hrp, hforce⟩
    have hσpM := mem_carrier_of_pair_mem (M := M) hτ houter
    have hrP : r ∈ ℙ.P := ℙ.le_left hrp
    have hrM : r ∈ M.carrier := ℙ.mem_carrier hrP
    have hpairM : ZFSet.pair σ r ∈ M.carrier := pair_mem_pair M hσpM.1 hrM
    have hσA : σ ∈ nameFirstBound τ := mem_nameFirstBound houter
    have hzB : ZFSet.pair σ r ∈ B :=
      pair_mem_pairBound M (nameFirstBound_mem M hτ) ℙ.P_mem hσA hrP
    have hzF : ZFSet.pair σ r ∈ F := by
      exact ZFSet.mem_pairSep.mpr ⟨σ, hσA, r, hrP, rfl, hforce⟩
    apply (hspec ⟨ZFSet.pair σ r, hpairM⟩).mpr
    refine ⟨hzB, ?_⟩
    rw [unaryRealize_separationPredicate]
    refine ⟨⟨σ, hσpM.1⟩, ⟨r, hrM⟩, ⟨p, hσpM.2⟩,
      ⟨ZFSet.pair σ p, pair_mem_pair M hσpM.1 hσpM.2⟩,
      ⟨ZFSet.pair r p, pair_mem_pair M hrM hσpM.2⟩,
      rfl, ?_, rfl, ?_, rfl, ?_⟩
    · simpa [params] using hzF
    · simpa [params] using houter
    · exact hrp

end ZFCForcingTheorem

namespace ZFCForcingTheorem

open FirstOrder
open ZFCForcingHL

universe u

theorem isPName_separationName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 1}
    {π : Fin k → ZFSet.{u}} {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hτN : IsPName ℙ τ)
    (hF : separationForcingSet ℙ φ π (nameFirstBound τ) ∈ M.carrier) :
    IsPName ℙ (separationName ℙ φ π hτ hF) := by
  apply IsPName.intro
  intro z hz
  obtain ⟨σ, r, p, rfl, houter, hrp, _hforce⟩ := (mem_separationName hτ hF).mp hz
  exact ⟨σ, r, ℙ.le_left hrp, rfl, IsPName.of_pair_mem hτN houter⟩

/-- Truth for the standard separation name.  Only the truth field of the
forcing theorem is used; internality comes from the uniform forcing graph. -/
theorem mem_valG_separationName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ) (hG : IsMGenericFilter ℙ G)
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 1}
    {π : Fin k → ZFSet.{u}} (hπ : InternalNames ℙ π)
    {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hF : separationForcingSet ℙ φ π (nameFirstBound τ) ∈ M.carrier)
    (z : mgCarrier ℙ G) :
    z.1 ∈ valG G (separationName ℙ φ π hτ hF) ↔
      z.1 ∈ valG G τ ∧
        UnaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ) z := by
  constructor
  · intro hz
    obtain ⟨σ, r, hpair, hrG, hval⟩ := mem_valG.mp hz
    obtain ⟨σ', r', p, he, houter, hrp, hforce⟩ :=
      (mem_separationName hτ hF).mp hpair
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem (M := M) hτ houter).1
    have hσN : IsPName ℙ σ := IsPName.of_pair_mem hτN houter
    have hxs : InternalNames ℙ (![σ] : Fin 1 → ZFSet.{u}) := by
      intro i
      fin_cases i
      exact ⟨hσM, hσN⟩
    have hreal : RealizeVal ℙ G φ π ![σ] :=
      (H.truth hG φ π ![σ] hπ hxs).mp ⟨r, hrG, hforce⟩
    have hunary := (realizeVal_unaryRealize ℙ G φ hπ hσM hσN).mp hreal
    have hzval : (⟨valG G σ, val_mem_mgCarrier hσM hσN⟩ : mgCarrier ℙ G) = z :=
      Subtype.ext hval.symm
    rw [hzval] at hunary
    refine ⟨?_, hunary⟩
    exact mem_valG.mpr ⟨σ, p, houter,
      hG.upward hrG (ℙ.le_right hrp) hrp, hval⟩
  · rintro ⟨hzτ, hφz⟩
    obtain ⟨σ, p, houter, hpG, hval⟩ := mem_valG.mp hzτ
    have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem (M := M) hτ houter).1
    have hσN : IsPName ℙ σ := IsPName.of_pair_mem hτN houter
    have hzval : (⟨valG G σ, val_mem_mgCarrier hσM hσN⟩ : mgCarrier ℙ G) = z :=
      Subtype.ext hval.symm
    have hφval : UnaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ)
        ⟨valG G σ, val_mem_mgCarrier hσM hσN⟩ := by
      rwa [hzval]
    have hreal : RealizeVal ℙ G φ π ![σ] :=
      (realizeVal_unaryRealize ℙ G φ hπ hσM hσN).mpr hφval
    have hxs : InternalNames ℙ (![σ] : Fin 1 → ZFSet.{u}) := by
      intro i
      fin_cases i
      exact ⟨hσM, hσN⟩
    obtain ⟨q, hqG, hforce⟩ := (H.truth hG φ π ![σ] hπ hxs).mpr hreal
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    have hforceR : Forces ℙ r φ π ![σ] :=
      forces_mono ℙ (hG.subset hqG) hforce (hG.subset hrG) hrq
    exact mem_valG.mpr ⟨σ, r, (mem_separationName hτ hF).mpr
      ⟨σ, r, p, rfl, houter, hrp, hforceR⟩, hrG, hval⟩

/-- Separation in a generic extension, conditional on the precise uniform
forcing-graph obligation needed to internalize the standard names. -/
theorem sep_mem_mgCarrier_of_uniform {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ) (hG : IsMGenericFilter ℙ G)
    (hU : UniformUnaryForcing ℙ) : InternalSeparation (mgCarrier ℙ G) := by
  intro k φ params a ha
  obtain ⟨π, hπ, hπval⟩ := exists_valueAssignment ℙ G params
  obtain ⟨τ, hτ, hτN, rfl⟩ := ha
  have hF : separationForcingSet ℙ φ π (nameFirstBound τ) ∈ M.carrier :=
    hU φ π hπ (nameFirstBound_mem M hτ)
  refine ⟨valG G (separationName ℙ φ π hτ hF),
    val_mem_mgCarrier (separationName_mem ℙ φ π hτ hF)
      (isPName_separationName hτ hτN hF), ?_⟩
  intro z
  rw [mem_valG_separationName H hG hπ hτ hτN hF, hπval]

end ZFCForcingTheorem

namespace ZFCForcingHL

open FirstOrder

universe u

/-- The operations needed before the Choice field of a transitive ZFC model is supplied. -/
structure PreChoiceModel : Type (u + 1) where
  carrier : Set ZFSet.{u}
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier
  pair_mem : ∀ {a b : ZFSet.{u}}, a ∈ carrier → b ∈ carrier →
    ({a, b} : ZFSet.{u}) ∈ carrier
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → a.sUnion ∈ carrier
  sep_mem : InternalSeparation carrier
  powerset_mem : ∀ {x : ZFSet.{u}}, x ∈ carrier → ∃ p ∈ carrier,
    ∀ z : ZFSet.{u}, z ∈ p ↔ z ∈ carrier ∧ z ⊆ x
  replacement : InternalReplacement carrier

namespace PreChoiceModel

variable (N : PreChoiceModel.{u})

noncomputable def internalPowerset (x : ZFSet.{u}) (hx : x ∈ N.carrier) : ZFSet.{u} :=
  Classical.choose (N.powerset_mem hx)

theorem internalPowerset_mem {x : ZFSet.{u}} (hx : x ∈ N.carrier) :
    N.internalPowerset x hx ∈ N.carrier :=
  (Classical.choose_spec (N.powerset_mem hx)).1

@[simp] theorem mem_internalPowerset {x : ZFSet.{u}} (hx : x ∈ N.carrier)
    {z : ZFSet.{u}} : z ∈ N.internalPowerset x hx ↔ z ∈ N.carrier ∧ z ⊆ x :=
  (Classical.choose_spec (N.powerset_mem hx)).2 z

theorem singleton_mem {a : ZFSet.{u}} (ha : a ∈ N.carrier) :
    ({a} : ZFSet.{u}) ∈ N.carrier := by
  simpa using N.pair_mem ha ha

theorem kuratowskiPair_mem {a b : ZFSet.{u}} (ha : a ∈ N.carrier)
    (hb : b ∈ N.carrier) : ZFSet.pair a b ∈ N.carrier := by
  simpa [ZFSet.pair] using N.pair_mem (N.singleton_mem ha) (N.pair_mem ha hb)

theorem union_pair_mem {a b : ZFSet.{u}} (ha : a ∈ N.carrier)
    (hb : b ∈ N.carrier) : (a ∪ b : ZFSet.{u}) ∈ N.carrier := by
  simpa using N.union_mem (N.pair_mem ha hb)

noncomputable def doubleInternalPowerset (a : ZFSet.{u}) (ha : a ∈ N.carrier) : ZFSet.{u} :=
  N.internalPowerset (N.internalPowerset a ha) (N.internalPowerset_mem ha)

theorem doubleInternalPowerset_mem {a : ZFSet.{u}} (ha : a ∈ N.carrier) :
    N.doubleInternalPowerset a ha ∈ N.carrier :=
  N.internalPowerset_mem (N.internalPowerset_mem ha)

theorem pair_mem_doubleInternalPowerset {a x y : ZFSet.{u}}
    (ha : a ∈ N.carrier) (hx : x ∈ a) (hy : y ∈ a) :
    ZFSet.pair x y ∈ N.doubleInternalPowerset a ha := by
  have hxM := N.transitive ha hx
  have hyM := N.transitive ha hy
  have hsingM : ({x} : ZFSet.{u}) ∈ N.carrier := N.singleton_mem hxM
  have hprM : ({x, y} : ZFSet.{u}) ∈ N.carrier := N.pair_mem hxM hyM
  have hsingSub : ({x} : ZFSet.{u}) ⊆ a := by
    intro z hz
    have hzx : z = x := by simpa using hz
    subst z
    exact hx
  have hprSub : ({x, y} : ZFSet.{u}) ⊆ a := by
    intro z hz
    have hzxy : z = x ∨ z = y := by simpa using hz
    obtain rfl | rfl := hzxy
    · exact hx
    · exact hy
  have hsingP : ({x} : ZFSet.{u}) ∈ N.internalPowerset a ha :=
    (N.mem_internalPowerset ha).mpr ⟨hsingM, hsingSub⟩
  have hprP : ({x, y} : ZFSet.{u}) ∈ N.internalPowerset a ha :=
    (N.mem_internalPowerset ha).mpr ⟨hprM, hprSub⟩
  have hpM : ZFSet.pair x y ∈ N.carrier := N.kuratowskiPair_mem hxM hyM
  apply (N.mem_internalPowerset (N.internalPowerset_mem ha)).mpr
  refine ⟨hpM, ?_⟩
  intro z hz
  have hz' : z = ({x} : ZFSet.{u}) ∨ z = ({x, y} : ZFSet.{u}) := by
    simpa [ZFSet.pair] using hz
  obtain rfl | rfl := hz'
  · exact hsingP
  · exact hprP

noncomputable def pairBound (a c : ZFSet.{u}) (ha : a ∈ N.carrier)
    (hc : c ∈ N.carrier) : ZFSet.{u} :=
  N.doubleInternalPowerset (a ∪ c) (N.union_pair_mem ha hc)

theorem pairBound_mem {a c : ZFSet.{u}} (ha : a ∈ N.carrier)
    (hc : c ∈ N.carrier) : N.pairBound a c ha hc ∈ N.carrier :=
  N.doubleInternalPowerset_mem (N.union_pair_mem ha hc)

theorem pair_mem_pairBound {a c x y : ZFSet.{u}} (ha : a ∈ N.carrier)
    (hc : c ∈ N.carrier) (hx : x ∈ a) (hy : y ∈ c) :
    ZFSet.pair x y ∈ N.pairBound a c ha hc := by
  apply N.pair_mem_doubleInternalPowerset (N.union_pair_mem ha hc)
  · exact ZFSet.mem_union.mpr (Or.inl hx)
  · exact ZFSet.mem_union.mpr (Or.inr hy)

/-- Formula-internal separation proves inverse-graph closure before Choice. -/
theorem inverseGraph_mem {f a b : ZFSet.{u}} (hf : f ∈ N.carrier)
    (ha : a ∈ N.carrier) (hb : b ∈ N.carrier) : inverseGraph f a b ∈ N.carrier := by
  let params : Fin 3 → N.carrier := ![⟨f, hf⟩, ⟨a, ha⟩, ⟨b, hb⟩]
  obtain ⟨s, hsM, hs⟩ := N.sep_mem SetFormula.inversePredicate params
    (N.pairBound_mem hb ha)
  have heq : s = inverseGraph f a b := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hzS
      have hzM := N.transitive hsM hzS
      obtain ⟨_hzB, hform⟩ := (hs ⟨z, hzM⟩).mp hzS
      rw [SetFormula.unaryRealize_inversePredicate N.transitive N.pair_mem] at hform
      simp only [params, Matrix.cons_val_zero] at hform
      obtain ⟨y, x, p, hzpair, hyb, hxa, hp, hpf⟩ := hform
      rw [inverseGraph, ZFSet.mem_pairSep]
      refine ⟨y.1, hyb, x.1, hxa, hzpair, ?_⟩
      rwa [← hp]
    · intro hz
      rw [inverseGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨y, hyb, x, hxa, rfl, hxy⟩ := hz
      have hzB : ZFSet.pair y x ∈ N.pairBound b a hb ha :=
        N.pair_mem_pairBound hb ha hyb hxa
      have hzM := N.transitive (N.pairBound_mem hb ha) hzB
      apply (hs ⟨ZFSet.pair y x, hzM⟩).mpr
      refine ⟨hzB, ?_⟩
      rw [SetFormula.unaryRealize_inversePredicate N.transitive N.pair_mem]
      have hyM := N.transitive hb hyb
      have hxM := N.transitive ha hxa
      have hpM : ZFSet.pair x y ∈ N.carrier :=
        N.transitive (N.pairBound_mem ha hb) (N.pair_mem_pairBound ha hb hxa hyb)
      refine ⟨⟨y, hyM⟩, ⟨x, hxM⟩, ⟨ZFSet.pair x y, hpM⟩, rfl, hyb, hxa, rfl, ?_⟩
      simpa [params] using hxy
  rw [← heq]
  exact hsM

theorem mem_carrier_of_pair_mem' {f x y : ZFSet.{u}} (hf : f ∈ N.carrier)
    (hxy : ZFSet.pair x y ∈ f) : x ∈ N.carrier ∧ y ∈ N.carrier := by
  have hp : ZFSet.pair x y ∈ N.carrier := N.transitive hf hxy
  have hsx : ({x} : ZFSet.{u}) ∈ N.carrier := N.transitive hp (by simp [ZFSet.pair])
  have hxy' : ({x, y} : ZFSet.{u}) ∈ N.carrier := N.transitive hp (by simp [ZFSet.pair])
  exact ⟨N.transitive hsx (by simp), N.transitive hxy' (by simp)⟩

/-- Formula-internal separation proves graph-composition closure before Choice. -/
theorem compGraph_mem {f g a c : ZFSet.{u}} (hf : f ∈ N.carrier)
    (hg : g ∈ N.carrier) (ha : a ∈ N.carrier) (hc : c ∈ N.carrier) :
    compGraph f g a c ∈ N.carrier := by
  let params : Fin 4 → N.carrier := ![⟨f, hf⟩, ⟨g, hg⟩, ⟨a, ha⟩, ⟨c, hc⟩]
  obtain ⟨s, hsM, hs⟩ := N.sep_mem SetFormula.compPredicate params
    (N.pairBound_mem ha hc)
  have heq : s = compGraph f g a c := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hzS
      have hzM := N.transitive hsM hzS
      obtain ⟨_hzB, hform⟩ := (hs ⟨z, hzM⟩).mp hzS
      rw [SetFormula.unaryRealize_compPredicate N.transitive N.pair_mem] at hform
      simp only [params, Matrix.cons_val_zero] at hform
      obtain ⟨x, z', y, p, q, hzpair, hxa, hzc, hp, hpf, hq, hqg⟩ := hform
      rw [compGraph, ZFSet.mem_pairSep]
      refine ⟨x.1, hxa, z'.1, hzc, hzpair, y.1, ?_, ?_⟩
      · rwa [← hp]
      · rwa [← hq]
    · intro hz
      rw [compGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨x, hxa, z', hzc, rfl, y, hxy, hyz⟩ := hz
      have hzB : ZFSet.pair x z' ∈ N.pairBound a c ha hc :=
        N.pair_mem_pairBound ha hc hxa hzc
      have hzM := N.transitive (N.pairBound_mem ha hc) hzB
      apply (hs ⟨ZFSet.pair x z', hzM⟩).mpr
      refine ⟨hzB, ?_⟩
      rw [SetFormula.unaryRealize_compPredicate N.transitive N.pair_mem]
      have hxM := N.transitive ha hxa
      have hz'M := N.transitive hc hzc
      have hyM := (N.mem_carrier_of_pair_mem' hf hxy).2
      have hpM : ZFSet.pair x y ∈ N.carrier := N.transitive hf hxy
      have hqM : ZFSet.pair y z' ∈ N.carrier := N.transitive hg hyz
      refine ⟨⟨x, hxM⟩, ⟨z', hz'M⟩, ⟨y, hyM⟩, ⟨ZFSet.pair x y, hpM⟩,
        ⟨ZFSet.pair y z', hqM⟩, rfl, hxa, hzc, rfl, hxy, rfl, ?_⟩
      simpa [params] using hyz
  rw [← heq]
  exact hsM

end PreChoiceModel

/-- A genuine binary formula for membership of `⟨x,y⟩` in the parameter graph. -/
def graphValueFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  (SetFormula.isKPair (SetFormula.newVar 2)
      (SetFormula.lift (SetFormula.bvar (n := 2) 0))
      (SetFormula.lift (SetFormula.bvar (n := 2) 1)) ⊓
    SetFormula.mem (SetFormula.newVar 2) (SetFormula.param (n := 3) 0)).ex

theorem binaryRealize_graphValueFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 1 → C) (x y : C) :
    BinaryRealize C graphValueFormula params x y ↔
      ZFSet.pair x.1 y.1 ∈ (params 0).1 := by
  let _ := carrierStructure C
  change (graphValueFormula.Realize params ![x, y] ↔ _)
  have hsing : ({x.1} : ZFSet.{u}) ∈ C := by simpa using hpair x.2 x.2
  have hpr : ({x.1, y.1} : ZFSet.{u}) ∈ C := hpair x.2 y.2
  have hp : ZFSet.pair x.1 y.1 ∈ C := by
    simpa [ZFSet.pair] using hpair hsing hpr
  simp [graphValueFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair),
    SetFormula.newVar, SetFormula.lift, SetFormula.bvar, hp]

end ZFCForcingHL

namespace ZFCForcingHL

/-- Pull back a relation on the codomain along a graph. -/
noncomputable def pullbackOrder (f s a d : ZFSet.{u}) : ZFSet.{u} :=
  compGraph (compGraph f s a d) (inverseGraph f a d) a a

theorem isFunc_pair_mem {f a d x i : ZFSet.{u}} (hf : ZFSet.IsFunc a d f)
    (hxi : ZFSet.pair x i ∈ f) : x ∈ a ∧ i ∈ d := by
  have h := hf.1 hxi
  rw [ZFSet.mem_prod] at h
  obtain ⟨x', hx, i', hi, heq⟩ := h
  obtain ⟨hxx, hii⟩ := ZFSet.pair_inj.mp heq
  simpa [← hxx, ← hii] using And.intro hx hi

theorem isFunc_value_unique' {f a d x i j : ZFSet.{u}} (hf : ZFSet.IsFunc a d f)
    (hxi : ZFSet.pair x i ∈ f) (hxj : ZFSet.pair x j ∈ f) : i = j := by
  obtain ⟨k, _hk, huniq⟩ := hf.2 x (isFunc_pair_mem hf hxi).1
  exact (huniq i hxi).trans (huniq j hxj).symm

@[simp] theorem mem_pullbackOrder {f s a d x y : ZFSet.{u}}
    (hf : ZFSet.IsFunc a d f) :
    ZFSet.pair x y ∈ pullbackOrder f s a d ↔
      x ∈ a ∧ y ∈ a ∧ ∃ i j : ZFSet.{u},
        ZFSet.pair x i ∈ f ∧ ZFSet.pair y j ∈ f ∧ ZFSet.pair i j ∈ s := by
  rw [pullbackOrder, mem_compGraph]
  constructor
  · rintro ⟨hxa, hya, j, ht, hinv⟩
    obtain ⟨-, _hjd, i, hxi, hij⟩ := mem_compGraph.mp ht
    obtain ⟨-, -, hyj⟩ := mem_inverseGraph.mp hinv
    exact ⟨hxa, hya, i, j, hxi, hyj, hij⟩
  · rintro ⟨hxa, hya, i, j, hxi, hyj, hij⟩
    have hjd : j ∈ d := (isFunc_pair_mem hf hyj).2
    refine ⟨hxa, hya, j, ?_, ?_⟩
    · exact mem_compGraph.mpr ⟨hxa, hjd, i, hxi, hij⟩
    · exact mem_inverseGraph.mpr ⟨hjd, hya, hyj⟩

end ZFCForcingHL

namespace ZFCForcingHL.PreChoiceModel

open ZFCForcingHL

variable (N : PreChoiceModel.{u})

theorem pullbackOrder_mem {f s a d : ZFSet.{u}} (hf : f ∈ N.carrier)
    (hs : s ∈ N.carrier) (ha : a ∈ N.carrier) (hd : d ∈ N.carrier) :
    pullbackOrder f s a d ∈ N.carrier := by
  apply N.compGraph_mem (N.compGraph_mem hf hs ha hd)
    (N.inverseGraph_mem hf ha hd) ha ha

/-- An internal injective graph pulls an internal well-order back to its domain. -/
theorem isInternalWellOrder_pullback {f a d s : ZFSet.{u}}
    (hfM : f ∈ N.carrier) (hf : ZFSet.IsFunc a d f)
    (hinj : ∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a →
      ∀ i : ZFSet.{u}, ZFSet.pair x₁ i ∈ f → ZFSet.pair x₂ i ∈ f → x₁ = x₂)
    (ha : a ∈ N.carrier) (hd : d ∈ N.carrier)
    (hs : IsInternalWellOrder N.carrier d s) :
    IsInternalWellOrder N.carrier a (pullbackOrder f s a d) where
  relation_mem := N.pullbackOrder_mem hfM hs.relation_mem ha hd
  subset_prod := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl, hr⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  refl := by
    intro x hx
    obtain ⟨i, hxi, _⟩ := hf.2 x hx
    exact (mem_pullbackOrder hf).mpr
      ⟨hx, hx, i, i, hxi, hxi, hs.refl i (isFunc_pair_mem hf hxi).2⟩
  antisymm := by
    intro x y hx hy hxy hyx
    obtain ⟨-, -, i, j, hxi, hyj, hij⟩ := (mem_pullbackOrder hf).mp hxy
    obtain ⟨-, -, k, l, hyk, hxl, hkl⟩ := (mem_pullbackOrder hf).mp hyx
    have hkj : k = j := isFunc_value_unique' hf hyk hyj
    have hli : l = i := isFunc_value_unique' hf hxl hxi
    subst k
    subst l
    have hij' : i = j := hs.antisymm (isFunc_pair_mem hf hxi).2
      (isFunc_pair_mem hf hyj).2 hij hkl
    subst j
    exact hinj x hx y hy i hxi hyj
  trans := by
    intro x y z hx hy hz hxy hyz
    obtain ⟨-, -, i, j, hxi, hyj, hij⟩ := (mem_pullbackOrder hf).mp hxy
    obtain ⟨-, -, k, l, hyk, hzl, hkl⟩ := (mem_pullbackOrder hf).mp hyz
    have hkj : k = j := isFunc_value_unique' hf hyk hyj
    subst k
    exact (mem_pullbackOrder hf).mpr ⟨hx, hz, i, l, hxi, hzl,
      hs.trans (isFunc_pair_mem hf hxi).2 (isFunc_pair_mem hf hyj).2
        (isFunc_pair_mem hf hzl).2 hij hkl⟩
  total := by
    intro x y hx hy
    obtain ⟨i, hxi, _⟩ := hf.2 x hx
    obtain ⟨j, hyj, _⟩ := hf.2 y hy
    rcases hs.total (isFunc_pair_mem hf hxi).2 (isFunc_pair_mem hf hyj).2 with hij | hji
    · exact Or.inl ((mem_pullbackOrder hf).mpr ⟨hx, hy, i, j, hxi, hyj, hij⟩)
    · exact Or.inr ((mem_pullbackOrder hf).mpr ⟨hy, hx, j, i, hyj, hxi, hji⟩)
  least := by
    intro b hbM hba hbne
    let params : Fin 1 → N.carrier := ![⟨f, hfM⟩]
    have hgraph (x y : N.carrier) :
        BinaryRealize N.carrier graphValueFormula params x y ↔
          ZFSet.pair x.1 y.1 ∈ f := by
      simpa [params] using binaryRealize_graphValueFormula N.transitive N.pair_mem params x y
    have hfun : ∀ x : N.carrier, x.1 ∈ b →
        ∃! y : N.carrier, BinaryRealize N.carrier graphValueFormula params x y := by
      intro x hx
      obtain ⟨j, hxj, huniq⟩ := hf.2 x.1 (hba hx)
      have hjC : j ∈ N.carrier := N.transitive hd (isFunc_pair_mem hf hxj).2
      refine ⟨⟨j, hjC⟩, (hgraph x ⟨j, hjC⟩).mpr hxj, ?_⟩
      intro y hy
      apply Subtype.ext
      exact huniq y.1 ((hgraph x y).mp hy)
    obtain ⟨c, hcM, hcspec⟩ := N.replacement graphValueFormula params hbM hfun
    have hcsub : c ⊆ d := by
      intro j hjc
      have hjC : j ∈ N.carrier := N.transitive hcM hjc
      obtain ⟨x, _hxb, hxj⟩ := (hcspec ⟨j, hjC⟩).mp hjc
      exact (isFunc_pair_mem hf ((hgraph x ⟨j, hjC⟩).mp hxj)).2
    have hcne : c ≠ ∅ := by
      obtain ⟨x, hxb⟩ : ∃ x : ZFSet.{u}, x ∈ b := by
        by_contra h
        push Not at h
        exact hbne ((ZFSet.eq_empty _).mpr h)
      obtain ⟨j, hxj, _⟩ := hf.2 x (hba hxb)
      have hjC : j ∈ N.carrier := N.transitive hd (isFunc_pair_mem hf hxj).2
      intro hcempty
      have hjc : j ∈ c := by
        apply (hcspec ⟨j, hjC⟩).mpr
        have hxC : x ∈ N.carrier := N.transitive hbM hxb
        exact ⟨⟨x, hxC⟩, hxb, (hgraph ⟨x, hxC⟩ ⟨j, hjC⟩).mpr hxj⟩
      rw [hcempty] at hjc
      exact ZFSet.notMem_empty j hjc
    obtain ⟨m, hmc, hmin⟩ := hs.least c hcM hcsub hcne
    have hmC : m ∈ N.carrier := N.transitive hcM hmc
    obtain ⟨x, hxb, hxm⟩ := (hcspec ⟨m, hmC⟩).mp hmc
    have hxm' : ZFSet.pair x.1 m ∈ f := (hgraph x ⟨m, hmC⟩).mp hxm
    refine ⟨x.1, hxb, ?_⟩
    intro z hzb
    obtain ⟨j, hzj, _⟩ := hf.2 z (hba hzb)
    have hjC : j ∈ N.carrier := N.transitive hd (isFunc_pair_mem hf hzj).2
    have hzC : z ∈ N.carrier := N.transitive hbM hzb
    have hjc : j ∈ c := (hcspec ⟨j, hjC⟩).mpr
      ⟨⟨z, hzC⟩, hzb, (hgraph ⟨z, hzC⟩ ⟨j, hjC⟩).mpr hzj⟩
    exact (mem_pullbackOrder hf).mpr ⟨hba hxb, hba hzb, m, j, hxm', hzj, hmin j hjc⟩

end ZFCForcingHL.PreChoiceModel

#print axioms ZFCForcingHL.binaryRealize_graphValueFormula
#print axioms ZFCForcingHL.PreChoiceModel.isInternalWellOrder_pullback

namespace ZFCForcingHL

/-- Every internal set has an internal injective graph into an internally
well-ordered set. This is the exact remaining hypothesis used by the pullback
construction; it is not assumed by `PreChoiceModel`. -/
def WellOrderableInjections (C : Set ZFSet.{u}) : Prop :=
  ∀ {a : ZFSet.{u}}, a ∈ C → ∃ d s f : ZFSet.{u},
    d ∈ C ∧ IsInternalWellOrder C d s ∧ f ∈ C ∧ ZFSet.IsFunc a d f ∧
      ∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a →
        ∀ i : ZFSet.{u}, ZFSet.pair x₁ i ∈ f → ZFSet.pair x₂ i ∈ f → x₁ = x₂

theorem internalChoice_of_wellOrderableInjections (N : PreChoiceModel.{u})
    (H : WellOrderableInjections N.carrier) : InternalChoice N.carrier := by
  intro a ha
  obtain ⟨d, s, f, hd, hs, hfM, hf, hinj⟩ := H ha
  exact ⟨pullbackOrder f s a d, N.isInternalWellOrder_pullback hfM hf hinj ha hd hs⟩

/-- Complete a pre-choice carrier to the source model type once the three
remaining fields have actually been supplied. -/
def PreChoiceModel.toZFCTransModel (N : PreChoiceModel.{u})
    (homega : ZFSet.omega ∈ N.carrier) (hchoice : InternalChoice N.carrier)
    (hfoundation : InternalFoundation N.carrier) : ZFCTransModel.{u} where
  carrier := N.carrier
  transitive := N.transitive
  omega_mem := homega
  pair_mem := N.pair_mem
  union_mem := N.union_mem
  sep_mem := N.sep_mem
  powerset_mem := N.powerset_mem
  replacement := N.replacement
  choice := hchoice
  foundation := hfoundation

#print axioms internalChoice_of_wellOrderableInjections
#print axioms PreChoiceModel.toZFCTransModel

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- Foundation of a name extension is ambient regularity; no residual proof is needed. -/
theorem mgCarrier_foundation {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (G : Set ZFSet.{u}) : InternalFoundation (mgCarrier ℙ G) :=
  internalFoundation _

/-- The model requested in the statement is exactly the packaged name-extension model. -/
abbrev mgModel {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (E : PNameGenericExtension ℙ G) : ZFCTransModel.{u} :=
  E.toZFCTransModel

/-- Packaging gives the required forcing-extension relation, with no existential wrapper. -/
theorem forcingExtends_mgModel {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (E : PNameGenericExtension ℙ G) :
    ForcingExtends M (mgModel E) :=
  ⟨ℙ, G, E, rfl⟩

#print axioms mgCarrier_foundation
#print axioms forcingExtends_mgModel

end ZFCForcingHL

#print axioms ZFCForcingHL.union_mem_mgCarrier

#print axioms ZFCForcingTheorem.sep_mem_mgCarrier_of_uniform

#print axioms ZFCForcingHL.internalChoice_of_wellOrderableInjections

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Parameters are `A, B, L, P`.  The distinguished variable is `p`.
This says: every `q ≤ p` in `P` lying in `A` also lies in `B`. -/
def impSetPredicate : setLanguage.BoundedFormula (Fin 4) 1 :=
  (((mem (bvar 1) (param 3)) ⊓
      (isKPair (bvar 2) (bvar 1) (bvar 0) ⊓ mem (bvar 2) (param 2))).imp
    ((mem (bvar 1) (param 0)).imp (mem (bvar 1) (param 1)))).all.all

/-- Parameters are `A, L, P`.  The distinguished variable is `p`.
This says that no extension of `p` in `P` lies in `A`. -/
def noExtensionPredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  (((mem (bvar 1) (param 2)) ⊓
      (isKPair (bvar 2) (bvar 1) (bvar 0) ⊓ mem (bvar 2) (param 1))).imp
    ((mem (bvar 1) (param 0)).imp ⊥)).all.all

end SetFormula

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

theorem unaryRealize_impSetPredicate (M : ZFCTransModel.{u})
    (params : Fin 4 → M.carrier) (p : M.carrier) :
    UnaryRealize M.carrier impSetPredicate params p ↔
      ∀ q : M.carrier, q.1 ∈ (params 3).1 →
        ZFSet.pair q.1 p.1 ∈ (params 2).1 →
          (q.1 ∈ (params 0).1 → q.1 ∈ (params 1).1) := by
  let _ := carrierStructure M.carrier
  change (impSetPredicate.Realize params ![p] ↔ _)
  simp [impSetPredicate,
    realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive) (hpair := M.pair_mem)]
  constructor
  · intro h q hq hqP hle hqA
    exact h q hq (ZFSet.pair q p.1) (pair_mem_pair M hq p.2)
      hqP rfl hle hqA
  · intro h q hq w hw hqP heq hwL hqA
    subst w
    exact h q hq hqP hwL hqA

theorem unaryRealize_noExtensionPredicate (M : ZFCTransModel.{u})
    (params : Fin 3 → M.carrier) (p : M.carrier) :
    UnaryRealize M.carrier noExtensionPredicate params p ↔
      ∀ q : M.carrier, q.1 ∈ (params 2).1 →
        ZFSet.pair q.1 p.1 ∈ (params 1).1 → q.1 ∉ (params 0).1 := by
  let _ := carrierStructure M.carrier
  change (noExtensionPredicate.Realize params ![p] ↔ _)
  simp [noExtensionPredicate,
    realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive) (hpair := M.pair_mem)]
  constructor
  · intro h q hq hqP hle hqA
    exact h q hq (ZFSet.pair q p.1) (pair_mem_pair M hq p.2)
      hqP rfl hle hqA
  · intro h q hq w hw hqP heq hwL hqA
    subst w
    exact h q hq hqP hwL hqA

end SetFormula

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- The implication operation on internal sets of conditions is internal. -/
theorem sep_imp_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A B : ZFSet.{u}} (hA : A ∈ M.carrier) (hB : B ∈ M.carrier) :
    ZFSet.sep (fun p => ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
      (q ∈ A → q ∈ B)) ℙ.P ∈ M.carrier := by
  let params : Fin 4 → M.carrier :=
    ![⟨A, hA⟩, ⟨B, hB⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨ℙ.P, ℙ.P_mem⟩]
  obtain ⟨b, hbM, hb⟩ := M.sep_mem SetFormula.impSetPredicate params ℙ.P_mem
  have hb_eq : b = ZFSet.sep (fun p => ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
      (q ∈ A → q ∈ B)) ℙ.P := by
    apply ZFSet.ext
    intro p
    rw [mem_of_separation_ambient M hbM hb, ZFSet.mem_sep]
    constructor
    · rintro ⟨hpM, hpP, hsem⟩
      refine ⟨hpP, ?_⟩
      have h := (SetFormula.unaryRealize_impSetPredicate M params ⟨p, hpM⟩).mp hsem
      intro q hqP hqp hqA
      have hqM := ℙ.mem_carrier hqP
      have hqB := h ⟨q, hqM⟩ (by simpa [params] using hqP)
        (by simpa [params, ForcingPoset.le] using hqp) (by simpa [params] using hqA)
      simpa [params] using hqB
    · rintro ⟨hpP, hf⟩
      have hpM := ℙ.mem_carrier hpP
      refine ⟨hpM, hpP, (SetFormula.unaryRealize_impSetPredicate M params ⟨p, hpM⟩).mpr ?_⟩
      intro q hqP hqp hqA
      have hqA' : q.1 ∈ A := by simpa [params] using hqA
      have hqB := hf q.1 (by simpa [params] using hqP)
        (by simpa [params, ForcingPoset.le] using hqp) hqA'
      simpa [params] using hqB
  rw [← hb_eq]
  exact hbM

/-- Definability is closed under implication. -/
theorem forces_definability_imp {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ ψ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier)
    (hψ : ZFSet.sep (fun p => Forces ℙ p ψ π xs) ℙ.P ∈ M.carrier) :
    ZFSet.sep (fun p => Forces ℙ p (.imp φ ψ) π xs) ℙ.P ∈ M.carrier := by
  have h := sep_imp_mem ℙ hφ hψ
  have heq : ZFSet.sep (fun p => ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
      (q ∈ ZFSet.sep (fun r => Forces ℙ r φ π xs) ℙ.P →
       q ∈ ZFSet.sep (fun r => Forces ℙ r ψ π xs) ℙ.P)) ℙ.P =
      ZFSet.sep (fun p => Forces ℙ p (.imp φ ψ) π xs) ℙ.P := by
    apply ZFSet.ext
    intro p
    simp only [ZFSet.mem_sep, Forces]
    constructor
    · rintro ⟨hpP, hf⟩
      refine ⟨hpP, ?_⟩
      intro q hqP hqp hqφ
      exact (hf q hqP hqp ⟨hqP, hqφ⟩).2
    · rintro ⟨hpP, hf⟩
      refine ⟨hpP, ?_⟩
      intro q hqP hqp hq
      exact ⟨hqP, hf q hqP hqp hq.2⟩
  rw [← heq]
  exact h

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- The set of conditions with no extension in an internal set `A` is internal. -/
theorem sep_noExtension_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A : ZFSet.{u}} (hA : A ∈ M.carrier) :
    ZFSet.sep (fun p => ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p → q ∉ A) ℙ.P ∈
      M.carrier := by
  let params : Fin 3 → M.carrier :=
    ![⟨A, hA⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨ℙ.P, ℙ.P_mem⟩]
  obtain ⟨b, hbM, hb⟩ := M.sep_mem SetFormula.noExtensionPredicate params ℙ.P_mem
  have hb_eq : b = ZFSet.sep (fun p => ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
      q ∉ A) ℙ.P := by
    apply ZFSet.ext
    intro p
    rw [mem_of_separation_ambient M hbM hb, ZFSet.mem_sep]
    constructor
    · rintro ⟨hpM, hpP, hsem⟩
      refine ⟨hpP, ?_⟩
      have h := (SetFormula.unaryRealize_noExtensionPredicate M params ⟨p, hpM⟩).mp hsem
      intro q hqP hqp hqA
      have hqM := ℙ.mem_carrier hqP
      exact h ⟨q, hqM⟩ (by simpa [params] using hqP)
        (by simpa [params, ForcingPoset.le] using hqp) (by simpa [params] using hqA)
    · rintro ⟨hpP, hf⟩
      have hpM := ℙ.mem_carrier hpP
      refine ⟨hpM, hpP,
        (SetFormula.unaryRealize_noExtensionPredicate M params ⟨p, hpM⟩).mpr ?_⟩
      intro q hqP hqp hqA
      have hqA' : q.1 ∈ A := by simpa [params] using hqA
      exact hf q.1 (by simpa [params] using hqP)
        (by simpa [params, ForcingPoset.le] using hqp) hqA'
  rw [← hb_eq]
  exact hbM

/-- A generic filter meets either an internal set of forcing conditions or the
internal set of conditions below which that forcing relation is impossible. -/
theorem generic_decides_forces {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hDef : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier) :
    ∃ q : ZFSet.{u}, q ∈ G ∧
      (Forces ℙ q φ π xs ∨ ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q →
        ¬ Forces ℙ r φ π xs) := by
  let A : ZFSet.{u} := ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P
  let B : ZFSet.{u} := ZFSet.sep (fun p => ∀ q : ZFSet.{u}, q ∈ ℙ.P →
    ℙ.le q p → q ∉ A) ℙ.P
  have hA : A ∈ M.carrier := hDef
  have hB : B ∈ M.carrier := sep_noExtension_mem ℙ hA
  have hDense : IsDenseIn ℙ (A ∪ B) := by
    intro p hpP
    by_cases h : ∃ q : ZFSet.{u}, q ∈ ℙ.P ∧ ℙ.le q p ∧ q ∈ A
    · obtain ⟨q, hqP, hqp, hqA⟩ := h
      exact ⟨q, hqP, ZFSet.mem_union.mpr (Or.inl hqA), hqp⟩
    · refine ⟨p, hpP, ZFSet.mem_union.mpr (Or.inr ?_), ℙ.le_refl' hpP⟩
      simp only [B, ZFSet.mem_sep]
      refine ⟨hpP, ?_⟩
      intro q hqP hqp hqA
      exact h ⟨q, hqP, hqp, hqA⟩
  obtain ⟨q, hqD, hqG⟩ := hG.dense (A ∪ B) (union_pair_mem M hA hB) hDense
  have hqP : q ∈ ℙ.P := hG.subset hqG
  rw [ZFSet.mem_union] at hqD
  refine ⟨q, hqG, ?_⟩
  rcases hqD with hqA | hqB
  · exact Or.inl ((ZFSet.mem_sep.mp hqA).2)
  · right
    have hqNo := (ZFSet.mem_sep.mp hqB).2
    intro r hrP hrq hrφ
    exact hqNo r hrP hrq (ZFSet.mem_sep.mpr ⟨hrP, hrφ⟩)

/-- Truth for implication, from Truth for the two constituents and internal
Definability of the antecedent. -/
theorem truth_imp {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ ψ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs) ↔ RealizeVal ℙ G φ π xs)
    (hψ : (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p ψ π xs) ↔ RealizeVal ℙ G ψ π xs)
    (hDefφ : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p (.imp φ ψ) π xs) ↔
      RealizeVal ℙ G (.imp φ ψ) π xs := by
  constructor
  · rintro ⟨p, hpG, hp⟩
    unfold RealizeVal
    intro hvalφ
    obtain ⟨q, hqG, hqφ⟩ := hφ.mpr hvalφ
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    have hpP : p ∈ ℙ.P := hG.subset hpG
    have hqP : q ∈ ℙ.P := hG.subset hqG
    have hrP : r ∈ ℙ.P := hG.subset hrG
    have hrImp : Forces ℙ r (.imp φ ψ) π xs := forces_mono ℙ hpP hp hrP hrp
    unfold Forces at hrImp
    have hrφ : Forces ℙ r φ π xs := forces_mono ℙ hqP hqφ hrP hrq
    have hrψ : Forces ℙ r ψ π xs := hrImp r hrP (ℙ.le_refl' hrP) hrφ
    exact hψ.mp ⟨r, hrG, hrψ⟩
  · intro hval
    unfold RealizeVal at hval
    by_cases hex : ∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs
    · have hvalψ := hval (hφ.mp hex)
      obtain ⟨p, hpG, hpψ⟩ := hψ.mpr hvalψ
      refine ⟨p, hpG, ?_⟩
      unfold Forces
      intro q hqP hqp _hqφ
      exact forces_mono ℙ (hG.subset hpG) hpψ hqP hqp
    · obtain ⟨q, hqG, hq | hq⟩ := generic_decides_forces ℙ hG φ π xs hDefφ
      · exact False.elim (hex ⟨q, hqG, hq⟩)
      · refine ⟨q, hqG, ?_⟩
        unfold Forces
        intro r hrP hrq hrφ
        exact False.elim (hq r hrP hrq hrφ)

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- Syntactic stability: failure of forcing is witnessed by a refinement
forcing the negation. -/
def ForcesStable {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ ℙ.P → ¬ Forces ℙ p φ π xs →
    ∃ q : ZFSet.{u}, q ∈ ℙ.P ∧ ℙ.le q p ∧
      Forces ℙ q (.imp φ .falsum) π xs

theorem forcesStable_falsum {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ForcesStable ℙ (.falsum : setLanguage.BoundedFormula (Fin k) n) π xs := by
  intro p hpP _hp
  refine ⟨p, hpP, ℙ.le_refl' hpP, ?_⟩
  unfold Forces
  intro q _hqP _hqp hq
  exact hq

/-- Stability is inherited by implication from its consequent. -/
theorem forcesStable_imp {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ ψ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hψ : ForcesStable ℙ ψ π xs) : ForcesStable ℙ (.imp φ ψ) π xs := by
  intro p hpP hp
  unfold Forces at hp
  push Not at hp
  obtain ⟨q, hqP, hqp, hqφ, hqψ⟩ := hp
  obtain ⟨r, hrP, hrq, hrψ⟩ := hψ q hqP hqψ
  have hrp : ℙ.le r p := ℙ.le_trans' hrP hqP hpP hrq hqp
  have hrφ : Forces ℙ r φ π xs := forces_mono ℙ hqP hqφ hrP hrq
  refine ⟨r, hrP, hrp, ?_⟩
  unfold Forces
  intro s hsP hsr hs
  unfold Forces at hs
  have hsφ : Forces ℙ s φ π xs := forces_mono ℙ hrP hrφ hsP hsr
  have hsψ : Forces ℙ s ψ π xs := hs s hsP (ℙ.le_refl' hsP) hsφ
  have hsNegψ : Forces ℙ s (.imp ψ .falsum) π xs :=
    forces_mono ℙ hrP hrψ hsP hsr
  unfold Forces at hsNegψ
  exact hsNegψ s hsP (ℙ.le_refl' hsP) hsψ

/-- Stability is inherited by the universal quantifier from every instance. -/
theorem forcesStable_all {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
      ForcesStable ℙ φ π (Fin.snoc xs τ)) : ForcesStable ℙ (.all φ) π xs := by
  intro p hpP hp
  unfold Forces at hp
  push Not at hp
  obtain ⟨τ, hτM, hτN, hpφ⟩ := hp
  obtain ⟨q, hqP, hqp, hqφ⟩ := hφ τ hτM hτN p hpP hpφ
  refine ⟨q, hqP, hqp, ?_⟩
  unfold Forces
  intro r hrP hrq hr
  unfold Forces at hr
  have hrNegφ : Forces ℙ r (.imp φ .falsum) π (Fin.snoc xs τ) :=
    forces_mono ℙ hqP hqφ hrP hrq
  unfold Forces at hrNegφ
  have hf : Forces ℙ r (.falsum : setLanguage.BoundedFormula (Fin k) (n + 1))
      π (Fin.snoc xs τ) := hrNegφ r hrP (ℙ.le_refl' hrP) (hr τ hτM hτN)
  unfold Forces at hf ⊢
  exact hf

theorem forces_definability_falsum {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ZFSet.sep (fun p => Forces ℙ p (.falsum : setLanguage.BoundedFormula (Fin k) n)
      π xs) ℙ.P ∈ M.carrier := by
  have h : ZFSet.sep (fun p => Forces ℙ p (.falsum : setLanguage.BoundedFormula (Fin k) n)
      π xs) ℙ.P = ∅ := by
    apply ZFSet.ext
    intro p
    simp [Forces]
  rw [h]
  exact empty_mem M

theorem truth_falsum {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) {k n : ℕ} (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p
      (.falsum : setLanguage.BoundedFormula (Fin k) n) π xs) ↔
      RealizeVal ℙ G (.falsum : setLanguage.BoundedFormula (Fin k) n) π xs := by
  simp [Forces, RealizeVal]

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- Conditions forcing the negation of some instance of a quantified body. -/
noncomputable def badNameConditions {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ τ : ZFSet.{u}, τ ∈ M.carrier ∧ IsPName ℙ τ ∧
    Forces ℙ p (.imp φ .falsum) π (Fin.snoc xs τ)) ℙ.P

/-- Truth for the universal quantifier.  The two internality hypotheses are
exactly those used to make the standard good/bad decision set dense and
`M`-internal. -/
theorem truth_all_of_badNameConditions {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π (Fin.snoc xs τ)) ↔
        RealizeVal ℙ G φ π (Fin.snoc xs τ)))
    (hStable : ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
      ForcesStable ℙ φ π (Fin.snoc xs τ))
    (hDefAll : ZFSet.sep (fun p => Forces ℙ p (.all φ) π xs) ℙ.P ∈ M.carrier)
    (hBad : badNameConditions ℙ φ π xs ∈ M.carrier) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p (.all φ) π xs) ↔
      RealizeVal ℙ G (.all φ) π xs := by
  constructor
  · intro hex
    unfold RealizeVal
    intro τ hτM hτN
    obtain ⟨p, hpG, hp⟩ := hex
    apply (hφ τ hτM hτN).mp
    refine ⟨p, hpG, ?_⟩
    unfold Forces at hp
    exact hp τ hτM hτN
  · intro hval
    unfold RealizeVal at hval
    let A : ZFSet.{u} := ZFSet.sep (fun p => Forces ℙ p (.all φ) π xs) ℙ.P
    let B : ZFSet.{u} := badNameConditions ℙ φ π xs
    have hA : A ∈ M.carrier := hDefAll
    have hB : B ∈ M.carrier := hBad
    have hDense : IsDenseIn ℙ (A ∪ B) := by
      intro p hpP
      by_cases hpAll : Forces ℙ p (.all φ) π xs
      · refine ⟨p, hpP, ZFSet.mem_union.mpr (Or.inl ?_), ℙ.le_refl' hpP⟩
        exact ZFSet.mem_sep.mpr ⟨hpP, hpAll⟩
      · unfold Forces at hpAll
        push Not at hpAll
        obtain ⟨τ, hτM, hτN, hpφ⟩ := hpAll
        obtain ⟨q, hqP, hqp, hqNeg⟩ := hStable τ hτM hτN p hpP hpφ
        refine ⟨q, hqP, ZFSet.mem_union.mpr (Or.inr ?_), hqp⟩
        exact ZFSet.mem_sep.mpr ⟨hqP, τ, hτM, hτN, hqNeg⟩
    obtain ⟨q, hqD, hqG⟩ := hG.dense (A ∪ B) (union_pair_mem M hA hB) hDense
    rw [ZFSet.mem_union] at hqD
    rcases hqD with hqA | hqB
    · have hqA' : q ∈ ZFSet.sep (fun p => Forces ℙ p (.all φ) π xs) ℙ.P := hqA
      exact ⟨q, hqG, (ZFSet.mem_sep.mp hqA').2⟩
    · exfalso
      have hqB' : q ∈ badNameConditions ℙ φ π xs := hqB
      rw [badNameConditions, ZFSet.mem_sep] at hqB'
      obtain ⟨τ, hτM, hτN, hqNeg⟩ := hqB'.2
      obtain ⟨p, hpG, hpφ⟩ := (hφ τ hτM hτN).mpr (hval τ hτM hτN)
      obtain ⟨r, hrG, hrq, hrp⟩ := hG.compatible hqG hpG
      have hqP : q ∈ ℙ.P := hG.subset hqG
      have hpP : p ∈ ℙ.P := hG.subset hpG
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hrNeg : Forces ℙ r (.imp φ .falsum) π (Fin.snoc xs τ) :=
        forces_mono ℙ hqP hqNeg hrP hrq
      have hrφ : Forces ℙ r φ π (Fin.snoc xs τ) :=
        forces_mono ℙ hpP hpφ hrP hrp
      unfold Forces at hrNeg
      have hf := hrNeg r hrP (ℙ.le_refl' hrP) hrφ
      unfold Forces at hf
      exact hf

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- Raw syntactic stability of equality forcing. -/
theorem forcesEq_stable_raw {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p τ₁ τ₂ : ZFSet.{u}} (_hpP : p ∈ ℙ.P) (hp : ¬ forcesEq ℙ p τ₁ τ₂) :
    ∃ q : ZFSet.{u}, q ∈ ℙ.P ∧ ℙ.le q p ∧
      ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → forcesEq ℙ r τ₁ τ₂ → False := by
  by_contra! hn
  apply hp
  rw [forcesEq_def]
  constructor
  · intro σ q₀ hσq r hrP hrp hrq₀
    obtain ⟨s, hsP, hsr, hsEq, -⟩ := hn r hrP hrp
    rw [forcesEq_def] at hsEq
    have hq₀P : q₀ ∈ ℙ.P := ℙ.le_right hrq₀
    have hsq₀ : ℙ.le s q₀ := ℙ.le_trans' hsP hrP hq₀P hsr hrq₀
    obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ :=
      hsEq.1 σ q₀ hσq s hsP (ℙ.le_refl' hsP) hsq₀
    exact ⟨σ', q', hσ'q', t, htP, ℙ.le_trans' htP hsP hrP hts hsr, htq', htEq⟩
  · intro σ' q' hσ'q' r hrP hrp hrq'
    obtain ⟨s, hsP, hsr, hsEq, -⟩ := hn r hrP hrp
    rw [forcesEq_def] at hsEq
    have hq'P : q' ∈ ℙ.P := ℙ.le_right hrq'
    have hsq' : ℙ.le s q' := ℙ.le_trans' hsP hrP hq'P hsr hrq'
    obtain ⟨σ, q, hσq, t, htP, hts, htq, htEq⟩ :=
      hsEq.2 σ' q' hσ'q' s hsP (ℙ.le_refl' hsP) hsq'
    exact ⟨σ, q, hσq, t, htP, ℙ.le_trans' htP hsP hrP hts hsr, htq, htEq⟩

/-- Raw syntactic stability of membership forcing. -/
theorem forcesMem_stable_raw {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p τ₁ τ₂ : ZFSet.{u}} (_hpP : p ∈ ℙ.P) (hp : ¬ forcesMem ℙ p τ₁ τ₂) :
    ∃ q : ZFSet.{u}, q ∈ ℙ.P ∧ ℙ.le q p ∧
      ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → forcesMem ℙ r τ₁ τ₂ → False := by
  by_contra! hn
  apply hp
  rw [forcesMem_def]
  intro q hqP hqp
  obtain ⟨r, hrP, hrq, hrMem, -⟩ := hn q hqP hqp
  rw [forcesMem_def] at hrMem
  obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hsEq⟩ :=
    hrMem r hrP (ℙ.le_refl' hrP)
  exact ⟨σ', q', hσ'q', s, hsP, ℙ.le_trans' hsP hrP hqP hsr hrq, hsq', hsEq⟩

theorem forcesStable_equal {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (t₁ t₂ : setLanguage.Term (Fin k ⊕ Fin n))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ForcesStable ℙ (.equal t₁ t₂) π xs := by
  intro p hpP hp
  unfold Forces at hp
  obtain ⟨q, hqP, hqp, hq⟩ := forcesEq_stable_raw ℙ hpP hp
  refine ⟨q, hqP, hqp, ?_⟩
  unfold Forces
  intro r hrP hrq hrEq
  unfold Forces at hrEq
  have hf := hq r hrP hrq hrEq
  unfold Forces
  exact hf

theorem forcesStable_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (ts : Fin 2 → setLanguage.Term (Fin k ⊕ Fin n))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ForcesStable ℙ (.rel SetRelation.mem ts) π xs := by
  intro p hpP hp
  unfold Forces at hp
  obtain ⟨q, hqP, hqp, hq⟩ := forcesMem_stable_raw ℙ hpP hp
  refine ⟨q, hqP, hqp, ?_⟩
  unfold Forces
  intro r hrP hrq hrMem
  unfold Forces at hrMem
  have hf := hq r hrP hrq hrMem
  unfold Forces
  exact hf

/-- Every forcing fibre is syntactically stable, with no Truth, genericity,
Definability, or name-closure hypothesis. -/
theorem forcesStable {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ForcesStable ℙ φ π xs := by
  induction φ with
  | falsum => exact forcesStable_falsum ℙ π xs
  | equal t₁ t₂ => exact forcesStable_equal ℙ t₁ t₂ π xs
  | rel R ts =>
      cases R with
      | mem => exact forcesStable_mem ℙ ts π xs
  | imp φ ψ _ihφ ihψ => exact forcesStable_imp ℙ φ ψ π xs (ihψ xs)
  | all φ ih =>
      apply forcesStable_all ℙ φ π xs
      intro τ _hτM _hτN
      exact ih (Fin.snoc xs τ)

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

theorem forces_definability_not {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier) :
    ZFSet.sep (fun p => Forces ℙ p φ.not π xs) ℙ.P ∈ M.carrier := by
  exact forces_definability_imp ℙ φ .falsum π xs hφ
    (forces_definability_falsum ℙ π xs)

theorem truth_not {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs) ↔ RealizeVal ℙ G φ π xs)
    (hDefφ : ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ.not π xs) ↔
      RealizeVal ℙ G φ.not π xs := by
  exact truth_imp ℙ hG φ .falsum π xs hφ (truth_falsum ℙ G π xs) hDefφ

/-- Universal Truth with syntactic stability discharged by the proved general
lemma; only the two internal decision-set obligations remain explicit. -/
theorem truth_all {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hφ : ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π (Fin.snoc xs τ)) ↔
        RealizeVal ℙ G φ π (Fin.snoc xs τ)))
    (hDefAll : ZFSet.sep (fun p => Forces ℙ p (.all φ) π xs) ℙ.P ∈ M.carrier)
    (hBad : badNameConditions ℙ φ π xs ∈ M.carrier) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p (.all φ) π xs) ↔
      RealizeVal ℙ G (.all φ) π xs := by
  apply truth_all_of_badNameConditions ℙ hG φ π xs hφ _ hDefAll hBad
  intro τ _hτM _hτN
  exact forcesStable ℙ φ π (Fin.snoc xs τ)

end ZFCForcingHL

namespace InternalRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula

universe u

/-- A recursion step has static parameters and three distinguished free
variables, for the node, the previous graph, and the output. -/
def StepRealize (C : Set ZFSet.{u}) {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
    (π : Fin n → C) (x f y : C) : Prop :=
  let _ := carrierStructure C
  θ.Realize (Sum.elim π ![x, f, y]) ![]

/-- Instantiate the three distinguished variables of a step by bounded
variables of an enclosing formula. -/
def stepAt {n m : ℕ} (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
    (static : Fin n → Fin (n + 3)) (idx : Fin 3 → Fin m) :
    setLanguage.BoundedFormula (Fin (n + 3)) m :=
  θ.relabel (Sum.elim (fun i => Sum.inl (static i)) (fun j => Sum.inr (idx j)))

section StepSemantics

variable {C : Set ZFSet.{u}} {n m : ℕ}
variable {θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0}
variable {π : Fin n → C} {params : Fin (n + 3) → C} {xs : Fin m → C}

theorem realize_stepAt (static : Fin n → Fin (n + 3)) (idx : Fin 3 → Fin m)
    (hstatic : ∀ i, params (static i) = π i) :
    let _ := carrierStructure C
    (stepAt θ static idx).Realize params xs ↔
      StepRealize C θ π (xs (idx 0)) (xs (idx 1)) (xs (idx 2)) := by
  let _ := carrierStructure C
  change (stepAt θ static idx).Realize params xs ↔ _
  rw [stepAt, FirstOrder.Language.BoundedFormula.realize_relabel]
  change θ.Realize _ _ ↔ θ.Realize _ _
  have hfree : (Sum.elim params (xs ∘ Fin.castAdd 0) ∘
      Sum.elim (fun i => Sum.inl (static i)) (fun j => Sum.inr (idx j))) =
      Sum.elim π ![xs (idx 0), xs (idx 1), xs (idx 2)] := by
    funext a
    cases a with
    | inl i => simp [hstatic i]
    | inr j => fin_cases j <;> rfl
  have hbound : (xs ∘ Fin.natAdd m) = (![] : Fin 0 → C) := by
    funext i
    exact Fin.elim0 i
  rw [hfree, hbound]

end StepSemantics

/-- The three extra parameters are respectively the ambient domain, the
codomain, and the predecessor relation. -/
def domainIdx {n : ℕ} : Fin (n + 3) := Fin.natAdd n 0

def codomainIdx {n : ℕ} : Fin (n + 3) := Fin.natAdd n 1

def relationIdx {n : ℕ} : Fin (n + 3) := Fin.natAdd n 2

def staticIdx {n : ℕ} (i : Fin n) : Fin (n + 3) := Fin.castAdd 3 i

open ZFCForcingHL.Architecture

/-- `f` is contained in the product of the first two extra parameters. -/
def approxSubset {n : ℕ} : setLanguage.BoundedFormula (Fin (n + 3)) 1 :=
  ((mem (bvar 1) (bvar 0)).imp
    ((mem (bvar 2) (param domainIdx)) ⊓
      (mem (bvar 3) (param codomainIdx)) ⊓
        isKPair (bvar 1) (bvar 2) (bvar 3)).ex.ex).all

/-- Distinct values at the same node cannot occur in an approximant. -/
def approxFunctional {n : ℕ} : setLanguage.BoundedFormula (Fin (n + 3)) 1 :=
  (((pairMem (bvar 1) (bvar 2) (bvar 0)) ⊓
      (pairMem (bvar 1) (bvar 3) (bvar 0))).imp
    (eq (bvar 2) (bvar 3))).all.all.all

/-- The domain of an approximant is closed under predecessors. -/
def approxClosed {n : ℕ} : setLanguage.BoundedFormula (Fin (n + 3)) 1 :=
  (((pairMem (bvar 1) (bvar 2) (bvar 0)) ⊓
      (pairMem (bvar 3) (bvar 1) (param relationIdx))).imp
    (pairMem (bvar 3) (bvar 4) (bvar 0)).ex).all.all.all

/-- Every value occurring in an approximant satisfies the recursion step. -/
def approxRecursive {n : ℕ} (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0) :
    setLanguage.BoundedFormula (Fin (n + 3)) 1 :=
  ((pairMem (bvar 1) (bvar 2) (bvar 0)).imp
    (stepAt θ staticIdx ![1, 0, 2])).all.all

/-- The complete first-order predicate for a recursion approximant. -/
def approxPredicate {n : ℕ} (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0) :
    setLanguage.BoundedFormula (Fin (n + 3)) 1 :=
  approxSubset ⊓ (approxFunctional ⊓ (approxClosed ⊓ approxRecursive θ))

/-- Semantic form of `approxPredicate`.  All quantification is over the
carrier, so this is a genuine first-order property of `f`. -/
def IsRecApprox (C : Set ZFSet.{u}) {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
    (π : Fin n → C) (A B R f : C) : Prop :=
  (∀ z : C, z.1 ∈ f.1 → ∃ x y : C,
    x.1 ∈ A.1 ∧ y.1 ∈ B.1 ∧ z.1 = ZFSet.pair x.1 y.1) ∧
  (∀ x y z : C, ZFSet.pair x.1 y.1 ∈ f.1 →
    ZFSet.pair x.1 z.1 ∈ f.1 → y = z) ∧
  (∀ x y w : C, ZFSet.pair x.1 y.1 ∈ f.1 →
    ZFSet.pair w.1 x.1 ∈ R.1 → ∃ v : C, ZFSet.pair w.1 v.1 ∈ f.1) ∧
  (∀ x y : C, ZFSet.pair x.1 y.1 ∈ f.1 → StepRealize C θ π x f y)

section ApproxSemantics

variable {C : Set ZFSet.{u}} {n : ℕ}
variable {θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0}
variable {π : Fin n → C} {params : Fin (n + 3) → C}

theorem unaryRealize_approxPredicate
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (hstatic : ∀ i, params (staticIdx i) = π i)
    (A B R f : C)
    (hA : params domainIdx = A) (hB : params codomainIdx = B)
    (hR : params relationIdx = R) :
    UnaryRealize C (approxPredicate θ) params f ↔ IsRecApprox C θ π A B R f := by
  let _ := carrierStructure C
  have hsub : approxSubset.Realize params ![f] ↔
      (∀ z : C, z.1 ∈ f.1 → ∃ x y : C,
        x.1 ∈ A.1 ∧ y.1 ∈ B.1 ∧ z.1 = ZFSet.pair x.1 y.1) := by
    simp [approxSubset, FirstOrder.Language.BoundedFormula.realize_ex, hA, hB,
      realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair)]
    constructor
    · intro h z hzC hzf
      obtain ⟨x, hxC, y, ⟨hxA, hyB⟩, hyC, heq⟩ := h z hzC hzf
      exact ⟨x, hxA, hxC, y, hyB, hyC, heq⟩
    · intro h z hzC hzf
      obtain ⟨x, hxA, hxC, y, hyB, hyC, heq⟩ := h z hzC hzf
      exact ⟨x, hxC, y, ⟨hxA, hyB⟩, hyC, heq⟩
  have hfun : approxFunctional.Realize params ![f] ↔
      (∀ x y z : C, ZFSet.pair x.1 y.1 ∈ f.1 →
        ZFSet.pair x.1 z.1 ∈ f.1 → y = z) := by
    simp [approxFunctional,
      realize_pairMem (C := C) (htrans := htrans) (hpair := hpair)]
  have hclosed : approxClosed.Realize params ![f] ↔
      (∀ x y w : C, ZFSet.pair x.1 y.1 ∈ f.1 →
        ZFSet.pair w.1 x.1 ∈ R.1 → ∃ v : C, ZFSet.pair w.1 v.1 ∈ f.1) := by
    simp [approxClosed, FirstOrder.Language.BoundedFormula.realize_ex,
      realize_pairMem (C := C) (htrans := htrans) (hpair := hpair), hR]
  have hrec : (approxRecursive θ).Realize params ![f] ↔
      (∀ x y : C, ZFSet.pair x.1 y.1 ∈ f.1 → StepRealize C θ π x f y) := by
    simp [approxRecursive,
      realize_pairMem (C := C) (htrans := htrans) (hpair := hpair),
      realize_stepAt (C := C) (θ := θ) (π := π) (params := params)
        staticIdx ![1, 0, 2] hstatic]
  simp only [approxPredicate, UnaryRealize,
    FirstOrder.Language.BoundedFormula.realize_inf, hsub, hfun, hclosed, hrec]
  rfl

end ApproxSemantics

section Model

variable (M : ZFCTransModel.{u}) {n : ℕ}
variable (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
variable (π : Fin n → M.carrier) (A B R : M.carrier)

/-- Parameter assignment for the recursion formula. -/
def recParams : Fin (n + 3) → M.carrier := Fin.append π ![A, B, R]

@[simp] theorem recParams_static (i : Fin n) :
    recParams M π A B R (staticIdx i) = π i := by
  simp [recParams, staticIdx]

@[simp] theorem recParams_domain : recParams M π A B R domainIdx = A := by
  simp [recParams, domainIdx]

@[simp] theorem recParams_codomain : recParams M π A B R codomainIdx = B := by
  simp [recParams, codomainIdx]

@[simp] theorem recParams_relation : recParams M π A B R relationIdx = R := by
  simp [recParams, relationIdx]

/-- The internal product and its internal power set bounding all approximants. -/
noncomputable def recursionProduct : ZFSet.{u} := internalProd M A.2 B.2

noncomputable def recursionPower : ZFSet.{u} :=
  internalPowerset M (recursionProduct M A B) (internalProd_mem M A.2 B.2)

theorem recursionPower_mem : recursionPower M A B ∈ M.carrier :=
  internalPowerset_mem M _

/-- The internal set of all recursion approximants. -/
noncomputable def approximants : ZFSet.{u} :=
  Classical.choose (M.sep_mem (approxPredicate θ) (recParams M π A B R)
    (recursionPower_mem M A B))

theorem approximants_mem : approximants M θ π A B R ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem (approxPredicate θ) (recParams M π A B R)
    (recursionPower_mem M A B))).1

theorem mem_approximants (f : M.carrier) :
    f.1 ∈ approximants M θ π A B R ↔
      f.1 ∈ recursionPower M A B ∧ IsRecApprox M.carrier θ π A B R f := by
  let spec := (Classical.choose_spec (M.sep_mem (approxPredicate θ)
    (recParams M π A B R) (recursionPower_mem M A B))).2
  unfold approximants
  rw [spec f]
  exact and_congr_right fun _ => unaryRealize_approxPredicate M.transitive M.pair_mem
    (recParams_static M π A B R) A B R f
    (recParams_domain M π A B R) (recParams_codomain M π A B R)
    (recParams_relation M π A B R)

theorem approx_subset_product {f : M.carrier}
    (hf : IsRecApprox M.carrier θ π A B R f) :
    f.1 ⊆ recursionProduct M A B := by
  intro z hz
  have hzM : z ∈ M.carrier := M.transitive f.2 hz
  obtain ⟨x, y, hxA, hyB, rfl⟩ := hf.1 ⟨z, hzM⟩ hz
  exact (mem_internalProd M A.2 B.2).mpr (ZFSet.pair_mem_prod.mpr ⟨hxA, hyB⟩)

theorem approx_mem_power {f : M.carrier}
    (hf : IsRecApprox M.carrier θ π A B R f) : f.1 ∈ recursionPower M A B :=
  (mem_internalPowerset M _).mpr ⟨f.2, approx_subset_product M θ π A B R hf⟩

/-- The union of all internal approximants. -/
noncomputable def recUnion : ZFSet.{u} := (approximants M θ π A B R).sUnion

theorem recUnion_mem : recUnion M θ π A B R ∈ M.carrier :=
  M.union_mem (approximants_mem M θ π A B R)

theorem mem_recUnion_iff {z : ZFSet.{u}} :
    z ∈ recUnion M θ π A B R ↔
      ∃ f : M.carrier, IsRecApprox M.carrier θ π A B R f ∧ z ∈ f.1 := by
  rw [recUnion, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨f, hf, hz⟩
    have hfM : f ∈ M.carrier := M.transitive (approximants_mem M θ π A B R) hf
    have hf' := (mem_approximants M θ π A B R ⟨f, hfM⟩).mp hf
    exact ⟨⟨f, hfM⟩, hf'.2, hz⟩
  · rintro ⟨f, hf, hz⟩
    exact ⟨f.1, (mem_approximants M θ π A B R f).mpr
      ⟨approx_mem_power M θ π A B R hf, hf⟩, hz⟩

theorem IsRecApprox.mem_coordinates {f x y : M.carrier}
    (hf : IsRecApprox M.carrier θ π A B R f)
    (hxy : ZFSet.pair x.1 y.1 ∈ f.1) : x.1 ∈ A.1 ∧ y.1 ∈ B.1 := by
  let z : M.carrier := ⟨ZFSet.pair x.1 y.1, kuratowskiPair_mem M x.2 y.2⟩
  obtain ⟨a, b, ha, hb, heq⟩ := hf.1 z hxy
  have heq' : ZFSet.pair x.1 y.1 = ZFSet.pair a.1 b.1 := heq
  obtain ⟨hxa, hyb⟩ := ZFSet.pair_inj.mp heq'
  rw [hxa, hyb]
  exact ⟨ha, hb⟩

/-- The step depends only on values at predecessors. -/
def StepExtensional : Prop :=
  ∀ x f g y : M.carrier,
    (∀ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 →
      (ZFSet.pair w.1 v.1 ∈ f.1 ↔ ZFSet.pair w.1 v.1 ∈ g.1)) →
    (StepRealize M.carrier θ π x f y ↔ StepRealize M.carrier θ π x g y)

/-- At every internal graph the step has an output in `B`. -/
def StepTotal : Prop :=
  ∀ x f : M.carrier, ∃ y : M.carrier, y.1 ∈ B.1 ∧ StepRealize M.carrier θ π x f y

/-- The step has at most one output in `B`. -/
def StepUnique : Prop :=
  ∀ x f y z : M.carrier, y.1 ∈ B.1 → z.1 ∈ B.1 →
    StepRealize M.carrier θ π x f y → StepRealize M.carrier θ π x f z → y = z

/-- The union as an object of the carrier. -/
noncomputable def recUnionCarrier : M.carrier := ⟨recUnion M θ π A B R, recUnion_mem M θ π A B R⟩

/-- Any two approximants agree on their common domain. -/
theorem recApprox_value_unique
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    {f g : M.carrier} (hf : IsRecApprox M.carrier θ π A B R f)
    (hg : IsRecApprox M.carrier θ π A B R g) :
    ∀ (x : ZFSet.{u}) (_hx : x ∈ M.carrier) (y z : M.carrier),
      ZFSet.pair x y.1 ∈ f.1 → ZFSet.pair x z.1 ∈ g.1 → y = z := by
  intro x
  refine wf.induction (C := fun x : ZFSet.{u} =>
    ∀ (hx : x ∈ M.carrier) (y z : M.carrier),
      ZFSet.pair x y.1 ∈ f.1 → ZFSet.pair x z.1 ∈ g.1 → y = z) x ?_
  intro x ih hx y z hxy hxz
  let xc : M.carrier := ⟨x, hx⟩
  change ZFSet.pair xc.1 y.1 ∈ f.1 at hxy
  change ZFSet.pair xc.1 z.1 ∈ g.1 at hxz
  have hyB := (IsRecApprox.mem_coordinates M θ π A B R hf hxy).2
  have hzB := (IsRecApprox.mem_coordinates M θ π A B R hg hxz).2
  have hagree : ∀ w v : M.carrier, ZFSet.pair w.1 xc.1 ∈ R.1 →
      (ZFSet.pair w.1 v.1 ∈ f.1 ↔ ZFSet.pair w.1 v.1 ∈ g.1) := by
    intro w v hwr
    constructor
    · intro hv
      obtain ⟨vg, hvg⟩ := hg.2.2.1 xc z w hxz hwr
      have e : v = vg := ih w.1 hwr w.2 v vg hv hvg
      simpa [e] using hvg
    · intro hv
      obtain ⟨vf, hvf⟩ := hf.2.2.1 xc y w hxy hwr
      have e : vf = v := ih w.1 hwr w.2 vf v hvf hv
      simpa [e] using hvf
  have hsy : StepRealize M.carrier θ π xc g y :=
    (hext xc f g y hagree).mp (hf.2.2.2 xc y hxy)
  exact hunique xc g y z hyB hzB hsy (hg.2.2.2 xc z hxz)

/-- The union of all approximants is itself an approximant. -/
theorem isRecApprox_recUnion
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B) :
    IsRecApprox M.carrier θ π A B R (recUnionCarrier M θ π A B R) := by
  let U := recUnionCarrier M θ π A B R
  have hsubset : ∀ z : M.carrier, z.1 ∈ U.1 → ∃ x y : M.carrier,
      x.1 ∈ A.1 ∧ y.1 ∈ B.1 ∧ z.1 = ZFSet.pair x.1 y.1 := by
    intro z hz
    obtain ⟨f, hf, hzf⟩ := (mem_recUnion_iff M θ π A B R).mp hz
    exact hf.1 z hzf
  have hfun : ∀ x y z : M.carrier, ZFSet.pair x.1 y.1 ∈ U.1 →
      ZFSet.pair x.1 z.1 ∈ U.1 → y = z := by
    intro x y z hxy hxz
    obtain ⟨f, hf, hxyf⟩ := (mem_recUnion_iff M θ π A B R).mp hxy
    obtain ⟨g, hg, hxzg⟩ := (mem_recUnion_iff M θ π A B R).mp hxz
    exact recApprox_value_unique M θ π A B R wf hext hunique hf hg x.1 x.2 y z hxyf hxzg
  have hclosed : ∀ x y w : M.carrier, ZFSet.pair x.1 y.1 ∈ U.1 →
      ZFSet.pair w.1 x.1 ∈ R.1 → ∃ v : M.carrier, ZFSet.pair w.1 v.1 ∈ U.1 := by
    intro x y w hxy hwr
    obtain ⟨f, hf, hxyf⟩ := (mem_recUnion_iff M θ π A B R).mp hxy
    obtain ⟨v, hv⟩ := hf.2.2.1 x y w hxyf hwr
    exact ⟨v, (mem_recUnion_iff M θ π A B R).mpr ⟨f, hf, hv⟩⟩
  have hrec : ∀ x y : M.carrier, ZFSet.pair x.1 y.1 ∈ U.1 →
      StepRealize M.carrier θ π x U y := by
    intro x y hxy
    obtain ⟨f, hf, hxyf⟩ := (mem_recUnion_iff M θ π A B R).mp hxy
    apply (hext x f U y ?_).mp (hf.2.2.2 x y hxyf)
    intro w v hwr
    constructor
    · intro hv
      exact (mem_recUnion_iff M θ π A B R).mpr ⟨f, hf, hv⟩
    · intro hv
      obtain ⟨g, hg, hvg⟩ := (mem_recUnion_iff M θ π A B R).mp hv
      obtain ⟨vf, hvf⟩ := hf.2.2.1 x y w hxyf hwr
      have e : vf = v := recApprox_value_unique M θ π A B R wf hext hunique hf hg
        w.1 w.2 vf v hvf hvg
      simpa [e] using hvf
  exact ⟨hsubset, hfun, hclosed, hrec⟩

/-- Adjoin one ordered pair to an internal graph. -/
def extendGraph (U x y : M.carrier) : M.carrier where
  val := insert (ZFSet.pair x.1 y.1) U.1
  property := by
    rw [ZFSet.insert_eq]
    exact union_pair_mem M (singleton_mem M (kuratowskiPair_mem M x.2 y.2)) U.2

@[simp] theorem mem_extendGraph {U x y : M.carrier} {z : ZFSet.{u}} :
    z ∈ (extendGraph M U x y).1 ↔ z = ZFSet.pair x.1 y.1 ∨ z ∈ U.1 :=
  ZFSet.mem_insert_iff

/-- If all predecessors of a missing node already have values, adjoining its
new value preserves the approximant property. -/
theorem isRecApprox_extend_recUnion
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    {x y : M.carrier} (hxA : x.1 ∈ A.1) (hyB : y.1 ∈ B.1)
    (hno : ∀ v : M.carrier, ZFSet.pair x.1 v.1 ∉ recUnion M θ π A B R)
    (hsy : StepRealize M.carrier θ π x (recUnionCarrier M θ π A B R) y)
    (ih : ∀ w : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 →
      ∃ v : M.carrier, ZFSet.pair w.1 v.1 ∈ recUnion M θ π A B R) :
    IsRecApprox M.carrier θ π A B R
      (extendGraph M (recUnionCarrier M θ π A B R) x y) := by
  let U := recUnionCarrier M θ π A B R
  let F := extendGraph M U x y
  have hU : IsRecApprox M.carrier θ π A B R U := isRecApprox_recUnion M θ π A B R wf hext hunique
  have hsubset : ∀ z : M.carrier, z.1 ∈ F.1 → ∃ a b : M.carrier,
      a.1 ∈ A.1 ∧ b.1 ∈ B.1 ∧ z.1 = ZFSet.pair a.1 b.1 := by
    intro z hz
    simp only [F, mem_extendGraph] at hz
    rcases hz with hz | hz
    · exact ⟨x, y, hxA, hyB, hz⟩
    · exact hU.1 z hz
  have hfun : ∀ a b c : M.carrier, ZFSet.pair a.1 b.1 ∈ F.1 →
      ZFSet.pair a.1 c.1 ∈ F.1 → b = c := by
    intro a b c hb hc
    simp only [F, mem_extendGraph] at hb hc
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact Subtype.ext (ZFSet.pair_inj.mp (hb.trans hc.symm)).2
    · have ha : a = x := Subtype.ext (ZFSet.pair_inj.mp hb).1
      subst a
      exact False.elim (hno c hc)
    · have ha : a = x := Subtype.ext (ZFSet.pair_inj.mp hc).1
      subst a
      exact False.elim (hno b hb)
    · exact hU.2.1 a b c hb hc
  have hclosed : ∀ a b w : M.carrier, ZFSet.pair a.1 b.1 ∈ F.1 →
      ZFSet.pair w.1 a.1 ∈ R.1 → ∃ v : M.carrier, ZFSet.pair w.1 v.1 ∈ F.1 := by
    intro a b w hab hwr
    simp only [F, mem_extendGraph] at hab
    rcases hab with hab | hab
    · have ha : a = x := Subtype.ext (ZFSet.pair_inj.mp hab).1
      subst a
      obtain ⟨v, hv⟩ := ih w hwr
      exact ⟨v, ZFSet.mem_insert_of_mem _ hv⟩
    · obtain ⟨v, hv⟩ := hU.2.2.1 a b w hab hwr
      exact ⟨v, ZFSet.mem_insert_of_mem _ hv⟩
  have hrec : ∀ a b : M.carrier, ZFSet.pair a.1 b.1 ∈ F.1 →
      StepRealize M.carrier θ π a F b := by
    intro a b hab
    simp only [F, mem_extendGraph] at hab
    rcases hab with hab | hab
    · obtain ⟨hax, hby⟩ := ZFSet.pair_inj.mp hab
      have ha : a = x := Subtype.ext hax
      have hb : b = y := Subtype.ext hby
      subst a
      subst b
      apply (hext x U F y ?_).mp hsy
      intro w v hwr
      constructor
      · intro hv
        exact ZFSet.mem_insert_of_mem _ hv
      · intro hv
        simp only [F, mem_extendGraph] at hv
        rcases hv with hv | hv
        · have hwx : w = x := Subtype.ext (ZFSet.pair_inj.mp hv).1
          subst w
          exact False.elim ((wf.asymmetric _ _ hwr) hwr)
        · exact hv
    · apply (hext a U F b ?_).mp (hU.2.2.2 a b hab)
      intro w v hwr
      constructor
      · intro hv
        exact ZFSet.mem_insert_of_mem _ hv
      · intro hv
        simp only [F, mem_extendGraph] at hv
        rcases hv with hv | hv
        · have hwx : w = x := Subtype.ext (ZFSet.pair_inj.mp hv).1
          subst w
          obtain ⟨z, hz⟩ := hU.2.2.1 a b x hab hwr
          exact False.elim (hno z hz)
        · exact hv
  exact ⟨hsubset, hfun, hclosed, hrec⟩

/-- The union is defined at every point of `A`, provided the relation stays
inside `A` and the step is total on the internal codomain. -/
theorem recUnion_has_value
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    (htotal : StepTotal M θ π B) (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1) :
    ∀ (x : ZFSet.{u}) (_hxM : x ∈ M.carrier) (_hxA : x ∈ A.1),
      ∃ y : M.carrier, ZFSet.pair x y.1 ∈ recUnion M θ π A B R := by
  intro x
  refine wf.induction (C := fun x : ZFSet.{u} => x ∈ M.carrier → x ∈ A.1 →
    ∃ y : M.carrier, ZFSet.pair x y.1 ∈ recUnion M θ π A B R) x ?_
  intro x ih hxM hxA
  let xc : M.carrier := ⟨x, hxM⟩
  by_cases h : ∃ y : M.carrier, ZFSet.pair x y.1 ∈ recUnion M θ π A B R
  · exact h
  · have hno : ∀ v : M.carrier, ZFSet.pair xc.1 v.1 ∉ recUnion M θ π A B R := by
      intro v hv
      exact h ⟨v, hv⟩
    have ih' : ∀ w : M.carrier, ZFSet.pair w.1 xc.1 ∈ R.1 →
        ∃ v : M.carrier, ZFSet.pair w.1 v.1 ∈ recUnion M θ π A B R := by
      intro w hwr
      have hwA : w.1 ∈ A.1 := (ZFSet.pair_mem_prod.mp (hRsub hwr)).1
      exact ih w.1 hwr w.2 hwA
    obtain ⟨y, hyB, hsy⟩ := htotal xc (recUnionCarrier M θ π A B R)
    have hF : IsRecApprox M.carrier θ π A B R
        (extendGraph M (recUnionCarrier M θ π A B R) xc y) :=
      isRecApprox_extend_recUnion M θ π A B R wf hext hunique hxA hyB hno hsy ih'
    refine ⟨y, (mem_recUnion_iff M θ π A B R).mpr
      ⟨extendGraph M (recUnionCarrier M θ π A B R) xc y, hF, ?_⟩⟩
    exact ZFSet.mem_insert _ _

/-- The union is a total internal functional graph from `A` to `B`. -/
theorem recUnion_isFunc
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    (htotal : StepTotal M θ π B) (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1) :
    ZFSet.IsFunc A.1 B.1 (recUnion M θ π A B R) := by
  have hU := isRecApprox_recUnion M θ π A B R wf hext hunique
  constructor
  · intro z hz
    have hzM : z ∈ M.carrier := M.transitive (recUnion_mem M θ π A B R) hz
    obtain ⟨x, y, hxA, hyB, heq⟩ := hU.1 ⟨z, hzM⟩ hz
    change z = ZFSet.pair x.1 y.1 at heq
    rw [heq]
    exact ZFSet.pair_mem_prod.mpr ⟨hxA, hyB⟩
  · intro x hxA
    have hxM : x ∈ M.carrier := M.transitive A.2 hxA
    obtain ⟨y, hy⟩ := recUnion_has_value M θ π A B R wf hext hunique htotal hRsub x hxM hxA
    refine ⟨y.1, hy, ?_⟩
    intro w hw
    have hwM : w ∈ M.carrier :=
      (mem_carrier_of_pair_mem (M := M) (recUnion_mem M θ π A B R) hw).2
    let xc : M.carrier := ⟨x, hxM⟩
    let wc : M.carrier := ⟨w, hwM⟩
    have he : y = wc := hU.2.1 xc y wc hy hw
    exact (congrArg Subtype.val he).symm

/-- Exact specification of the recursively defined internal graph. -/
theorem recUnion_spec
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    (htotal : StepTotal M θ π B) (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1)
    (x y : M.carrier) :
    ZFSet.pair x.1 y.1 ∈ recUnion M θ π A B R ↔
      x.1 ∈ A.1 ∧ y.1 ∈ B.1 ∧ StepRealize M.carrier θ π x (recUnionCarrier M θ π A B R) y := by
  have hU := isRecApprox_recUnion M θ π A B R wf hext hunique
  constructor
  · intro hxy
    exact ⟨(IsRecApprox.mem_coordinates M θ π A B R hU hxy).1,
      (IsRecApprox.mem_coordinates M θ π A B R hU hxy).2, hU.2.2.2 x y hxy⟩
  · rintro ⟨hxA, hyB, hsy⟩
    obtain ⟨z, hz⟩ := recUnion_has_value M θ π A B R wf hext hunique htotal hRsub x.1 x.2 hxA
    have hzB := (IsRecApprox.mem_coordinates M θ π A B R hU hz).2
    have he : z = y := hunique x (recUnionCarrier M θ π A B R) z y hzB hyB
      (hU.2.2.2 x z hz) hsy
    simpa [he] using hz

/-- General internal well-founded recursion with a uniform internal codomain.
The step itself is a genuine bounded formula, and all collection is done by
internal Separation, Power Set, and Union. -/
theorem internal_recursion_exists
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    (htotal : StepTotal M θ π B) (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1) :
    ∃ F : M.carrier, ZFSet.IsFunc A.1 B.1 F.1 ∧
      (∀ x y : M.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
        StepRealize M.carrier θ π x F y) := by
  refine ⟨recUnionCarrier M θ π A B R, recUnion_isFunc M θ π A B R wf hext hunique htotal hRsub, ?_⟩
  exact (isRecApprox_recUnion M θ π A B R wf hext hunique).2.2.2

/-- Every total recursive graph is itself an approximant. -/
theorem isRecApprox_of_isFunc
    (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1) {F : M.carrier}
    (hF : ZFSet.IsFunc A.1 B.1 F.1)
    (hFrec : ∀ x y : M.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      StepRealize M.carrier θ π x F y) : IsRecApprox M.carrier θ π A B R F := by
  have hsubset : ∀ z : M.carrier, z.1 ∈ F.1 → ∃ x y : M.carrier,
      x.1 ∈ A.1 ∧ y.1 ∈ B.1 ∧ z.1 = ZFSet.pair x.1 y.1 := by
    intro z hz
    obtain ⟨x, hxA, y, hyB, heq⟩ := ZFSet.mem_prod.mp (hF.1 hz)
    exact ⟨⟨x, M.transitive A.2 hxA⟩, ⟨y, M.transitive B.2 hyB⟩, hxA, hyB, heq⟩
  have hfun : ∀ x y z : M.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      ZFSet.pair x.1 z.1 ∈ F.1 → y = z := by
    intro x y z hxy hxz
    have hxA := (ZFSet.pair_mem_prod.mp (hF.1 hxy)).1
    obtain ⟨w, _hw, huniq⟩ := hF.2 x.1 hxA
    exact Subtype.ext ((huniq y.1 hxy).trans (huniq z.1 hxz).symm)
  have hclosed : ∀ x y w : M.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      ZFSet.pair w.1 x.1 ∈ R.1 → ∃ v : M.carrier, ZFSet.pair w.1 v.1 ∈ F.1 := by
    intro x y w hxy hwr
    have hwA := (ZFSet.pair_mem_prod.mp (hRsub hwr)).1
    obtain ⟨v, hv, _⟩ := hF.2 w.1 hwA
    have hvB := (ZFSet.pair_mem_prod.mp (hF.1 hv)).2
    exact ⟨⟨v, M.transitive B.2 hvB⟩, hv⟩
  exact ⟨hsubset, hfun, hclosed, hFrec⟩

/-- The maximal union is the unique total recursive graph. -/
theorem eq_recUnion_of_isFunc
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1)
    {F : M.carrier} (hF : ZFSet.IsFunc A.1 B.1 F.1)
    (hFrec : ∀ x y : M.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      StepRealize M.carrier θ π x F y) : F.1 = recUnion M θ π A B R := by
  have hFa : IsRecApprox M.carrier θ π A B R F :=
    isRecApprox_of_isFunc M θ π A B R hRsub hF hFrec
  have hUa := isRecApprox_recUnion M θ π A B R wf hext hunique
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact (mem_recUnion_iff M θ π A B R).mpr ⟨F, hFa, hz⟩
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive (recUnion_mem M θ π A B R) hz
    obtain ⟨x, y, hxA, _hyB, heq⟩ := hUa.1 ⟨z, hzM⟩ hz
    change z = ZFSet.pair x.1 y.1 at heq
    have hxyU : ZFSet.pair x.1 y.1 ∈ recUnion M θ π A B R := by
      rwa [← heq]
    obtain ⟨w, hw, _⟩ := hF.2 x.1 hxA
    have hwB := (ZFSet.pair_mem_prod.mp (hF.1 hw)).2
    let wc : M.carrier := ⟨w, M.transitive B.2 hwB⟩
    have he : wc = y := recApprox_value_unique M θ π A B R wf hext hunique hFa hUa
      x.1 x.2 wc y hw hxyU
    have he' : w = y.1 := congrArg Subtype.val he
    rw [heq, ← he']
    exact hw

/-- Existence and uniqueness of internal well-founded recursion, with no
external-separation or external-family premise. -/
theorem internal_recursion_exists_unique
    (wf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1))
    (hext : StepExtensional M θ π R) (hunique : StepUnique M θ π B)
    (htotal : StepTotal M θ π B) (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1) :
    ∃! F : M.carrier, ZFSet.IsFunc A.1 B.1 F.1 ∧
      (∀ x y : M.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
        StepRealize M.carrier θ π x F y) := by
  refine ⟨recUnionCarrier M θ π A B R,
    ⟨recUnion_isFunc M θ π A B R wf hext hunique htotal hRsub,
      (isRecApprox_recUnion M θ π A B R wf hext hunique).2.2.2⟩, ?_⟩
  intro F hF
  exact Subtype.ext (eq_recUnion_of_isFunc M θ π A B R wf hext hunique hRsub hF.1 hF.2)

#print axioms internal_recursion_exists_unique
#print axioms recUnion_spec

end Model

end InternalRecursion

namespace ZFCForcingTheorem.NeemanReplacement

open FirstOrder
open ZFCForcingHL

universe u

/-- The uniform ternary graph needed when both names in a binary formula and
its forcing condition vary over internal sets. -/
def binaryForcingSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (A D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ ρ η r : ZFSet.{u}, ρ ∈ A ∧ η ∈ D ∧ r ∈ ℙ.P ∧
    z = ZFSet.pair (ZFSet.pair ρ η) r ∧ Forces ℙ r φ π ![ρ, η])
    (ZFSet.prod (ZFSet.prod A D) ℙ.P)

@[simp] theorem mem_binaryForcingSet {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 2}
    {π : Fin k → ZFSet.{u}} {A D z : ZFSet.{u}} :
    z ∈ binaryForcingSet ℙ φ π A D ↔
      ∃ ρ η r : ZFSet.{u}, ρ ∈ A ∧ η ∈ D ∧ r ∈ ℙ.P ∧
        z = ZFSet.pair (ZFSet.pair ρ η) r ∧ Forces ℙ r φ π ![ρ, η] := by
  rw [binaryForcingSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨_hz, ρ, η, r, hρ, hη, hr, he, hforce⟩
    exact ⟨ρ, η, r, hρ, hη, hr, he, hforce⟩
  · rintro ⟨ρ, η, r, hρ, hη, hr, he, hforce⟩
    subst z
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hρ, hη⟩, hr⟩,
      ρ, η, r, hρ, hη, hr, rfl, hforce⟩

/-- A consequence of the desired fully uniform bounded representation of
`Forces`; fixed-fibre `ForcingTheoremHolds.definability` is not sufficient. -/
def UniformBinaryForcing {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
    ∀ {A D : ZFSet.{u}}, A ∈ M.carrier → D ∈ M.carrier →
      binaryForcingSet ℙ φ π A D ∈ M.carrier

/-- Full-carrier positive control for the graph interface. -/
theorem fullUniformBinary (ℙ : ForcingPoset fullZFCTransModel.{u}) :
    UniformBinaryForcing ℙ := by
  intro k φ π _hπ A D _hA _hD
  exact mem_fullZFCTransModel _

/-- Neeman's collection of output names, stated without any external family
being passed to internal Replacement. -/
def PNameOutputCollection {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
    ∀ {A : ZFSet.{u}}, A ∈ M.carrier →
      ∃ D : ZFSet.{u}, D ∈ M.carrier ∧
        (∀ η ∈ D, η ∈ M.carrier ∧ IsPName ℙ η) ∧
        ∀ ρ p : ZFSet.{u}, ρ ∈ A → p ∈ ℙ.P →
          (∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
            Forces ℙ p φ π ![ρ, η]) →
          ∃ η ∈ D, Forces ℙ p φ π ![ρ, η]

/-- An external choice of output names.  This is deliberately not passed to
internal Replacement; it is used only to expose and test the collection gap. -/
noncomputable def selectedOutput {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (A : ZFSet.{u})
    (e : ↥A × ↥ℙ.P) : ZFSet.{u} := by
  classical
  exact if h : ∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
    Forces ℙ e.2.1 φ π ![e.1.1, η] then Classical.choose h else ∅

theorem selectedOutput_data {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (A : ZFSet.{u}) (e : ↥A × ↥ℙ.P) :
    selectedOutput ℙ φ π A e ∈ M.carrier ∧ IsPName ℙ (selectedOutput ℙ φ π A e) := by
  classical
  by_cases h : ∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
    Forces ℙ e.2.1 φ π ![e.1.1, η]
  · rw [selectedOutput, dif_pos h]
    exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  · rw [selectedOutput, dif_neg h]
    exact ⟨empty_mem M, isPName_empty ℙ⟩

theorem selectedOutput_forces {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (A : ZFSet.{u}) (e : ↥A × ↥ℙ.P)
    (h : ∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
      Forces ℙ e.2.1 φ π ![e.1.1, η]) :
    Forces ℙ e.2.1 φ π ![e.1.1, selectedOutput ℙ φ π A e] := by
  rw [selectedOutput, dif_pos h]
  exact (Classical.choose_spec h).2.2

/-- The externally collected range of `selectedOutput`. -/
noncomputable def outputNameRange {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (selectedOutput ℙ φ π A)

theorem outputNameRange_names {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (A : ZFSet.{u}) :
    ∀ η ∈ outputNameRange ℙ φ π A, η ∈ M.carrier ∧ IsPName ℙ η := by
  intro η hη
  obtain ⟨e, he⟩ := ZFSet.mem_range.mp hη
  rw [← he]
  exact selectedOutput_data ℙ φ π A e

theorem outputNameRange_covers {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) {A ρ p : ZFSet.{u}} (hρ : ρ ∈ A) (hp : p ∈ ℙ.P)
    (h : ∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
      Forces ℙ p φ π ![ρ, η]) :
    ∃ η ∈ outputNameRange ℙ φ π A, Forces ℙ p φ π ![ρ, η] := by
  let e : ↥A × ↥ℙ.P := (⟨ρ, hρ⟩, ⟨p, hp⟩)
  exact ⟨selectedOutput ℙ φ π A e, ZFSet.mem_range_self e,
    selectedOutput_forces ℙ φ π A e h⟩

/-- The exact ordinal bound used in Neeman's Lemma 1.25. -/
def PNameRankBound {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
    ∀ {A : ZFSet.{u}}, A ∈ M.carrier →
      ∃ δ : ZFSet.{u}, IsInternalOrdinal M δ ∧
        ∀ ρ p : ZFSet.{u}, ρ ∈ A → p ∈ ℙ.P →
          (∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
            Forces ℙ p φ π ![ρ, η]) →
          ∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
            ZFSet.rank η < ZFSet.rank δ ∧ Forces ℙ p φ π ![ρ, η]

/-- Positive control: over the full carrier the external range is internal. -/
theorem fullOutputCollection (ℙ : ForcingPoset fullZFCTransModel.{u}) :
    PNameOutputCollection ℙ := by
  intro k φ π _hπ A _hA
  exact ⟨outputNameRange ℙ φ π A, mem_fullZFCTransModel _,
    outputNameRange_names ℙ φ π A,
    fun ρ p hρ hp h => outputNameRange_covers ℙ φ π hρ hp h⟩

/-- Positive control for the ordinal conversions in `PNameRankBound`. -/
theorem fullRankBound (ℙ : ForcingPoset fullZFCTransModel.{u}) :
    PNameRankBound ℙ := by
  intro k φ π _hπ A _hA
  let D := outputNameRange ℙ φ π A
  refine ⟨(ZFSet.rank D).toZFSet,
    ⟨mem_fullZFCTransModel _, ZFSet.isOrdinal_toZFSet _⟩, ?_⟩
  intro ρ p hρ hp h
  obtain ⟨η, hηD, hforce⟩ := outputNameRange_covers ℙ φ π hρ hp h
  exact ⟨η, mem_fullZFCTransModel _, (outputNameRange_names ℙ φ π A η hηD).2,
    by simpa [D] using ZFSet.rank_lt_of_mem hηD, hforce⟩

/-- An internal von Neumann level, using the ordinal represented by `δ`. -/
def IsVonNeumannLevel (M : ZFCTransModel.{u}) (δ V : ZFSet.{u}) : Prop :=
  ∀ η : ZFSet.{u}, η ∈ V ↔ η ∈ M.carrier ∧ ZFSet.rank η < ZFSet.rank δ

def HasVonNeumannLevels (M : ZFCTransModel.{u}) : Prop :=
  ∀ δ : ZFSet.{u}, IsInternalOrdinal M δ →
    ∃ V : ZFSet.{u}, V ∈ M.carrier ∧ IsVonNeumannLevel M δ V

/-- A genuine bounded representation of hereditary names, not merely ambient
classical definability. -/
def IsPNameRepresentable {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∃ ψ : setLanguage.BoundedFormula (Fin 1) 1,
    ∀ η : M.carrier,
      UnaryRealize M.carrier ψ ![⟨ℙ.P, ℙ.P_mem⟩] η ↔ IsPName ℙ η.1

/-- An internal level of hereditary names below the rank of an internal
ordinal. -/
def IsPNameLevel {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (δ V : ZFSet.{u}) : Prop :=
  ∀ η : ZFSet.{u}, η ∈ V ↔ η ∈ M.carrier ∧ IsPName ℙ η ∧
    ZFSet.rank η < ZFSet.rank δ

def HasPNameLevels {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ δ : ZFSet.{u}, IsInternalOrdinal M δ →
    ∃ V : ZFSet.{u}, V ∈ M.carrier ∧ IsPNameLevel ℙ δ V

/-- Internal Separation turns a von Neumann level into the corresponding level
of hereditary names; no external separation is involved. -/
theorem pNameLevels_of_vonNeumann {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hV : HasVonNeumannLevels M) (hNames : IsPNameRepresentable ℙ) :
    HasPNameLevels ℙ := by
  intro δ hδ
  obtain ⟨V, hVM, hVδ⟩ := hV δ hδ
  obtain ⟨ψ, hψ⟩ := hNames
  obtain ⟨W, hWM, hW⟩ := M.sep_mem ψ ![⟨ℙ.P, ℙ.P_mem⟩] hVM
  refine ⟨W, hWM, ?_⟩
  intro η
  rw [mem_of_separation_ambient M hWM hW]
  constructor
  · rintro ⟨hηM, hηV, hform⟩
    exact ⟨hηM, (hψ ⟨η, hηM⟩).mp hform, ((hVδ η).mp hηV).2⟩
  · rintro ⟨hηM, hηN, hrank⟩
    exact ⟨hηM, (hVδ η).mpr ⟨hηM, hrank⟩, (hψ ⟨η, hηM⟩).mpr hηN⟩

/-- Rank bounds plus internal name levels give precisely the collection input
used by the range-name construction. -/
theorem outputCollection_of_rankBound {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (hRank : PNameRankBound ℙ)
    (hLevels : HasPNameLevels ℙ) : PNameOutputCollection ℙ := by
  intro k φ π hπ A hA
  obtain ⟨δ, hδ, hbound⟩ := hRank φ π hπ hA
  obtain ⟨V, hVM, hV⟩ := hLevels δ hδ
  refine ⟨V, hVM, ?_, ?_⟩
  · intro η hη
    exact ⟨(hV η).mp hη |>.1, (hV η).mp hη |>.2.1⟩
  · intro ρ p hρ hp hex
    obtain ⟨η, hηM, hηN, hrank, hforce⟩ := hbound ρ p hρ hp hex
    exact ⟨η, (hV η).mpr ⟨hηM, hηN, hrank⟩, hforce⟩

theorem outputCollection_of_rankBound_representable {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (hRank : PNameRankBound ℙ)
    (hV : HasVonNeumannLevels M) (hNames : IsPNameRepresentable ℙ) :
    PNameOutputCollection ℙ :=
  outputCollection_of_rankBound hRank (pNameLevels_of_vonNeumann hV hNames)

namespace SetFormula

/-- Parameters are the input name `τ`, the order graph, and a uniform binary
forcing graph.  The bounded variable is a prospective range-name entry. -/
def replacementBody : setLanguage.BoundedFormula (Fin 3) 6 :=
  ZFCForcingHL.SetFormula.isKPair (ZFCForcingHL.SetFormula.bvar 0)
      (ZFCForcingHL.SetFormula.bvar 1) (ZFCForcingHL.SetFormula.bvar 2) ⊓
    (Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 3)
      (ZFCForcingHL.SetFormula.bvar 4) (ZFCForcingHL.SetFormula.param 0) ⊓
      (Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 2)
        (ZFCForcingHL.SetFormula.bvar 4) (ZFCForcingHL.SetFormula.param 1) ⊓
        (ZFCForcingHL.SetFormula.isKPair (ZFCForcingHL.SetFormula.bvar 5)
          (ZFCForcingHL.SetFormula.bvar 3) (ZFCForcingHL.SetFormula.bvar 1) ⊓
          Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 5)
            (ZFCForcingHL.SetFormula.bvar 2) (ZFCForcingHL.SetFormula.param 2))))

def replacementPredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  replacementBody.ex.ex.ex.ex.ex

end SetFormula

/-- Semantics of `replacementPredicate`. -/
theorem unaryRealize_replacementPredicate (M : ZFCTransModel.{u})
    (params : Fin 3 → M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier SetFormula.replacementPredicate params z ↔
      ∃ η r ρ q e : M.carrier,
        z.1 = ZFSet.pair η.1 r.1 ∧
        ZFSet.pair ρ.1 q.1 ∈ (params 0).1 ∧
        ZFSet.pair r.1 q.1 ∈ (params 1).1 ∧
        e.1 = ZFSet.pair ρ.1 η.1 ∧
        ZFSet.pair e.1 r.1 ∈ (params 2).1 := by
  let _ := carrierStructure M.carrier
  change (SetFormula.replacementPredicate.Realize params ![z] ↔ _)
  simp [SetFormula.replacementPredicate, SetFormula.replacementBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem M.transitive M.pair_mem,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier
      (C := M.carrier) (htrans := M.transitive) (hpair := M.pair_mem)]

/-- Neeman's exact range name.  Its entries are `⟨η,r⟩` with `η ∈ D` and, for
some `⟨ρ,q⟩ ∈ τ`, both `r ≤ q` and `r ⊩ φ(ρ,η)`. -/
noncomputable def replacementName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) {τ A D : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hD : D ∈ M.carrier) (hF : binaryForcingSet ℙ φ π A D ∈ M.carrier) :
    ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.replacementPredicate
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨binaryForcingSet ℙ φ π A D, hF⟩]
    (pairBound_mem M hD ℙ.P_mem))

theorem replacementName_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) {τ A D : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hD : D ∈ M.carrier) (hF : binaryForcingSet ℙ φ π A D ∈ M.carrier) :
    replacementName ℙ φ π hτ hD hF ∈ M.carrier := by
  unfold replacementName
  exact (Classical.choose_spec (M.sep_mem SetFormula.replacementPredicate
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨binaryForcingSet ℙ φ π A D, hF⟩]
    (pairBound_mem M hD ℙ.P_mem))).1

/-- Membership in the range name, with no semantic or external-separation
premise. -/
theorem mem_replacementName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 2}
    {π : Fin k → ZFSet.{u}} {τ A D : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hD : D ∈ M.carrier) (hF : binaryForcingSet ℙ φ π A D ∈ M.carrier)
    {z : ZFSet.{u}} :
    z ∈ replacementName ℙ φ π hτ hD hF ↔
      ∃ η r ρ q : ZFSet.{u}, η ∈ D ∧ ρ ∈ A ∧ z = ZFSet.pair η r ∧
        ZFSet.pair ρ q ∈ τ ∧ ℙ.le r q ∧ Forces ℙ r φ π ![ρ, η] := by
  let F := binaryForcingSet ℙ φ π A D
  let params : Fin 3 → M.carrier :=
    ![⟨τ, hτ⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨F, hF⟩]
  let B := pairBound M D ℙ.P hD ℙ.P_mem
  have hB : B ∈ M.carrier := pairBound_mem M hD ℙ.P_mem
  have hspec : ∀ w : M.carrier, w.1 ∈ replacementName ℙ φ π hτ hD hF ↔
      w.1 ∈ B ∧ UnaryRealize M.carrier SetFormula.replacementPredicate params w := by
    exact (Classical.choose_spec (M.sep_mem SetFormula.replacementPredicate params hB)).2
  constructor
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive (replacementName_mem ℙ φ π hτ hD hF) hz
    obtain ⟨_hzB, hform⟩ := (hspec ⟨z, hzM⟩).mp hz
    rw [unaryRealize_replacementPredicate] at hform
    obtain ⟨η, r, ρ, q, e, hzpair, houter, hle, he, heF⟩ := hform
    have hpairF : ZFSet.pair (ZFSet.pair ρ.1 η.1) r.1 ∈ F := by
      rw [← he]
      simpa [params] using heF
    obtain ⟨ρ', η', r', hρA, hηD, hrP, heq, hforce⟩ := mem_binaryForcingSet.mp hpairF
    obtain ⟨hinner, hrr⟩ := ZFSet.pair_inj.mp heq
    subst r'
    obtain ⟨hρ, hη⟩ := ZFSet.pair_inj.mp hinner
    subst ρ'
    subst η'
    refine ⟨η.1, r.1, ρ.1, q.1, hηD, hρA, hzpair, ?_, ?_, hforce⟩
    · simpa [params] using houter
    · change ZFSet.pair r.1 q.1 ∈ ℙ.leGraph
      simpa [params] using hle
  · rintro ⟨η, r, ρ, q, hηD, hρA, rfl, houter, hrq, hforce⟩
    have hρqM := mem_carrier_of_pair_mem (M := M) hτ houter
    have hηM : η ∈ M.carrier := M.transitive hD hηD
    have hrP : r ∈ ℙ.P := ℙ.le_left hrq
    have hrM : r ∈ M.carrier := ℙ.mem_carrier hrP
    have hpairM : ZFSet.pair η r ∈ M.carrier := pair_mem_pair M hηM hrM
    have hzB : ZFSet.pair η r ∈ B := pair_mem_pairBound M hD ℙ.P_mem hηD hrP
    have hpairF : ZFSet.pair (ZFSet.pair ρ η) r ∈ F :=
      mem_binaryForcingSet.mpr ⟨ρ, η, r, hρA, hηD, hrP, rfl, hforce⟩
    apply (hspec ⟨ZFSet.pair η r, hpairM⟩).mpr
    refine ⟨hzB, ?_⟩
    rw [unaryRealize_replacementPredicate]
    refine ⟨⟨η, hηM⟩, ⟨r, hrM⟩, ⟨ρ, hρqM.1⟩, ⟨q, hρqM.2⟩,
      ⟨ZFSet.pair ρ η, pair_mem_pair M hρqM.1 hηM⟩, rfl, ?_, ?_, rfl, ?_⟩
    · simpa [params] using houter
    · change ZFSet.pair r q ∈ ℙ.leGraph
      exact hrq
    · simpa [params] using hpairF

/-- Truth specialized to two varying internal names. -/
theorem binary_forces_iff_realize {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ) (hG : IsMGenericFilter ℙ G)
    {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
    {π : Fin k → ZFSet.{u}} (hπ : InternalNames ℙ π)
    {ρ η : ZFSet.{u}} (hρM : ρ ∈ M.carrier) (hρN : IsPName ℙ ρ)
    (hηM : η ∈ M.carrier) (hηN : IsPName ℙ η) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π ![ρ, η]) ↔
      BinaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ)
        ⟨valG G ρ, val_mem_mgCarrier hρM hρN⟩
        ⟨valG G η, val_mem_mgCarrier hηM hηN⟩ := by
  have hxs : InternalNames ℙ (![ρ, η] : Fin 2 → ZFSet.{u}) := by
    intro i
    fin_cases i
    · exact ⟨hρM, hρN⟩
    · exact ⟨hηM, hηN⟩
  exact (H.truth hG φ π ![ρ, η] hπ hxs).trans
    (realizeVal_binaryRealize ℙ G φ hπ hρM hρN hηM hηN)

/-- Every entry of the range name is a condition-labelled hereditary name. -/
theorem isPName_replacementName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 2}
    {π : Fin k → ZFSet.{u}} {τ A D : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hD : D ∈ M.carrier) (hF : binaryForcingSet ℙ φ π A D ∈ M.carrier)
    (hDnames : ∀ η ∈ D, η ∈ M.carrier ∧ IsPName ℙ η) :
    IsPName ℙ (replacementName ℙ φ π hτ hD hF) := by
  apply IsPName.intro
  intro z hz
  obtain ⟨η, r, ρ, q, hηD, _hρA, hz, _houter, hrq, _hforce⟩ :=
    (mem_replacementName hτ hD hF).mp hz
  exact ⟨η, r, ℙ.le_left hrq, hz, (hDnames η hηD).2⟩

/-- The range name has exactly the values prescribed by a functional binary
formula on the value of `τ`. -/
theorem mem_valG_replacementName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ) (hG : IsMGenericFilter ℙ G)
    {k : ℕ} {φ : setLanguage.BoundedFormula (Fin k) 2}
    {π : Fin k → ZFSet.{u}} (hπ : InternalNames ℙ π)
    {τ D : ZFSet.{u}} (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hD : D ∈ M.carrier) (hDnames : ∀ η ∈ D, η ∈ M.carrier ∧ IsPName ℙ η)
    (hDcover : ∀ ρ p : ZFSet.{u}, ρ ∈ nameFirstBound τ → p ∈ ℙ.P →
      (∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
        Forces ℙ p φ π ![ρ, η]) → ∃ η ∈ D, Forces ℙ p φ π ![ρ, η])
    (hF : binaryForcingSet ℙ φ π (nameFirstBound τ) D ∈ M.carrier)
    (hfun : ∀ x : mgCarrier ℙ G, x.1 ∈ valG G τ →
      ∃! y : mgCarrier ℙ G,
        BinaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ) x y)
    (z : mgCarrier ℙ G) :
    z.1 ∈ valG G (replacementName ℙ φ π hτ hD hF) ↔
      ∃ x : mgCarrier ℙ G, x.1 ∈ valG G τ ∧
        BinaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ) x z := by
  constructor
  · intro hz
    obtain ⟨η, r, hpair, hrG, hval⟩ := mem_valG.mp hz
    obtain ⟨η', r', ρ, q, hηD, _hρA, he, houter, hrq, hforce⟩ :=
      (mem_replacementName hτ hD hF).mp hpair
    obtain ⟨hη, hr⟩ := ZFSet.pair_inj.mp he
    subst η'
    subst r'
    have hρM : ρ ∈ M.carrier := (mem_carrier_of_pair_mem (M := M) hτ houter).1
    have hρN : IsPName ℙ ρ := IsPName.of_pair_mem hτN houter
    have hηdata := hDnames η hηD
    have hqG : q ∈ G := hG.upward hrG (ℙ.le_right hrq) hrq
    have hxτ : valG G ρ ∈ valG G τ := mem_valG.mpr ⟨ρ, q, houter, hqG, rfl⟩
    have hb := (binary_forces_iff_realize H hG φ hπ hρM hρN hηdata.1 hηdata.2).mp
      ⟨r, hrG, hforce⟩
    have hzval : (⟨valG G η, val_mem_mgCarrier hηdata.1 hηdata.2⟩ : mgCarrier ℙ G) = z :=
      Subtype.ext hval.symm
    rw [hzval] at hb
    exact ⟨⟨valG G ρ, val_mem_mgCarrier hρM hρN⟩, hxτ, hb⟩
  · rintro ⟨x, hxτ, hφz⟩
    obtain ⟨ρ, q, houter, hqG, hxval⟩ := mem_valG.mp hxτ
    have hρM : ρ ∈ M.carrier := (mem_carrier_of_pair_mem (M := M) hτ houter).1
    have hρN : IsPName ℙ ρ := IsPName.of_pair_mem hτN houter
    obtain ⟨θ, hθM, hθN, hθval⟩ := z.property
    have hxsub : (⟨valG G ρ, val_mem_mgCarrier hρM hρN⟩ : mgCarrier ℙ G) = x :=
      Subtype.ext hxval.symm
    have hzsub : (⟨valG G θ, val_mem_mgCarrier hθM hθN⟩ : mgCarrier ℙ G) = z :=
      Subtype.ext hθval
    have hφθ := hφz
    rw [← hxsub, ← hzsub] at hφθ
    obtain ⟨p, hpG, hforceθ⟩ :=
      (binary_forces_iff_realize H hG φ hπ hρM hρN hθM hθN).mpr hφθ
    obtain ⟨η, hηD, hforceη⟩ := hDcover ρ p (mem_nameFirstBound houter)
      (hG.subset hpG) ⟨θ, hθM, hθN, hforceθ⟩
    have hηdata := hDnames η hηD
    have hbη := (binary_forces_iff_realize H hG φ hπ hρM hρN hηdata.1 hηdata.2).mp
      ⟨p, hpG, hforceη⟩
    rw [hxsub] at hbη
    obtain ⟨w, _hw, huniq⟩ := hfun x hxτ
    have hz_eq : (⟨valG G η, val_mem_mgCarrier hηdata.1 hηdata.2⟩ : mgCarrier ℙ G) = z :=
      (huniq _ hbη).trans (huniq z hφz).symm
    obtain ⟨r, hrG, hrq, hrp⟩ := hG.compatible hqG hpG
    have hforceR : Forces ℙ r φ π ![ρ, η] :=
      forces_mono ℙ (hG.subset hpG) hforceη (hG.subset hrG) hrp
    have hpair : ZFSet.pair η r ∈ replacementName ℙ φ π hτ hD hF :=
      (mem_replacementName hτ hD hF).mpr
        ⟨η, r, ρ, q, hηD, mem_nameFirstBound houter, rfl, houter, hrq, hforceR⟩
    have hmem : valG G η ∈ valG G (replacementName ℙ φ π hτ hD hF) :=
      mem_valG.mpr ⟨η, r, hpair, hrG, rfl⟩
    have hv := congrArg Subtype.val hz_eq
    change valG G η = z.1 at hv
    rwa [← hv]

/-- **Neeman Replacement, reduced to its two exact internal inputs.**  No
external separation, `NameClosed`, Choice, or generic-evaluation definability
is used. -/
theorem internalReplacement_of_uniformBinary {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (U : UniformBinaryForcing ℙ) (C : PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G) : InternalReplacement (mgCarrier ℙ G) := by
  intro k φ params a ha hfun
  obtain ⟨π, hπ, hπval⟩ := exists_valueAssignment ℙ G params
  obtain ⟨τ, hτ, hτN, rfl⟩ := ha
  obtain ⟨D, hDM, hDnames, hDcover⟩ := C φ π hπ (nameFirstBound_mem M hτ)
  have hF : binaryForcingSet ℙ φ π (nameFirstBound τ) D ∈ M.carrier :=
    U φ π hπ (nameFirstBound_mem M hτ) hDM
  refine ⟨valG G (replacementName ℙ φ π hτ hDM hF),
    val_mem_mgCarrier (replacementName_mem ℙ φ π hτ hDM hF)
      (isPName_replacementName hτ hDM hF hDnames), ?_⟩
  intro z
  have hfun' : ∀ x : mgCarrier ℙ G, x.1 ∈ valG G τ →
      ∃! y : mgCarrier ℙ G,
        BinaryRealize (mgCarrier ℙ G) φ (valueAssignment ℙ G hπ) x y := by
    simpa only [hπval] using hfun
  rw [mem_valG_replacementName H hG hπ hτ hτN hDM hDnames hDcover hF hfun' z]
  simp only [hπval]

/-- The same conclusion directly from Neeman's rank bound and internal name
levels.  These premises are intentionally not asserted by this file. -/
theorem internalReplacement_of_rankBound {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (U : UniformBinaryForcing ℙ) (hRank : PNameRankBound ℙ)
    (hLevels : HasPNameLevels ℙ) (hG : IsMGenericFilter ℙ G) :
    InternalReplacement (mgCarrier ℙ G) :=
  internalReplacement_of_uniformBinary H U
    (outputCollection_of_rankBound hRank hLevels) hG

/-- Replacement with the name-level obligation reduced to the two primitive
uniformity interfaces. -/
theorem internalReplacement_of_rankBound_representable {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (U : UniformBinaryForcing ℙ) (hRank : PNameRankBound ℙ)
    (hV : HasVonNeumannLevels M) (hNames : IsPNameRepresentable ℙ)
    (hG : IsMGenericFilter ℙ G) : InternalReplacement (mgCarrier ℙ G) :=
  internalReplacement_of_uniformBinary H U
    (outputCollection_of_rankBound_representable hRank hV hNames) hG

/-- End-to-end positive control with the actual trivial generic filter. -/
theorem positive_trivial_replacement :
    InternalReplacement (mgCarrier (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u})) :=
  internalReplacement_of_uniformBinary
    (AtomicTruth.forcingTheoremHolds_trivial fullZFCTransModel)
    (fullUniformBinary _) (fullOutputCollection _) (trivialPoset_generic _)

end ZFCForcingTheorem.NeemanReplacement

#print axioms ZFCForcingTheorem.NeemanReplacement.fullOutputCollection
#print axioms ZFCForcingTheorem.NeemanReplacement.fullRankBound
#print axioms ZFCForcingTheorem.NeemanReplacement.pNameLevels_of_vonNeumann
#print axioms ZFCForcingTheorem.NeemanReplacement.outputCollection_of_rankBound
#print axioms ZFCForcingTheorem.NeemanReplacement.mem_valG_replacementName
#print axioms ZFCForcingTheorem.NeemanReplacement.internalReplacement_of_uniformBinary
#print axioms ZFCForcingTheorem.NeemanReplacement.internalReplacement_of_rankBound
#print axioms ZFCForcingTheorem.NeemanReplacement.internalReplacement_of_rankBound_representable
#print axioms ZFCForcingTheorem.NeemanReplacement.positive_trivial_replacement

namespace InternalNames

open FirstOrder
open ZFCForcingHL

universe u

namespace SetFormula

/-- Bounded universal quantification over the elements of a term. -/
def allMem {α : Type} {n : ℕ} (s : ZFCForcingHL.SetFormula.Term α n)
    (φ : ZFCForcingHL.setLanguage.BoundedFormula α (n + 1)) :
    ZFCForcingHL.setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.newVar n)
    (ZFCForcingHL.SetFormula.lift s)).imp φ).all

/-- Bounded existential quantification over the elements of a term. -/
def exMem {α : Type} {n : ℕ} (s : ZFCForcingHL.SetFormula.Term α n)
    (φ : ZFCForcingHL.setLanguage.BoundedFormula α (n + 1)) :
    ZFCForcingHL.setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.newVar n)
    (ZFCForcingHL.SetFormula.lift s)) ⊓ φ).ex

/-- First-order transitivity of a set. -/
def isTransitive {α : Type} {n : ℕ} (t : ZFCForcingHL.SetFormula.Term α n) :
    ZFCForcingHL.setLanguage.BoundedFormula α n :=
  allMem t (allMem (ZFCForcingHL.SetFormula.newVar n)
    (ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.newVar (n + 1))
      (ZFCForcingHL.SetFormula.lift (ZFCForcingHL.SetFormula.lift t))))

/-- First-order inclusion between two sets. -/
def subset {α : Type} {n : ℕ} (s t : ZFCForcingHL.SetFormula.Term α n) :
    ZFCForcingHL.setLanguage.BoundedFormula α n :=
  allMem s (ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.newVar n)
    (ZFCForcingHL.SetFormula.lift t))

/-- `y` is the least transitive set containing `x`. -/
def minTransitiveClosure : ZFCForcingHL.setLanguage.BoundedFormula (Fin 0) 2 :=
  (ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar 0)
      (ZFCForcingHL.SetFormula.bvar 1)) ⊓
    (isTransitive (ZFCForcingHL.SetFormula.bvar 1) ⊓
      (((isTransitive (ZFCForcingHL.SetFormula.newVar 2) ⊓
          ZFCForcingHL.SetFormula.mem
            (ZFCForcingHL.SetFormula.lift (ZFCForcingHL.SetFormula.bvar 0))
            (ZFCForcingHL.SetFormula.newVar 2)).imp
        (subset (ZFCForcingHL.SetFormula.lift (ZFCForcingHL.SetFormula.bvar 1))
          (ZFCForcingHL.SetFormula.newVar 2)))).all)

end SetFormula

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : ZFCForcingHL.setLanguage.Structure C :=
  ZFCForcingHL.carrierStructure C

open ZFCForcingHL.SetFormula

@[simp] theorem realize_allMem (s : ZFCForcingHL.SetFormula.Term α n)
    (φ : ZFCForcingHL.setLanguage.BoundedFormula α (n + 1)) :
    (SetFormula.allMem s φ).Realize v xs ↔
      ∀ a : C, a.1 ∈ (s.realize (Sum.elim v xs)).1 →
        φ.Realize v (Fin.snoc xs a) := by
  simp [SetFormula.allMem]

@[simp] theorem realize_exMem (s : ZFCForcingHL.SetFormula.Term α n)
    (φ : ZFCForcingHL.setLanguage.BoundedFormula α (n + 1)) :
    (SetFormula.exMem s φ).Realize v xs ↔
      ∃ a : C, a.1 ∈ (s.realize (Sum.elim v xs)).1 ∧
        φ.Realize v (Fin.snoc xs a) := by
  simp [SetFormula.exMem]

theorem realize_isTransitive_of_mem
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (t : ZFCForcingHL.SetFormula.Term α n)
    (ht : (t.realize (Sum.elim v xs)).1 ∈ C) :
    (SetFormula.isTransitive t).Realize v xs ↔
      (t.realize (Sum.elim v xs)).1.IsTransitive := by
  rw [SetFormula.isTransitive]
  simp only [realize_allMem, realize_lift, realize_newVar, realize_mem]
  constructor
  · intro h y hy z hz
    exact h ⟨y, htrans ht hy⟩ hy ⟨z, htrans (htrans ht hy) hz⟩ hz
  · intro h y hy z hz
    exact h y.1 hy hz

theorem realize_subset_of_mem
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (s t : ZFCForcingHL.SetFormula.Term α n)
    (hs : (s.realize (Sum.elim v xs)).1 ∈ C) :
    (SetFormula.subset s t).Realize v xs ↔
      (s.realize (Sum.elim v xs)).1 ⊆ (t.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.subset]
  simp only [realize_allMem, realize_lift, realize_newVar, realize_mem]
  constructor
  · intro h z hz
    exact h ⟨z, htrans hs hz⟩ hz
  · intro h z hz
    exact h hz

end Semantics

section MinTransitiveClosure

variable (M : ZFCTransModel.{u})

local instance : ZFCForcingHL.setLanguage.Structure M.carrier :=
  ZFCForcingHL.carrierStructure M.carrier

open ZFCForcingHL.SetFormula

/-- Semantic specification of the formula used to collect transitive closures. -/
theorem binaryRealize_minTransitiveClosure (x T : M.carrier) :
    BinaryRealize M.carrier SetFormula.minTransitiveClosure (fun i => Fin.elim0 i) x T ↔
      x.1 ∈ T.1 ∧ T.1.IsTransitive ∧
        ∀ S : M.carrier, S.1.IsTransitive → x.1 ∈ S.1 → T.1 ⊆ S.1 := by
  change (SetFormula.minTransitiveClosure.Realize (fun i => Fin.elim0 i) ![x, T] ↔ _)
  rw [SetFormula.minTransitiveClosure]
  simp only [FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    realize_mem, realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lift, realize_newVar]
  rw [realize_isTransitive_of_mem (v := fun i => Fin.elim0 i) (xs := ![x, T])
    M.transitive (bvar 1) (by simp)]
  constructor
  · rintro ⟨hxT, hT, hmin⟩
    refine ⟨hxT, hT, ?_⟩
    intro S hS hxS
    have h := hmin S
    rw [realize_isTransitive_of_mem (v := fun i => Fin.elim0 i)
        (xs := Fin.snoc ![x, T] S) M.transitive (newVar 2) (by simp),
      realize_subset_of_mem (v := fun i => Fin.elim0 i)
        (xs := Fin.snoc ![x, T] S) M.transitive _ _ (by simp)] at h
    exact h ⟨hS, hxS⟩
  · rintro ⟨hxT, hT, hmin⟩
    refine ⟨hxT, hT, ?_⟩
    intro S
    rw [realize_isTransitive_of_mem (v := fun i => Fin.elim0 i)
        (xs := Fin.snoc ![x, T] S) M.transitive (newVar 2) (by simp),
      realize_subset_of_mem (v := fun i => Fin.elim0 i)
        (xs := Fin.snoc ![x, T] S) M.transitive _ _ (by simp)]
    intro hS
    exact hmin S hS.1 hS.2

/-- Every internal set has an internal least transitive closure.  The proof uses
Replacement only for the genuine formula `minTransitiveClosure`. -/
theorem exists_minTransitiveClosure (x : ZFSet.{u}) (hx : x ∈ M.carrier) :
    ∃ T : M.carrier, x ∈ T.1 ∧ T.1.IsTransitive ∧
      ∀ S : M.carrier, S.1.IsTransitive → x ∈ S.1 → T.1 ⊆ S.1 := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    have hfun : ∀ y : M.carrier, y.1 ∈ x → ∃! T : M.carrier,
        BinaryRealize M.carrier SetFormula.minTransitiveClosure
          (fun i => Fin.elim0 i) y T := by
      intro y hy
      obtain ⟨T, hT⟩ := ih y.1 (ZFSet.rank_lt_of_mem hy) (M.transitive hx hy)
      refine ⟨T, (binaryRealize_minTransitiveClosure M y T).mpr hT, ?_⟩
      intro S hS
      have hS' := (binaryRealize_minTransitiveClosure M y S).mp hS
      apply Subtype.ext
      exact subset_antisymm (hS'.2.2 T hT.2.1 hT.1) (hT.2.2 S hS'.2.1 hS'.1)
    obtain ⟨b, hb, hspec⟩ := M.replacement SetFormula.minTransitiveClosure
      (fun i => Fin.elim0 i) hx hfun
    let T : ZFSet.{u} := ({x} : ZFSet.{u}) ∪ b.sUnion
    have hTdef : T = ({x} : ZFSet.{u}) ∪ b.sUnion := rfl
    have hTM : T ∈ M.carrier :=
      union_pair_mem M (singleton_mem M hx) (M.union_mem hb)
    have hxT : x ∈ T := by
      simp [T]
    have hTtrans : T.IsTransitive := by
      intro y hy z hz
      rw [hTdef, ZFSet.mem_union] at hy
      rw [hTdef, ZFSet.mem_union]
      rcases hy with hy | hy
      · have hyx : y = x := by simpa using hy
        subst y
        have hzM : z ∈ M.carrier := M.transitive hx hz
        obtain ⟨U, hU, _⟩ := hfun ⟨z, hzM⟩ hz
        have hU' := (binaryRealize_minTransitiveClosure M ⟨z, hzM⟩ U).mp hU
        have hUb : U.1 ∈ b := (hspec U).mpr ⟨⟨z, hzM⟩, hz, hU⟩
        exact Or.inr (ZFSet.mem_sUnion.mpr ⟨U.1, hUb, hU'.1⟩)
      · obtain ⟨U, hUb, hyU⟩ := ZFSet.mem_sUnion.mp hy
        have hUM : U ∈ M.carrier := M.transitive hb hUb
        obtain ⟨w, hwx, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
        have hU' := (binaryRealize_minTransitiveClosure M w ⟨U, hUM⟩).mp hwU
        exact Or.inr (ZFSet.mem_sUnion.mpr ⟨U, hUb, hU'.2.1 y hyU hz⟩)
    refine ⟨⟨T, hTM⟩, hxT, hTtrans, ?_⟩
    intro S hS hxS y hy
    change y ∈ T at hy
    rw [hTdef, ZFSet.mem_union] at hy
    rcases hy with hy | hy
    · have hyx : y = x := by simpa using hy
      rwa [hyx]
    · obtain ⟨U, hUb, hyU⟩ := ZFSet.mem_sUnion.mp hy
      have hUM : U ∈ M.carrier := M.transitive hb hUb
      obtain ⟨w, hwx, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
      have hU' := (binaryRealize_minTransitiveClosure M w ⟨U, hUM⟩).mp hwU
      have hwS : w.1 ∈ S.1 := hS.mem_trans hwx hxS
      exact hU'.2.2 S hS hwS hyU

/-- The chosen internal least transitive closure. -/
noncomputable def internalTransitiveClosure (x : ZFSet.{u}) (hx : x ∈ M.carrier) :
    ZFSet.{u} := (Classical.choose (exists_minTransitiveClosure M x hx) : M.carrier).1

theorem internalTransitiveClosure_carrier (x : ZFSet.{u}) (hx : x ∈ M.carrier) :
    internalTransitiveClosure M x hx ∈ M.carrier :=
  (Classical.choose (exists_minTransitiveClosure M x hx)).2

theorem mem_internalTransitiveClosure (x : ZFSet.{u}) (hx : x ∈ M.carrier) :
    x ∈ internalTransitiveClosure M x hx :=
  (Classical.choose_spec (exists_minTransitiveClosure M x hx)).1

theorem isTransitive_internalTransitiveClosure (x : ZFSet.{u}) (hx : x ∈ M.carrier) :
    (internalTransitiveClosure M x hx).IsTransitive :=
  (Classical.choose_spec (exists_minTransitiveClosure M x hx)).2.1

theorem internalTransitiveClosure_min (x : ZFSet.{u}) (hx : x ∈ M.carrier)
    (S : M.carrier) (hS : S.1.IsTransitive) (hxS : x ∈ S.1) :
    internalTransitiveClosure M x hx ⊆ S.1 :=
  (Classical.choose_spec (exists_minTransitiveClosure M x hx)).2.2 S hS hxS

/-- Least transitive closures are unique. -/
theorem minTransitiveClosure_unique {x A B : ZFSet.{u}}
    (hA : x ∈ A ∧ A.IsTransitive ∧
      ∀ S : ZFSet.{u}, S.IsTransitive → x ∈ S → A ⊆ S)
    (hB : x ∈ B ∧ B.IsTransitive ∧
      ∀ S : ZFSet.{u}, S.IsTransitive → x ∈ S → B ⊆ S) : A = B := by
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => hA.2.2 B hB.2.1 hB.1 hz,
    fun hz => hB.2.2 A hA.2.1 hA.1 hz⟩

end MinTransitiveClosure

end InternalNames

namespace InternalNames

open FirstOrder
open ZFCForcingHL

universe u

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Some ordered pair with the given components belongs to `s`. -/
def pairMem {α : Type} {n : ℕ} (s x y : Term α n) : setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift s)) ⊓ isKPair (newVar n) (lift x) (lift y)).ex

/-- `z = ⟨x,p⟩` for some `x` and some `p ∈ P`. -/
def nameEntry {α : Type} {n : ℕ} (z P : Term α n) : setLanguage.BoundedFormula α n :=
  ((mem (newVar (n + 1)) (lift (lift P))) ⊓
    isKPair (lift (lift z)) (lift (newVar n)) (newVar (n + 1))).ex.ex

/-- The distinguished element is the first coordinate of a pair in parameter
`0` whose second coordinate lies in parameter `1`. -/
def nameChild : setLanguage.BoundedFormula (Fin 2) 1 :=
  ((mem (newVar 1) (lift (param 1))) ⊓
    pairMem (lift (param 0)) (lift (bvar 0)) (newVar 1)).ex

/-- Every member of `z` is a name--condition pair. -/
def nameShape {α : Type} {n : ℕ} (z P : Term α n) : setLanguage.BoundedFormula α n :=
  allMem z (nameEntry (newVar n) (lift P))

/-- `C` contains `root` and is closed under first coordinates of
name--condition pairs in its elements. -/
def nameClosed {α : Type} {n : ℕ} (root C P : Term α n) :
    setLanguage.BoundedFormula α n :=
  (mem root C) ⊓ allMem C
    (((mem (newVar (n + 2)) (lift (lift (lift P))) ⊓
      pairMem (lift (lift (newVar n))) (lift (newVar (n + 1)))
        (newVar (n + 2))).imp
      (mem (lift (newVar (n + 1))) (lift (lift (lift C))))).all.all)

/-- Every element of `C` has the local name shape. -/
def allNameShape {α : Type} {n : ℕ} (C P : Term α n) :
    setLanguage.BoundedFormula α n :=
  allMem C (nameShape (newVar n) (lift P))

/-- The least name-closed set containing its input. -/
def minNameClosure : setLanguage.BoundedFormula (Fin 1) 2 :=
  nameClosed (bvar 0) (bvar 1) (param 0) ⊓
    (((nameClosed (lift (bvar 0)) (newVar 2) (lift (param 0))).imp
      (subset (lift (bvar 1)) (newVar 2))).all ⊓
    allNameShape (bvar 1) (param 0))

/-- Uniform first-order representation of hereditary names. -/
def isPName : setLanguage.BoundedFormula (Fin 1) 1 :=
  (nameClosed (bvar 0) (newVar 1) (param 0) ⊓
    allNameShape (newVar 1) (param 0)).ex

end SetFormula

/-- The local, nonrecursive part of being a hereditary name. -/
def NameShape (P z : ZFSet.{u}) : Prop :=
  ∀ e ∈ z, ∃ x p : ZFSet.{u}, p ∈ P ∧ e = ZFSet.pair x p

/-- A set closed along the child relation on hereditary names. -/
def NameClosed (P root C : ZFSet.{u}) : Prop :=
  root ∈ C ∧ ∀ z ∈ C, ∀ x p : ZFSet.{u}, p ∈ P →
    ZFSet.pair x p ∈ z → x ∈ C

section NameFormulaSemantics

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

variable {α : Type} {n : ℕ} {v : α → M.carrier} {xs : Fin n → M.carrier}

theorem realize_pairMem (s x y : Term α n) :
    (SetFormula.pairMem s x y).Realize v xs ↔
      ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 ∈
        (s.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.pairMem]
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_mem,
    realize_lift, realize_newVar]
  simp_rw [realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
  simp only [realize_lift, realize_newVar]
  constructor
  · rintro ⟨z, hz, heq⟩
    rw [← heq]
    exact hz
  · intro h
    have hp : ZFSet.pair (x.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 ∈ M.carrier :=
      kuratowskiPair_mem M (x.realize (Sum.elim v xs)).2 (y.realize (Sum.elim v xs)).2
    exact ⟨⟨_, hp⟩, h, rfl⟩

theorem realize_nameEntry (z P : Term α n) :
    (SetFormula.nameEntry z P).Realize v xs ↔
      ∃ x p : M.carrier, p.1 ∈ (P.realize (Sum.elim v xs)).1 ∧
        (z.realize (Sum.elim v xs)).1 = ZFSet.pair x.1 p.1 := by
  rw [SetFormula.nameEntry]
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_mem,
    realize_lift, realize_newVar]
  simp_rw [realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
  simp only [realize_lift, realize_newVar]

theorem unaryRealize_nameChild (τ P x : M.carrier) :
    UnaryRealize M.carrier SetFormula.nameChild ![τ, P] x ↔
      ∃ p : M.carrier, p.1 ∈ P.1 ∧ ZFSet.pair x.1 p.1 ∈ τ.1 := by
  change (SetFormula.nameChild.Realize ![τ, P] ![x] ↔ _)
  rw [SetFormula.nameChild]
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_pairMem]
  change (∃ p : M.carrier, p.1 ∈ P.1 ∧ ZFSet.pair x.1 p.1 ∈ τ.1) ↔ _
  rfl

theorem realize_nameShape (z P : Term α n) :
    (SetFormula.nameShape z P).Realize v xs ↔
      NameShape (P.realize (Sum.elim v xs)).1 (z.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.nameShape]
  simp only [realize_allMem, realize_lift, realize_nameEntry, realize_newVar]
  constructor
  · intro h e he
    obtain ⟨x, p, hp, heq⟩ := h ⟨e, M.transitive (z.realize (Sum.elim v xs)).2 he⟩ he
    exact ⟨x.1, p.1, hp, heq⟩
  · intro h e he
    obtain ⟨x, p, hp, heq⟩ := h e.1 he
    have hxp : x ∈ M.carrier ∧ p ∈ M.carrier :=
      mem_carrier_of_pair_mem (z.realize (Sum.elim v xs)).2 (heq ▸ he)
    exact ⟨⟨x, hxp.1⟩, ⟨p, hxp.2⟩, hp, heq⟩

theorem realize_nameClosed (root C P : Term α n) :
    (SetFormula.nameClosed root C P).Realize v xs ↔
      NameClosed (P.realize (Sum.elim v xs)).1 (root.realize (Sum.elim v xs)).1
        (C.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.nameClosed, NameClosed]
  simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_allMem,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp, realize_mem,
    realize_lift, realize_newVar, realize_pairMem]
  constructor
  · rintro ⟨hroot, hclosed⟩
    refine ⟨hroot, ?_⟩
    intro z hz x p hp hpair
    have hzM : z ∈ M.carrier := M.transitive (C.realize (Sum.elim v xs)).2 hz
    have hxp : x ∈ M.carrier ∧ p ∈ M.carrier := mem_carrier_of_pair_mem hzM hpair
    exact hclosed ⟨z, hzM⟩ hz ⟨x, hxp.1⟩ ⟨p, hxp.2⟩ ⟨hp, hpair⟩
  · rintro ⟨hroot, hclosed⟩
    refine ⟨hroot, ?_⟩
    intro z hz x p h
    exact hclosed z.1 hz x.1 p.1 h.1 h.2

theorem realize_allNameShape (C P : Term α n) :
    (SetFormula.allNameShape C P).Realize v xs ↔
      ∀ z ∈ (C.realize (Sum.elim v xs)).1,
        NameShape (P.realize (Sum.elim v xs)).1 z := by
  rw [SetFormula.allNameShape]
  simp only [realize_allMem, realize_lift, realize_nameShape, realize_newVar]
  constructor
  · intro h z hz
    exact h ⟨z, M.transitive (C.realize (Sum.elim v xs)).2 hz⟩ hz
  · intro h z hz
    exact h z.1 hz

end NameFormulaSemantics

section UniformPName

variable (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

/-- A closed certificate on which every element has local name shape really is
a hereditary name certificate. -/
theorem isPName_of_certificate {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (h : ∃ C : M.carrier, NameClosed ℙ.P τ C.1 ∧
      ∀ z ∈ C.1, NameShape ℙ.P z) : IsPName ℙ τ := by
  induction τ using wf_rankLt.induction with
  | h τ ih =>
    obtain ⟨C, hC, hshape⟩ := h
    apply IsPName.intro
    intro e he
    obtain ⟨x, p, hp, heq⟩ := hshape τ hC.1 e he
    have hpair : ZFSet.pair x p ∈ τ := heq ▸ he
    have hxC : x ∈ C.1 := hC.2 τ hC.1 x p hp hpair
    have hxM : x ∈ M.carrier := M.transitive C.2 hxC
    refine ⟨x, p, hp, heq, ih x (rank_lt_of_pair_mem hpair) hxM ?_⟩
    exact ⟨C, ⟨hxC, hC.2⟩, hshape⟩

/-- Every element of a closed name certificate is itself an internal
hereditary name. -/
theorem names_of_closed_certificate {C : M.carrier}
    (hC : NameClosed ℙ.P root C.1) (hshape : ∀ z ∈ C.1, NameShape ℙ.P z)
    {z : ZFSet.{u}} (hz : z ∈ C.1) : z ∈ M.carrier ∧ IsPName ℙ z := by
  have hzM : z ∈ M.carrier := M.transitive C.2 hz
  refine ⟨hzM, isPName_of_certificate M ℙ hzM ?_⟩
  exact ⟨C, ⟨hz, hC.2⟩, hshape⟩

theorem binaryRealize_minNameClosure (x C : M.carrier) :
    BinaryRealize M.carrier SetFormula.minNameClosure ![⟨ℙ.P, ℙ.P_mem⟩] x C ↔
      NameClosed ℙ.P x.1 C.1 ∧
        (∀ D : M.carrier, NameClosed ℙ.P x.1 D.1 → C.1 ⊆ D.1) ∧
        ∀ z ∈ C.1, NameShape ℙ.P z := by
  change (SetFormula.minNameClosure.Realize ![⟨ℙ.P, ℙ.P_mem⟩] ![x, C] ↔ _)
  rw [SetFormula.minNameClosure]
  simp only [FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp]
  simp_rw [realize_nameClosed M, realize_allNameShape M]
  constructor
  · rintro ⟨hC, hmin, hshape⟩
    refine ⟨hC, ?_, hshape⟩
    intro D hD
    have h := hmin D
    rw [realize_subset_of_mem (v := ![⟨ℙ.P, ℙ.P_mem⟩])
      (xs := Fin.snoc ![x, C] D) M.transitive _ _ (by simp)] at h
    exact h hD
  · rintro ⟨hC, hmin, hshape⟩
    refine ⟨hC, ?_, hshape⟩
    intro D
    rw [realize_subset_of_mem (v := ![⟨ℙ.P, ℙ.P_mem⟩])
      (xs := Fin.snoc ![x, C] D) M.transitive _ _ (by simp)]
    exact hmin D

theorem unaryRealize_isPName (τ : M.carrier) :
    UnaryRealize M.carrier SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] τ ↔
      ∃ C : M.carrier, NameClosed ℙ.P τ.1 C.1 ∧
        ∀ z ∈ C.1, NameShape ℙ.P z := by
  change (SetFormula.isPName.Realize ![⟨ℙ.P, ℙ.P_mem⟩] ![τ] ↔ _)
  rw [SetFormula.isPName]
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  simp_rw [realize_nameClosed M, realize_allNameShape M]
  change (∃ C : M.carrier, NameClosed ℙ.P τ.1 C.1 ∧
    ∀ z ∈ C.1, NameShape ℙ.P z) ↔ _
  rfl

/-- Every internal hereditary name has an internal least closed certificate,
and every element of that certificate has local name shape. -/
theorem exists_minNameClosure {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) :
    ∃ C : M.carrier, NameClosed ℙ.P τ C.1 ∧
      (∀ D : M.carrier, NameClosed ℙ.P τ D.1 → C.1 ⊆ D.1) ∧
      ∀ z ∈ C.1, NameShape ℙ.P z := by
  induction τ using wf_rankLt.induction with
  | h τ ih =>
    let D : ZFSet.{u} := pNameDomain τ hτ hN
    have hDM : D ∈ M.carrier := pNameDomain_mem hτ hN
    have hfun : ∀ x : M.carrier, x.1 ∈ D → ∃! C : M.carrier,
        BinaryRealize M.carrier SetFormula.minNameClosure ![⟨ℙ.P, ℙ.P_mem⟩] x C := by
      intro x hx
      have hxD : x.1 ∈ pNameDomain τ hτ hN := hx
      obtain ⟨p, hpair⟩ := (mem_pNameDomain hτ hN x).mp hxD
      have hNx : IsPName ℙ x.1 := isPName_of_mem_pNameDomain hτ hN x.2 hxD
      obtain ⟨C, hC⟩ := ih x.1 (rank_lt_of_pair_mem hpair) x.2 hNx
      refine ⟨C, (binaryRealize_minNameClosure M ℙ x C).mpr hC, ?_⟩
      intro E hE
      have hE' := (binaryRealize_minNameClosure M ℙ x E).mp hE
      apply Subtype.ext
      exact subset_antisymm (hE'.2.1 C hC.1) (hC.2.1 E hE'.1)
    obtain ⟨b, hb, hspec⟩ := M.replacement SetFormula.minNameClosure
      ![⟨ℙ.P, ℙ.P_mem⟩] hDM hfun
    let C : ZFSet.{u} := ({τ} : ZFSet.{u}) ∪ b.sUnion
    have hCdef : C = ({τ} : ZFSet.{u}) ∪ b.sUnion := rfl
    have hCM : C ∈ M.carrier :=
      union_pair_mem M (singleton_mem M hτ) (M.union_mem hb)
    have hτC : τ ∈ C := by simp [C]
    have hCclosed : NameClosed ℙ.P τ C := by
      refine ⟨hτC, ?_⟩
      intro z hz x p hp hpair
      rw [hCdef, ZFSet.mem_union] at hz
      rw [hCdef, ZFSet.mem_union]
      rcases hz with hz | hz
      · have hzτ : z = τ := by simpa using hz
        subst z
        have hxD : x ∈ D := mem_pNameDomain_of_pair_mem hτ hN hpair
        have hxM : x ∈ M.carrier := (mem_carrier_of_pair_mem hτ hpair).1
        obtain ⟨U, hU, _⟩ := hfun ⟨x, hxM⟩ hxD
        have hU' := (binaryRealize_minNameClosure M ℙ ⟨x, hxM⟩ U).mp hU
        have hUb : U.1 ∈ b := (hspec U).mpr ⟨⟨x, hxM⟩, hxD, hU⟩
        exact Or.inr (ZFSet.mem_sUnion.mpr ⟨U.1, hUb, hU'.1.1⟩)
      · obtain ⟨U, hUb, hzU⟩ := ZFSet.mem_sUnion.mp hz
        have hUM : U ∈ M.carrier := M.transitive hb hUb
        obtain ⟨w, hwD, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
        have hU' := (binaryRealize_minNameClosure M ℙ w ⟨U, hUM⟩).mp hwU
        exact Or.inr (ZFSet.mem_sUnion.mpr
          ⟨U, hUb, hU'.1.2 z hzU x p hp hpair⟩)
    have hCmin : ∀ E : M.carrier, NameClosed ℙ.P τ E.1 → C ⊆ E.1 := by
      intro E hE y hy
      rw [hCdef, ZFSet.mem_union] at hy
      rcases hy with hy | hy
      · have hyτ : y = τ := by simpa using hy
        rw [hyτ]
        exact hE.1
      · obtain ⟨U, hUb, hyU⟩ := ZFSet.mem_sUnion.mp hy
        have hUM : U ∈ M.carrier := M.transitive hb hUb
        obtain ⟨w, hwD, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
        have hU' := (binaryRealize_minNameClosure M ℙ w ⟨U, hUM⟩).mp hwU
        obtain ⟨p, hpair⟩ := (mem_pNameDomain hτ hN w).mp hwD
        have hpP : p.1 ∈ ℙ.P := isPName_cond_mem hN hpair
        have hwE : w.1 ∈ E.1 := hE.2 τ hE.1 w.1 p.1 hpP hpair
        exact hU'.2.1 E ⟨hwE, hE.2⟩ hyU
    have hCshape : ∀ z ∈ C, NameShape ℙ.P z := by
      intro z hz
      rw [hCdef, ZFSet.mem_union] at hz
      rcases hz with hz | hz
      · have hzτ : z = τ := by simpa using hz
        subst z
        intro e he
        obtain ⟨x, p, hp, heq, _⟩ := IsPName.iff.mp hN e he
        exact ⟨x, p, hp, heq⟩
      · obtain ⟨U, hUb, hzU⟩ := ZFSet.mem_sUnion.mp hz
        have hUM : U ∈ M.carrier := M.transitive hb hUb
        obtain ⟨w, _hwD, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
        have hU' := (binaryRealize_minNameClosure M ℙ w ⟨U, hUM⟩).mp hwU
        exact hU'.2.2 z hzU
    exact ⟨⟨C, hCM⟩, hCclosed, hCmin, hCshape⟩

/-- Uniform first-order definability of hereditary `ℙ`-names on every
`ZFCTransModel`, with no separation or Truth hypothesis beyond the model. -/
theorem isPName_iff_unaryRealize (τ : M.carrier) :
    IsPName ℙ τ.1 ↔
      UnaryRealize M.carrier SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] τ := by
  rw [unaryRealize_isPName]
  constructor
  · intro hN
    obtain ⟨C, hC, _, hshape⟩ := exists_minNameClosure M ℙ τ.2 hN
    exact ⟨C, hC, hshape⟩
  · intro h
    exact isPName_of_certificate M ℙ τ.2 h

/-- Canonical internal set of immediate subnames, with no hereditary-name
hypothesis and no proof argument depending on one. -/
noncomputable def nameChildren {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.nameChild ![⟨τ, hτ⟩, ⟨ℙ.P, ℙ.P_mem⟩]
    (ZFCForcingTheorem.nameFirstBound_mem M hτ))

theorem nameChildren_mem {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) :
    nameChildren M ℙ hτ ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem SetFormula.nameChild
    ![⟨τ, hτ⟩, ⟨ℙ.P, ℙ.P_mem⟩] (ZFCForcingTheorem.nameFirstBound_mem M hτ))).1

theorem mem_nameChildren {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier) (x : M.carrier) :
    x.1 ∈ nameChildren M ℙ hτ ↔
      ∃ p : M.carrier, p.1 ∈ ℙ.P ∧ ZFSet.pair x.1 p.1 ∈ τ := by
  let spec := (Classical.choose_spec (M.sep_mem SetFormula.nameChild
    ![⟨τ, hτ⟩, ⟨ℙ.P, ℙ.P_mem⟩] (ZFCForcingTheorem.nameFirstBound_mem M hτ))).2 x
  change x.1 ∈ Classical.choose (M.sep_mem SetFormula.nameChild
    ![⟨τ, hτ⟩, ⟨ℙ.P, ℙ.P_mem⟩] (ZFCForcingTheorem.nameFirstBound_mem M hτ)) ↔ _
  rw [spec, unaryRealize_nameChild]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨p, hp, hpair⟩
    exact ⟨ZFCForcingTheorem.mem_nameFirstBound hpair, ⟨p, hp, hpair⟩⟩

theorem nameChildren_eq_pNameDomain {τ : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hN : IsPName ℙ τ) :
    nameChildren M ℙ hτ = pNameDomain τ hτ hN := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    have hxM : x ∈ M.carrier := M.transitive (nameChildren_mem M ℙ hτ) hx
    obtain ⟨p, _hp, hpair⟩ := (mem_nameChildren M ℙ hτ ⟨x, hxM⟩).mp hx
    exact (mem_pNameDomain hτ hN ⟨x, hxM⟩).mpr ⟨p, hpair⟩
  · intro hx
    have hxM : x ∈ M.carrier := M.transitive (pNameDomain_mem hτ hN) hx
    obtain ⟨p, hpair⟩ := (mem_pNameDomain hτ hN ⟨x, hxM⟩).mp hx
    have hp : p.1 ∈ ℙ.P := isPName_cond_mem hN hpair
    exact (mem_nameChildren M ℙ hτ ⟨x, hxM⟩).mpr ⟨p, hp, hpair⟩

/-- The internal set of hereditary names in any internal bounding set. -/
noncomputable def internalNamesIn {a : ZFSet.{u}} (ha : a ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] ha)

theorem internalNamesIn_mem {a : ZFSet.{u}} (ha : a ∈ M.carrier) :
    internalNamesIn M ℙ ha ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] ha)).1

theorem mem_internalNamesIn {a : ZFSet.{u}} (ha : a ∈ M.carrier) (z : M.carrier) :
    z.1 ∈ internalNamesIn M ℙ ha ↔ z.1 ∈ a ∧ IsPName ℙ z.1 := by
  let spec := (Classical.choose_spec
    (M.sep_mem SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] ha)).2 z
  change z.1 ∈ Classical.choose
    (M.sep_mem SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] ha) ↔ _
  rw [spec, isPName_iff_unaryRealize]

end UniformPName

end InternalNames

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL

universe u

/-- Evaluation of a set-theoretic term with arbitrary parameter type. -/
def evalName {α : Type} (v : α → ZFSet.{u}) : setLanguage.Term α → ZFSet.{u}
  | .var i => v i
  | .func f _ => Empty.elim f

@[simp] theorem evalName_relabel {α β : Type} (v : β → ZFSet.{u})
    (g : α → β) (t : setLanguage.Term α) :
    evalName v (t.relabel g) = evalName (v ∘ g) t := by
  cases t with
  | var i => rfl
  | func f _ => exact Empty.elim f

@[simp] theorem evalName_eq_nameOfTerm {k n : ℕ} (π : Fin k → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) (t : setLanguage.Term (Fin k ⊕ Fin n)) :
    evalName (Sum.elim π xs) t = nameOfTerm π xs t := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact Empty.elim f

/-- Atomic relation forcing with arbitrary parameter type. -/
def ForcesRel {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (p : ZFSet.{u})
    {l : ℕ} (R : setLanguage.Relations l) (ts : Fin l → ZFSet.{u}) : Prop :=
  match R with
  | .mem => forcesMem ℙ p (ts 0) (ts 1)

/-- `Forces` with arbitrary parameter type; on `Fin k` it is definitionally
the original relation. -/
def ForcesGen {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (p : ZFSet.{u})
    {α : Type} {n : ℕ} : setLanguage.BoundedFormula α n →
      (α → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Prop
  | .falsum, _, _ => False
  | .equal t₁ t₂, v, xs =>
      forcesEq ℙ p (evalName (Sum.elim v xs) t₁) (evalName (Sum.elim v xs) t₂)
  | .rel R ts, v, xs => ForcesRel ℙ p R (fun i => evalName (Sum.elim v xs) (ts i))
  | .imp φ ψ, v, xs =>
      ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        ForcesGen ℙ q φ v xs → ForcesGen ℙ q ψ v xs
  | .all φ, v, xs =>
      ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
        ForcesGen ℙ p φ v (Fin.snoc xs τ)

@[simp] theorem forcesGen_eq_forces {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    ForcesGen ℙ p φ π xs ↔ Forces ℙ p φ π xs := by
  induction φ generalizing p with
  | falsum => simp only [ForcesGen, Forces]
  | equal t₁ t₂ => simp only [ForcesGen, Forces, evalName_eq_nameOfTerm]
  | rel R ts =>
      cases R
      simp only [ForcesGen, Forces, ForcesRel, evalName_eq_nameOfTerm]
  | imp φ ψ ihφ ihψ => simp only [ForcesGen, Forces, ihφ, ihψ]
  | all φ ih => simp only [ForcesGen, Forces, ih]

theorem snoc_comp_cast_assoc (k n : ℕ) (xs : Fin (k + n) → ZFSet.{u})
    (x : ZFSet.{u}) :
    (Fin.snoc xs x) ∘ Fin.cast (Nat.add_assoc k n 1).symm = Fin.snoc xs x := by
  funext i
  have he : Fin.cast (Nat.add_assoc k n 1).symm i = i := by
    apply Fin.ext
    rfl
  simp only [Function.comp_apply, he]

/-- Custom forcing under a cast by an equality of arities. -/
theorem forcesGen_castLE_of_eq {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α : Type} {m n : ℕ} (h : m = n) {h' : m ≤ n}
    {φ : setLanguage.BoundedFormula α m} {v : α → ZFSet.{u}}
    {xs : Fin n → ZFSet.{u}} :
    ForcesGen ℙ p (φ.castLE h') v xs ↔
      ForcesGen ℙ p φ v (xs ∘ Fin.cast h) := by
  subst n
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl, Fin.cast_refl,
    Function.comp_id]

/-- Custom-forcing analogue of `realize_mapTermRel_add_castLe`. -/
theorem forcesGen_mapTermRel_add_castLe {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {p : ZFSet.{u}} {α β : Type} {k n : ℕ}
    {ft : ∀ n, setLanguage.Term (α ⊕ Fin n) →
      setLanguage.Term (β ⊕ Fin (k + n))}
    {fr : ∀ n, setLanguage.Relations n → setLanguage.Relations n}
    {φ : setLanguage.BoundedFormula α n}
    (v : ∀ {n}, (Fin (k + n) → ZFSet.{u}) → α → ZFSet.{u})
    {v' : β → ZFSet.{u}} (xs : Fin (k + n) → ZFSet.{u})
    (h1 : ∀ (n) (t : setLanguage.Term (α ⊕ Fin n))
      (xs' : Fin (k + n) → ZFSet.{u}),
      evalName (Sum.elim v' xs') (ft n t) =
        evalName (Sum.elim (v xs') (xs' ∘ Fin.natAdd _)) t)
    (h2 : ∀ (q : ZFSet.{u}) (n) (R : setLanguage.Relations n)
      (x : Fin n → ZFSet.{u}),
      ForcesRel ℙ q (fr n R) x ↔ ForcesRel ℙ q R x)
    (hv : ∀ (n) (xs : Fin (k + n) → ZFSet.{u}) (x : ZFSet.{u}),
      @v (n + 1) (Fin.snoc xs x) = v xs) :
    ForcesGen ℙ p
      (φ.mapTermRel ft fr fun _ => FirstOrder.Language.BoundedFormula.castLE (Nat.add_assoc _ _ _).symm.le)
      v' xs ↔ ForcesGen ℙ p φ (v xs) (xs ∘ Fin.natAdd _) := by
  induction φ generalizing p with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen]
      rw [h1, h1]
  | rel R ts =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen]
      rw [show (fun i => evalName (Sum.elim v' xs) (ft _ (ts i))) =
        (fun i => evalName (Sum.elim (v xs) (xs ∘ Fin.natAdd _)) (ts i)) by
          funext i
          exact h1 _ _ _]
      exact h2 p _ _ _
  | imp φ ψ ihφ ihψ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen, ihφ, ihψ]
  | all φ ih =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen,
        forcesGen_castLE_of_eq (Nat.add_assoc _ _ _).symm, ih,
        snoc_comp_cast_assoc, hv, Fin.snoc_comp_natAdd]

/-- Custom-forcing analogue of `BoundedFormula.realize_relabel`. -/
theorem forcesGen_relabel {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α β : Type} {m n : ℕ}
    {φ : setLanguage.BoundedFormula α n} {g : α → β ⊕ Fin m}
    {v : β → ZFSet.{u}} {xs : Fin (m + n) → ZFSet.{u}} :
    ForcesGen ℙ p (φ.relabel g) v xs ↔
      ForcesGen ℙ p φ (Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) (xs ∘ Fin.natAdd m) := by
  apply forcesGen_mapTermRel_add_castLe <;> simp

end ZFCForcingTheorem.FixedFibre

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL

universe u

/-- Custom-forcing analogue of `BoundedFormula.realize_toFormula`. -/
theorem forcesGen_toFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α : Type} {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (v : α ⊕ Fin n → ZFSet.{u}) :
    ForcesGen ℙ p φ.toFormula v Fin.elim0 ↔
      ForcesGen ℙ p φ (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  induction φ generalizing p with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp [ForcesGen, FirstOrder.Language.BoundedFormula.toFormula,
        FirstOrder.Language.Term.equal, FirstOrder.Language.Term.bdEqual,
        Function.comp_def]
      have hv : (fun x => v x) =
          Sum.elim (fun x => v (Sum.inl x)) (fun x => v (Sum.inr x)) := by
        funext x
        cases x <;> rfl
      rw [hv]
  | rel R ts =>
      cases R
      simp [ForcesGen, ForcesRel, FirstOrder.Language.BoundedFormula.toFormula,
        FirstOrder.Language.Relations.formula,
        FirstOrder.Language.Relations.boundedFormula, Function.comp_def]
      have hv : (fun x => v x) =
          Sum.elim (fun x => v (Sum.inl x)) (fun x => v (Sum.inr x)) := by
        funext x
        cases x <;> rfl
      rw [hv]
  | imp φ ψ ihφ ihψ =>
      simp only [FirstOrder.Language.BoundedFormula.toFormula, ForcesGen, ihφ, ihψ]
  | all φ ih =>
      rw [FirstOrder.Language.BoundedFormula.toFormula]
      simp only [ForcesGen]
      refine forall_congr' fun τ => ?_
      refine forall_congr' fun _ => ?_
      refine forall_congr' fun _ => ?_
      rw [forcesGen_relabel]
      have h := ih (p := p) (Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) τ))
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
      have hparam :
          Sum.elim v ((Fin.snoc Fin.elim0 τ) ∘ Fin.castAdd 0) ∘
            (Sum.elim (Sum.inl ∘ Sum.inl)
              (Sum.map Sum.inr id ∘ finSumFinEquiv.symm)) =
            Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) τ) := by
        funext x
        rcases x with x | x
        · simp
        · refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [Fin.snoc]
          · simp only [Fin.castSucc, Sum.elim_inr]
            rw [← Fin.castSucc]
            simp
      have hempty : (Fin.snoc Fin.elim0 τ) ∘ Fin.natAdd 1 =
          (Fin.elim0 : Fin 0 → ZFSet.{u}) := Subsingleton.elim _ _
      rw [hparam, hempty]
      exact h

end ZFCForcingTheorem.FixedFibre

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL

universe u

/-- Custom-forcing analogue of `realize_mapTermRel_id`. -/
theorem forcesGen_mapTermRel_id {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α β : Type} {n : ℕ}
    {ft : ∀ n, setLanguage.Term (α ⊕ Fin n) → setLanguage.Term (β ⊕ Fin n)}
    {fr : ∀ n, setLanguage.Relations n → setLanguage.Relations n}
    {φ : setLanguage.BoundedFormula α n} {v : α → ZFSet.{u}}
    {v' : β → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (h1 : ∀ (n) (t : setLanguage.Term (α ⊕ Fin n)) (xs : Fin n → ZFSet.{u}),
      evalName (Sum.elim v' xs) (ft n t) = evalName (Sum.elim v xs) t)
    (h2 : ∀ (q : ZFSet.{u}) (n) (R : setLanguage.Relations n)
      (x : Fin n → ZFSet.{u}),
      ForcesRel ℙ q (fr n R) x ↔ ForcesRel ℙ q R x) :
    ForcesGen ℙ p (φ.mapTermRel ft fr fun _ => id) v' xs ↔
      ForcesGen ℙ p φ v xs := by
  induction φ generalizing p with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen]
      rw [h1, h1]
  | rel R ts =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen]
      rw [show (fun i => evalName (Sum.elim v' xs) (ft _ (ts i))) =
        (fun i => evalName (Sum.elim v xs) (ts i)) by
          funext i
          exact h1 _ _ _]
      exact h2 p _ _ _
  | imp φ ψ ihφ ihψ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen, ihφ, ihψ]
  | all φ ih =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen, id_eq, ih]

/-- Custom-forcing analogue of `BoundedFormula.realize_relabelEquiv`. -/
theorem forcesGen_relabelEquiv {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α β : Type} {n : ℕ} (e : α ≃ β)
    {φ : setLanguage.BoundedFormula α n} {v : β → ZFSet.{u}}
    {xs : Fin n → ZFSet.{u}} :
    ForcesGen ℙ p (φ.relabelEquiv e) v xs ↔ ForcesGen ℙ p φ (v ∘ e) xs := by
  apply forcesGen_mapTermRel_id
  · intro n t xs
    rw [show (FirstOrder.Language.Term.relabelEquiv
      (e.sumCongr (Equiv.refl (Fin n)))) t =
        t.relabel (Sum.map e id) from rfl, evalName_relabel]
    congr 1
    funext i
    cases i <;> rfl
  · intro q n R x
    rfl

end ZFCForcingTheorem.FixedFibre

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL

universe u

/-- Custom-forcing analogue of `BoundedFormula.realize_liftAt`. -/
theorem forcesGen_liftAt {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α : Type} {n n' m : ℕ}
    {φ : setLanguage.BoundedFormula α n} {v : α → ZFSet.{u}}
    {xs : Fin (n + n') → ZFSet.{u}} (hmn : m ≤ n) :
    ForcesGen ℙ p (φ.liftAt n' m) v xs ↔
      ForcesGen ℙ p φ v
        (xs ∘ fun i => if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') := by
  rw [FirstOrder.Language.BoundedFormula.liftAt]
  induction φ generalizing p with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen,
        FirstOrder.Language.Term.liftAt, Sum.elim_comp_map]
  | rel R ts =>
      simp [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen,
        FirstOrder.Language.Term.liftAt, Sum.elim_comp_map]
  | imp φ ψ ihφ ihψ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen,
        ihφ hmn, ihψ hmn]
  | @all k φ ih =>
      have h : k + 1 + n' = k + n' + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 n', ← Nat.add_assoc]
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, ForcesGen,
        forcesGen_castLE_of_eq h, ih (hmn.trans k.le_succ)]
      refine forall_congr' fun x => ?_
      refine forall_congr' fun _ => ?_
      refine forall_congr' fun _ => ?_
      have hvec :
          ((Fin.snoc xs x ∘ Fin.cast h) ∘ fun (i : Fin (k + 1)) =>
            if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') =
          Fin.snoc (xs ∘ fun (i : Fin k) =>
            if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') x := by
        funext i
        induction i using Fin.lastCases with
        | last =>
            simp only [Function.comp_apply, Fin.val_last, Fin.snoc_last]
            refine (congr rfl (Fin.ext ?_)).trans (Fin.snoc_last _ _)
            dsimp
            rw [if_neg (Nat.not_lt.mpr hmn), Fin.val_addNat, Fin.val_last]
        | cast i =>
            simp only [Function.comp_apply, Fin.snoc_castSucc]
            refine (congr rfl (Fin.ext ?_)).trans (Fin.snoc_castSucc _ _ _)
            simp only [Fin.val_castSucc, Fin.val_cast]
            split_ifs <;> simp
      rw [hvec]

end ZFCForcingTheorem.FixedFibre

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL

universe u

/-- Adding an unused variable at the beginning of a formula preserves custom
forcing. -/
theorem forcesGen_liftAt_one_zero {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {α : Type} (φ : setLanguage.Formula α)
    (v : α → ZFSet.{u}) (σ : ZFSet.{u}) :
    ForcesGen ℙ p (φ.liftAt 1 0) v ![σ] ↔ ForcesGen ℙ p φ v Fin.elim0 := by
  rw [forcesGen_liftAt (Nat.zero_le 0)]
  let ys : Fin 0 → ZFSet.{u} := ![σ] ∘ fun (i : Fin 0) =>
    if i.val < 0 then Fin.castAdd 1 i else Fin.addNat i 1
  have hys : ys = Fin.elim0 := Subsingleton.elim _ _
  change ForcesGen ℙ p φ v ys ↔ ForcesGen ℙ p φ v Fin.elim0
  rw [hys]

/-- Close all original in-scope variables into the parameter list, retaining
one unused unary variable. -/
def closeForcingFormula {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n) :
    setLanguage.BoundedFormula (Fin (k + n)) 1 :=
  (φ.toFormula.relabelEquiv finSumFinEquiv).liftAt 1 0

@[simp] theorem append_comp_finSumFinEquiv {k n : ℕ} (π : Fin k → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    Fin.append π xs ∘ (finSumFinEquiv : Fin k ⊕ Fin n ≃ Fin (k + n)) =
      Sum.elim π xs := by
  exact Fin.append_comp_sumElim

/-- The closed unary formula forces at an arbitrary dummy name exactly when
the original formula forces with its original parameters and variables. -/
theorem forces_closeForcingFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {p : ZFSet.{u}} {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (σ : ZFSet.{u}) :
    Forces ℙ p (closeForcingFormula φ) (Fin.append π xs) ![σ] ↔
      Forces ℙ p φ π xs := by
  calc
    Forces ℙ p (closeForcingFormula φ) (Fin.append π xs) ![σ] ↔
        ForcesGen ℙ p (closeForcingFormula φ) (Fin.append π xs) ![σ] :=
      (forcesGen_eq_forces _ _ _).symm
    _ ↔ ForcesGen ℙ p (φ.toFormula.relabelEquiv finSumFinEquiv)
        (Fin.append π xs) Fin.elim0 := by
      exact forcesGen_liftAt_one_zero _ _ _
    _ ↔ ForcesGen ℙ p φ.toFormula (Sum.elim π xs) Fin.elim0 := by
      rw [forcesGen_relabelEquiv, append_comp_finSumFinEquiv]
    _ ↔ ForcesGen ℙ p φ π xs := by
      simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr] using
        (forcesGen_toFormula (ℙ := ℙ) (p := p) φ (Sum.elim π xs))
    _ ↔ Forces ℙ p φ π xs := forcesGen_eq_forces _ _ _

end ZFCForcingTheorem.FixedFibre

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula

universe u

@[simp] theorem internalNames_append {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs) :
    InternalNames ℙ (Fin.append π xs) := by
  intro i
  exact Fin.addCases (m := k) (n := n)
    (fun j => by simpa only [Fin.append_left] using hπ j)
    (fun j => by simpa only [Fin.append_right] using hxs j) i

/-- Formula saying that the ordered pair of the empty set and the unary
variable belongs to the second parameter. -/
def dummyPairPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  ZFCForcingHL.Architecture.pairMem (param 0) (bvar 0) (param 1)

theorem unaryRealize_dummyPairPredicate {M : ZFCTransModel.{u}}
    {F : ZFSet.{u}} (hF : F ∈ M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier dummyPairPredicate
      ![⟨∅, empty_mem M⟩, ⟨F, hF⟩] z ↔ ZFSet.pair ∅ z.1 ∈ F := by
  unfold UnaryRealize dummyPairPredicate
  rw [ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]
  rfl

/-- Internal extraction of conditions from a graph on `{∅} × ℙ`. -/
theorem conditionGraphProjection_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {F : ZFSet.{u}} (hF : F ∈ M.carrier) :
    ZFSet.sep (fun p => ZFSet.pair ∅ p ∈ F) ℙ.P ∈ M.carrier := by
  refine ZFCForcingTheorem.sep_mem_of_unaryRealize (M := M) ℙ.P_mem _
    dummyPairPredicate ![⟨∅, empty_mem M⟩, ⟨F, hF⟩] ?_
  intro z _
  exact unaryRealize_dummyPairPredicate hF z

/-- A dummy-fibre graph yields the arbitrary fixed-fibre definability
obligation. -/
theorem fixedDefinability_of_dummyGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (F : ZFSet.{u})
    (hF : F ∈ M.carrier)
    (hgraph : ∀ p, ZFSet.pair ∅ p ∈ F ↔ p ∈ ℙ.P ∧ Forces ℙ p φ π xs) :
    ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier := by
  have hp := conditionGraphProjection_mem ℙ hF
  have heq : ZFSet.sep (fun p => ZFSet.pair ∅ p ∈ F) ℙ.P =
      ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P := by
    apply ZFSet.ext
    intro p
    rw [ZFSet.mem_sep, ZFSet.mem_sep]
    constructor
    · rintro ⟨hpP, hpF⟩
      exact ⟨hpP, ((hgraph p).mp hpF).2⟩
    · rintro ⟨hpP, hp⟩
      exact ⟨hpP, (hgraph p).mpr ⟨hpP, hp⟩⟩
  rw [← heq]
  exact hp

end ZFCForcingTheorem.FixedFibre

namespace ZFCForcingTheorem.FixedFibre

open FirstOrder
open ZFCForcingHL

universe u

/-- Uniform unary forcing graphs imply every fixed-fibre definability field. -/
theorem fixedDefinability_of_uniformUnaryForcing {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (U : ZFCForcingTheorem.UniformUnaryForcing ℙ) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier := by
  intro k n φ π xs hπ hxs
  let F : ZFSet.{u} := ZFSet.pairSep
    (fun σ p => Forces ℙ p (closeForcingFormula φ) (Fin.append π xs) ![σ]) {∅} ℙ.P
  have hF : F ∈ M.carrier := by
    exact U (closeForcingFormula φ) (Fin.append π xs)
      (internalNames_append hπ hxs) (singleton_mem M (empty_mem M))
  refine fixedDefinability_of_dummyGraph ℙ φ π xs F hF ?_
  intro p
  constructor
  · intro hp
    obtain ⟨σ, hσ, r, hrP, heq, hforce⟩ := ZFSet.mem_pairSep.mp hp
    have hσ' : σ = ∅ := ZFSet.mem_singleton.mp hσ
    subst σ
    obtain ⟨-, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hrP, (forces_closeForcingFormula φ π xs ∅).mp hforce⟩
  · rintro ⟨hpP, hp⟩
    refine ZFSet.mem_pairSep.mpr ⟨∅, ZFSet.mem_singleton.mpr rfl,
      p, hpP, rfl, ?_⟩
    exact (forces_closeForcingFormula φ π xs ∅).mpr hp

/-- Uniform forcing-pair sets also imply every fixed-fibre definability
field. -/
theorem fixedDefinability_of_uniformForcingDefinability {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (U : UniformForcingDefinability ℙ) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier := by
  intro k n φ π xs hπ hxs
  let F : ZFSet.{u} := forcingPairs ℙ (closeForcingFormula φ)
    (Fin.append π xs) {∅}
  have hD : ∀ σ ∈ ({∅} : ZFSet.{u}), σ ∈ M.carrier ∧ IsPName ℙ σ := by
    intro σ hσ
    have hσ' : σ = ∅ := ZFSet.mem_singleton.mp hσ
    subst σ
    exact ⟨empty_mem M, isPName_empty ℙ⟩
  have hF : F ∈ M.carrier := by
    exact U (closeForcingFormula φ) (Fin.append π xs) {∅}
      (internalNames_append hπ hxs) (singleton_mem M (empty_mem M)) hD
  refine fixedDefinability_of_dummyGraph ℙ φ π xs F hF ?_
  intro p
  change (ZFSet.pair ∅ p ∈ forcingPairs ℙ (closeForcingFormula φ)
    (Fin.append π xs) {∅} ↔ _)
  rw [pair_mem_forcingPairs]
  simp only [ZFSet.mem_singleton, true_and, forces_closeForcingFormula]

end ZFCForcingTheorem.FixedFibre

set_option maxHeartbeats 800000

namespace ZFCForcingTruth

open FirstOrder
open ZFCForcingHL

universe u

/-- A relation whose distinguished arguments are free variables, with no bounded
variables. It can be instantiated below any number of quantifiers. -/
abbrev FreeFormula (m r : ℕ) := setLanguage.BoundedFormula (Fin m ⊕ Fin r) 0

def FreeRealize {C : Set ZFSet.{u}} {m r : ℕ} (ψ : FreeFormula m r)
    (params : Fin m → C) (args : Fin r → C) : Prop :=
  let _ := carrierStructure C
  ψ.Realize (Sum.elim params args) ![]

/-- Instantiate every free variable by a free or bounded variable in an
arbitrary context. -/
def compile {m r : ℕ} {β : Type} (n : ℕ) (ψ : FreeFormula m r)
    (vars : Fin m ⊕ Fin r → β ⊕ Fin n) :
    setLanguage.BoundedFormula β n :=
  ψ.relabel vars

theorem realize_compile {C : Set ZFSet.{u}} {m r : ℕ} {β : Type} {n : ℕ}
    (ψ : FreeFormula m r) (vars : Fin m ⊕ Fin r → β ⊕ Fin n)
    (v : β → C) (xs : Fin n → C) :
    let _ := carrierStructure C
    (compile n ψ vars).Realize v xs ↔
      ψ.Realize (Sum.elim v xs ∘ vars) ![] := by
  let _ := carrierStructure C
  change (compile n ψ vars).Realize v xs ↔ _
  rw [compile, FirstOrder.Language.BoundedFormula.realize_relabel]
  simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [Matrix.empty_eq (xs ∘ Fin.natAdd n)]

@[simp] theorem snoc_single {C : Type*} (p τ : C) :
    Fin.snoc ![p] τ = ![p, τ] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem snoc_double {C : Type*} (z p σ : C) :
    Fin.snoc ![z, p] σ = ![z, p, σ] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem snoc_triple {C : Type*} (a b c d : C) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem snoc_quad {C : Type*} (a b c d e : C) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem snoc_quint {C : Type*} (a b c d e f : C) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by
  funext i
  fin_cases i <;> rfl

theorem val_snoc {M : ZFCTransModel.{u}} {n : ℕ}
    (xs : Fin n → M.carrier) (τ : M.carrier) :
    (fun i => ((Fin.snoc xs τ : Fin (n + 1) → M.carrier) i).1) =
      Fin.snoc (fun i => (xs i).1) τ.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- A bounded first-order representation of a relation on finitely many
carrier elements. -/
structure FreeRep (M : ZFCTransModel.{u}) (r : ℕ)
    (R : (Fin r → M.carrier) → Prop) where
  m : ℕ
  formula : FreeFormula m r
  params : Fin m → M.carrier
  spec : ∀ args, FreeRealize formula params args ↔ R args

/-- `toFormula` changes bounded arguments into the free arguments used by
`FreeRep`, with no semantic modification. -/
theorem freeRealize_toFormula {C : Set ZFSet.{u}} {m r : ℕ}
    (ψ : setLanguage.BoundedFormula (Fin m) r) (params : Fin m → C)
    (args : Fin r → C) :
    FreeRealize ψ.toFormula params args ↔
      let _ := carrierStructure C
      ψ.Realize params args := by
  let _ := carrierStructure C
  change ψ.toFormula.Realize (Sum.elim params args) ↔ ψ.Realize params args
  rw [FirstOrder.Language.BoundedFormula.realize_toFormula]
  simp

/-- Package any bounded relation, of any arity, as a free representation. -/
def freeRepOfBounded {M : ZFCTransModel.{u}} {m r : ℕ}
    {R : (Fin r → M.carrier) → Prop} (ψ : setLanguage.BoundedFormula (Fin m) r)
    (params : Fin m → M.carrier)
    (spec : ∀ args, let _ := carrierStructure M.carrier
      ψ.Realize params args ↔ R args) :
    FreeRep M r R where
  m := m
  formula := ψ.toFormula
  params := params
  spec := by
    intro args
    exact (freeRealize_toFormula ψ params args).trans (spec args)

/-- The arguments are the condition first, followed by the bounded names. -/
def ForcesRelation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (args : Fin (n + 1) → M.carrier) : Prop :=
  Forces ℙ (args 0).1 φ π (fun i => (args i.succ).1)

/-- The hereditary-name field is already solved by the canonical internal
name construction; `toFormula` only changes its argument convention. -/
def internalIsPNameRep {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    FreeRep M 1 (fun args => IsPName ℙ (args 0).1) :=
  freeRepOfBounded InternalNames.SetFormula.isPName ![⟨ℙ.P, ℙ.P_mem⟩] (by
    intro args
    have ha : args = ![args 0] := by
      funext i
      fin_cases i
      rfl
    rw [ha]
    exact (InternalNames.isPName_iff_unaryRealize M ℙ (args 0)).symm)

/-- Exact output expected from the uniform bounded-graph construction.  This
structure contains no Truth, genericity, or external-separation field. -/
structure UniformRepresentation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) where
  isPName : FreeRep M 1 (fun args => IsPName ℙ (args 0).1) := internalIsPNameRep ℙ
  forcesEq : FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1)
  forcesMem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1)
  forces : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}), InternalNames ℙ π → FreeRep M (n + 1) (ForcesRelation ℙ φ π)

namespace UniformRepresentation

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}

/-- Remaining input after the canonical `IsPName` construction: only the two
atomic graphs and the uniform graph of formula forcing. -/
def ofGraphs
    (eq : FreeRep M 3 (fun args => ZFCForcingHL.forcesEq ℙ (args 0).1 (args 1).1 (args 2).1))
    (mem : FreeRep M 3 (fun args => ZFCForcingHL.forcesMem ℙ (args 0).1 (args 1).1 (args 2).1))
    (forces : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
      FreeRep M (n + 1) (ForcesRelation ℙ φ π)) : UniformRepresentation ℙ where
  forcesEq := eq
  forcesMem := mem
  forces := forces

/-- Freeze all names and leave the condition as the sole bounded variable. -/
def fixedVars {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) :
    let rep := R.forces φ π hπ
    Fin rep.m ⊕ Fin (n + 1) → Fin (rep.m + n) ⊕ Fin 1 :=
  fun a => match a with
    | .inl i => .inl (Fin.castAdd n i)
    | .inr i => Fin.cases (.inr 0) (fun j => .inl (Fin.natAdd _ j)) i

def fixedParams {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) (xs : Fin n → M.carrier) :
    let rep := R.forces φ π hπ
    Fin (rep.m + n) → M.carrier :=
  Fin.append (R.forces φ π hπ).params xs

def fixedFormula {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) :
    let rep := R.forces φ π hπ
    setLanguage.BoundedFormula (Fin (rep.m + n)) 1 :=
  compile 1 (R.forces φ π hπ).formula (fixedVars φ π hπ R)

theorem unaryRealize_fixedFormula {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) (xs : Fin n → ZFSet.{u})
    (hxs : InternalNames ℙ xs) (p : M.carrier) :
    UnaryRealize M.carrier (fixedFormula φ π hπ R)
      (fixedParams φ π hπ R (fun i => ⟨xs i, (hxs i).1⟩)) p ↔
      Forces ℙ p.1 φ π xs := by
  let rep := R.forces φ π hπ
  let xsM : Fin n → M.carrier := fun i => ⟨xs i, (hxs i).1⟩
  let args : Fin (n + 1) → M.carrier := Fin.cases p xsM
  let _ := carrierStructure M.carrier
  change (compile 1 rep.formula (fixedVars φ π hπ R)).Realize
    (fixedParams φ π hπ R xsM) ![p] ↔ _
  have hc := realize_compile rep.formula (fixedVars φ π hπ R)
    (fixedParams φ π hπ R xsM) ![p]
  change (compile 1 rep.formula (fixedVars φ π hπ R)).Realize
    (fixedParams φ π hπ R xsM) ![p] ↔ _ at hc
  rw [hc]
  have hvars : Sum.elim (fixedParams φ π hπ R xsM) ![p] ∘ (fixedVars φ π hπ R) =
      Sum.elim rep.params args := by
    funext a
    cases a with
    | inl i => simp [fixedVars, fixedParams, rep]
    | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [fixedVars, args]
        · simp [fixedVars, fixedParams, args, xsM, rep]
  rw [hvars]
  simpa [FreeRealize, ForcesRelation, args, xsM, val_snoc] using rep.spec args

/-- Uniform bounded graphs yield exactly the fixed-fibre representability
obligation already present in `ZFCForcingTheorem`. -/
theorem forcesRepresentable (R : UniformRepresentation ℙ) :
    ZFCForcingTheorem.ForcesRepresentable ℙ := by
  intro k n φ π xs hπ hxs
  refine ⟨_, fixedFormula φ π hπ R,
    fixedParams φ π hπ R (fun i => ⟨xs i, (hxs i).1⟩), ?_⟩
  intro p _hp
  exact unaryRealize_fixedFormula φ π hπ R xs hxs p

/-- In particular, uniform graphs prove the fixed-fibre Definability field. -/
theorem definability (R : UniformRepresentation ℙ) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier :=
  ZFCForcingTheorem.definability_of_forcesRepresentable R.forcesRepresentable


/-- Leave the last name and the condition as the two bounded variables, in
that order `(p,τ)`, and freeze all earlier names. -/
def lastVars {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) :
    let rep := R.forces φ π hπ
    Fin rep.m ⊕ Fin (n + 1 + 1) → Fin (rep.m + n) ⊕ Fin 2 :=
  fun a => match a with
    | .inl i => .inl (Fin.castAdd n i)
    | .inr i => Fin.cases (.inr 0)
        (fun j => Fin.lastCases (.inr 1) (fun l => .inl (Fin.natAdd _ l)) j) i

def lastParams {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) (xs : Fin n → M.carrier) :
    let rep := R.forces φ π hπ
    Fin (rep.m + n) → M.carrier :=
  Fin.append (R.forces φ π hπ).params xs

def lastFormula {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) :
    let rep := R.forces φ π hπ
    setLanguage.BoundedFormula (Fin (rep.m + n)) 2 :=
  compile 2 (R.forces φ π hπ).formula (lastVars φ π hπ R)

theorem realize_lastFormula {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (R : UniformRepresentation ℙ) (xs : Fin n → ZFSet.{u})
    (hxs : InternalNames ℙ xs) (p τ : M.carrier) :
    let _ := carrierStructure M.carrier
    (lastFormula φ π hπ R).Realize
      (lastParams φ π hπ R (fun i => ⟨xs i, (hxs i).1⟩)) ![p, τ] ↔
      Forces ℙ p.1 φ π (Fin.snoc xs τ.1) := by
  let rep := R.forces φ π hπ
  let xsM : Fin n → M.carrier := fun i => ⟨xs i, (hxs i).1⟩
  let args : Fin (n + 1 + 1) → M.carrier := Fin.cases p (Fin.snoc xsM τ)
  let _ := carrierStructure M.carrier
  change (compile 2 rep.formula (lastVars φ π hπ R)).Realize
    (lastParams φ π hπ R xsM) ![p, τ] ↔ _
  have hc := realize_compile rep.formula (lastVars φ π hπ R)
    (lastParams φ π hπ R xsM) ![p, τ]
  change (compile 2 rep.formula (lastVars φ π hπ R)).Realize
    (lastParams φ π hπ R xsM) ![p, τ] ↔ _ at hc
  rw [hc]
  have hvars : Sum.elim (lastParams φ π hπ R xsM) ![p, τ] ∘ (lastVars φ π hπ R) =
      Sum.elim rep.params args := by
    funext a
    cases a with
    | inl i => simp [lastVars, lastParams, rep]
    | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [lastVars, args]
        · refine Fin.lastCases ?_ (fun l => ?_) j
          · simp only [lastVars, Function.comp_apply, Sum.elim_inr, Fin.cases_succ,
              Fin.lastCases_last, args, Fin.snoc_last, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · simp [lastVars, lastParams, args, xsM, rep]
  rw [hvars]
  simpa [FreeRealize, ForcesRelation, args, xsM, val_snoc] using rep.spec args

/-- Variables for the name predicate in the context `(p,τ)`. -/
def badNameVars (R : UniformRepresentation ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) :
    Fin R.isPName.m ⊕ Fin 1 →
      Fin (R.isPName.m + ((R.forces (.imp φ .falsum) π hπ).m + n)) ⊕ Fin 2 :=
  fun a => match a with
    | .inl i => .inl (Fin.castAdd _ i)
    | .inr _ => .inr 1

/-- Variables for the negated body in the context `(p,τ)`. -/
def badForcesVars (R : UniformRepresentation ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) :
    let rep := R.forces (.imp φ .falsum) π hπ
    Fin rep.m ⊕ Fin (n + 1 + 1) →
      Fin (R.isPName.m + (rep.m + n)) ⊕ Fin 2 :=
  fun a => match a with
    | .inl i => .inl (Fin.natAdd _ (Fin.castAdd n i))
    | .inr i => Fin.cases (.inr 0)
        (fun j => Fin.lastCases (.inr 1)
          (fun l => .inl (Fin.natAdd _ (Fin.natAdd _ l))) j) i

def badParams (R : UniformRepresentation ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) (xs : Fin n → M.carrier) :
    let rep := R.forces (.imp φ .falsum) π hπ
    Fin (R.isPName.m + (rep.m + n)) → M.carrier :=
  Fin.append R.isPName.params (Fin.append (R.forces (.imp φ .falsum) π hπ).params xs)

/-- A unary formula on conditions saying that some internal name makes the
negated body forced. -/
def badNameFormula (R : UniformRepresentation ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) :
    let rep := R.forces (.imp φ .falsum) π hπ
    setLanguage.BoundedFormula (Fin (R.isPName.m + (rep.m + n))) 1 :=
  ((compile 2 R.isPName.formula (badNameVars R φ π hπ)) ⊓
    (compile 2 (R.forces (.imp φ .falsum) π hπ).formula
      (badForcesVars R φ π hπ))).ex

theorem unaryRealize_badNameFormula (R : UniformRepresentation ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π)
    (xs : Fin n → ZFSet.{u}) (hxs : InternalNames ℙ xs) (p : M.carrier) :
    UnaryRealize M.carrier (badNameFormula R φ π hπ)
      (badParams R φ π hπ (fun i => ⟨xs i, (hxs i).1⟩)) p ↔
      ∃ τ : M.carrier, IsPName ℙ τ.1 ∧
        Forces ℙ p.1 (.imp φ .falsum) π (Fin.snoc xs τ.1) := by
  let xsM : Fin n → M.carrier := fun i => ⟨xs i, (hxs i).1⟩
  let _ := carrierStructure M.carrier
  change (((compile 2 R.isPName.formula (badNameVars R φ π hπ)) ⊓
    (compile 2 (R.forces (.imp φ .falsum) π hπ).formula
      (badForcesVars R φ π hπ))).ex.Realize
      (badParams R φ π hπ xsM) ![p] ↔ _)
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, snoc_single]
  constructor
  · rintro ⟨τ, hn, hf⟩
    refine ⟨τ, ?_, ?_⟩
    · have hc := realize_compile R.isPName.formula (badNameVars R φ π hπ)
        (badParams R φ π hπ xsM) ![p, τ]
      change (compile 2 R.isPName.formula (badNameVars R φ π hπ)).Realize
        (badParams R φ π hπ xsM) ![p, τ] ↔ _ at hc
      rw [hc] at hn
      have hvars : Sum.elim (badParams R φ π hπ xsM) ![p, τ] ∘
          (badNameVars R φ π hπ) = Sum.elim R.isPName.params ![τ] := by
        funext a
        cases a with
        | inl i => simp [badNameVars, badParams]
        | inr i => fin_cases i; simp [badNameVars]
      rw [hvars] at hn
      exact (R.isPName.spec ![τ]).mp hn
    · have hc := realize_compile (R.forces (.imp φ .falsum) π hπ).formula
        (badForcesVars R φ π hπ) (badParams R φ π hπ xsM) ![p, τ]
      change (compile 2 (R.forces (.imp φ .falsum) π hπ).formula
        (badForcesVars R φ π hπ)).Realize (badParams R φ π hπ xsM) ![p, τ] ↔ _ at hc
      rw [hc] at hf
      let args : Fin (n + 1 + 1) → M.carrier := Fin.cases p (Fin.snoc xsM τ)
      have hvars : Sum.elim (badParams R φ π hπ xsM) ![p, τ] ∘
          (badForcesVars R φ π hπ) =
          Sum.elim (R.forces (.imp φ .falsum) π hπ).params args := by
        funext a
        cases a with
        | inl i => simp [badForcesVars, badParams]
        | inr i =>
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [badForcesVars, args]
            · refine Fin.lastCases ?_ (fun l => ?_) j
              · simp only [badForcesVars, Function.comp_apply, Sum.elim_inr, Fin.cases_succ,
                  Fin.lastCases_last, args, Fin.snoc_last, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              · simp [badForcesVars, badParams, args, xsM]
      rw [hvars] at hf
      have h := ((R.forces (.imp φ .falsum) π hπ).spec args).mp hf
      simpa [FreeRealize, ForcesRelation, args, xsM, val_snoc] using h
  · rintro ⟨τ, hn, hf⟩
    refine ⟨τ, ?_, ?_⟩
    · have hc := realize_compile R.isPName.formula (badNameVars R φ π hπ)
        (badParams R φ π hπ xsM) ![p, τ]
      change (compile 2 R.isPName.formula (badNameVars R φ π hπ)).Realize
        (badParams R φ π hπ xsM) ![p, τ] ↔ _ at hc
      rw [hc]
      have hvars : Sum.elim (badParams R φ π hπ xsM) ![p, τ] ∘
          (badNameVars R φ π hπ) = Sum.elim R.isPName.params ![τ] := by
        funext a
        cases a with
        | inl i => simp [badNameVars, badParams]
        | inr i => fin_cases i; simp [badNameVars]
      rw [hvars]
      exact (R.isPName.spec ![τ]).mpr hn
    · have hc := realize_compile (R.forces (.imp φ .falsum) π hπ).formula
        (badForcesVars R φ π hπ) (badParams R φ π hπ xsM) ![p, τ]
      change (compile 2 (R.forces (.imp φ .falsum) π hπ).formula
        (badForcesVars R φ π hπ)).Realize (badParams R φ π hπ xsM) ![p, τ] ↔ _ at hc
      rw [hc]
      let args : Fin (n + 1 + 1) → M.carrier := Fin.cases p (Fin.snoc xsM τ)
      have hvars : Sum.elim (badParams R φ π hπ xsM) ![p, τ] ∘
          (badForcesVars R φ π hπ) =
          Sum.elim (R.forces (.imp φ .falsum) π hπ).params args := by
        funext a
        cases a with
        | inl i => simp [badForcesVars, badParams]
        | inr i =>
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [badForcesVars, args]
            · refine Fin.lastCases ?_ (fun l => ?_) j
              · simp only [badForcesVars, Function.comp_apply, Sum.elim_inr, Fin.cases_succ,
                  Fin.lastCases_last, args, Fin.snoc_last, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              · simp [badForcesVars, badParams, args, xsM]
      rw [hvars]
      apply ((R.forces (.imp φ .falsum) π hπ).spec args).mpr
      simpa [FreeRealize, ForcesRelation, args, xsM, val_snoc] using hf

/-- The uniform name/body graphs make the bad-name decision fibre internal. -/
theorem badNameConditions_mem (R : UniformRepresentation ℙ) {k n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin k) (n + 1))
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs) :
    badNameConditions ℙ φ π xs ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    (badNameFormula R φ π hπ)
    (badParams R φ π hπ (fun i => ⟨xs i, (hxs i).1⟩))
  intro p _hp
  rw [unaryRealize_badNameFormula R φ π hπ xs hxs p]
  constructor
  · rintro ⟨τ, hN, hf⟩
    exact ⟨τ.1, τ.2, hN, hf⟩
  · rintro ⟨τ, hτM, hN, hf⟩
    exact ⟨⟨τ, hτM⟩, hN, hf⟩


/-- Formula on a putative ordered pair, with binary predicate arguments in
the order `(p,σ)`. -/
def pairFormula {m : ℕ} (ψ : setLanguage.BoundedFormula (Fin m) 2) :
    setLanguage.BoundedFormula (Fin m) 1 :=
  (SetFormula.isKPair (SetFormula.bvar 0) (SetFormula.bvar 2) (SetFormula.bvar 1) ⊓
    ψ.liftAt 1 0).ex.ex

theorem unaryRealize_pairFormula (M : ZFCTransModel.{u}) {m : ℕ}
    (ψ : setLanguage.BoundedFormula (Fin m) 2) (params : Fin m → M.carrier)
    (z : M.carrier) :
    UnaryRealize M.carrier (pairFormula ψ) params z ↔
      ∃ p σ : M.carrier, z.1 = ZFSet.pair σ.1 p.1 ∧ BinaryRealize M.carrier ψ params p σ := by
  let _ := carrierStructure M.carrier
  change ((SetFormula.isKPair (SetFormula.bvar 0) (SetFormula.bvar 2)
    (SetFormula.bvar 1) ⊓ ψ.liftAt 1 0).ex.ex.Realize params ![z] ↔ _)
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, snoc_single, snoc_double,
    SetFormula.realize_isKPair_carrier (C := M.carrier)
      (htrans := M.transitive) (hpair := M.pair_mem), SetFormula.realize_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨p, σ, hz, hψ⟩
    refine ⟨p, σ, hz, ?_⟩
    have hl := FirstOrder.Language.BoundedFormula.realize_liftAt_one
      (φ := ψ) (v := params) (xs := ![z, p, σ]) (Nat.zero_le 2)
    rw [hl] at hψ
    have hv : (![z, p, σ] ∘ fun i => if i.val < 0 then Fin.castSucc i else i.succ) =
        ![p, σ] := by
      funext i
      fin_cases i <;> rfl
    rwa [hv] at hψ
  · rintro ⟨p, σ, hz, hψ⟩
    refine ⟨p, σ, hz, ?_⟩
    have hl := FirstOrder.Language.BoundedFormula.realize_liftAt_one
      (φ := ψ) (v := params) (xs := ![z, p, σ]) (Nat.zero_le 2)
    rw [hl]
    have hv : (![z, p, σ] ∘ fun i => if i.val < 0 then Fin.castSucc i else i.succ) =
        ![p, σ] := by
      funext i
      fin_cases i <;> rfl
    rwa [hv]

/-- Internal separation on the internal product gives internality of `pairSep`
for every binary predicate represented by a bounded formula. -/
theorem pairSep_mem_of_binaryFormula {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (pred : ZFSet.{u} → ZFSet.{u} → Prop)
    {m : ℕ} (ψ : setLanguage.BoundedFormula (Fin m) 2) (params : Fin m → M.carrier)
    (hrep : ∀ σ p : M.carrier, BinaryRealize M.carrier ψ params p σ ↔ pred σ.1 p.1) :
    ZFSet.pairSep pred a b ∈ M.carrier := by
  let c := internalProd M ha hb
  let predC : ZFSet.{u} → Prop := fun z => ∃ p σ : M.carrier,
    z = ZFSet.pair σ.1 p.1 ∧ pred σ.1 p.1
  have hc : c ∈ M.carrier := internalProd_mem M ha hb
  have hsem : ∀ z : M.carrier, z.1 ∈ c →
      (UnaryRealize M.carrier (pairFormula ψ) params z ↔ predC z.1) := by
    intro z _hz
    rw [unaryRealize_pairFormula]
    constructor
    · rintro ⟨p, σ, hz, hψ⟩
      exact ⟨p, σ, hz, (hrep σ p).mp hψ⟩
    · rintro ⟨p, σ, hz, h⟩
      exact ⟨p, σ, hz, (hrep σ p).mpr h⟩
  have hmem := ZFCForcingTheorem.sep_mem_of_unaryRealize hc predC
    (pairFormula ψ) params hsem
  have heq : ZFSet.pairSep pred a b = ZFSet.sep predC c := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨σ, hσa, p, hpb, rfl, hpred⟩ := ZFSet.mem_pairSep.mp hz
      have hσM := M.transitive ha hσa
      have hpM := M.transitive hb hpb
      apply ZFSet.mem_sep.mpr
      refine ⟨?_, ⟨⟨p, hpM⟩, ⟨σ, hσM⟩, rfl, hpred⟩⟩
      rw [mem_internalProd M ha hb, ZFSet.mem_prod]
      exact ⟨σ, hσa, p, hpb, rfl⟩
    · intro hz
      obtain ⟨hzc, p, σ, hz, hpred⟩ := ZFSet.mem_sep.mp hz
      rw [mem_internalProd M ha hb, ZFSet.mem_prod] at hzc
      obtain ⟨σ₀, hσ₀a, p₀, hp₀b, hz₀⟩ := hzc
      rw [ZFSet.mem_pairSep]
      refine ⟨σ₀, hσ₀a, p₀, hp₀b, hz₀, ?_⟩
      have hpairs : ZFSet.pair σ.1 p.1 = ZFSet.pair σ₀ p₀ := hz.symm.trans hz₀
      obtain ⟨hσ, hp⟩ := ZFSet.pair_inj.mp hpairs
      simpa [← hσ, ← hp] using hpred
  rw [heq]
  exact hmem

/-- Uniform forcing graphs yield the strong unary pair-separation field. -/
theorem uniformUnary (R : UniformRepresentation ℙ) : ZFCForcingTheorem.UniformUnaryForcing ℙ := by
  intro k φ π hπ a ha
  let xs : Fin 0 → ZFSet.{u} := ![]
  have hxs : InternalNames ℙ xs := by
    intro i
    exact Fin.elim0 i
  let params := lastParams φ π hπ R (fun i => ⟨xs i, (hxs i).1⟩)
  apply pairSep_mem_of_binaryFormula ha ℙ.P_mem _
    (lastFormula φ π hπ R) params
  intro σ p
  have h := realize_lastFormula φ π hπ R xs hxs p σ
  simpa [BinaryRealize, params, xs] using h

/-- The stronger collection form follows from the same pair separation. -/
theorem uniformForcingDefinability (R : UniformRepresentation ℙ) :
    ZFCForcingHL.UniformForcingDefinability ℙ := by
  intro k φ π D hπ hDM _hD
  have hmem := R.uniformUnary φ π hπ hDM
  have heq : forcingPairs ℙ φ π D =
      ZFSet.pairSep (fun σ p => Forces ℙ p φ π ![σ]) D ℙ.P := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      rw [forcingPairs, ZFSet.mem_sep] at hz
      obtain ⟨_hz, σ, p, hσ, hp, rfl, hF⟩ := hz
      exact ZFSet.mem_pairSep.mpr ⟨σ, hσ, p, hp, rfl, hF⟩
    · intro hz
      obtain ⟨σ, hσ, p, hp, rfl, hF⟩ := ZFSet.mem_pairSep.mp hz
      exact pair_mem_forcingPairs.mpr ⟨hσ, hp, hF⟩
  rw [heq]
  exact hmem

theorem realize_compile_rep {M : ZFCTransModel.{u}} {r : ℕ}
    {R : (Fin r → M.carrier) → Prop} (rep : FreeRep M r R)
    {β : Type} {n : ℕ} (vars : Fin rep.m ⊕ Fin r → β ⊕ Fin n)
    (v : β → M.carrier) (xs : Fin n → M.carrier) (args : Fin r → M.carrier)
    (hvars : Sum.elim v xs ∘ vars = Sum.elim rep.params args) :
    let _ := carrierStructure M.carrier
    (compile n rep.formula vars).Realize v xs ↔ R args := by
  let _ := carrierStructure M.carrier
  have hc := realize_compile rep.formula vars v xs
  change (compile n rep.formula vars).Realize v xs ↔ _ at hc
  change (compile n rep.formula vars).Realize v xs ↔ R args
  rw [hc, hvars]
  exact rep.spec args

/-- Membership as a free binary relation. -/
def membershipRep (M : ZFCTransModel.{u}) :
    FreeRep M 2 (fun args => (args 0).1 ∈ (args 1).1) where
  m := 0
  formula := SetFormula.mem (SetFormula.param (.inr 0)) (SetFormula.param (.inr 1))
  params := fun i => Fin.elim0 i
  spec := by
    intro args
    rfl

/-- Ordered-pair membership as a free ternary relation `(x,y,a)`. -/
def pairMembershipRep (M : ZFCTransModel.{u}) :
    FreeRep M 3 (fun args => ZFSet.pair (args 0).1 (args 1).1 ∈ (args 2).1) where
  m := 0
  formula := Architecture.pairMem (SetFormula.param (.inr 0))
    (SetFormula.param (.inr 1)) (SetFormula.param (.inr 2))
  params := fun i => Fin.elim0 i
  spec := by
    intro args
    exact Architecture.realize_pairMem M.transitive M.pair_mem _ _ _

/-- Freeze the two names of a ternary relation and leave its condition bound. -/
def atomicFibreVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) :
    Fin E.m ⊕ Fin 3 → Fin (E.m + 2) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (Fin.castAdd 2 i))
    ![.inr 0, .inl (Fin.natAdd E.m 0), .inl (Fin.natAdd E.m 1)]

def atomicFibreParams {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) (σ τ : M.carrier) : Fin (E.m + 2) → M.carrier :=
  Fin.append E.params ![σ, τ]

def atomicFibreFormula {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) : setLanguage.BoundedFormula (Fin (E.m + 2)) 1 :=
  compile 1 E.formula (atomicFibreVars E)

theorem unaryRealize_atomicFibreFormula {M : ZFCTransModel.{u}}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F)
    (σ τ p : M.carrier) :
    UnaryRealize M.carrier (atomicFibreFormula E) (atomicFibreParams E σ τ) p ↔
      F ![p, σ, τ] := by
  let _ := carrierStructure M.carrier
  apply realize_compile_rep E _ _ _ ![p, σ, τ]
  funext a
  cases a with
  | inl i => simp [atomicFibreVars, atomicFibreParams]
  | inr j => fin_cases j <;> simp [atomicFibreVars, atomicFibreParams]

theorem atomicFibreSep_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) (σ τ : M.carrier)
    (D : ZFSet.{u} → Prop) (hD : ∀ p : M.carrier, D p.1 ↔ F ![p, σ, τ]) :
    ZFSet.sep D ℙ.P ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem D
    (atomicFibreFormula E) (atomicFibreParams E σ τ)
  intro p _hp
  exact (unaryRealize_atomicFibreFormula E σ τ p).trans (hD p).symm

/-- Variable maps for `∃σ′ q′, ⟨σ′,q′⟩∈τ ∧ r≤q′ ∧ F r σ σ′`. -/
def memDensePairVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) : Fin 0 ⊕ Fin 3 → Fin (E.m + 3) ⊕ Fin 3 :=
  Sum.elim (fun i => Fin.elim0 i)
    ![.inr 1, .inr 2, .inl (Fin.natAdd E.m 0)]

def memDenseLeVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) : Fin 0 ⊕ Fin 3 → Fin (E.m + 3) ⊕ Fin 3 :=
  Sum.elim (fun i => Fin.elim0 i)
    ![.inr 0, .inr 2, .inl (Fin.natAdd E.m 1)]

def memDenseForceVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) : Fin E.m ⊕ Fin 3 → Fin (E.m + 3) ⊕ Fin 3 :=
  Sum.elim (fun i => .inl (Fin.castAdd 3 i))
    ![.inr 0, .inl (Fin.natAdd E.m 2), .inr 1]

def memDenseParams {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) (σ τ : M.carrier) :
    Fin (E.m + 3) → M.carrier :=
  Fin.append E.params ![τ, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, σ]

def memDenseFormula {M : ZFCTransModel.{u}}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) :
    setLanguage.BoundedFormula (Fin (E.m + 3)) 1 :=
  (((compile 3 (pairMembershipRep M).formula (memDensePairVars E)) ⊓
    (compile 3 (pairMembershipRep M).formula (memDenseLeVars E))) ⊓
    (compile 3 E.formula (memDenseForceVars E))).ex.ex

theorem unaryRealize_memDenseFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F)
    (σ τ r : M.carrier) :
    UnaryRealize M.carrier (memDenseFormula E) (memDenseParams (ℙ := ℙ) E σ τ) r ↔
      ∃ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ τ.1 ∧ ℙ.le r.1 q'.1 ∧
        F ![r, σ, σ'] := by
  let _ := carrierStructure M.carrier
  change (((compile 3 (pairMembershipRep M).formula (memDensePairVars E) ⊓
    compile 3 (pairMembershipRep M).formula (memDenseLeVars E)) ⊓
    compile 3 E.formula (memDenseForceVars E)).ex.ex.Realize
      (memDenseParams (ℙ := ℙ) E σ τ) ![r] ↔ _)
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, snoc_single, snoc_double]
  apply exists_congr
  intro σ'
  apply exists_congr
  intro q'
  have hp : (compile 3 (pairMembershipRep M).formula (memDensePairVars E)).Realize
      (memDenseParams (ℙ := ℙ) E σ τ) ![r, σ', q'] ↔
      ZFSet.pair σ'.1 q'.1 ∈ τ.1 := by
    apply realize_compile_rep (pairMembershipRep M) _ _ _ ![σ', q', τ]
    funext a
    cases a with
    | inl i => exact Fin.elim0 i
    | inr j =>
        fin_cases j
        · rfl
        · rfl
        · change (Fin.append E.params ![τ, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, σ]
            (Fin.natAdd E.m 0)) = τ
          rw [Fin.append_right]
          rfl
  have hl : (compile 3 (pairMembershipRep M).formula (memDenseLeVars E)).Realize
      (memDenseParams (ℙ := ℙ) E σ τ) ![r, σ', q'] ↔ ℙ.le r.1 q'.1 := by
    apply realize_compile_rep (pairMembershipRep M) _ _ _
      ![r, q', ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
    funext a
    cases a with
    | inl i => exact Fin.elim0 i
    | inr j =>
        fin_cases j
        · rfl
        · rfl
        · change (Fin.append E.params ![τ, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, σ]
            (Fin.natAdd E.m 1)) = ⟨ℙ.leGraph, ℙ.leGraph_mem⟩
          rw [Fin.append_right]
          rfl
  have hf : (compile 3 E.formula (memDenseForceVars E)).Realize
      (memDenseParams (ℙ := ℙ) E σ τ) ![r, σ', q'] ↔ F ![r, σ, σ'] := by
    apply realize_compile_rep E _ _ _ ![r, σ, σ']
    funext a
    cases a with
    | inl i => simp [memDenseForceVars, memDenseParams]
    | inr j =>
        fin_cases j
        · rfl
        · simp [memDenseForceVars, memDenseParams, Fin.append_right]
        · rfl
  rw [hp, hl, hf, and_assoc]

/-- Internality of the dense predicate used in membership Truth and in the
forward directions of equality Truth. -/
theorem memDenseSep_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) (σ τ : M.carrier)
    (D : ZFSet.{u} → Prop)
    (hD : ∀ r : M.carrier, D r.1 ↔ ∃ σ' q' : M.carrier,
      ZFSet.pair σ'.1 q'.1 ∈ τ.1 ∧ ℙ.le r.1 q'.1 ∧ F ![r, σ, σ']) :
    ZFSet.sep D ℙ.P ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem D
    (memDenseFormula E) (memDenseParams (ℙ := ℙ) E σ τ)
  intro r _hr
  exact (unaryRealize_memDenseFormula E σ τ r).trans (hD r).symm

/-- Context maps for relations represented with free arguments. -/
def contextPairVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) (l n : ℕ) (x y : Fin n) (a : Fin (E.m + l)) :
    Fin 0 ⊕ Fin 3 → Fin (E.m + l) ⊕ Fin n :=
  Sum.elim (fun i => Fin.elim0 i) ![.inr x, .inr y, .inl a]

def contextMemVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) (l n : ℕ) (x : Fin n) (a : Fin (E.m + l)) :
    Fin 0 ⊕ Fin 2 → Fin (E.m + l) ⊕ Fin n :=
  Sum.elim (fun i => Fin.elim0 i) ![.inr x, .inl a]

def contextForceVars {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) (l n : ℕ) (p σ τ : Fin n) :
    Fin E.m ⊕ Fin 3 → Fin (E.m + l) ⊕ Fin n :=
  Sum.elim (fun i => .inl (Fin.castAdd l i)) ![.inr p, .inr σ, .inr τ]

theorem realize_contextPair {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) {l n : ℕ} (x y : Fin n) (a : Fin (E.m + l))
    (extra : Fin l → M.carrier) (xs : Fin n → M.carrier)
    (xv yv av : M.carrier) (hx : xs x = xv) (hy : xs y = yv)
    (ha : Fin.append E.params extra a = av) :
    let _ := carrierStructure M.carrier
    (compile n (pairMembershipRep M).formula (contextPairVars E l n x y a)).Realize
      (Fin.append E.params extra) xs ↔ ZFSet.pair xv.1 yv.1 ∈ av.1 := by
  let _ := carrierStructure M.carrier
  apply realize_compile_rep (pairMembershipRep M) _ _ _ ![xv, yv, av]
  funext z
  cases z with
  | inl i => exact Fin.elim0 i
  | inr j =>
      fin_cases j
      · exact hx
      · exact hy
      · exact ha

theorem realize_contextMem {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) {l n : ℕ} (x : Fin n) (a : Fin (E.m + l))
    (extra : Fin l → M.carrier) (xs : Fin n → M.carrier)
    (xv av : M.carrier) (hx : xs x = xv)
    (ha : Fin.append E.params extra a = av) :
    let _ := carrierStructure M.carrier
    (compile n (membershipRep M).formula (contextMemVars E l n x a)).Realize
      (Fin.append E.params extra) xs ↔ xv.1 ∈ av.1 := by
  let _ := carrierStructure M.carrier
  apply realize_compile_rep (membershipRep M) _ _ _ ![xv, av]
  funext z
  cases z with
  | inl i => exact Fin.elim0 i
  | inr j =>
      fin_cases j
      · exact hx
      · exact ha

theorem realize_contextForce {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) {l n : ℕ} (p σ τ : Fin n)
    (extra : Fin l → M.carrier) (xs : Fin n → M.carrier)
    (pv σv τv : M.carrier) (hp : xs p = pv) (hσ : xs σ = σv) (hτ : xs τ = τv) :
    let _ := carrierStructure M.carrier
    (compile n E.formula (contextForceVars E l n p σ τ)).Realize
      (Fin.append E.params extra) xs ↔ F ![pv, σv, τv] := by
  let _ := carrierStructure M.carrier
  apply realize_compile_rep E _ _ _ ![pv, σv, τv]
  funext z
  cases z with
  | inl i => simp [contextForceVars]
  | inr j =>
      fin_cases j
      · exact hp
      · exact hσ
      · exact hτ

/-- The four extra parameters of `badSide` are `τA,τB,leGraph,P`. -/
def badSideParam {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) (j : Fin 4) : Fin (E.m + 4) :=
  Fin.natAdd E.m j

def badSideExtra {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (τA τB : M.carrier) : Fin 4 → M.carrier :=
  ![τA, τB, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨ℙ.P, ℙ.P_mem⟩]

def badSideParams {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) (τA τB : M.carrier) :
    Fin (E.m + 4) → M.carrier :=
  Fin.append E.params (badSideExtra ℙ τA τB)

/-- In the context `[r,σA,qA,t,σB,qB]`, this is the generic one-sided
obstruction to equality. -/
def badSideFormula {M : ZFCTransModel.{u}}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) :
    setLanguage.BoundedFormula (Fin (E.m + 4)) 1 :=
  (((compile 3 (pairMembershipRep M).formula
      (contextPairVars E 4 3 1 2 (badSideParam E 0))) ⊓
    (compile 3 (pairMembershipRep M).formula
      (contextPairVars E 4 3 0 2 (badSideParam E 2)))) ⊓
    ((compile 6 (membershipRep M).formula
      (contextMemVars E 4 6 3 (badSideParam E 3))).imp
    ((compile 6 (pairMembershipRep M).formula
      (contextPairVars E 4 6 3 0 (badSideParam E 2))).imp
    ((compile 6 (pairMembershipRep M).formula
      (contextPairVars E 4 6 4 5 (badSideParam E 1))).imp
    ((compile 6 (pairMembershipRep M).formula
      (contextPairVars E 4 6 3 5 (badSideParam E 2))) ⊓
      (compile 6 E.formula (contextForceVars E 4 6 3 1 4))).not))).all.all.all).ex.ex

theorem unaryRealize_badSideFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F)
    (τA τB r : M.carrier) :
    UnaryRealize M.carrier (badSideFormula E) (badSideParams (ℙ := ℙ) E τA τB) r ↔
      ∃ σA qA : M.carrier, ZFSet.pair σA.1 qA.1 ∈ τA.1 ∧ ℙ.le r.1 qA.1 ∧
        ∀ t σB qB : M.carrier, t.1 ∈ ℙ.P → ℙ.le t.1 r.1 →
          ZFSet.pair σB.1 qB.1 ∈ τB.1 →
            ¬ (ℙ.le t.1 qB.1 ∧ F ![t, σA, σB]) := by
  let _ := carrierStructure M.carrier
  change UnaryRealize M.carrier (badSideFormula E) (badSideParams (ℙ := ℙ) E τA τB) r ↔ _
  simp only [badSideFormula, UnaryRealize, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not, snoc_single, snoc_double,
    snoc_triple, snoc_quad, snoc_quint]
  apply exists_congr
  intro σA
  apply exists_congr
  intro qA
  have hpA : (compile 3 (pairMembershipRep M).formula
      (contextPairVars E 4 3 1 2 (badSideParam E 0))).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA] ↔ ZFSet.pair σA.1 qA.1 ∈ τA.1 := by
    apply realize_contextPair E _ _ _ (badSideExtra ℙ τA τB) ![r, σA, qA]
    · rfl
    · rfl
    · exact Fin.append_right _ _ _
  have hlA : (compile 3 (pairMembershipRep M).formula
      (contextPairVars E 4 3 0 2 (badSideParam E 2))).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA] ↔ ℙ.le r.1 qA.1 := by
    apply realize_contextPair E 0 2 (badSideParam E 2) (badSideExtra ℙ τA τB)
      ![r, σA, qA] r qA ⟨ℙ.leGraph, ℙ.leGraph_mem⟩
    · rfl
    · rfl
    · exact Fin.append_right _ _ _
  rw [hpA, hlA, and_assoc]
  apply and_congr_right
  intro _h
  apply and_congr_right
  intro _h
  apply forall_congr'
  intro t
  apply forall_congr'
  intro σB
  apply forall_congr'
  intro qB
  have hm : (compile 6 (membershipRep M).formula
      (contextMemVars E 4 6 3 (badSideParam E 3))).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA, t, σB, qB] ↔ t.1 ∈ ℙ.P := by
    apply realize_contextMem E 3 (badSideParam E 3) (badSideExtra ℙ τA τB)
      ![r, σA, qA, t, σB, qB] t ⟨ℙ.P, ℙ.P_mem⟩
    · rfl
    · exact Fin.append_right _ _ _
  have htr : (compile 6 (pairMembershipRep M).formula
      (contextPairVars E 4 6 3 0 (badSideParam E 2))).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA, t, σB, qB] ↔ ℙ.le t.1 r.1 := by
    apply realize_contextPair E 3 0 (badSideParam E 2) (badSideExtra ℙ τA τB)
      ![r, σA, qA, t, σB, qB] t r ⟨ℙ.leGraph, ℙ.leGraph_mem⟩
    · rfl
    · rfl
    · exact Fin.append_right _ _ _
  have hpB : (compile 6 (pairMembershipRep M).formula
      (contextPairVars E 4 6 4 5 (badSideParam E 1))).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA, t, σB, qB] ↔
      ZFSet.pair σB.1 qB.1 ∈ τB.1 := by
    apply realize_contextPair E _ _ _ (badSideExtra ℙ τA τB) ![r, σA, qA, t, σB, qB]
    · rfl
    · rfl
    · exact Fin.append_right _ _ _
  have htq : (compile 6 (pairMembershipRep M).formula
      (contextPairVars E 4 6 3 5 (badSideParam E 2))).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA, t, σB, qB] ↔ ℙ.le t.1 qB.1 := by
    apply realize_contextPair E 3 5 (badSideParam E 2) (badSideExtra ℙ τA τB)
      ![r, σA, qA, t, σB, qB] t qB ⟨ℙ.leGraph, ℙ.leGraph_mem⟩
    · rfl
    · rfl
    · exact Fin.append_right _ _ _
  have hf : (compile 6 E.formula (contextForceVars E 4 6 3 1 4)).Realize
      (badSideParams (ℙ := ℙ) E τA τB) ![r, σA, qA, t, σB, qB] ↔ F ![t, σA, σB] := by
    apply realize_contextForce E _ _ _ (badSideExtra ℙ τA τB) ![r, σA, qA, t, σB, qB]
    · rfl
    · rfl
    · rfl
  rw [hm, htr, hpB, htq, hf]

theorem badSideSep_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) (τA τB : M.carrier)
    (D : ZFSet.{u} → Prop)
    (hD : ∀ r : M.carrier, D r.1 ↔ ∃ σA qA : M.carrier,
      ZFSet.pair σA.1 qA.1 ∈ τA.1 ∧ ℙ.le r.1 qA.1 ∧
        ∀ t σB qB : M.carrier, t.1 ∈ ℙ.P → ℙ.le t.1 r.1 →
          ZFSet.pair σB.1 qB.1 ∈ τB.1 →
            ¬ (ℙ.le t.1 qB.1 ∧ F ![t, σA, σB])) :
    ZFSet.sep D ℙ.P ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem D
    (badSideFormula E) (badSideParams (ℙ := ℙ) E τA τB)
  intro r _hr
  exact (unaryRealize_badSideFormula E τA τB r).trans (hD r).symm

/-- Swap the two name arguments of a ternary free representation. -/
def swapNamesRep {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) : FreeRep M 3 (fun args => F ![args 0, args 2, args 1]) where
  m := E.m
  formula := compile 0 E.formula
    (Sum.elim (fun i => .inl (.inl i))
      (fun j => .inl (![Sum.inr 0, Sum.inr 2, Sum.inr 1] j)))
  params := E.params
  spec := by
    intro args
    let _ := carrierStructure M.carrier
    apply realize_compile_rep E _ _ _ ![args 0, args 2, args 1]
    funext z
    cases z with
    | inl i => rfl
    | inr j => fin_cases j <;> rfl

/-- The concrete dense predicate in membership/forward-equality Truth. -/
theorem eqDenseSep_mem (R : UniformRepresentation ℙ) (σ τ : M.carrier) :
    ZFSet.sep (fun r => ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ.1 ∧
      ℙ.le r q' ∧ ZFCForcingHL.forcesEq ℙ r σ.1 σ') ℙ.P ∈ M.carrier := by
  apply memDenseSep_mem R.forcesEq σ τ _
  intro r
  constructor
  · rintro ⟨σ', q', hpair, hl, hf⟩
    have hc := mem_carrier_of_pair_mem τ.2 hpair
    exact ⟨⟨σ', hc.1⟩, ⟨q', hc.2⟩, hpair, hl, hf⟩
  · rintro ⟨σ', q', hpair, hl, hf⟩
    exact ⟨σ'.1, q'.1, hpair, hl, hf⟩

/-- The same predicate with the two names of `forcesEq` exchanged. -/
theorem eqDenseSwapSep_mem (R : UniformRepresentation ℙ) (σ τ : M.carrier) :
    ZFSet.sep (fun r => ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ.1 ∧
      ℙ.le r q' ∧ ZFCForcingHL.forcesEq ℙ r σ' σ.1) ℙ.P ∈ M.carrier := by
  apply memDenseSep_mem (swapNamesRep R.forcesEq) σ τ _
  intro r
  constructor
  · rintro ⟨σ', q', hpair, hl, hf⟩
    have hc := mem_carrier_of_pair_mem τ.2 hpair
    exact ⟨⟨σ', hc.1⟩, ⟨q', hc.2⟩, hpair, hl, hf⟩
  · rintro ⟨σ', q', hpair, hl, hf⟩
    exact ⟨σ'.1, q'.1, hpair, hl, hf⟩

/-- Add the internally defined incompatibility alternative to any internal
separation fibre. -/
theorem incompatUnionSep_mem {q : ZFSet.{u}} (hqP : q ∈ ℙ.P)
    (D : ZFSet.{u} → Prop) (hD : ZFSet.sep D ℙ.P ∈ M.carrier) :
    ZFSet.sep (fun r => (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
      D r) ℙ.P ∈ M.carrier := by
  let A := Architecture.incompatSet ℙ hqP
  let B := ZFSet.sep D ℙ.P
  have hA : A ∈ M.carrier := Architecture.incompatSet_mem hqP
  have hB : B ∈ M.carrier := hD
  have heq : ZFSet.sep (fun r => (∀ s : ZFSet.{u}, s ∈ ℙ.P →
      ℙ.le s r → ℙ.le s q → False) ∨ D r) ℙ.P = A ∪ B := by
    apply ZFSet.ext
    intro r
    constructor
    · intro hr
      obtain ⟨hrP, hr | hr⟩ := ZFSet.mem_sep.mp hr
      · apply ZFSet.mem_union.mpr
        left
        apply (Architecture.mem_incompatSet hqP).mpr
        refine ⟨hrP, ?_⟩
        intro s hsP hsr hsq
        exact hr s hsP hsr hsq
      · exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_sep.mpr ⟨hrP, hr⟩))
    · intro hr
      rcases ZFSet.mem_union.mp hr with hr | hr
      · obtain ⟨hrP, h⟩ := (Architecture.mem_incompatSet hqP).mp hr
        apply ZFSet.mem_sep.mpr
        refine ⟨hrP, Or.inl ?_⟩
        intro s hsP hsr hsq
        exact h s hsP hsr hsq
      · obtain ⟨hrP, h⟩ := ZFSet.mem_sep.mp hr
        exact ZFSet.mem_sep.mpr ⟨hrP, Or.inr h⟩
  rw [heq]
  exact union_pair_mem M hA hB

/-- Internal dense predicate for the first forward equality direction. -/
theorem eqForwardDenseSep_mem (R : UniformRepresentation ℙ)
    {q : ZFSet.{u}} (hqP : q ∈ ℙ.P) (σ τ : M.carrier) :
    ZFSet.sep (fun r => (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
      ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ.1 ∧ ℙ.le r q' ∧
        ZFCForcingHL.forcesEq ℙ r σ.1 σ') ℙ.P ∈ M.carrier :=
  incompatUnionSep_mem hqP _ (R.eqDenseSep_mem σ τ)

/-- Internal dense predicate with the equality names exchanged. -/
theorem eqForwardDenseSwapSep_mem (R : UniformRepresentation ℙ)
    {q : ZFSet.{u}} (hqP : q ∈ ℙ.P) (σ τ : M.carrier) :
    ZFSet.sep (fun r => (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
      ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ.1 ∧ ℙ.le r q' ∧
        ZFCForcingHL.forcesEq ℙ r σ' σ.1) ℙ.P ∈ M.carrier :=
  incompatUnionSep_mem hqP _ (R.eqDenseSwapSep_mem σ τ)

/-- One-sided obstruction in the backward equality direction. -/
theorem badLeftSep_mem (R : UniformRepresentation ℙ) (τA τB : M.carrier) :
    ZFSet.sep (fun r => ∃ σA qA : ZFSet.{u}, ZFSet.pair σA qA ∈ τA.1 ∧
      ℙ.le r qA ∧ ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
        ∀ σB qB : ZFSet.{u}, ZFSet.pair σB qB ∈ τB.1 →
          ¬ (ℙ.le t qB ∧ ZFCForcingHL.forcesEq ℙ t σA σB)) ℙ.P ∈ M.carrier := by
  apply badSideSep_mem R.forcesEq τA τB _
  intro r
  constructor
  · rintro ⟨σA, qA, hpairA, hlA, h⟩
    have hA := mem_carrier_of_pair_mem τA.2 hpairA
    refine ⟨⟨σA, hA.1⟩, ⟨qA, hA.2⟩, hpairA, hlA, ?_⟩
    intro t σB qB htP htr hpairB
    exact h t.1 htP htr σB.1 qB.1 hpairB
  · rintro ⟨σA, qA, hpairA, hlA, h⟩
    refine ⟨σA.1, qA.1, hpairA, hlA, ?_⟩
    intro t htP htr σB qB hpairB
    have hB := mem_carrier_of_pair_mem τB.2 hpairB
    exact h ⟨t, ℙ.mem_carrier htP⟩ ⟨σB, hB.1⟩ ⟨qB, hB.2⟩ htP htr hpairB

/-- The other one-sided obstruction, with equality arguments exchanged. -/
theorem badRightSep_mem (R : UniformRepresentation ℙ) (τA τB : M.carrier) :
    ZFSet.sep (fun r => ∃ σA qA : ZFSet.{u}, ZFSet.pair σA qA ∈ τA.1 ∧
      ℙ.le r qA ∧ ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
        ∀ σB qB : ZFSet.{u}, ZFSet.pair σB qB ∈ τB.1 →
          ¬ (ℙ.le t qB ∧ ZFCForcingHL.forcesEq ℙ t σB σA)) ℙ.P ∈ M.carrier := by
  apply badSideSep_mem (swapNamesRep R.forcesEq) τA τB _
  intro r
  constructor
  · rintro ⟨σA, qA, hpairA, hlA, h⟩
    have hA := mem_carrier_of_pair_mem τA.2 hpairA
    refine ⟨⟨σA, hA.1⟩, ⟨qA, hA.2⟩, hpairA, hlA, ?_⟩
    intro t σB qB htP htr hpairB
    exact h t.1 htP htr σB.1 qB.1 hpairB
  · rintro ⟨σA, qA, hpairA, hlA, h⟩
    refine ⟨σA.1, qA.1, hpairA, hlA, ?_⟩
    intro t htP htr σB qB hpairB
    have hB := mem_carrier_of_pair_mem τB.2 hpairB
    exact h ⟨t, ℙ.mem_carrier htP⟩ ⟨σB, hB.1⟩ ⟨qB, hB.2⟩ htP htr hpairB

/-- The full three-way dense predicate in backward equality Truth is internal. -/
theorem eqBackwardDenseSep_mem (R : UniformRepresentation ℙ) (τ₁ τ₂ : M.carrier) :
    ZFSet.sep (fun r => ZFCForcingHL.forcesEq ℙ r τ₁.1 τ₂.1 ∨
      (∃ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁.1 ∧ ℙ.le r q₁ ∧
        ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
          ∀ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂.1 →
            ¬ (ℙ.le t q₂ ∧ ZFCForcingHL.forcesEq ℙ t σ₁ σ₂)) ∨
      (∃ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂.1 ∧ ℙ.le r q₂ ∧
        ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
          ∀ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁.1 →
            ¬ (ℙ.le t q₁ ∧ ZFCForcingHL.forcesEq ℙ t σ₁ σ₂))) ℙ.P ∈ M.carrier := by
  have hA : ZFSet.sep (fun r => ZFCForcingHL.forcesEq ℙ r τ₁.1 τ₂.1) ℙ.P ∈
      M.carrier := atomicFibreSep_mem R.forcesEq τ₁ τ₂ _ (fun _ => Iff.rfl)
  have hB := R.badLeftSep_mem τ₁ τ₂
  have hC := R.badRightSep_mem τ₂ τ₁
  have heq : ZFSet.sep (fun r => ZFCForcingHL.forcesEq ℙ r τ₁.1 τ₂.1 ∨
      (∃ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁.1 ∧ ℙ.le r q₁ ∧
        ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
          ∀ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂.1 →
            ¬ (ℙ.le t q₂ ∧ ZFCForcingHL.forcesEq ℙ t σ₁ σ₂)) ∨
      (∃ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂.1 ∧ ℙ.le r q₂ ∧
        ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
          ∀ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁.1 →
            ¬ (ℙ.le t q₁ ∧ ZFCForcingHL.forcesEq ℙ t σ₁ σ₂))) ℙ.P =
      ZFSet.sep (fun r => ZFCForcingHL.forcesEq ℙ r τ₁.1 τ₂.1) ℙ.P ∪
        (ZFSet.sep (fun r => ∃ σA qA : ZFSet.{u}, ZFSet.pair σA qA ∈ τ₁.1 ∧
          ℙ.le r qA ∧ ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σB qB : ZFSet.{u}, ZFSet.pair σB qB ∈ τ₂.1 →
              ¬ (ℙ.le t qB ∧ ZFCForcingHL.forcesEq ℙ t σA σB)) ℙ.P ∪
        ZFSet.sep (fun r => ∃ σA qA : ZFSet.{u}, ZFSet.pair σA qA ∈ τ₂.1 ∧
          ℙ.le r qA ∧ ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σB qB : ZFSet.{u}, ZFSet.pair σB qB ∈ τ₁.1 →
              ¬ (ℙ.le t qB ∧ ZFCForcingHL.forcesEq ℙ t σB σA)) ℙ.P) := by
    apply ZFSet.ext
    intro r
    simp only [ZFSet.mem_sep, ZFSet.mem_union]
    constructor
    · rintro ⟨hrP, hA | hB | hC⟩
      · exact Or.inl ⟨hrP, hA⟩
      · exact Or.inr (Or.inl ⟨hrP, hB⟩)
      · exact Or.inr (Or.inr ⟨hrP, hC⟩)
    · rintro (⟨hrP, hA⟩ | ⟨hrP, hB⟩ | ⟨hrP, hC⟩)
      · exact ⟨hrP, Or.inl hA⟩
      · exact ⟨hrP, Or.inr (Or.inl hB)⟩
      · exact ⟨hrP, Or.inr (Or.inr hC)⟩
  rw [heq]
  exact union_pair_mem M hA (union_pair_mem M hB hC)

/-- Dense-below meeting with only the required separated fibre internal. -/
theorem exists_mem_of_denseBelow_sep {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {p : ZFSet.{u}} (hpG : p ∈ G) {D : ZFSet.{u} → Prop}
    (hDM : ZFSet.sep D ℙ.P ∈ M.carrier)
    (hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p → ∃ r : ZFSet.{u},
      r ∈ ℙ.P ∧ ℙ.le r q ∧ D r) :
    ∃ r : ZFSet.{u}, r ∈ G ∧ D r := by
  obtain ⟨r, hrG, hrD⟩ := Architecture.exists_mem_of_denseBelow_internal hG hpG hDM (by
    intro q hqP hqp
    obtain ⟨r, hrP, hrq, hDr⟩ := hD q hqP hqp
    exact ⟨r, hrP, hrq, ZFSet.mem_sep.mpr ⟨hrP, hDr⟩⟩)
  exact ⟨r, hrG, (ZFSet.mem_sep.mp hrD).2⟩

theorem atomic_truth_aux (R : UniformRepresentation ℙ)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) :
    ∀ x : ZFSet.{u} × ZFSet.{u},
      x.1 ∈ M.carrier → x.2 ∈ M.carrier →
      IsPName ℙ x.1 → IsPName ℙ x.2 →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p x.1 x.2) ↔ valG G x.1 = valG G x.2) ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p x.1 x.2) ↔ valG G x.1 ∈ valG G x.2) := by
  intro x
  refine (wf_rankLt.prod_lex wf_rankLt).induction
    (C := fun x : ZFSet.{u} × ZFSet.{u} =>
      x.1 ∈ M.carrier → x.2 ∈ M.carrier →
      IsPName ℙ x.1 → IsPName ℙ x.2 →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p x.1 x.2) ↔ valG G x.1 = valG G x.2) ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p x.1 x.2) ↔ valG G x.1 ∈ valG G x.2)) x ?_
  rintro ⟨τ₁, τ₂⟩ ih hM₁ hM₂ hN₁ hN₂
  -- induction hypothesis for pairs (σ, σ') with rank σ < rank τ₁
  have ih_pair : ∀ (σ σ' : ZFSet.{u}), ZFSet.rank σ < ZFSet.rank τ₁ →
      σ ∈ M.carrier → σ' ∈ M.carrier → IsPName ℙ σ → IsPName ℙ σ' →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p σ σ') ↔ valG G σ = valG G σ') ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p σ σ') ↔ valG G σ ∈ valG G σ') := by
    intro σ σ' hrank hσM hσ'M hσN hσ'N
    exact ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) hrank) hσM hσ'M hσN hσ'N
  -- induction hypothesis for pairs (τ₁, σ') with rank σ' < rank τ₂
  have ih_snd : ∀ (σ' : ZFSet.{u}), ZFSet.rank σ' < ZFSet.rank τ₂ →
      σ' ∈ M.carrier → IsPName ℙ σ' →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p τ₁ σ') ↔ valG G τ₁ = valG G σ') := by
    intro σ' hrank hσ'M hσ'N
    exact (ih (τ₁, σ') (Prod.Lex.right (a := τ₁) (b₁ := σ') (b₂ := τ₂) hrank) hM₁ hσ'M hN₁ hσ'N).1

  -- membership forward
  have mem_forward : (∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p τ₁ τ₂) → valG G τ₁ ∈ valG G τ₂ := by
    rintro ⟨p, hpG, hp⟩
    have hpP : p ∈ ℙ.P := hG.subset hpG
    let D : ZFSet.{u} → Prop := fun r =>
      ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧ ℙ.le r q' ∧ ZFCForcingHL.forcesEq ℙ r τ₁ σ'
    have hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r := by
      intro q hqP hqp
      obtain ⟨σ', q', hpair2, r, hrP, hrq, hrq', hEq⟩ := hp q hqP hqp
      exact ⟨r, hrP, hrq, ⟨σ', q', hpair2, hrq', hEq⟩⟩
    obtain ⟨r, hrG, σ', q', hpair2, hrq', hEq⟩ := exists_mem_of_denseBelow_sep hG hpG (D := D)
      (R.eqDenseSep_mem ⟨τ₁, hM₁⟩ ⟨τ₂, hM₂⟩) hD
    have hrP : r ∈ ℙ.P := hG.subset hrG
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
    have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
    have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
    have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hpair2
    have hrank : ZFSet.rank σ' < ZFSet.rank τ₂ := rank_lt_of_pair_mem hpair2
    have heqval : valG G τ₁ = valG G σ' := (ih_snd σ' hrank hσ'M hσ'N).mp ⟨r, hrG, hEq⟩
    rw [mem_valG]
    exact ⟨σ', q', hpair2, hq'G, heqval⟩

  -- membership backward
  have mem_backward : valG G τ₁ ∈ valG G τ₂ → (∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p τ₁ τ₂) := by
    intro hmem
    rw [mem_valG] at hmem
    obtain ⟨σ', q', hpair2, hq'G, hval⟩ := hmem
    have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
    have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hpair2
    have hrank : ZFSet.rank σ' < ZFSet.rank τ₂ := rank_lt_of_pair_mem hpair2
    obtain ⟨q, hqG, hEq⟩ := (ih_snd σ' hrank hσ'M hσ'N).mpr hval
    have hqP : q ∈ ℙ.P := hG.subset hqG
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
    obtain ⟨r, hrG, hrq, hrq'⟩ := hG.compatible hqG hq'G
    have hrP : r ∈ ℙ.P := hG.subset hrG
    refine ⟨r, hrG, ?_⟩
    intro s hsP hsr
    have hsq : ℙ.le s q := ℙ.le_trans' hsP hrP hqP hsr hrq
    have hsq' : ℙ.le s q' := ℙ.le_trans' hsP hrP hq'P hsr hrq'
    have hEqs : ZFCForcingHL.forcesEq ℙ s τ₁ σ' := forcesEq_mono ℙ hqP hEq hsP hsq
    exact ⟨σ', q', hpair2, s, hsP, ℙ.le_refl' hsP, hsq', hEqs⟩

  -- equality forward
  have eq_forward : (∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p τ₁ τ₂) → valG G τ₁ = valG G τ₂ := by
    rintro ⟨p, hpG, hp⟩
    have hpP : p ∈ ℙ.P := hG.subset hpG
    have hpdef := (forcesEq_def ℙ p τ₁ τ₂).mp hp
    apply ZFSet.ext
    intro x
    constructor
    · -- x ∈ valG τ₁ → x ∈ valG τ₂
      intro hx
      rw [mem_valG] at hx ⊢
      obtain ⟨σ, q, hσq, hqG, rfl⟩ := hx
      let D : ZFSet.{u} → Prop := fun r =>
        (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧ ℙ.le r q' ∧ ZFCForcingHL.forcesEq ℙ r σ σ'
      have hD : ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
          ∃ t : ZFSet.{u}, t ∈ ℙ.P ∧ ℙ.le t r ∧ D t := by
        intro r hrP hrp
        by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q
        · obtain ⟨s, hsP, hsr, hsq⟩ := hcompat
          have hsp : ℙ.le s p := ℙ.le_trans' hsP hrP hpP hsr hrp
          obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ := hpdef.1 σ q hσq s hsP hsp hsq
          refine ⟨t, htP, ℙ.le_trans' htP hsP hrP hts hsr, Or.inr ?_⟩
          exact ⟨σ', q', hσ'q', htq', htEq⟩
        · refine ⟨r, hrP, ℙ.le_refl' hrP, Or.inl ?_⟩
          intro s hsP hsr hsq
          exact hcompat ⟨s, hsP, hsr, hsq⟩
      obtain ⟨r, hrG, hDr⟩ := exists_mem_of_denseBelow_sep hG hpG (D := D)
        (R.eqForwardDenseSep_mem (isPName_cond_mem hN₁ hσq)
          ⟨σ, (mem_carrier_of_pair_mem hM₁ hσq).1⟩ ⟨τ₂, hM₂⟩) hD
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hqP : q ∈ ℙ.P := isPName_cond_mem hN₁ hσq
      rcases hDr with hincompat | ⟨σ', q', hσ'q', hrq', hrEq⟩
      · exfalso
        obtain ⟨t, htG, htr, htq⟩ := hG.compatible hrG hqG
        exact hincompat t (hG.subset htG) htr htq
      · have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hσq).1
        have hσN : IsPName ℙ σ := IsPName.of_pair_mem hN₁ hσq
        have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hσ'q').1
        have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hσ'q'
        have hrank : ZFSet.rank σ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hσq
        have hvalσσ' : valG G σ = valG G σ' :=
          (ih_pair σ σ' hrank hσM hσ'M hσN hσ'N).1.mp ⟨r, hrG, hrEq⟩
        have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hσ'q'
        have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
        exact ⟨σ', q', hσ'q', hq'G, hvalσσ'⟩
    · -- x ∈ valG τ₂ → x ∈ valG τ₁
      intro hx
      rw [mem_valG] at hx ⊢
      obtain ⟨σ, q, hσq, hqG, rfl⟩ := hx
      let D : ZFSet.{u} → Prop := fun r =>
        (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₁ ∧ ℙ.le r q' ∧ ZFCForcingHL.forcesEq ℙ r σ' σ
      have hD : ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
          ∃ t : ZFSet.{u}, t ∈ ℙ.P ∧ ℙ.le t r ∧ D t := by
        intro r hrP hrp
        by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q
        · obtain ⟨s, hsP, hsr, hsq⟩ := hcompat
          have hsp : ℙ.le s p := ℙ.le_trans' hsP hrP hpP hsr hrp
          obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ := hpdef.2 σ q hσq s hsP hsp hsq
          refine ⟨t, htP, ℙ.le_trans' htP hsP hrP hts hsr, Or.inr ?_⟩
          exact ⟨σ', q', hσ'q', htq', htEq⟩
        · refine ⟨r, hrP, ℙ.le_refl' hrP, Or.inl ?_⟩
          intro s hsP hsr hsq
          exact hcompat ⟨s, hsP, hsr, hsq⟩
      obtain ⟨r, hrG, hDr⟩ := exists_mem_of_denseBelow_sep hG hpG (D := D)
        (R.eqForwardDenseSwapSep_mem (isPName_cond_mem hN₂ hσq)
          ⟨σ, (mem_carrier_of_pair_mem hM₂ hσq).1⟩ ⟨τ₁, hM₁⟩) hD
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hqP : q ∈ ℙ.P := isPName_cond_mem hN₂ hσq
      rcases hDr with hincompat | ⟨σ', q', hσ'q', hrq', hrEq⟩
      · exfalso
        obtain ⟨t, htG, htr, htq⟩ := hG.compatible hrG hqG
        exact hincompat t (hG.subset htG) htr htq
      · have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hσq).1
        have hσN : IsPName ℙ σ := IsPName.of_pair_mem hN₂ hσq
        have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hσ'q').1
        have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₁ hσ'q'
        have hrank : ZFSet.rank σ' < ZFSet.rank τ₁ := rank_lt_of_pair_mem hσ'q'
        have hval : valG G σ' = valG G σ :=
          (ih_pair σ' σ hrank hσ'M hσM hσ'N hσN).1.mp ⟨r, hrG, hrEq⟩
        have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₁ hσ'q'
        have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
        exact ⟨σ', q', hσ'q', hq'G, hval.symm⟩

  constructor
  · constructor
    · exact eq_forward
    · -- equality backward
      intro hval
      let D : ZFSet.{u} → Prop := fun r =>
        ZFCForcingHL.forcesEq ℙ r τ₁ τ₂ ∨
        (∃ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁ ∧ ℙ.le r q₁ ∧
          ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂ →
              ¬ (ℙ.le t q₂ ∧ ZFCForcingHL.forcesEq ℙ t σ₁ σ₂)) ∨
        (∃ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂ ∧ ℙ.le r q₂ ∧
          ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁ →
              ¬ (ℙ.le t q₁ ∧ ZFCForcingHL.forcesEq ℙ t σ₁ σ₂))
      have hDense : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q ℙ.one →
          ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r := by
        intro q hqP _
        by_cases hEq : ZFCForcingHL.forcesEq ℙ q τ₁ τ₂
        · exact ⟨q, hqP, ℙ.le_refl' hqP, Or.inl hEq⟩
        · have hnot : ¬ ((∀ σ q₁ : ZFSet.{u}, ZFSet.pair σ q₁ ∈ τ₁ →
              ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → ℙ.le r q₁ →
                ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
                  ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧ ZFCForcingHL.forcesEq ℙ s σ σ') ∧
            (∀ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ →
              ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → ℙ.le r q' →
                ∃ σ q₁ : ZFSet.{u}, ∃ (_ : ZFSet.pair σ q₁ ∈ τ₁),
                  ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q₁ ∧ ZFCForcingHL.forcesEq ℙ s σ σ')) :=
            fun h => hEq ((forcesEq_def ℙ q τ₁ τ₂).mpr h)
          rw [not_and_or] at hnot
          rcases hnot with hC1 | hC2
          · push Not at hC1
            obtain ⟨σ₁, q₁, hpair1, r, hrP, hrq, hrq₁, hno⟩ := hC1
            refine ⟨r, hrP, hrq, Or.inr (Or.inl ?_)⟩
            refine ⟨σ₁, q₁, hpair1, hrq₁, ?_⟩
            intro t htP htr σ₂ q₂ hpair2 hconj
            exact hno σ₂ q₂ hpair2 t htP htr hconj.1 hconj.2
          · push Not at hC2
            obtain ⟨σ₂, q₂, hpair2, r, hrP, hrq, hrq₂, hno⟩ := hC2
            refine ⟨r, hrP, hrq, Or.inr (Or.inr ?_)⟩
            refine ⟨σ₂, q₂, hpair2, hrq₂, ?_⟩
            intro t htP htr σ₁ q₁ hpair1 hconj
            exact hno σ₁ q₁ hpair1 t htP htr hconj.1 hconj.2
      obtain ⟨p, hpG, hDp⟩ := exists_mem_of_denseBelow_sep hG hG.one_mem (D := D)
        (R.eqBackwardDenseSep_mem ⟨τ₁, hM₁⟩ ⟨τ₂, hM₂⟩) hDense
      have hpP : p ∈ ℙ.P := hG.subset hpG
      rcases hDp with hEq | hleft | hright
      · exact ⟨p, hpG, hEq⟩
      · obtain ⟨σ₁, q₁, hpair1, hpq₁, hno⟩ := hleft
        have hq₁P : q₁ ∈ ℙ.P := isPName_cond_mem hN₁ hpair1
        have hq₁G : q₁ ∈ G := hG.upward hpG hq₁P hpq₁
        have hmem1 : valG G σ₁ ∈ valG G τ₁ := by
          rw [mem_valG]; exact ⟨σ₁, q₁, hpair1, hq₁G, rfl⟩
        rw [hval] at hmem1
        rw [mem_valG] at hmem1
        obtain ⟨σ₂, q₂, hpair2, hq₂G, hval12⟩ := hmem1
        have hσ₁M : σ₁ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hpair1).1
        have hσ₁N : IsPName ℙ σ₁ := IsPName.of_pair_mem hN₁ hpair1
        have hσ₂M : σ₂ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
        have hσ₂N : IsPName ℙ σ₂ := IsPName.of_pair_mem hN₂ hpair2
        have hrank : ZFSet.rank σ₁ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hpair1
        obtain ⟨q, hqG, hqEq⟩ := (ih_pair σ₁ σ₂ hrank hσ₁M hσ₂M hσ₁N hσ₂N).1.mpr hval12
        have hqP : q ∈ ℙ.P := hG.subset hqG
        have hq₂P : q₂ ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
        obtain ⟨r₁, hr₁G, hr₁p, hr₁q⟩ := hG.compatible hpG hqG
        obtain ⟨r, hrG, hr₁, hrq₂⟩ := hG.compatible hr₁G hq₂G
        have hr₁P : r₁ ∈ ℙ.P := hG.subset hr₁G
        have hrP : r ∈ ℙ.P := hG.subset hrG
        have hrp : ℙ.le r p := ℙ.le_trans' hrP hr₁P hpP hr₁ hr₁p
        have hrq : ℙ.le r q := ℙ.le_trans' hrP hr₁P hqP hr₁ hr₁q
        have hrEq : ZFCForcingHL.forcesEq ℙ r σ₁ σ₂ := forcesEq_mono ℙ hqP hqEq hrP hrq
        exact absurd ⟨hrq₂, hrEq⟩ (hno r hrP hrp σ₂ q₂ hpair2)
      · obtain ⟨σ₂, q₂, hpair2, hpq₂, hno⟩ := hright
        have hq₂P : q₂ ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
        have hq₂G : q₂ ∈ G := hG.upward hpG hq₂P hpq₂
        have hmem2 : valG G σ₂ ∈ valG G τ₂ := by
          rw [mem_valG]; exact ⟨σ₂, q₂, hpair2, hq₂G, rfl⟩
        rw [← hval] at hmem2
        rw [mem_valG] at hmem2
        obtain ⟨σ₁, q₁, hpair1, hq₁G, hval12⟩ := hmem2
        have hσ₁M : σ₁ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hpair1).1
        have hσ₁N : IsPName ℙ σ₁ := IsPName.of_pair_mem hN₁ hpair1
        have hσ₂M : σ₂ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
        have hσ₂N : IsPName ℙ σ₂ := IsPName.of_pair_mem hN₂ hpair2
        have hrank : ZFSet.rank σ₁ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hpair1
        obtain ⟨q, hqG, hqEq⟩ := (ih_pair σ₁ σ₂ hrank hσ₁M hσ₂M hσ₁N hσ₂N).1.mpr hval12.symm
        have hqP : q ∈ ℙ.P := hG.subset hqG
        have hq₁P : q₁ ∈ ℙ.P := isPName_cond_mem hN₁ hpair1
        obtain ⟨r₁, hr₁G, hr₁p, hr₁q⟩ := hG.compatible hpG hqG
        obtain ⟨r, hrG, hr₁, hrq₁⟩ := hG.compatible hr₁G hq₁G
        have hr₁P : r₁ ∈ ℙ.P := hG.subset hr₁G
        have hrP : r ∈ ℙ.P := hG.subset hrG
        have hrp : ℙ.le r p := ℙ.le_trans' hrP hr₁P hpP hr₁ hr₁p
        have hrq : ℙ.le r q := ℙ.le_trans' hrP hr₁P hqP hr₁ hr₁q
        have hrEq : ZFCForcingHL.forcesEq ℙ r σ₁ σ₂ := forcesEq_mono ℙ hqP hqEq hrP hrq
        exact absurd ⟨hrq₁, hrEq⟩ (hno r hrP hrp σ₁ q₁ hpair1)
  · constructor
    · exact mem_forward
    · exact mem_backward

/-- Atomic equality Truth from uniform bounded graphs, with no external
separation premise. -/
theorem atomic_truth_eq (R : UniformRepresentation ℙ)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p τ₁ τ₂) ↔
      valG G τ₁ = valG G τ₂ :=
  (R.atomic_truth_aux hG (τ₁, τ₂) hM₁ hM₂ hN₁ hN₂).1

/-- Atomic membership Truth from uniform bounded graphs. -/
theorem atomic_truth_mem (R : UniformRepresentation ℙ)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p τ₁ τ₂) ↔
      valG G τ₁ ∈ valG G τ₂ :=
  (R.atomic_truth_aux hG (τ₁, τ₂) hM₁ hM₂ hN₁ hN₂).2

/-- General Truth from the two atomic instances.  Every non-atomic internality
premise is discharged by the uniform representation. -/
theorem truth_of_atomic (R : UniformRepresentation ℙ)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hEq : ∀ {τ₁ τ₂ : ZFSet.{u}}, τ₁ ∈ M.carrier → τ₂ ∈ M.carrier →
      IsPName ℙ τ₁ → IsPName ℙ τ₂ →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesEq ℙ p τ₁ τ₂) ↔ valG G τ₁ = valG G τ₂))
    (hMem : ∀ {τ₁ τ₂ : ZFSet.{u}}, τ₁ ∈ M.carrier → τ₂ ∈ M.carrier →
      IsPName ℙ τ₁ → IsPName ℙ τ₂ →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ ZFCForcingHL.forcesMem ℙ p τ₁ τ₂) ↔
        valG G τ₁ ∈ valG G τ₂)) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs) ↔ RealizeVal ℙ G φ π xs) := by
  intro k n φ
  induction φ with
  | falsum =>
      intro π xs _hπ _hxs
      exact truth_falsum ℙ G π xs
  | equal t₁ t₂ =>
      intro π xs hπ hxs
      simpa only [Forces, RealizeVal] using
        hEq (nameOfTerm_internal ℙ hπ hxs t₁).1
          (nameOfTerm_internal ℙ hπ hxs t₂).1
          (nameOfTerm_internal ℙ hπ hxs t₁).2
          (nameOfTerm_internal ℙ hπ hxs t₂).2
  | rel S ts =>
      cases S with
      | mem =>
          intro π xs hπ hxs
          simpa only [Forces, RealizeVal] using
            hMem (nameOfTerm_internal ℙ hπ hxs (ts 0)).1
              (nameOfTerm_internal ℙ hπ hxs (ts 1)).1
              (nameOfTerm_internal ℙ hπ hxs (ts 0)).2
              (nameOfTerm_internal ℙ hπ hxs (ts 1)).2
  | imp φ ψ ihφ ihψ =>
      intro π xs hπ hxs
      exact truth_imp ℙ hG φ ψ π xs (ihφ π xs hπ hxs) (ihψ π xs hπ hxs)
        (R.definability φ π xs hπ hxs)
  | all φ ih =>
      intro π xs hπ hxs
      apply truth_all ℙ hG φ π xs _ (R.definability (.all φ) π xs hπ hxs)
        (R.badNameConditions_mem φ π xs hπ hxs)
      intro τ hτM hτN
      exact ih π (Fin.snoc xs τ) hπ (AtomicTruth.internalNames_snoc hxs hτM hτN)

/-- General Truth with every atomic and logical internality obligation
 discharged by the bounded uniform graphs. -/
theorem truth (R : UniformRepresentation ℙ)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs) ↔ RealizeVal ℙ G φ π xs) :=
  R.truth_of_atomic hG (R.atomic_truth_eq hG) (R.atomic_truth_mem hG)

/-- The full forcing-theorem bundle from bounded uniform graphs.  Unlike the
 old trivial-poset or `noGeneric` controls, this covers every supplied generic. -/
theorem forcingTheoremHolds (R : UniformRepresentation ℙ) :
    ForcingTheoremHolds ℙ where
  truth := by
    intro G hG
    exact R.truth hG
  definability := R.definability

end UniformRepresentation
end ZFCForcingTruth

namespace ZFCForcingAudit

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem

universe u

/-- The uniform unary graphs are extensionally the graphs used by
`UniformForcingDefinability`; its hereditary-name hypothesis on `D` is not
needed for this projection. -/
theorem uniformForcingDefinability_of_uniformUnary {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (U : UniformUnaryForcing ℙ) :
    UniformForcingDefinability ℙ := by
  intro k φ π D hπ hDM _hD
  have hmem := U φ π hπ hDM
  have heq : forcingPairs ℙ φ π D =
      ZFSet.pairSep (fun σ p => Forces ℙ p φ π ![σ]) D ℙ.P := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      rw [forcingPairs, ZFSet.mem_sep] at hz
      obtain ⟨_hz, σ, p, hσ, hp, rfl, hF⟩ := hz
      exact ZFSet.mem_pairSep.mpr ⟨σ, hσ, p, hp, rfl, hF⟩
    · intro hz
      obtain ⟨σ, hσ, p, hp, rfl, hF⟩ := ZFSet.mem_pairSep.mp hz
      exact pair_mem_forcingPairs.mpr ⟨hσ, hp, hF⟩
  rwa [heq]

#print axioms ZFCForcingAudit.uniformForcingDefinability_of_uniformUnary

end ZFCForcingAudit

namespace ZFCForcingHL

open FirstOrder

universe u

/-- `σ` occurs as the first coordinate of an ordered pair in `τ`. -/
def NamePred (σ τ : ZFSet.{u}) : Prop :=
  ∃ q : ZFSet.{u}, ZFSet.pair σ q ∈ τ

theorem rank_lt_of_namePred {σ τ : ZFSet.{u}} (h : NamePred σ τ) :
    ZFSet.rank σ < ZFSet.rank τ := by
  obtain ⟨q, hq⟩ := h
  exact rank_lt_of_pair_mem hq

/-- Immediate name inclusion is well-founded. -/
theorem wf_namePred : WellFounded (NamePred : ZFSet.{u} → ZFSet.{u} → Prop) := by
  exact Subrelation.wf (r := InvImage (· < ·) ZFSet.rank)
    (fun h => rank_lt_of_namePred h) wf_rankLt

/-- The product relation along which both atomic forcing recursions descend.
Unlike the raw rank presentation, this relation is directly definable from
membership and ordered pairs on any prescribed set of name pairs. -/
def EqNodeRel : (ZFSet.{u} × ZFSet.{u}) → (ZFSet.{u} × ZFSet.{u}) → Prop :=
  Prod.Lex NamePred NamePred

theorem wf_eqNodeRel : WellFounded (EqNodeRel : (ZFSet.{u} × ZFSet.{u}) →
    (ZFSet.{u} × ZFSet.{u}) → Prop) :=
  wf_namePred.prod_lex wf_namePred

theorem eqNodeRel_to_rankLex {x y : ZFSet.{u} × ZFSet.{u}}
    (h : EqNodeRel x y) :
    Prod.Lex (InvImage (· < ·) ZFSet.rank) (InvImage (· < ·) ZFSet.rank) x y := by
  cases h with
  | left b₁ b₂ h => exact Prod.Lex.left b₁ b₂ (rank_lt_of_namePred h)
  | right a h => exact Prod.Lex.right a (rank_lt_of_namePred h)

/-- One step of the bidirectional equality-forcing recursion, with the
recursive relation supplied explicitly. -/
def ForcesEqStep {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop)
    (x : ZFSet.{u} × ZFSet.{u}) (p : ZFSet.{u}) : Prop :=
  (∀ σ q : ZFSet.{u}, ZFSet.pair σ q ∈ x.1 →
    ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q →
      ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ x.2 ∧
        ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧ F (σ, σ') s)
  ∧
  (∀ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ x.2 →
    ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q' →
      ∃ σ q : ZFSet.{u}, ZFSet.pair σ q ∈ x.1 ∧
        ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q ∧ F (σ, σ') s)

/-- A total recursive presentation of equality forcing. -/
def ForcesEqEquation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop) : Prop :=
  ∀ x p, F x p ↔ ForcesEqStep ℙ F x p

/-- The ambient definition is a fixpoint of the rank-free step. -/
theorem forcesEq_equation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    ForcesEqEquation ℙ (fun x p => forcesEq ℙ p x.1 x.2) := by
  intro x p
  rcases x with ⟨τ₁, τ₂⟩
  simpa only [ForcesEqStep, exists_prop] using forcesEq_def ℙ p τ₁ τ₂

/-- There is only one total fixpoint: no recursion on internal ordinals or on
an internal rank graph is needed for the uniqueness/completeness direction. -/
theorem eq_of_forcesEqEquation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop}
    (hF : ForcesEqEquation ℙ F) (x : ZFSet.{u} × ZFSet.{u}) (p : ZFSet.{u}) :
    F x p ↔ forcesEq ℙ p x.1 x.2 := by
  induction x using wf_eqNodeRel.induction generalizing p with
  | h x ih =>
      rw [hF x p, forcesEq_def]
      constructor
      · rintro ⟨hleft, hright⟩
        constructor
        · intro σ q hσq r hrP hrp hrq
          obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
            hleft σ q hσq r hrP hrp hrq
          refine ⟨σ', q', hσ'q', s, hsP, hsr, hsq', ?_⟩
          exact (ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := x.2) (show NamePred σ x.1 from ⟨q, hσq⟩)) s).mp hs
        · intro σ' q' hσ'q' r hrP hrp hrq'
          obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
            hright σ' q' hσ'q' r hrP hrp hrq'
          refine ⟨σ, q, hσq, s, hsP, hsr, hsq, ?_⟩
          exact (ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := x.2) (show NamePred σ x.1 from ⟨q, hσq⟩)) s).mp hs
      · rintro ⟨hleft, hright⟩
        constructor
        · intro σ q hσq r hrP hrp hrq
          obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
            hleft σ q hσq r hrP hrp hrq
          refine ⟨σ', q', hσ'q', s, hsP, hsr, hsq', ?_⟩
          exact (ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := x.2) (show NamePred σ x.1 from ⟨q, hσq⟩)) s).mpr hs
        · intro σ' q' hσ'q' r hrP hrp hrq'
          obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
            hright σ' q' hσ'q' r hrP hrp hrq'
          refine ⟨σ, q, hσq, s, hsP, hsr, hsq, ?_⟩
          exact (ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := x.2) (show NamePred σ x.1 from ⟨q, hσq⟩)) s).mpr hs

end ZFCForcingHL

#print axioms ZFCForcingHL.wf_namePred
#print axioms ZFCForcingHL.wf_eqNodeRel
#print axioms ZFCForcingHL.forcesEq_equation
#print axioms ZFCForcingHL.eq_of_forcesEqEquation

namespace ZFCForcingHL

universe u

/-- A class of name pairs containing every node needed by its recursive step. -/
def EqNodeClosed (A : (ZFSet.{u} × ZFSet.{u}) → Prop) : Prop :=
  ∀ x, A x → ∀ y, EqNodeRel y x → A y

/-- The equality-forcing recursion required only on a specified downward-closed
class of nodes. This is the semantic equation produced by set-based internal
well-founded recursion. -/
def ForcesEqLocalEquation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : (ZFSet.{u} × ZFSet.{u}) → Prop)
    (F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop) : Prop :=
  ∀ x, A x → ∀ p, F x p ↔ ForcesEqStep ℙ F x p

theorem eqNodeRel_of_left_pair {σ σ' q τ₁ τ₂ : ZFSet.{u}}
    (h : ZFSet.pair σ q ∈ τ₁) : EqNodeRel (σ, σ') (τ₁, τ₂) :=
  Prod.Lex.left σ' τ₂ ⟨q, h⟩

theorem eqNodeRel_of_right_pair {τ₁ σ' q' τ₂ : ZFSet.{u}}
    (h : ZFSet.pair σ' q' ∈ τ₂) : EqNodeRel (τ₁, σ') (τ₁, τ₂) :=
  Prod.Lex.right τ₁ ⟨q', h⟩

/-- A local recursive graph is complete and sound for ambient `forcesEq`.
The induction hypothesis is applied only at nodes supplied by downward
closure; no global graph of all names is used. -/
theorem eq_of_forcesEqLocalEquation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A : (ZFSet.{u} × ZFSet.{u}) → Prop} (hA : EqNodeClosed A)
    {F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop}
    (hF : ForcesEqLocalEquation ℙ A F) {x : ZFSet.{u} × ZFSet.{u}}
    (hx : A x) (p : ZFSet.{u}) : F x p ↔ forcesEq ℙ p x.1 x.2 := by
  induction x using wf_eqNodeRel.induction generalizing p with
  | h x ih =>
      rw [hF x hx p, forcesEq_def]
      constructor
      · rintro ⟨hleft, hright⟩
        constructor
        · intro σ q hσq r hrP hrp hrq
          obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
            hleft σ q hσq r hrP hrp hrq
          refine ⟨σ', q', hσ'q', s, hsP, hsr, hsq', ?_⟩
          have hrel : EqNodeRel (σ, σ') x := eqNodeRel_of_left_pair hσq
          exact (ih (σ, σ') hrel (hA x hx _ hrel) s).mp hs
        · intro σ' q' hσ'q' r hrP hrp hrq'
          obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
            hright σ' q' hσ'q' r hrP hrp hrq'
          refine ⟨σ, q, hσq, s, hsP, hsr, hsq, ?_⟩
          have hrel : EqNodeRel (σ, σ') x := eqNodeRel_of_left_pair hσq
          exact (ih (σ, σ') hrel (hA x hx _ hrel) s).mp hs
      · rintro ⟨hleft, hright⟩
        constructor
        · intro σ q hσq r hrP hrp hrq
          obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
            hleft σ q hσq r hrP hrp hrq
          refine ⟨σ', q', hσ'q', s, hsP, hsr, hsq', ?_⟩
          have hrel : EqNodeRel (σ, σ') x := eqNodeRel_of_left_pair hσq
          exact (ih (σ, σ') hrel (hA x hx _ hrel) s).mpr hs
        · intro σ' q' hσ'q' r hrP hrp hrq'
          obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
            hright σ' q' hσ'q' r hrP hrp hrq'
          refine ⟨σ, q, hσq, s, hsP, hsr, hsq, ?_⟩
          have hrel : EqNodeRel (σ, σ') x := eqNodeRel_of_left_pair hσq
          exact (ih (σ, σ') hrel (hA x hx _ hrel) s).mpr hs

end ZFCForcingHL

#print axioms ZFCForcingHL.eq_of_forcesEqLocalEquation

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- A genuine bounded formula for `NamePred`: some ordered pair with first
coordinate `σ` belongs to `τ`. -/
def namePred {α : Type} {n : ℕ} (σ τ : Term α n) :
    setLanguage.BoundedFormula α n :=
  (Architecture.pairMem (lift σ) (newVar n) (lift τ)).ex

/-- The rank-free predecessor relation on two pairs of names, with the four
coordinates supplied separately. -/
def eqNodeRel {α : Type} {n : ℕ} (a b x y : Term α n) :
    setLanguage.BoundedFormula α n :=
  namePred a x ⊔ (eq a x ⊓ namePred b y)

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_namePred
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (σ τ : Term α n) :
    (namePred σ τ).Realize v xs ↔
      NamePred (σ.realize (Sum.elim v xs)).1 (τ.realize (Sum.elim v xs)).1 := by
  simp [namePred, NamePred, FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair]
  constructor
  · rintro ⟨q, _hqC, hq⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    have hτC := (τ.realize (Sum.elim v xs)).2
    have hpC := htrans hτC hq
    have hprC : ({(σ.realize (Sum.elim v xs)).1, q} : ZFSet.{u}) ∈ C :=
      htrans hpC (by simp [ZFSet.pair])
    have hqC : q ∈ C := htrans hprC (by simp)
    exact ⟨q, hqC, hq⟩

theorem eqNodeRel_iff (a b x y : ZFSet.{u}) :
    EqNodeRel (a, b) (x, y) ↔ NamePred a x ∨ a = x ∧ NamePred b y := by
  constructor
  · intro h
    cases h with
    | left b₁ b₂ h => exact Or.inl h
    | right a h => exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Prod.Lex.left b y h
    · exact Prod.Lex.right a h

theorem realize_eqNodeRel
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (a b x y : Term α n) :
    (eqNodeRel a b x y).Realize v xs ↔
      EqNodeRel
        ((a.realize (Sum.elim v xs)).1, (b.realize (Sum.elim v xs)).1)
        ((x.realize (Sum.elim v xs)).1, (y.realize (Sum.elim v xs)).1) := by
  rw [eqNodeRel_iff]
  simp [eqNodeRel, realize_namePred htrans hpair, Subtype.ext_iff]

end Semantics

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.realize_namePred
#print axioms ZFCForcingHL.SetFormula.realize_eqNodeRel

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Membership of `⟨⟨a,b⟩,p⟩` in a graph `F`. -/
def nodeMem {α : Type} {n : ℕ} (a b p F : Term α n) :
    setLanguage.BoundedFormula α n :=
  (isKPair (newVar n) (lift a) (lift b) ⊓
    Architecture.pairMem (newVar n) (lift p) (lift F)).ex

section NodeMemSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_nodeMem
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (a b p F : Term α n) :
    (nodeMem a b p F).Realize v xs ↔
      ZFSet.pair
        (ZFSet.pair (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1)
        (p.realize (Sum.elim v xs)).1 ∈ (F.realize (Sum.elim v xs)).1 := by
  simp [nodeMem, FirstOrder.Language.BoundedFormula.realize_ex,
    realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair),
    Architecture.realize_pairMem htrans hpair]
  intro _
  have ha := (a.realize (Sum.elim v xs)).2
  have hb := (b.realize (Sum.elim v xs)).2
  have hs : ({(a.realize (Sum.elim v xs)).1} : ZFSet.{u}) ∈ C := by
    simpa using hpair ha ha
  simpa [ZFSet.pair] using hpair hs (hpair ha hb)

end NodeMemSemantics

/-- Parameters are `P, L, F`; bounded variables are `a, b, p`.
This is the left half of `ForcesEqStep`, with recursive calls read from `F`. -/
def forcesEqLeftCore : setLanguage.BoundedFormula (Fin 3) 6 :=
  (Architecture.pairMem (bvar 3) (bvar 4) (bvar 0)).imp
    ((mem (bvar 5) (param 0)).imp
      ((Architecture.pairMem (bvar 5) (bvar 2) (param 1)).imp
        ((Architecture.pairMem (bvar 5) (bvar 4) (param 1)).imp
          (show setLanguage.BoundedFormula (Fin 3) 6 from
            (show setLanguage.BoundedFormula (Fin 3) 9 from
              (Architecture.pairMem (bvar 6) (bvar 7) (bvar 1) ⊓
                (mem (bvar 8) (param 0) ⊓
                  (Architecture.pairMem (bvar 8) (bvar 5) (param 1) ⊓
                    (Architecture.pairMem (bvar 8) (bvar 7) (param 1) ⊓
                      nodeMem (bvar 3) (bvar 6) (bvar 8) (param 2)))))).ex.ex.ex))))

/-- The right half of the bidirectional step. -/
def forcesEqRightCore : setLanguage.BoundedFormula (Fin 3) 6 :=
  (Architecture.pairMem (bvar 3) (bvar 4) (bvar 1)).imp
    ((mem (bvar 5) (param 0)).imp
      ((Architecture.pairMem (bvar 5) (bvar 2) (param 1)).imp
        ((Architecture.pairMem (bvar 5) (bvar 4) (param 1)).imp
          (show setLanguage.BoundedFormula (Fin 3) 6 from
            (show setLanguage.BoundedFormula (Fin 3) 9 from
              (Architecture.pairMem (bvar 6) (bvar 7) (bvar 0) ⊓
                (mem (bvar 8) (param 0) ⊓
                  (Architecture.pairMem (bvar 8) (bvar 5) (param 1) ⊓
                    (Architecture.pairMem (bvar 8) (bvar 7) (param 1) ⊓
                      nodeMem (bvar 6) (bvar 3) (bvar 8) (param 2)))))).ex.ex.ex))))

/-- A bounded formula for one equality-forcing recursive step. -/
def forcesEqStep : setLanguage.BoundedFormula (Fin 3) 3 :=
  (forcesEqLeftCore.all.all.all) ⊓ (forcesEqRightCore.all.all.all)

end SetFormula

end ZFCForcingHL

namespace ZFCForcingHL

open FirstOrder

universe u

/-- The recursive step with every quantifier restricted to the internal
carrier. This is the direct semantics of the bounded formula. -/
def ForcesEqStepInternal {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop)
    (x : ZFSet.{u} × ZFSet.{u}) (p : ZFSet.{u}) : Prop :=
  (∀ σ q : M.carrier, ZFSet.pair σ.1 q.1 ∈ x.1 →
    ∀ r : M.carrier, r.1 ∈ ℙ.P → ℙ.le r.1 p → ℙ.le r.1 q.1 →
      ∃ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ x.2 ∧
        ∃ s : M.carrier, s.1 ∈ ℙ.P ∧ ℙ.le s.1 r.1 ∧ ℙ.le s.1 q'.1 ∧
          F (σ.1, σ'.1) s.1)
  ∧
  (∀ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ x.2 →
    ∀ r : M.carrier, r.1 ∈ ℙ.P → ℙ.le r.1 p → ℙ.le r.1 q'.1 →
      ∃ σ q : M.carrier, ZFSet.pair σ.1 q.1 ∈ x.1 ∧
        ∃ s : M.carrier, s.1 ∈ ℙ.P ∧ ℙ.le s.1 r.1 ∧ ℙ.le s.1 q.1 ∧
          F (σ.1, σ'.1) s.1)

/-- Internal and ambient quantification give the same recursive step. All
needed closure facts follow from the two internal input names and `P_mem`. -/
theorem forcesEqStepInternal_iff {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (F : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop)
    {x : ZFSet.{u} × ZFSet.{u}} (hx₁ : x.1 ∈ M.carrier) (hx₂ : x.2 ∈ M.carrier)
    (p : ZFSet.{u}) :
    ForcesEqStepInternal ℙ F x p ↔ ForcesEqStep ℙ F x p := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro σ q hσq r hrP hrp hrq
      have hσ := mem_carrier_of_pair_mem hx₁ hσq
      obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
        hleft ⟨σ, hσ.1⟩ ⟨q, hσ.2⟩ hσq ⟨r, ℙ.mem_carrier hrP⟩ hrP hrp hrq
      exact ⟨σ'.1, q'.1, hσ'q', s.1, hsP, hsr, hsq', hs⟩
    · intro σ' q' hσ'q' r hrP hrp hrq'
      have hσ' := mem_carrier_of_pair_mem hx₂ hσ'q'
      obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
        hright ⟨σ', hσ'.1⟩ ⟨q', hσ'.2⟩ hσ'q' ⟨r, ℙ.mem_carrier hrP⟩ hrP hrp hrq'
      exact ⟨σ.1, q.1, hσq, s.1, hsP, hsr, hsq, hs⟩
  · rintro ⟨hleft, hright⟩
    constructor
    · intro σ q hσq r hrP hrp hrq
      obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
        hleft σ.1 q.1 hσq r.1 hrP hrp hrq
      have hσ' := mem_carrier_of_pair_mem hx₂ hσ'q'
      exact ⟨⟨σ', hσ'.1⟩, ⟨q', hσ'.2⟩, hσ'q', ⟨s, ℙ.mem_carrier hsP⟩,
        hsP, hsr, hsq', hs⟩
    · intro σ' q' hσ'q' r hrP hrp hrq'
      obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
        hright σ'.1 q'.1 hσ'q' r.1 hrP hrp hrq'
      have hσ := mem_carrier_of_pair_mem hx₁ hσq
      exact ⟨⟨σ, hσ.1⟩, ⟨q, hσ.2⟩, hσq, ⟨s, ℙ.mem_carrier hsP⟩,
        hsP, hsr, hsq, hs⟩

end ZFCForcingHL

#print axioms ZFCForcingHL.forcesEqStepInternal_iff

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Realization with three distinguished bounded variables. -/
def TernaryRealize (C : Set ZFSet.{u}) {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 3)
    (params : Fin n → C) (a b p : C) : Prop :=
  let _ := carrierStructure C
  φ.Realize params ![a, b, p]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem realize_forcesEqStep (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (F a b p : M.carrier) :
    TernaryRealize M.carrier forcesEqStep
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, F] a b p ↔
      ForcesEqStepInternal ℙ
        (fun x s => ZFSet.pair (ZFSet.pair x.1 x.2) s ∈ F.1)
        (a.1, b.1) p.1 := by
  unfold TernaryRealize
  let _ := carrierStructure M.carrier
  simp [forcesEqStep, forcesEqLeftCore, forcesEqRightCore, ForcesEqStepInternal,
    Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_nodeMem M.transitive M.pair_mem]
  aesop

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.realize_forcesEqStep

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Read a condition from the output assigned by a functional graph `f` to
the node `⟨a,b⟩`. -/
def prevValue {α : Type} {n : ℕ} (a b p f : Term α n) :
    setLanguage.BoundedFormula α n :=
  (nodeMem (lift a) (lift b) (newVar n) (lift f) ⊓
    mem (lift p) (newVar n)).ex

section PrevValueSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_prevValue
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (a b p f : Term α n) :
    (prevValue a b p f).Realize v xs ↔
      ∃ w : C,
        ZFSet.pair
          (ZFSet.pair (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1)
          w.1 ∈ (f.realize (Sum.elim v xs)).1 ∧
        (p.realize (Sum.elim v xs)).1 ∈ w.1 := by
  simp [prevValue, FirstOrder.Language.BoundedFormula.realize_ex,
    realize_nodeMem htrans hpair]

end PrevValueSemantics

/-- The left step, reading recursive values from a functional graph. -/
def forcesEqPrevLeftCore : setLanguage.BoundedFormula (Fin 3) 6 :=
  (Architecture.pairMem (bvar 3) (bvar 4) (bvar 0)).imp
    ((mem (bvar 5) (param 0)).imp
      ((Architecture.pairMem (bvar 5) (bvar 2) (param 1)).imp
        ((Architecture.pairMem (bvar 5) (bvar 4) (param 1)).imp
          (show setLanguage.BoundedFormula (Fin 3) 6 from
            (show setLanguage.BoundedFormula (Fin 3) 9 from
              (Architecture.pairMem (bvar 6) (bvar 7) (bvar 1) ⊓
                (mem (bvar 8) (param 0) ⊓
                  (Architecture.pairMem (bvar 8) (bvar 5) (param 1) ⊓
                    (Architecture.pairMem (bvar 8) (bvar 7) (param 1) ⊓
                      prevValue (bvar 3) (bvar 6) (bvar 8) (param 2)))))).ex.ex.ex))))

/-- The right step, reading recursive values from a functional graph. -/
def forcesEqPrevRightCore : setLanguage.BoundedFormula (Fin 3) 6 :=
  (Architecture.pairMem (bvar 3) (bvar 4) (bvar 1)).imp
    ((mem (bvar 5) (param 0)).imp
      ((Architecture.pairMem (bvar 5) (bvar 2) (param 1)).imp
        ((Architecture.pairMem (bvar 5) (bvar 4) (param 1)).imp
          (show setLanguage.BoundedFormula (Fin 3) 6 from
            (show setLanguage.BoundedFormula (Fin 3) 9 from
              (Architecture.pairMem (bvar 6) (bvar 7) (bvar 0) ⊓
                (mem (bvar 8) (param 0) ⊓
                  (Architecture.pairMem (bvar 8) (bvar 5) (param 1) ⊓
                    (Architecture.pairMem (bvar 8) (bvar 7) (param 1) ⊓
                      prevValue (bvar 6) (bvar 3) (bvar 8) (param 2)))))).ex.ex.ex))))

def forcesEqPrevStep : setLanguage.BoundedFormula (Fin 3) 3 :=
  (forcesEqPrevLeftCore.all.all.all) ⊓ (forcesEqPrevRightCore.all.all.all)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem realize_forcesEqPrevStep (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (f a b p : M.carrier) :
    TernaryRealize M.carrier forcesEqPrevStep
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, f] a b p ↔
      ForcesEqStepInternal ℙ
        (fun x s => ∃ w : M.carrier,
          ZFSet.pair (ZFSet.pair x.1 x.2) w.1 ∈ f.1 ∧ s ∈ w.1)
        (a.1, b.1) p.1 := by
  unfold TernaryRealize
  let _ := carrierStructure M.carrier
  simp [forcesEqPrevStep, forcesEqPrevLeftCore, forcesEqPrevRightCore,
    ForcesEqStepInternal, Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_prevValue M.transitive M.pair_mem]
  aesop

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.realize_prevValue
#print axioms ZFCForcingHL.SetFormula.realize_forcesEqPrevStep

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Free-variable map for the forcing recursion step. The two static
parameters are `P,L`; the three distinguished variables are `x,f,y`. -/
def eqPrevMap : Fin 3 → (Fin 2 ⊕ Fin 3) ⊕ Fin 0 :=
  ![Sum.inl (Sum.inl (0 : Fin 2)),
    Sum.inl (Sum.inl (1 : Fin 2)),
    Sum.inl (Sum.inr (1 : Fin 3))]

/-- The previous-step formula in the recursion library's free-variable
convention. Bounded variables remain `a,b,p`. -/
def prevAt : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 3 :=
  forcesEqPrevStep.relabel eqPrevMap

/-- The condition/output equivalence at fixed coordinates `a,b`. -/
def eqRecIff : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 3 :=
  (mem (bvar 2) (param (Sum.inr (2 : Fin 3)))).iff
    ((mem (bvar 2) (param (Sum.inl (0 : Fin 2)))) ⊓ prevAt)

/-- On a genuine pair node, `y` is the set of conditions satisfying the step. -/
def eqRecBody : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 2 :=
  isKPair (param (Sum.inr (0 : Fin 3))) (bvar 0) (bvar 1) ⊓ eqRecIff.all

/-- The step on genuine pair nodes. -/
def eqRecursionStep : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 0 :=
  eqRecBody.ex.ex

/-- Local copy of the library's step semantics, kept here so this probe only
imports the canonical Standalone modules. -/
def RecStepRealize (C : Set ZFSet.{u}) {n : ℕ}
    (θ : setLanguage.BoundedFormula (Fin n ⊕ Fin 3) 0)
    (π : Fin n → C) (x f y : C) : Prop :=
  let _ := carrierStructure C
  θ.Realize (Sum.elim π ![x, f, y]) ![]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem stepRealize_eqRecursionStep (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (x f y : M.carrier) :
    RecStepRealize M.carrier eqRecursionStep
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] x f y ↔
      ∃ a b : M.carrier, x.1 = ZFSet.pair a.1 b.1 ∧
        ∀ p : M.carrier, p.1 ∈ y.1 ↔ p.1 ∈ ℙ.P ∧
          ForcesEqStepInternal ℙ
            (fun z s => ∃ w : M.carrier,
              ZFSet.pair (ZFSet.pair z.1 z.2) w.1 ∈ f.1 ∧ s ∈ w.1)
            (a.1, b.1) p.1 := by
  unfold RecStepRealize
  let _ := carrierStructure M.carrier
  have hprev (a b p : M.carrier) :
      forcesEqPrevStep.Realize
        (Sum.elim (Sum.elim ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
          ![x, f, y]) (![a, b, p] ∘ Fin.castAdd 3) ∘ eqPrevMap) ![a, b, p] ↔
        ForcesEqStepInternal ℙ
          (fun z s => ∃ w : M.carrier,
            ZFSet.pair (ZFSet.pair z.1 z.2) w.1 ∈ f.1 ∧ s ∈ w.1)
          (a.1, b.1) p.1 := by
    have heq :
        (Sum.elim (Sum.elim ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
          ![x, f, y]) (![a, b, p] ∘ Fin.castAdd 3) ∘ eqPrevMap) =
          ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, f] := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    simpa only [TernaryRealize] using realize_forcesEqPrevStep M ℙ f a b p
  simp [eqRecursionStep, eqRecBody, eqRecIff, prevAt,
    FirstOrder.Language.BoundedFormula.realize_relabel,
    realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
      (hpair := M.pair_mem), hprev]

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.stepRealize_eqRecursionStep

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- Unary previous-step predicate. Parameters are `P,L,f,a,b`; the sole
bounded variable is `p`. -/
def forcesEqPrevUnaryLeftCore : setLanguage.BoundedFormula (Fin 5) 4 :=
  (Architecture.pairMem (bvar 1) (bvar 2) (param 3)).imp
    ((mem (bvar 3) (param 0)).imp
      ((Architecture.pairMem (bvar 3) (bvar 0) (param 1)).imp
        ((Architecture.pairMem (bvar 3) (bvar 2) (param 1)).imp
          (show setLanguage.BoundedFormula (Fin 5) 4 from
            (show setLanguage.BoundedFormula (Fin 5) 7 from
              (Architecture.pairMem (bvar 4) (bvar 5) (param 4) ⊓
                (mem (bvar 6) (param 0) ⊓
                  (Architecture.pairMem (bvar 6) (bvar 3) (param 1) ⊓
                    (Architecture.pairMem (bvar 6) (bvar 5) (param 1) ⊓
                      prevValue (bvar 1) (bvar 4) (bvar 6) (param 2)))))).ex.ex.ex))))

def forcesEqPrevUnaryRightCore : setLanguage.BoundedFormula (Fin 5) 4 :=
  (Architecture.pairMem (bvar 1) (bvar 2) (param 4)).imp
    ((mem (bvar 3) (param 0)).imp
      ((Architecture.pairMem (bvar 3) (bvar 0) (param 1)).imp
        ((Architecture.pairMem (bvar 3) (bvar 2) (param 1)).imp
          (show setLanguage.BoundedFormula (Fin 5) 4 from
            (show setLanguage.BoundedFormula (Fin 5) 7 from
              (Architecture.pairMem (bvar 4) (bvar 5) (param 3) ⊓
                (mem (bvar 6) (param 0) ⊓
                  (Architecture.pairMem (bvar 6) (bvar 3) (param 1) ⊓
                    (Architecture.pairMem (bvar 6) (bvar 5) (param 1) ⊓
                      prevValue (bvar 4) (bvar 1) (bvar 6) (param 2)))))).ex.ex.ex))))

def forcesEqPrevUnary : setLanguage.BoundedFormula (Fin 5) 1 :=
  (forcesEqPrevUnaryLeftCore.all.all.all) ⊓
    (forcesEqPrevUnaryRightCore.all.all.all)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem unaryRealize_forcesEqPrevUnary (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (f a b p : M.carrier) :
    UnaryRealize M.carrier forcesEqPrevUnary
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, f, a, b] p ↔
      ForcesEqStepInternal ℙ
        (fun z s => ∃ w : M.carrier,
          ZFSet.pair (ZFSet.pair z.1 z.2) w.1 ∈ f.1 ∧ s ∈ w.1)
        (a.1, b.1) p.1 := by
  unfold UnaryRealize
  let _ := carrierStructure M.carrier
  simp [forcesEqPrevUnary, forcesEqPrevUnaryLeftCore, forcesEqPrevUnaryRightCore,
    ForcesEqStepInternal, Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_prevValue M.transitive M.pair_mem]
  aesop

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.unaryRealize_forcesEqPrevUnary

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- `x` is not an ordered pair. -/
def eqNonpair : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 0 :=
  (isKPair (param (Sum.inr (0 : Fin 3))) (bvar 0) (bvar 1)).ex.ex.not

/-- `y` is empty. -/
def eqEmptyOutput : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 0 :=
  (mem (bvar 0) (param (Sum.inr (2 : Fin 3)))).not.all

/-- Totalized forcing recursion step: outside pair nodes the output is empty. -/
def eqTotalRecursionStep : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 0 :=
  eqRecursionStep ⊔ (eqNonpair ⊓ eqEmptyOutput)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem stepRealize_eqTotalRecursionStep (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (x f y : M.carrier) :
    RecStepRealize M.carrier eqTotalRecursionStep
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] x f y ↔
      ((∃ a b : M.carrier, x.1 = ZFSet.pair a.1 b.1 ∧
        ∀ p : M.carrier, p.1 ∈ y.1 ↔ p.1 ∈ ℙ.P ∧
          ForcesEqStepInternal ℙ
            (fun z s => ∃ w : M.carrier,
              ZFSet.pair (ZFSet.pair z.1 z.2) w.1 ∈ f.1 ∧ s ∈ w.1)
            (a.1, b.1) p.1) ∨
       ((¬ ∃ a b : M.carrier, x.1 = ZFSet.pair a.1 b.1) ∧
        ∀ p : M.carrier, p.1 ∉ y.1)) := by
  have hneg :
      RecStepRealize M.carrier (eqNonpair ⊓ eqEmptyOutput)
        ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] x f y ↔
        ((¬ ∃ a b : M.carrier, x.1 = ZFSet.pair a.1 b.1) ∧
          ∀ p : M.carrier, p.1 ∉ y.1) := by
    unfold RecStepRealize
    let _ := carrierStructure M.carrier
    simp [eqNonpair, eqEmptyOutput,
      realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
        (hpair := M.pair_mem)]
  unfold RecStepRealize
  let _ := carrierStructure M.carrier
  simp only [eqTotalRecursionStep, FirstOrder.Language.BoundedFormula.realize_sup]
  exact or_congr (stepRealize_eqRecursionStep M ℙ x f y) hneg

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.stepRealize_eqTotalRecursionStep

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- The internal output assigned to coordinates `a,b` by the previous graph
`f`. Internality is proved from the genuine unary step formula. -/
noncomputable def eqOutput {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (f a b : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun p => ForcesEqStepInternal ℙ
    (fun z s => ∃ w : M.carrier,
      ZFSet.pair (ZFSet.pair z.1 z.2) w.1 ∈ f.1 ∧ s ∈ w.1)
    (a.1, b.1) p) ℙ.P

theorem eqOutput_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (f a b : M.carrier) : eqOutput ℙ f a b ∈ M.carrier := by
  unfold eqOutput
  exact ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    forcesEqPrevUnary ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, f, a, b]
    (fun z _ => unaryRealize_forcesEqPrevUnary M ℙ f a b z)

theorem mem_eqOutput {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (f a b : M.carrier) {p : ZFSet.{u}} :
    p ∈ eqOutput ℙ f a b ↔ p ∈ ℙ.P ∧
      ForcesEqStepInternal ℙ
        (fun z s => ∃ w : M.carrier,
          ZFSet.pair (ZFSet.pair z.1 z.2) w.1 ∈ f.1 ∧ s ∈ w.1)
        (a.1, b.1) p := by
  rw [eqOutput, ZFSet.mem_sep]

/-- The forcing step is total with codomain `𝒫(P)^M`. -/
theorem eqRecursionStep_total {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    ∀ x f : M.carrier, ∃ y : M.carrier,
      y.1 ∈ internalPowerset M ℙ.P ℙ.P_mem ∧
      RecStepRealize M.carrier eqTotalRecursionStep
        ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] x f y := by
  intro x f
  by_cases hx : ∃ a b : M.carrier, x.1 = ZFSet.pair a.1 b.1
  · obtain ⟨a, b, hx⟩ := hx
    let y : M.carrier := ⟨eqOutput ℙ f a b, eqOutput_mem ℙ f a b⟩
    refine ⟨y, (mem_internalPowerset M ℙ.P_mem).mpr ⟨y.2, ?_⟩, ?_⟩
    · intro p hp
      exact (mem_eqOutput ℙ f a b).mp hp |>.1
    · rw [stepRealize_eqTotalRecursionStep]
      left
      refine ⟨a, b, hx, ?_⟩
      intro p
      exact mem_eqOutput ℙ f a b
  · refine ⟨⟨∅, empty_mem M⟩, (mem_internalPowerset M ℙ.P_mem).mpr
      ⟨empty_mem M, ?_⟩, ?_⟩
    · intro p hp
      exact False.elim (ZFSet.notMem_empty p hp)
    · rw [stepRealize_eqTotalRecursionStep]
      exact Or.inr ⟨hx, by intro p; simp⟩

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.eqOutput_mem
#print axioms ZFCForcingHL.SetFormula.eqRecursionStep_total

namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

/-- The total forcing step has a unique output. -/
theorem eqRecursionStep_unique {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    ∀ x f y z : M.carrier,
      y.1 ∈ internalPowerset M ℙ.P ℙ.P_mem →
      z.1 ∈ internalPowerset M ℙ.P ℙ.P_mem →
      RecStepRealize M.carrier eqTotalRecursionStep
        ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] x f y →
      RecStepRealize M.carrier eqTotalRecursionStep
        ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] x f z →
      y = z := by
  intro x f y z _ _ hy hz
  rw [stepRealize_eqTotalRecursionStep] at hy hz
  rcases hy with ⟨a, b, hx, hy⟩ | ⟨hnx, hy⟩
  · rcases hz with ⟨c, d, hx', hz⟩ | ⟨hnx, -⟩
    · have hcoords := ZFSet.pair_inj.mp (hx.symm.trans hx')
      have hac : a = c := Subtype.ext hcoords.1
      have hbd : b = d := Subtype.ext hcoords.2
      subst c
      subst d
      apply Subtype.ext
      apply ZFSet.ext
      intro p
      constructor
      · intro hp
        have hpM := M.transitive y.2 hp
        exact (hz ⟨p, hpM⟩).mpr ((hy ⟨p, hpM⟩).mp hp)
      · intro hp
        have hpM := M.transitive z.2 hp
        exact (hy ⟨p, hpM⟩).mpr ((hz ⟨p, hpM⟩).mp hp)
    · exact False.elim (hnx ⟨a, b, hx⟩)
  · rcases hz with ⟨a, b, hx, -⟩ | ⟨-, hz⟩
    · exact False.elim (hnx ⟨a, b, hx⟩)
    · apply Subtype.ext
      apply ZFSet.ext
      intro p
      constructor
      · intro hp
        exact False.elim (hy ⟨p, M.transitive y.2 hp⟩ hp)
      · intro hp
        exact False.elim (hz ⟨p, M.transitive z.2 hp⟩ hp)

end SetFormula

end ZFCForcingHL

#print axioms ZFCForcingHL.SetFormula.eqRecursionStep_unique

namespace ZFCForcingHL

open FirstOrder

universe u

/-- Equality-forcing steps depend only on recursive values at immediate
predecessors of the first name. -/
theorem forcesEqStepInternal_congr {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {F G : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop}
    {a b : M.carrier}
    (h : ∀ σ σ' s : M.carrier, NamePred σ.1 a.1 →
      (F (σ.1, σ'.1) s.1 ↔ G (σ.1, σ'.1) s.1))
    (p : ZFSet.{u}) :
    ForcesEqStepInternal ℙ F (a.1, b.1) p ↔
      ForcesEqStepInternal ℙ G (a.1, b.1) p := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro σ q hσq r hrP hrp hrq
      obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
        hleft σ q hσq r hrP hrp hrq
      exact ⟨σ', q', hσ'q', s, hsP, hsr, hsq',
        (h σ σ' s ⟨q, hσq⟩).mp hs⟩
    · intro σ' q' hσ'q' r hrP hrp hrq'
      obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
        hright σ' q' hσ'q' r hrP hrp hrq'
      exact ⟨σ, q, hσq, s, hsP, hsr, hsq,
        (h σ σ' s ⟨q, hσq⟩).mp hs⟩
  · rintro ⟨hleft, hright⟩
    constructor
    · intro σ q hσq r hrP hrp hrq
      obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
        hleft σ q hσq r hrP hrp hrq
      exact ⟨σ', q', hσ'q', s, hsP, hsr, hsq',
        (h σ σ' s ⟨q, hσq⟩).mpr hs⟩
    · intro σ' q' hσ'q' r hrP hrp hrq'
      obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
        hright σ' q' hσ'q' r hrP hrp hrq'
      exact ⟨σ, q, hσq, s, hsP, hsr, hsq,
        (h σ σ' s ⟨q, hσq⟩).mpr hs⟩

end ZFCForcingHL

#print axioms ZFCForcingHL.forcesEqStepInternal_congr




set_option warningAsError true

namespace ZFCForcingHL
namespace PositiveInternal

open FirstOrder
open SetFormula

universe u

/-- Free variables of a positive step: ordinary parameters, output, the
candidate relation, and its bounding set. -/
abbrev Vars (α : Type) := α ⊕ Fin 3

/-- Reindex a step formula for distinguished output `x`, with `R` kept free. -/
def stepMap {α : Type} : Vars α → Vars α ⊕ Fin 1
  | Sum.inl a => Sum.inl (Sum.inl a)
  | Sum.inr i => ![
      (Sum.inr (0 : Fin 1) : Vars α ⊕ Fin 1),
      Sum.inl (Sum.inr (1 : Fin 3)),
      Sum.inl (Sum.inr (2 : Fin 3))] i

/-- Reindex a step formula in context `[outer-x,R,y]`: its output is `y`. -/
def postMap {α : Type} : Vars α → Vars α ⊕ Fin 3
  | Sum.inl a => Sum.inl (Sum.inl a)
  | Sum.inr i => ![
      (Sum.inr (2 : Fin 3) : Vars α ⊕ Fin 3),
      Sum.inr (1 : Fin 3),
      Sum.inl (Sum.inr (2 : Fin 3))] i

/-- A one-step predicate with free output, relation and bound variables. -/
def stepFormula {α : Type} (θ : setLanguage.BoundedFormula (Vars α) 0) :
    setLanguage.BoundedFormula (Vars α) 1 :=
  θ.relabel stepMap

/-- The step formula at the universally quantified member of `R`. -/
def stepBody {α : Type} (θ : setLanguage.BoundedFormula (Vars α) 0) :
    setLanguage.BoundedFormula (Vars α) 3 :=
  θ.relabel postMap

/-- In context `[x,R]`, say `R ⊆ A ∧ R ⊆ T(R)`. -/
def postFixedFormula {α : Type} (θ : setLanguage.BoundedFormula (Vars α) 0) :
    setLanguage.BoundedFormula (Vars α) 2 :=
  (((mem (bvar (2 : Fin 3)) (bvar (1 : Fin 3))).imp
      (mem (bvar (2 : Fin 3)) (param (Sum.inr (2 : Fin 3))))) ⊓
    ((mem (bvar (2 : Fin 3)) (bvar (1 : Fin 3))).imp (stepBody θ))).all

/-- A bounded formula for membership in the carrier-restricted greatest
fixed point. -/
def greatestFixedPointFormula {α : Type}
    (θ : setLanguage.BoundedFormula (Vars α) 0) :
    setLanguage.BoundedFormula (Vars α) 1 :=
  mem (bvar (0 : Fin 1)) (param (Sum.inr (2 : Fin 3))) ⊓
    (postFixedFormula θ ⊓ mem (bvar (0 : Fin 2)) (bvar (1 : Fin 2))).ex

/-- Evaluate the free variables of a step formula. -/
def stepEval {C : Set ZFSet.{u}} {α : Type} (params : Vars α → C) (x R : C) :
    Vars α → C
  | Sum.inl a => params (Sum.inl a)
  | Sum.inr i => ![x, R, params (Sum.inr (2 : Fin 3))] i

/-- Satisfaction of a one-step predicate. -/
def StepSat {C : Set ZFSet.{u}} {α : Type}
    (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (x R : C) : Prop :=
  let _ := carrierStructure C
  θ.Realize (stepEval params x R) ![]

/-- The reindexed unary formula computes the step at the relation parameter. -/
theorem realize_stepFormula {C : Set ZFSet.{u}} {α : Type}
    (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (x : C) :
    let _ := carrierStructure C
    (stepFormula θ).Realize params ![x] ↔
      StepSat θ params x (params (Sum.inr (1 : Fin 3))) := by
  let _ := carrierStructure C
  change (stepFormula θ).Realize params ![x] ↔
    θ.Realize (stepEval params x (params (Sum.inr (1 : Fin 3)))) ![]
  rw [stepFormula, FirstOrder.Language.BoundedFormula.realize_relabel]
  have heval : (Sum.elim params (![x] ∘ Fin.castAdd 0) ∘ stepMap) =
      stepEval params x (params (Sum.inr (1 : Fin 3))) := by
    funext a
    cases a with
    | inl a => rfl
    | inr i => fin_cases i <;> rfl
  have hxs : (![x] ∘ Fin.natAdd 1) = (![] : Fin 0 → C) := by
    funext i
    exact i.elim0
  rw [heval, hxs]

/-- The step at `y` in the context `[x,R,y]`. -/
theorem realize_stepBody {C : Set ZFSet.{u}} {α : Type}
    (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (xs : Fin 3 → C) :
    let _ := carrierStructure C
    (stepBody θ).Realize params xs ↔ StepSat θ params (xs 2) (xs 1) := by
  let _ := carrierStructure C
  change (stepBody θ).Realize params xs ↔
    θ.Realize (stepEval params (xs 2) (xs 1)) ![]
  rw [stepBody, FirstOrder.Language.BoundedFormula.realize_relabel]
  have heval : (Sum.elim params (xs ∘ Fin.castAdd 0) ∘ postMap) =
      stepEval params (xs 2) (xs 1) := by
    funext a
    cases a with
    | inl a => rfl
    | inr i => fin_cases i <;> rfl
  have hxs : (xs ∘ Fin.natAdd 3) = (![] : Fin 0 → C) := by
    funext i
    exact i.elim0
  rw [heval, hxs]

/-- Semantic post-fixedness of an internal candidate relation. -/
def PostFixedSat {C : Set ZFSet.{u}} {α : Type}
    (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (R : C) : Prop :=
  R.1 ⊆ (params (Sum.inr (2 : Fin 3))).1 ∧
    ∀ y : C, y.1 ∈ R.1 → StepSat θ params y R

/-- The formula for `R ⊆ A ∧ R ⊆ T(R)` has exactly its intended semantics
on a transitive carrier. -/
theorem binaryRealize_postFixedFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    {α : Type} (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (x R : C) :
    let _ := carrierStructure C
    (postFixedFormula θ).Realize params ![x, R] ↔ PostFixedSat θ params R := by
  let _ := carrierStructure C
  change (postFixedFormula θ).Realize params ![x, R] ↔ _
  simp only [postFixedFormula, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_imp,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param]
  have hsnoc : ∀ y : C, Fin.snoc ![x, R] y = ![x, R, y] := by
    intro y
    funext i
    fin_cases i <;> rfl
  simp_rw [hsnoc, realize_stepBody]
  change ((∀ y : C, (y.1 ∈ R.1 → y.1 ∈ (params (Sum.inr (2 : Fin 3))).1) ∧
      (y.1 ∈ R.1 → StepSat θ params y R)) ↔ _)
  constructor
  · intro h
    refine ⟨?_, fun y hy => (h y).2 hy⟩
    intro z hz
    have hzC : z ∈ C := htrans R.2 hz
    exact (h ⟨z, hzC⟩).1 hz
  · rintro ⟨hRA, hstep⟩ y
    exact ⟨fun hy => hRA hy, fun hy => hstep y hy⟩

/-- Semantic membership in the carrier-restricted greatest fixed point. -/
def GreatestFixedPointSat {C : Set ZFSet.{u}} {α : Type}
    (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (x : C) : Prop :=
  x.1 ∈ (params (Sum.inr (2 : Fin 3))).1 ∧
    ∃ R : C, PostFixedSat θ params R ∧ x.1 ∈ R.1

/-- The separated greatest-fixed-point formula has its intended semantics. -/
theorem unaryRealize_greatestFixedPointFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    {α : Type} (θ : setLanguage.BoundedFormula (Vars α) 0)
    (params : Vars α → C) (x : C) :
    let _ := carrierStructure C
    (greatestFixedPointFormula θ).Realize params ![x] ↔
      GreatestFixedPointSat θ params x := by
  let _ := carrierStructure C
  change (greatestFixedPointFormula θ).Realize params ![x] ↔ _
  simp only [greatestFixedPointFormula,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param]
  have hsnoc : ∀ R : C, Fin.snoc ![x] R = ![x, R] := by
    intro R
    funext i
    fin_cases i <;> rfl
  simp_rw [hsnoc, binaryRealize_postFixedFormula htrans]
  rfl

/-- Convert ordinary finite parameters and the three special variables to a
single `Fin (k+3)` assignment. -/
def finParams {C : Set ZFSet.{u}} {k : ℕ} (params : Fin (k + 3) → C) :
    Vars (Fin k) → C :=
  params ∘ finSumFinEquiv

/-- `stepFormula` with the parameter type required by `M.sep_mem`. -/
def stepFormulaFin {k : ℕ} (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0) :
    setLanguage.BoundedFormula (Fin (k + 3)) 1 :=
  FirstOrder.Language.BoundedFormula.relabelEquiv finSumFinEquiv (stepFormula θ)

/-- `greatestFixedPointFormula` with finite parameter indexing. -/
def greatestFixedPointFormulaFin {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0) :
    setLanguage.BoundedFormula (Fin (k + 3)) 1 :=
  FirstOrder.Language.BoundedFormula.relabelEquiv finSumFinEquiv
    (greatestFixedPointFormula θ)

/-- Finite-parameter form of `realize_stepFormula`. -/
theorem unaryRealize_stepFormulaFin {C : Set ZFSet.{u}} {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → C) (x : C) :
    UnaryRealize C (stepFormulaFin θ) params x ↔
      StepSat θ (finParams params) x (finParams params (Sum.inr (1 : Fin 3))) := by
  let _ := carrierStructure C
  unfold UnaryRealize
  rw [stepFormulaFin, FirstOrder.Language.BoundedFormula.realize_relabelEquiv]
  exact realize_stepFormula θ (finParams params) x

/-- Finite-parameter form of the greatest-fixed-point semantics. -/
theorem unaryRealize_greatestFixedPointFormulaFin {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    {k : ℕ} (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → C) (x : C) :
    UnaryRealize C (greatestFixedPointFormulaFin θ) params x ↔
      GreatestFixedPointSat θ (finParams params) x := by
  let _ := carrierStructure C
  unfold UnaryRealize
  rw [greatestFixedPointFormulaFin,
    FirstOrder.Language.BoundedFormula.realize_relabelEquiv]
  exact unaryRealize_greatestFixedPointFormula htrans θ (finParams params) x

/-- Replace only the candidate-relation parameter. -/
def updateRelation {C : Set ZFSet.{u}} {α : Type} (params : Vars α → C) (R : C) :
    Vars α → C
  | Sum.inl a => params (Sum.inl a)
  | Sum.inr i => ![params (Sum.inr (0 : Fin 3)), R,
      params (Sum.inr (2 : Fin 3))] i

/-- Index of the relation parameter in the finite assignment. -/
def relationParam (k : ℕ) : Fin (k + 3) :=
  finSumFinEquiv (Sum.inr (1 : Fin 3))

/-- Index of the bounding-set parameter in the finite assignment. -/
def boundParam (k : ℕ) : Fin (k + 3) :=
  finSumFinEquiv (Sum.inr (2 : Fin 3))

/-- Finite-assignment version of `updateRelation`. -/
def withRelation {C : Set ZFSet.{u}} {k : ℕ} (params : Fin (k + 3) → C)
    (R : C) : Fin (k + 3) → C :=
  Function.update params (relationParam k) R

@[simp] theorem finParams_relation {C : Set ZFSet.{u}} {k : ℕ}
    (params : Fin (k + 3) → C) :
    finParams params (Sum.inr (1 : Fin 3)) = params (relationParam k) := rfl

@[simp] theorem finParams_bound {C : Set ZFSet.{u}} {k : ℕ}
    (params : Fin (k + 3) → C) :
    finParams params (Sum.inr (2 : Fin 3)) = params (boundParam k) := rfl

/-- The finite update computes the special-variable update. -/
theorem finParams_withRelation {C : Set ZFSet.{u}} {k : ℕ}
    (params : Fin (k + 3) → C) (R : C) :
    finParams (withRelation params R) = updateRelation (finParams params) R := by
  funext a
  cases a with
  | inl a =>
    change Function.update params (Fin.natAdd k 1) R (Fin.castAdd 3 a) =
      params (Fin.castAdd 3 a)
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  | inr i => fin_cases i <;> simp [finParams, withRelation, updateRelation, relationParam]

/-- Updating the relation parameter does not change the other step inputs. -/
theorem stepEval_updateRelation {C : Set ZFSet.{u}} {α : Type}
    (params : Vars α → C) (R x : C) :
    stepEval (updateRelation params R) x (updateRelation params R (Sum.inr (1 : Fin 3))) =
      stepEval params x R := by
  funext a
  cases a with
  | inl a => rfl
  | inr i => fin_cases i <;> rfl

/-- Semantics of the step after replacing its relation parameter. -/
theorem stepSat_withRelation {C : Set ZFSet.{u}} {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → C) (R x : C) :
    StepSat θ (finParams (withRelation params R)) x
        (finParams (withRelation params R) (Sum.inr (1 : Fin 3))) ↔
      StepSat θ (finParams params) x R := by
  rw [finParams_withRelation]
  change (let _ := carrierStructure C
    θ.Realize (stepEval (updateRelation (finParams params) R) x
      (updateRelation (finParams params) R (Sum.inr (1 : Fin 3)))) ![]) ↔ _
  rw [stepEval_updateRelation]
  rfl

/-- The one-step image of an internal candidate relation, separated from the
specified bound. -/
noncomputable def stepSet (M : ZFCTransModel.{u}) {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) (R : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ hx : x ∈ M.carrier,
    StepSat θ (finParams params) ⟨x, hx⟩ R) (params (boundParam k)).1

@[simp] theorem mem_stepSet {M : ZFCTransModel.{u}} {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) (R : M.carrier) {x : ZFSet.{u}} :
    x ∈ stepSet M θ params R ↔ x ∈ (params (boundParam k)).1 ∧
      ∃ hx : x ∈ M.carrier, StepSat θ (finParams params) ⟨x, hx⟩ R := by
  rw [stepSet, ZFSet.mem_sep]

/-- Internal separation constructs every one-step image. -/
theorem stepSet_mem (M : ZFCTransModel.{u}) {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) (R : M.carrier) :
    stepSet M θ params R ∈ M.carrier := by
  obtain ⟨b, hb, spec⟩ := M.sep_mem (stepFormulaFin θ) (withRelation params R)
    (params (boundParam k)).2
  have heq : b = stepSet M θ params R := by
    apply ZFSet.ext
    intro z
    rw [mem_of_separation_ambient M hb spec, mem_stepSet]
    constructor
    · rintro ⟨hzM, hzA, hθ⟩
      refine ⟨hzA, hzM, ?_⟩
      exact (stepSat_withRelation θ params R ⟨z, hzM⟩).mp
        ((unaryRealize_stepFormulaFin θ (withRelation params R) ⟨z, hzM⟩).mp hθ)
    · rintro ⟨hzA, hzM, hθ⟩
      refine ⟨hzM, hzA, ?_⟩
      apply (unaryRealize_stepFormulaFin θ (withRelation params R) ⟨z, hzM⟩).mpr
      exact (stepSat_withRelation θ params R ⟨z, hzM⟩).mpr hθ
  rw [← heq]
  exact hb

/-- The greatest fixed point, with witnesses ranging only over the carrier. -/
noncomputable def internalGreatestFixedPoint (M : ZFCTransModel.{u}) {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ R : M.carrier, PostFixedSat θ (finParams params) R ∧ x ∈ R.1)
    (params (boundParam k)).1

@[simp] theorem mem_internalGreatestFixedPoint {M : ZFCTransModel.{u}} {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) {x : ZFSet.{u}} :
    x ∈ internalGreatestFixedPoint M θ params ↔ x ∈ (params (boundParam k)).1 ∧
      ∃ R : M.carrier, PostFixedSat θ (finParams params) R ∧ x ∈ R.1 := by
  rw [internalGreatestFixedPoint, ZFSet.mem_sep]

/-- The greatest-fixed-point object is internal by one application of formula
separation. -/
theorem internalGreatestFixedPoint_mem (M : ZFCTransModel.{u}) {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) :
    internalGreatestFixedPoint M θ params ∈ M.carrier := by
  obtain ⟨b, hb, spec⟩ := M.sep_mem (greatestFixedPointFormulaFin θ) params
    (params (boundParam k)).2
  have heq : b = internalGreatestFixedPoint M θ params := by
    apply ZFSet.ext
    intro z
    rw [mem_of_separation_ambient M hb spec, mem_internalGreatestFixedPoint]
    constructor
    · rintro ⟨hzM, hzA, hθ⟩
      have hsat := (unaryRealize_greatestFixedPointFormulaFin M.transitive θ params
        ⟨z, hzM⟩).mp hθ
      exact hsat
    · rintro ⟨hzA, R, hR, hzR⟩
      have hzM : z ∈ M.carrier := M.transitive (params (boundParam k)).2 hzA
      refine ⟨hzM, hzA, ?_⟩
      exact (unaryRealize_greatestFixedPointFormulaFin M.transitive θ params
        ⟨z, hzM⟩).mpr ⟨hzA, R, hR, hzR⟩
  rw [← heq]
  exact hb

/-- Formula-level and set-level post-fixedness agree. -/
theorem postFixedSat_iff {M : ZFCTransModel.{u}} {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier) (R : M.carrier) :
    PostFixedSat θ (finParams params) R ↔
      R.1 ⊆ (params (boundParam k)).1 ∧ R.1 ⊆ stepSet M θ params R := by
  constructor
  · rintro ⟨hRA, hstep⟩
    refine ⟨hRA, ?_⟩
    intro z hz
    have hzM : z ∈ M.carrier := M.transitive R.2 hz
    exact (mem_stepSet θ params R).mpr ⟨hRA hz, hzM, hstep ⟨z, hzM⟩ hz⟩
  · rintro ⟨hRA, hstep⟩
    refine ⟨hRA, ?_⟩
    intro y hy
    exact ((mem_stepSet θ params R).mp (hstep hy)).2.2

/-- Monotonicity makes the carrier-restricted greatest fixed point
post-fixed. -/
theorem internalGreatestFixedPoint_postFixed (M : ZFCTransModel.{u}) {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier)
    (hmono : ∀ (R S : M.carrier), R.1 ⊆ S.1 →
      stepSet M θ params R ⊆ stepSet M θ params S) :
    let G := internalGreatestFixedPoint M θ params
    G ⊆ (params (boundParam k)).1 ∧
      G ⊆ stepSet M θ params ⟨G, internalGreatestFixedPoint_mem M θ params⟩ := by
  let G := internalGreatestFixedPoint M θ params
  have hGmem : G ∈ M.carrier := internalGreatestFixedPoint_mem M θ params
  change G ⊆ (params (boundParam k)).1 ∧
    G ⊆ stepSet M θ params ⟨G, hGmem⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ((mem_internalGreatestFixedPoint θ params).mp hx).1
  · intro x hx
    obtain ⟨hxA, R, hR, hxR⟩ := (mem_internalGreatestFixedPoint θ params).mp hx
    have hRG : R.1 ⊆ G := by
      intro y hy
      exact (mem_internalGreatestFixedPoint θ params).mpr ⟨hR.1 hy, R, hR, hy⟩
    have hxstep : x ∈ stepSet M θ params R :=
      ((postFixedSat_iff θ params R).mp hR).2 hxR
    exact hmono R ⟨G, hGmem⟩ hRG hxstep

/-- The internally separated greatest fixed point satisfies its one-step
equation, without Replacement. -/
theorem internalGreatestFixedPoint_eq_stepSet (M : ZFCTransModel.{u}) {k : ℕ}
    (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier)
    (hmono : ∀ (R S : M.carrier), R.1 ⊆ S.1 →
      stepSet M θ params R ⊆ stepSet M θ params S) :
    let G := internalGreatestFixedPoint M θ params
    G = stepSet M θ params ⟨G, internalGreatestFixedPoint_mem M θ params⟩ := by
  let G := internalGreatestFixedPoint M θ params
  have hGmem : G ∈ M.carrier := internalGreatestFixedPoint_mem M θ params
  have hpost : G ⊆ (params (boundParam k)).1 ∧
      G ⊆ stepSet M θ params ⟨G, hGmem⟩ :=
    internalGreatestFixedPoint_postFixed M θ params hmono
  change G = stepSet M θ params ⟨G, hGmem⟩
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    exact hpost.2 hx
  · intro hx
    let S : ZFSet.{u} := stepSet M θ params ⟨G, hGmem⟩
    have hSmem : S ∈ M.carrier := stepSet_mem M θ params ⟨G, hGmem⟩
    have hSA : S ⊆ (params (boundParam k)).1 := by
      intro y hy
      exact ((mem_stepSet θ params ⟨G, hGmem⟩).mp hy).1
    have hSpost : S ⊆ stepSet M θ params ⟨S, hSmem⟩ := by
      exact hmono ⟨G, hGmem⟩ ⟨S, hSmem⟩ hpost.2
    exact (mem_internalGreatestFixedPoint θ params).mpr
      ⟨hSA hx, ⟨S, hSmem⟩, (postFixedSat_iff θ params ⟨S, hSmem⟩).mpr
        ⟨hSA, hSpost⟩, hx⟩

/-- Positive well-founded recursion is representable by formula separation.
The external fixed point `F` is not assumed to belong to the carrier. -/
theorem mem_internalGreatestFixedPoint_iff_of_fixed (M : ZFCTransModel.{u})
    {k : ℕ} (θ : setLanguage.BoundedFormula (Vars (Fin k)) 0)
    (params : Fin (k + 3) → M.carrier)
    (T : ZFSet.{u} → ZFSet.{u}) (F : ZFSet.{u})
    {r : ZFSet.{u} → ZFSet.{u} → Prop} (wf : WellFounded r)
    (hmono : ∀ (R S : M.carrier), R.1 ⊆ S.1 →
      stepSet M θ params R ⊆ stepSet M θ params S)
    (hFA : F ⊆ (params (boundParam k)).1) (hF : F = T F)
    (hlocal : ∀ (R : M.carrier) (S : ZFSet.{u}) (x : ZFSet.{u}),
      (∀ y : ZFSet.{u}, r y x → (y ∈ R.1 ↔ y ∈ S)) →
        (x ∈ stepSet M θ params R ↔ x ∈ T S)) (x : ZFSet.{u}) :
    x ∈ internalGreatestFixedPoint M θ params ↔ x ∈ F := by
  let G := internalGreatestFixedPoint M θ params
  have hGmem : G ∈ M.carrier := internalGreatestFixedPoint_mem M θ params
  have hGfix : G = stepSet M θ params ⟨G, hGmem⟩ :=
    internalGreatestFixedPoint_eq_stepSet M θ params hmono
  change x ∈ G ↔ x ∈ F
  induction x using wf.induction with
  | h x ih =>
    by_cases hxA : x ∈ (params (boundParam k)).1
    · rw [hGfix, hF]
      exact hlocal ⟨G, hGmem⟩ F x ih
    · exact iff_of_false
        (fun hx => hxA ((mem_internalGreatestFixedPoint θ params).mp hx).1)
        (fun hx => hxA (hFA hx))

end PositiveInternal
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveInternal.realize_stepFormula
#print axioms ZFCForcingHL.PositiveInternal.binaryRealize_postFixedFormula
#print axioms ZFCForcingHL.PositiveInternal.unaryRealize_greatestFixedPointFormula
#print axioms ZFCForcingHL.PositiveInternal.unaryRealize_stepFormulaFin
#print axioms ZFCForcingHL.PositiveInternal.unaryRealize_greatestFixedPointFormulaFin
#print axioms ZFCForcingHL.PositiveInternal.stepSat_withRelation
#print axioms ZFCForcingHL.PositiveInternal.stepSet_mem
#print axioms ZFCForcingHL.PositiveInternal.internalGreatestFixedPoint_mem
#print axioms ZFCForcingHL.PositiveInternal.postFixedSat_iff
#print axioms ZFCForcingHL.PositiveInternal.internalGreatestFixedPoint_postFixed
#print axioms ZFCForcingHL.PositiveInternal.internalGreatestFixedPoint_eq_stepSet
#print axioms ZFCForcingHL.PositiveInternal.mem_internalGreatestFixedPoint_iff_of_fixed


namespace ZFCForcingHL
namespace PositiveForcing

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- Reindex the total recursion step in context `[x,y]`, keeping its previous
graph as the special relation variable. -/
def eqGraphMap : (Fin 2 ⊕ Fin 3) → PositiveInternal.Vars (Fin 2) ⊕ Fin 2
  | Sum.inl i => Sum.inl (Sum.inl i)
  | Sum.inr i => ![
      (Sum.inr (0 : Fin 2) : PositiveInternal.Vars (Fin 2) ⊕ Fin 2),
      Sum.inl (Sum.inr (1 : Fin 3)),
      Sum.inr (1 : Fin 2)] i

/-- The total step in context `[x,y]`. -/
def eqGraphStepBody : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 2)) 2 :=
  eqTotalRecursionStep.relabel eqGraphMap

/-- One step on a set of Kuratowski graph pairs. -/
def eqGraphStep : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 2)) 0 :=
  (isKPair (param (Sum.inr (0 : Fin 3))) (bvar (0 : Fin 2)) (bvar (1 : Fin 2)) ⊓
    eqGraphStepBody).ex.ex

/-- Static `P,L` parameters of the forcing step. -/
def staticParams {M : ZFCTransModel.{u}} (params : Fin (2 + 3) → M.carrier) :
    Fin 2 → M.carrier :=
  fun i => finParams params (Sum.inl i)

/-- Reindexing preserves the exact total-step semantics of `m3`. -/
theorem realize_eqGraphStepBody (M : ZFCTransModel.{u})
    (params : Fin (2 + 3) → M.carrier) (z R x y : M.carrier) :
    let _ := carrierStructure M.carrier
    eqGraphStepBody.Realize (stepEval (finParams params) z R) ![x, y] ↔
      RecStepRealize M.carrier eqTotalRecursionStep (staticParams params) x R y := by
  let _ := carrierStructure M.carrier
  change eqGraphStepBody.Realize (stepEval (finParams params) z R) ![x, y] ↔
    eqTotalRecursionStep.Realize (Sum.elim (staticParams params) ![x, R, y]) ![]
  rw [eqGraphStepBody, FirstOrder.Language.BoundedFormula.realize_relabel]
  have heval :
      (Sum.elim (stepEval (finParams params) z R) (![x, y] ∘ Fin.castAdd 0) ∘
        eqGraphMap) = Sum.elim (staticParams params) ![x, R, y] := by
    funext a
    cases a with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  have hxs : (![x, y] ∘ Fin.natAdd 2) = (![] : Fin 0 → M.carrier) := by
    funext i
    exact i.elim0
  rw [heval, hxs]

/-- The pair-encoded step has the intended graph semantics. -/
theorem stepSat_eqGraphStep (M : ZFCTransModel.{u})
    (params : Fin (2 + 3) → M.carrier) (z R : M.carrier) :
    StepSat eqGraphStep (finParams params) z R ↔
      ∃ x y : M.carrier, z.1 = ZFSet.pair x.1 y.1 ∧
        RecStepRealize M.carrier eqTotalRecursionStep (staticParams params) x R y := by
  let _ := carrierStructure M.carrier
  change eqGraphStep.Realize (stepEval (finParams params) z R) ![] ↔ _
  simp only [eqGraphStep, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  have hsnoc : ∀ x y : M.carrier, Fin.snoc (Fin.snoc ![] x) y = ![x, y] := by
    intro x y
    funext i
    fin_cases i <;> rfl
  simp_rw [hsnoc, realize_eqGraphStepBody]
  simp only [realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
    (hpair := M.pair_mem)]
  rfl

end PositiveForcing
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveForcing.stepSat_eqGraphStep


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- Static parameters of the direct equality-forcing step. -/
def tripleStepMap : Fin 3 → PositiveInternal.Vars (Fin 2) ⊕ Fin 0 :=
  ![Sum.inl (Sum.inl (0 : Fin 2)),
    Sum.inl (Sum.inl (1 : Fin 2)),
    Sum.inl (Sum.inr (1 : Fin 3))]

/-- The direct step before adding the witness `w = ⟨a,b⟩`. -/
def eqTripleBase : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 2)) 3 :=
  forcesEqStep.relabel tripleStepMap

/-- The direct step in context `[w,a,b,p]`. -/
def eqTripleBody : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 2)) 4 :=
  eqTripleBase.liftAt 1 0

/-- Positive one-step membership for a graph of triples `⟨⟨a,b⟩,p⟩`. -/
def eqTripleStep : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 2)) 0 :=
  (isKPair (bvar (0 : Fin 4)) (bvar 1) (bvar 2) ⊓
    (isKPair (param (Sum.inr (0 : Fin 3))) (bvar 0) (bvar 3) ⊓
      (mem (bvar 3) (param (Sum.inl (0 : Fin 2))) ⊓ eqTripleBody))).ex.ex.ex.ex

/-- The lifted direct step has the semantics verified for `forcesEqStep`. -/
theorem realize_eqTripleBody (M : ZFCTransModel.{u})
    (params : Fin (2 + 3) → M.carrier) (z R w a b p : M.carrier) :
    let _ := carrierStructure M.carrier
    eqTripleBody.Realize (stepEval (finParams params) z R) ![w, a, b, p] ↔
      TernaryRealize M.carrier forcesEqStep
        ![PositiveForcing.staticParams params 0,
          PositiveForcing.staticParams params 1, R] a b p := by
  let _ := carrierStructure M.carrier
  change eqTripleBody.Realize (stepEval (finParams params) z R) ![w, a, b, p] ↔
    forcesEqStep.Realize
      ![PositiveForcing.staticParams params 0,
        PositiveForcing.staticParams params 1, R] ![a, b, p]
  rw [eqTripleBody, FirstOrder.Language.BoundedFormula.realize_liftAt_one (Nat.zero_le 3)]
  have hxs : (![w, a, b, p] ∘ fun i : Fin 3 =>
      if (i : ℕ) < 0 then Fin.castSucc i else i.succ) = ![a, b, p] := by
    funext i
    fin_cases i <;> rfl
  rw [hxs, eqTripleBase, FirstOrder.Language.BoundedFormula.realize_relabel]
  have heval :
      (Sum.elim (stepEval (finParams params) z R) (![a, b, p] ∘ Fin.castAdd 3) ∘
        tripleStepMap) =
        ![PositiveForcing.staticParams params 0,
          PositiveForcing.staticParams params 1, R] := by
    funext i
    fin_cases i <;> rfl
  have hbound : (![a, b, p] ∘ Fin.natAdd 0) = ![a, b, p] := by
    funext i
    fin_cases i <;> rfl
  rw [heval, hbound]

/-- Exact semantics of the positive graph-of-triples step. -/
theorem stepSat_eqTripleStep (M : ZFCTransModel.{u})
    (params : Fin (2 + 3) → M.carrier) (z R : M.carrier) :
    StepSat eqTripleStep (finParams params) z R ↔
      ∃ w a b p : M.carrier,
        w.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 ∧
        p.1 ∈ (PositiveForcing.staticParams params 0).1 ∧
        TernaryRealize M.carrier forcesEqStep
          ![PositiveForcing.staticParams params 0,
            PositiveForcing.staticParams params 1, R] a b p := by
  let _ := carrierStructure M.carrier
  change eqTripleStep.Realize (stepEval (finParams params) z R) ![] ↔ _
  simp only [eqTripleStep, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_param]
  have h4 : ∀ w a b p : M.carrier,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![] w) a) b) p = ![w, a, b, p] := by
    intro w a b p
    funext i
    fin_cases i <;> rfl
  simp_rw [h4, realize_eqTripleBody]
  simp only [realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
    (hpair := M.pair_mem), SetFormula.realize_bvar, SetFormula.realize_param]
  rfl

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.stepSat_eqTripleStep


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- Kuratowski encoding of a forcing triple. -/
def EqTriple (a b p : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (ZFSet.pair a b) p

/-- Parameters `P,L`, dummy output/relation, and the chosen bounding set. -/
def eqParams {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (A : M.carrier) :
    Fin (2 + 3) → M.carrier :=
  Sum.elim ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] ![A, A, A] ∘
    finSumFinEquiv.symm

@[simp] theorem static_eqParams_zero {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (A : M.carrier) :
    PositiveForcing.staticParams (eqParams ℙ A) 0 = ⟨ℙ.P, ℙ.P_mem⟩ := by
  rfl

@[simp] theorem static_eqParams_one {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (A : M.carrier) :
    PositiveForcing.staticParams (eqParams ℙ A) 1 = ⟨ℙ.leGraph, ℙ.leGraph_mem⟩ := by
  rfl

/-- The graph-of-triples step specialized to a forcing poset. -/
theorem stepSat_eqTripleStep_forcing {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A z R : M.carrier) :
    StepSat eqTripleStep (finParams (eqParams ℙ A)) z R ↔
      ∃ w a b p : M.carrier,
        w.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 ∧ p.1 ∈ ℙ.P ∧
        ForcesEqStepInternal ℙ
          (fun x s => EqTriple x.1 x.2 s ∈ R.1) (a.1, b.1) p.1 := by
  rw [stepSat_eqTripleStep]
  simp only [static_eqParams_zero, static_eqParams_one]
  apply exists_congr
  intro w
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply exists_congr
  intro p
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    realize_forcesEqStep M ℙ R a b p

/-- Ambient one-step predicate on triples, with no internality requirement on
the candidate graph. -/
def EqTripleStepPred {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (R z : ZFSet.{u}) : Prop :=
  ∃ a b p : ZFSet.{u}, z = EqTriple a b p ∧ p ∈ ℙ.P ∧
    ForcesEqStep ℙ (fun x s => EqTriple x.1 x.2 s ∈ R) (a, b) p

/-- The corresponding separated one-step operator. -/
noncomputable def EqTripleStepSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (EqTripleStepPred ℙ R) A

/-- If an ordered pair is internal, so are its two components. -/
theorem carrier_components_of_pair {M : ZFCTransModel.{u}} {x y z : ZFSet.{u}}
    (hz : z = ZFSet.pair x y) (hzM : z ∈ M.carrier) : x ∈ M.carrier ∧ y ∈ M.carrier := by
  subst z
  have hsx : ({x} : ZFSet.{u}) ∈ M.carrier := M.transitive hzM (by simp [ZFSet.pair])
  have hsxy : ({x, y} : ZFSet.{u}) ∈ M.carrier := M.transitive hzM (by simp [ZFSet.pair])
  exact ⟨M.transitive hsx (by simp), M.transitive hsxy (by simp)⟩

/-- The generic internal step agrees exactly with the ambient triple step. -/
theorem stepSet_eq_eqTripleStepSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A R : M.carrier) :
    stepSet M eqTripleStep (eqParams ℙ A) R = EqTripleStepSet ℙ A.1 R.1 := by
  apply ZFSet.ext
  intro z
  rw [mem_stepSet, EqTripleStepSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzA, hzM, hstep⟩
    obtain ⟨w, a, b, p, hw, hz, hpP, hstep⟩ :=
      (stepSat_eqTripleStep_forcing ℙ A ⟨z, hzM⟩ R).mp hstep
    refine ⟨hzA, a.1, b.1, p.1, ?_, hpP, ?_⟩
    · change z = ZFSet.pair w.1 p.1 at hz
      rw [hz, hw]
      rfl
    · exact (forcesEqStepInternal_iff ℙ _ a.2 b.2 p.1).mp hstep
  · rintro ⟨hzA, a, b, p, hz, hpP, hstep⟩
    have hzM : z ∈ M.carrier := M.transitive A.2 hzA
    have hwp : (ZFSet.pair a b) ∈ M.carrier ∧ p ∈ M.carrier := by
      apply carrier_components_of_pair (x := ZFSet.pair a b) (y := p) (z := z)
      · exact hz
      · exact hzM
    have hab : a ∈ M.carrier ∧ b ∈ M.carrier :=
      carrier_components_of_pair (x := a) (y := b) (z := ZFSet.pair a b) rfl hwp.1
    let w : M.carrier := ⟨ZFSet.pair a b, hwp.1⟩
    refine ⟨hzA, hzM, (stepSat_eqTripleStep_forcing ℙ A ⟨z, hzM⟩ R).mpr
      ⟨w, ⟨a, hab.1⟩, ⟨b, hab.2⟩, ⟨p, hwp.2⟩, rfl, hz, hpP, ?_⟩⟩
    exact (forcesEqStepInternal_iff ℙ _ hab.1 hab.2 p).mpr hstep

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.stepSat_eqTripleStep_forcing
#print axioms ZFCForcingHL.PositiveTriples.stepSet_eq_eqTripleStepSet


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- Monotonicity of the ambient direct step. -/
theorem eqStep_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {F G : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop}
    (hFG : ∀ x s, F x s → G x s) {a b p : ZFSet.{u}} :
    ForcesEqStep ℙ F (a, b) p → ForcesEqStep ℙ G (a, b) p := by
  rintro ⟨hleft, hright⟩
  constructor
  · intro σ q hσq r hrP hrp hrq
    obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ := hleft σ q hσq r hrP hrp hrq
    exact ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hFG (σ, σ') s hs⟩
  · intro σ' q' hσ'q' r hrP hrp hrq'
    obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ := hright σ' q' hσ'q' r hrP hrp hrq'
    exact ⟨σ, q, hσq, s, hsP, hsr, hsq, hFG (σ, σ') s hs⟩

/-- Only recursive values with both names below the two current names occur
in a direct step. -/
theorem eqStep_congr {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {F G : (ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} → Prop} {a b p : ZFSet.{u}}
    (h : ∀ σ σ' s : ZFSet.{u}, NamePred σ a → NamePred σ' b → s ∈ ℙ.P →
      (F (σ, σ') s ↔ G (σ, σ') s)) :
    ForcesEqStep ℙ F (a, b) p ↔ ForcesEqStep ℙ G (a, b) p := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro σ q hσq r hrP hrp hrq
      obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ := hleft σ q hσq r hrP hrp hrq
      exact ⟨σ', q', hσ'q', s, hsP, hsr, hsq',
        (h σ σ' s ⟨q, hσq⟩ ⟨q', hσ'q'⟩ hsP).mp hs⟩
    · intro σ' q' hσ'q' r hrP hrp hrq'
      obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ := hright σ' q' hσ'q' r hrP hrp hrq'
      exact ⟨σ, q, hσq, s, hsP, hsr, hsq,
        (h σ σ' s ⟨q, hσq⟩ ⟨q', hσ'q'⟩ hsP).mp hs⟩
  · rintro ⟨hleft, hright⟩
    constructor
    · intro σ q hσq r hrP hrp hrq
      obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ := hleft σ q hσq r hrP hrp hrq
      exact ⟨σ', q', hσ'q', s, hsP, hsr, hsq',
        (h σ σ' s ⟨q, hσq⟩ ⟨q', hσ'q'⟩ hsP).mpr hs⟩
    · intro σ' q' hσ'q' r hrP hrp hrq'
      obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ := hright σ' q' hσ'q' r hrP hrp hrq'
      exact ⟨σ, q, hσq, s, hsP, hsr, hsq,
        (h σ σ' s ⟨q, hσq⟩ ⟨q', hσ'q'⟩ hsP).mpr hs⟩

/-- Monotonicity on triple predicates and on their separated graphs. -/
theorem eqTripleStepPred_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {R S : ZFSet.{u}} (hRS : R ⊆ S) {z : ZFSet.{u}} :
    EqTripleStepPred ℙ R z → EqTripleStepPred ℙ S z := by
  rintro ⟨a, b, p, rfl, hpP, hstep⟩
  exact ⟨a, b, p, rfl, hpP, eqStep_mono ℙ (fun _ _ h => hRS h) hstep⟩

theorem eqTripleStepSet_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A R S : ZFSet.{u}} (hRS : R ⊆ S) :
    EqTripleStepSet ℙ A R ⊆ EqTripleStepSet ℙ A S := by
  intro z hz
  rw [EqTripleStepSet, ZFSet.mem_sep] at hz ⊢
  exact ⟨hz.1, eqTripleStepPred_mono ℙ hRS hz.2⟩

/-- Monotonicity required by the generic positive-fixed-point theorem. -/
theorem stepSet_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A R S : M.carrier) (hRS : R.1 ⊆ S.1) :
    stepSet M eqTripleStep (eqParams ℙ A) R ⊆
      stepSet M eqTripleStep (eqParams ℙ A) S := by
  rw [stepSet_eq_eqTripleStepSet, stepSet_eq_eqTripleStepSet]
  exact eqTripleStepSet_mono ℙ hRS

/-- Predecessors of a forcing triple: the two names descend by `EqNodeRel`,
while the condition is unconstrained. -/
def EqTripleRel (w z : ZFSet.{u}) : Prop :=
  ∃ a b p c d q : ZFSet.{u}, w = EqTriple a b p ∧ z = EqTriple c d q ∧
    EqNodeRel (a, b) (c, d)

/-- The predecessor relation on triples is well-founded. -/
theorem wf_eqTripleRel : WellFounded (EqTripleRel : ZFSet.{u} → ZFSet.{u} → Prop) := by
  refine ⟨fun z => ?_⟩
  by_cases hz : ∃ a b p : ZFSet.{u}, z = EqTriple a b p
  · obtain ⟨a, b, p, rfl⟩ := hz
    refine wf_eqNodeRel.induction
      (C := fun node => ∀ q : ZFSet.{u},
        Acc EqTripleRel (EqTriple node.1 node.2 q)) (a, b) ?_ p
    intro node ih
    rcases node with ⟨c, d⟩
    intro q
    apply Acc.intro
    intro w hw
    obtain ⟨a, b, r, c', d', q', hw, htarget, hrel⟩ := hw
    obtain ⟨hnode, -⟩ := ZFSet.pair_inj.mp htarget
    obtain ⟨hc, hd⟩ := ZFSet.pair_inj.mp hnode
    rw [hw]
    apply ih (a, b) ?_ r
    change EqNodeRel (a, b) ((c, d).1, (c, d).2)
    rwa [hc, hd]
  · apply Acc.intro
    intro w hw
    obtain ⟨a, b, p, c, d, q, _, htarget, _⟩ := hw
    exact False.elim (hz ⟨c, d, q, htarget⟩)

/-- Locality of the triple step on predecessors. -/
theorem eqTripleStepPred_local {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (R S z : ZFSet.{u})
    (h : ∀ w : ZFSet.{u}, EqTripleRel w z → (w ∈ R ↔ w ∈ S)) :
    EqTripleStepPred ℙ R z ↔ EqTripleStepPred ℙ S z := by
  constructor
  · rintro ⟨a, b, p, rfl, hpP, hstep⟩
    refine ⟨a, b, p, rfl, hpP, (eqStep_congr ℙ (fun σ σ' s hσ hσ' _hsP =>
      h (EqTriple σ σ' s) ⟨σ, σ', s, a, b, p, rfl, rfl,
        Prod.Lex.left (b₁ := σ') (b₂ := b) hσ⟩)).mp hstep⟩
  · rintro ⟨a, b, p, rfl, hpP, hstep⟩
    refine ⟨a, b, p, rfl, hpP, (eqStep_congr ℙ (fun σ σ' s hσ hσ' _hsP =>
      (h (EqTriple σ σ' s) ⟨σ, σ', s, a, b, p, rfl, rfl,
        Prod.Lex.left (b₁ := σ') (b₂ := b) hσ⟩).symm)).mp hstep⟩

/-- Set-level locality of the triple operator. -/
theorem eqTripleStepSet_local {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A R S z : ZFSet.{u})
    (h : ∀ w : ZFSet.{u}, EqTripleRel w z → (w ∈ R ↔ w ∈ S)) :
    z ∈ EqTripleStepSet ℙ A R ↔ z ∈ EqTripleStepSet ℙ A S := by
  rw [EqTripleStepSet, ZFSet.mem_sep, EqTripleStepSet, ZFSet.mem_sep]
  exact and_congr_right fun _ => eqTripleStepPred_local ℙ R S z h

/-- Locality in the exact form consumed by `PositiveInternal`. -/
theorem stepSet_local {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : M.carrier) (R : M.carrier) (S z : ZFSet.{u})
    (h : ∀ w : ZFSet.{u}, EqTripleRel w z → (w ∈ R.1 ↔ w ∈ S)) :
    z ∈ stepSet M eqTripleStep (eqParams ℙ A) R ↔ z ∈ EqTripleStepSet ℙ A.1 S := by
  rw [stepSet_eq_eqTripleStepSet]
  exact eqTripleStepSet_local ℙ A.1 R.1 S z h

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.eqStep_mono
#print axioms ZFCForcingHL.PositiveTriples.eqStep_congr
#print axioms ZFCForcingHL.PositiveTriples.stepSet_mono
#print axioms ZFCForcingHL.PositiveTriples.wf_eqTripleRel
#print axioms ZFCForcingHL.PositiveTriples.stepSet_local


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- The intended graph of equality forcing on a prescribed domain. -/
noncomputable def EqForcingGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b p : ZFSet.{u},
    z = EqTriple a b p ∧ p ∈ ℙ.P ∧ forcesEq ℙ p a b) A

/-- A domain containing every recursive triple below each of its elements. -/
def EqTripleClosed {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : ZFSet.{u}) : Prop :=
  ∀ a b p : ZFSet.{u}, EqTriple a b p ∈ A →
    ∀ σ σ' s : ZFSet.{u}, NamePred σ a → NamePred σ' b → s ∈ ℙ.P →
      EqTriple σ σ' s ∈ A

/-- Recursive membership in the intended graph is just ambient forcing,
provided the current triple belongs to the closed domain. -/
theorem mem_recursive_eqForcingGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A a b p σ σ' s : ZFSet.{u}} (hclosed : EqTripleClosed ℙ A)
    (hab : EqTriple a b p ∈ A) (hσ : NamePred σ a) (hσ' : NamePred σ' b)
    (hsP : s ∈ ℙ.P) :
    EqTriple σ σ' s ∈ EqForcingGraph ℙ A ↔ forcesEq ℙ s σ σ' := by
  rw [EqForcingGraph, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, a', b', p', heq, -, hforce⟩
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact hforce
  · intro hforce
    exact ⟨hclosed a b p hab σ σ' s hσ hσ' hsP, σ, σ', s, rfl, hsP, hforce⟩

/-- On a closed domain the intended forcing graph satisfies the direct step. -/
theorem eqStep_eqForcingGraph_iff {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A a b p : ZFSet.{u}} (hclosed : EqTripleClosed ℙ A)
    (hab : EqTriple a b p ∈ A) :
    ForcesEqStep ℙ (fun x s => EqTriple x.1 x.2 s ∈ EqForcingGraph ℙ A)
      (a, b) p ↔ forcesEq ℙ p a b := by
  rw [forcesEq_def]
  simpa only [ForcesEqStep, exists_prop] using
    (eqStep_congr ℙ (fun σ σ' s hσ hσ' hsP =>
      mem_recursive_eqForcingGraph ℙ hclosed hab hσ hσ' hsP) (F :=
        fun x s => EqTriple x.1 x.2 s ∈ EqForcingGraph ℙ A)
      (G := fun x s => forcesEq ℙ s x.1 x.2) (a := a) (b := b) (p := p))

/-- Fixed-point equation of the intended graph on a closed domain. -/
theorem eqForcingGraph_eq_step {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {A : ZFSet.{u}} (hclosed : EqTripleClosed ℙ A) :
    EqForcingGraph ℙ A = EqTripleStepSet ℙ A (EqForcingGraph ℙ A) := by
  apply ZFSet.ext
  intro z
  rw [EqForcingGraph, ZFSet.mem_sep, EqTripleStepSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzA, a, b, p, rfl, hpP, hforce⟩
    exact ⟨hzA, a, b, p, rfl, hpP,
      (eqStep_eqForcingGraph_iff ℙ hclosed hzA).mpr hforce⟩
  · rintro ⟨hzA, a, b, p, rfl, hpP, hstep⟩
    exact ⟨hzA, a, b, p, rfl, hpP,
      (eqStep_eqForcingGraph_iff ℙ hclosed hzA).mp hstep⟩

/-- **Internal equality-forcing graph by positive fixed point.** No general
well-founded recursion library, external separation, or Replacement is used. -/
theorem mem_internalGreatestFixedPoint_eqForcingGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (A : M.carrier) (hclosed : EqTripleClosed ℙ A.1)
    (z : ZFSet.{u}) :
    z ∈ internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) ↔
      z ∈ EqForcingGraph ℙ A.1 := by
  apply mem_internalGreatestFixedPoint_iff_of_fixed M eqTripleStep (eqParams ℙ A)
    (EqTripleStepSet ℙ A.1) (EqForcingGraph ℙ A.1) wf_eqTripleRel
    (fun R S hRS => stepSet_mono ℙ A R S hRS)
    (fun z hz => (ZFSet.mem_sep.mp hz).1)
    (eqForcingGraph_eq_step ℙ hclosed)
  intro R S z h
  exact stepSet_local ℙ A R S z h

/-- In particular, every closed internal domain carries an internal graph of
`forcesEq`, obtained using only the `ZFCTransModel` axioms. -/
theorem eqForcingGraph_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : M.carrier) (hclosed : EqTripleClosed ℙ A.1) :
    EqForcingGraph ℙ A.1 ∈ M.carrier := by
  have heq : internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) =
      EqForcingGraph ℙ A.1 := by
    apply ZFSet.ext
    intro z
    exact mem_internalGreatestFixedPoint_eqForcingGraph ℙ A hclosed z
  rw [← heq]
  exact internalGreatestFixedPoint_mem M eqTripleStep (eqParams ℙ A)

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.eqForcingGraph_eq_step
#print axioms ZFCForcingHL.PositiveTriples.mem_internalGreatestFixedPoint_eqForcingGraph
#print axioms ZFCForcingHL.PositiveTriples.eqForcingGraph_mem


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- The internal domain `(N × N) × P`, encoded as forcing triples. -/
noncomputable def eqDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) : ZFSet.{u} :=
  internalProd M (internalProd_mem M N.2 N.2) ℙ.P_mem

/-- Exact decomposition of members of `eqDomain`. -/
theorem mem_eqDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) {z : ZFSet.{u}} :
    z ∈ eqDomain ℙ N ↔ ∃ a b p : ZFSet.{u},
      a ∈ N.1 ∧ b ∈ N.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p := by
  rw [eqDomain, mem_internalProd]
  constructor
  · intro hz
    obtain ⟨w, hw, p, hp, hz⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨a, ha, b, hb, hw⟩ := ZFSet.mem_prod.mp ((mem_internalProd M N.2 N.2).mp hw)
    refine ⟨a, b, p, ha, hb, hp, ?_⟩
    rw [hz, hw]
    rfl
  · rintro ⟨a, b, p, ha, hb, hp, rfl⟩
    apply ZFSet.mem_prod.mpr
    refine ⟨ZFSet.pair a b, ?_, p, hp, rfl⟩
    exact (mem_internalProd M N.2 N.2).mpr (ZFSet.mem_prod.mpr ⟨a, ha, b, hb, rfl⟩)

/-- A transitive set contains every immediate name predecessor of its
members. -/
theorem namePred_mem_of_transitive {N : ZFSet.{u}} (hN : N.IsTransitive)
    {σ a : ZFSet.{u}} (ha : a ∈ N) (h : NamePred σ a) : σ ∈ N := by
  obtain ⟨q, hq⟩ := h
  have hpair : ZFSet.pair σ q ∈ N := hN.mem_trans hq ha
  have hsing : ({σ} : ZFSet.{u}) ∈ N := hN.mem_trans (by simp [ZFSet.pair]) hpair
  exact hN.mem_trans (by simp) hsing

/-- The product domain of a transitive set is closed for equality forcing. -/
theorem eqTripleClosed_eqDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) (hN : N.1.IsTransitive) : EqTripleClosed ℙ (eqDomain ℙ N) := by
  intro a b p hab σ σ' s hσ hσ' hsP
  obtain ⟨a', b', p', ha, hb, hp, heq⟩ := (mem_eqDomain ℙ N).mp hab
  obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
  exact (mem_eqDomain ℙ N).mpr ⟨σ, σ', s,
    namePred_mem_of_transitive hN ha hσ,
    namePred_mem_of_transitive hN hb hσ', hsP, rfl⟩

/-- Every internal transitive `N` yields an internal equality-forcing graph
on `(N × N) × P`. -/
theorem eqForcingGraph_eqDomain_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) (hN : N.1.IsTransitive) :
    EqForcingGraph ℙ (eqDomain ℙ N) ∈ M.carrier :=
  eqForcingGraph_mem ℙ ⟨eqDomain ℙ N, by
    rw [eqDomain]
    exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem⟩
    (eqTripleClosed_eqDomain ℙ N hN)

/-- Membership in the graph over a transitive product domain. -/
theorem mem_eqForcingGraph_eqDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) {z : ZFSet.{u}} :
    z ∈ EqForcingGraph ℙ (eqDomain ℙ N) ↔ ∃ a b p : ZFSet.{u},
      a ∈ N.1 ∧ b ∈ N.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesEq ℙ p a b := by
  rw [EqForcingGraph, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzA, a, b, p, rfl, hpP, hforce⟩
    obtain ⟨a', b', p', ha, hb, hp, heq⟩ := (mem_eqDomain ℙ N).mp hzA
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact ⟨a, b, p, ha, hb, hpP, rfl, hforce⟩
  · rintro ⟨a, b, p, ha, hb, hpP, rfl, hforce⟩
    exact ⟨(mem_eqDomain ℙ N).mpr ⟨a, b, p, ha, hb, hpP, rfl⟩,
      a, b, p, rfl, hpP, hforce⟩

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.eqTripleClosed_eqDomain
#print axioms ZFCForcingHL.PositiveTriples.eqForcingGraph_eqDomain_mem
#print axioms ZFCForcingHL.PositiveTriples.mem_eqForcingGraph_eqDomain


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- `z` is a forcing triple in `G` whose names lie in `U,V` and whose
condition lies in `P`. Parameters are `G,U,V,P`. -/
def uniformTriplePredicate : setLanguage.BoundedFormula (Fin 4) 1 :=
  (isKPair (bvar (1 : Fin 5)) (bvar 2) (bvar 3) ⊓
    (isKPair (bvar 0) (bvar 1) (bvar 4) ⊓
      (mem (bvar 2) (param (1 : Fin 4)) ⊓
        (mem (bvar 3) (param (2 : Fin 4)) ⊓
          (mem (bvar 4) (param (3 : Fin 4)) ⊓
            mem (bvar 0) (param (0 : Fin 4))))))).ex.ex.ex.ex

/-- Semantics of the uniform triple selector. -/
theorem unaryRealize_uniformTriplePredicate (M : ZFCTransModel.{u})
    (G U V P z : M.carrier) :
    UnaryRealize M.carrier uniformTriplePredicate ![G, U, V, P] z ↔
      ∃ w a b p : M.carrier,
        w.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 ∧
        a.1 ∈ U.1 ∧ b.1 ∈ V.1 ∧ p.1 ∈ P.1 ∧ z.1 ∈ G.1 := by
  let _ := carrierStructure M.carrier
  unfold UnaryRealize
  simp only [uniformTriplePredicate, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param]
  have h5 : ∀ w a b p : M.carrier,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![z] w) a) b) p = ![z, w, a, b, p] := by
    intro w a b p
    funext i
    fin_cases i <;> rfl
  simp_rw [h5]
  simp only [realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
    (hpair := M.pair_mem), SetFormula.realize_bvar]
  rfl

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.unaryRealize_uniformTriplePredicate


namespace ZFCForcingHL
namespace PositiveTriples

open FirstOrder
open SetFormula
open PositiveInternal

universe u

/-- The uniform forcing graph restricted to names in `U,V`. -/
noncomputable def uniformEqGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V N : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b p : ZFSet.{u}, a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧
    z = EqTriple a b p ∧ z ∈ EqForcingGraph ℙ (eqDomain ℙ N)) (eqDomain ℙ N)

/-- The selector is internal by genuine formula separation. -/
theorem uniformEqGraph_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V N : M.carrier) (hN : N.1.IsTransitive) :
    uniformEqGraph ℙ U V N ∈ M.carrier := by
  let G : M.carrier := ⟨EqForcingGraph ℙ (eqDomain ℙ N),
    eqForcingGraph_eqDomain_mem ℙ N hN⟩
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (a := eqDomain ℙ N) (by
      rw [eqDomain]
      exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem)
    _ uniformTriplePredicate ![G, U, V, ⟨ℙ.P, ℙ.P_mem⟩]
  intro z _hzA
  rw [unaryRealize_uniformTriplePredicate]
  constructor
  · rintro ⟨w, a, b, p, hw, hz, ha, hb, hp, hzG⟩
    refine ⟨a.1, b.1, p.1, ha, hb, hp, ?_, hzG⟩
    change z.1 = ZFSet.pair w.1 p.1 at hz
    rw [hz, hw]
    rfl
  · rintro ⟨a, b, p, ha, hb, hp, hz, hzG⟩
    have hab : a ∈ M.carrier ∧ b ∈ M.carrier := by
      have hzM : z.1 ∈ M.carrier := M.transitive G.2 hzG
      have hwp := carrier_components_of_pair (x := ZFSet.pair a b) (y := p) hz hzM
      exact carrier_components_of_pair (x := a) (y := b) rfl hwp.1
    have hpM : p ∈ M.carrier := by
      have hzM : z.1 ∈ M.carrier := M.transitive G.2 hzG
      exact (carrier_components_of_pair (x := ZFSet.pair a b) (y := p) hz hzM).2
    have hwM : ZFSet.pair a b ∈ M.carrier := kuratowskiPair_mem M hab.1 hab.2
    refine ⟨⟨ZFSet.pair a b, hwM⟩, ⟨a, hab.1⟩, ⟨b, hab.2⟩, ⟨p, hpM⟩,
      rfl, hz, ha, hb, hp, hzG⟩

/-- Specification of the uniform graph when `U,V` are contained in `N`. -/
theorem mem_uniformEqGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {U V N : M.carrier} (hUN : U.1 ⊆ N.1) (hVN : V.1 ⊆ N.1)
    {z : ZFSet.{u}} :
    z ∈ uniformEqGraph ℙ U V N ↔ ∃ a b p : ZFSet.{u},
      a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesEq ℙ p a b := by
  rw [uniformEqGraph, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, a, b, p, ha, hb, hp, rfl, hzG⟩
    obtain ⟨a', b', p', -, -, -, heq, hforce⟩ :=
      (mem_eqForcingGraph_eqDomain ℙ N).mp hzG
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact ⟨a, b, p, ha, hb, hp, rfl, hforce⟩
  · rintro ⟨a, b, p, ha, hb, hp, rfl, hforce⟩
    have hzG : EqTriple a b p ∈ EqForcingGraph ℙ (eqDomain ℙ N) :=
      (mem_eqForcingGraph_eqDomain ℙ N).mpr
        ⟨a, b, p, hUN ha, hVN hb, hp, rfl, hforce⟩
    have hzA : EqTriple a b p ∈ eqDomain ℙ N :=
      (mem_eqDomain ℙ N).mpr ⟨a, b, p, hUN ha, hVN hb, hp, rfl⟩
    exact ⟨hzA, a, b, p, ha, hb, hp, rfl, hzG⟩

/-- The least internal transitive closure of the pair `⟨U,V⟩`. -/
noncomputable def tcPair {M : ZFCTransModel.{u}} (U V : M.carrier) : M.carrier :=
  let hpair : ZFSet.pair U.1 V.1 ∈ M.carrier := kuratowskiPair_mem M U.2 V.2
  ⟨InternalNames.internalTransitiveClosure M (ZFSet.pair U.1 V.1) hpair,
    InternalNames.internalTransitiveClosure_carrier M (ZFSet.pair U.1 V.1) hpair⟩

/-- Transitivity of `tcPair`. -/
theorem tcPair_transitive {M : ZFCTransModel.{u}} (U V : M.carrier) :
    (tcPair U V).1.IsTransitive := by
  let hpair : ZFSet.pair U.1 V.1 ∈ M.carrier := kuratowskiPair_mem M U.2 V.2
  exact InternalNames.isTransitive_internalTransitiveClosure M (ZFSet.pair U.1 V.1) hpair

/-- `tcPair` contains all elements of `U`. -/
theorem mem_tcPair_left {M : ZFCTransModel.{u}} {U V : M.carrier}
    {a : ZFSet.{u}} (ha : a ∈ U.1) : a ∈ (tcPair U V).1 := by
  let hpair : ZFSet.pair U.1 V.1 ∈ M.carrier := kuratowskiPair_mem M U.2 V.2
  have hroot : ZFSet.pair U.1 V.1 ∈ (tcPair U V).1 :=
    InternalNames.mem_internalTransitiveClosure M (ZFSet.pair U.1 V.1) hpair
  have hset : ({U.1, V.1} : ZFSet.{u}) ∈ (tcPair U V).1 :=
    (tcPair_transitive U V).mem_trans (by simp [ZFSet.pair]) hroot
  have hU : U.1 ∈ (tcPair U V).1 :=
    (tcPair_transitive U V).mem_trans (by simp) hset
  exact (tcPair_transitive U V).mem_trans ha hU

/-- `tcPair` contains all elements of `V`. -/
theorem mem_tcPair_right {M : ZFCTransModel.{u}} {U V : M.carrier}
    {b : ZFSet.{u}} (hb : b ∈ V.1) : b ∈ (tcPair U V).1 := by
  let hpair : ZFSet.pair U.1 V.1 ∈ M.carrier := kuratowskiPair_mem M U.2 V.2
  have hroot : ZFSet.pair U.1 V.1 ∈ (tcPair U V).1 :=
    InternalNames.mem_internalTransitiveClosure M (ZFSet.pair U.1 V.1) hpair
  have hset : ({U.1, V.1} : ZFSet.{u}) ∈ (tcPair U V).1 :=
    (tcPair_transitive U V).mem_trans (by simp [ZFSet.pair]) hroot
  have hV : V.1 ∈ (tcPair U V).1 :=
    (tcPair_transitive U V).mem_trans (by simp) hset
  exact (tcPair_transitive U V).mem_trans hb hV

/-- Canonical uniform equality-forcing graph on arbitrary internal `U,V`. -/
noncomputable def uniformForcesEqGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : ZFSet.{u} :=
  uniformEqGraph ℙ U V (tcPair U V)

/-- The canonical uniform graph is internal. -/
theorem uniformForcesEqGraph_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : uniformForcesEqGraph ℙ U V ∈ M.carrier :=
  uniformEqGraph_mem ℙ U V (tcPair U V) (tcPair_transitive U V)

/-- Exact specification of the canonical uniform graph. -/
theorem mem_uniformForcesEqGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {U V : M.carrier} {z : ZFSet.{u}} :
    z ∈ uniformForcesEqGraph ℙ U V ↔ ∃ a b p : ZFSet.{u},
      a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesEq ℙ p a b := by
  apply mem_uniformEqGraph ℙ (fun a ha => mem_tcPair_left ha)
    (fun b hb => mem_tcPair_right hb)

end PositiveTriples
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveTriples.uniformEqGraph_mem
#print axioms ZFCForcingHL.PositiveTriples.mem_uniformEqGraph
#print axioms ZFCForcingHL.PositiveTriples.uniformForcesEqGraph_mem
#print axioms ZFCForcingHL.PositiveTriples.mem_uniformForcesEqGraph

namespace ZFCForcingHL
namespace PositiveMem

open FirstOrder
open SetFormula
open PositiveInternal
open PositiveTriples

universe u

/-- Internal semantics of the membership-forcing step, with equality forcing
read from the graph `E`. -/
def ForcesMemStepInternal {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E a b p : ZFSet.{u}) : Prop :=
  ∀ q : M.carrier, q.1 ∈ ℙ.P → ℙ.le q.1 p →
    ∃ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ b ∧
      ∃ r : M.carrier, r.1 ∈ ℙ.P ∧ ℙ.le r.1 q.1 ∧ ℙ.le r.1 q'.1 ∧
        EqTriple a σ'.1 r.1 ∈ E

/-- The existential witness block, in context `[a,b,p,q,σ',q',r]`. -/
def memWitness : setLanguage.BoundedFormula (Fin 3) 7 :=
  Architecture.pairMem (bvar 4) (bvar 5) (bvar 1) ⊓
    (mem (bvar 6) (param 0) ⊓
      (Architecture.pairMem (bvar 6) (bvar 3) (param 1) ⊓
        (Architecture.pairMem (bvar 6) (bvar 5) (param 1) ⊓
          nodeMem (bvar 0) (bvar 4) (bvar 6) (param 2))))

/-- The membership step before the final universal quantifier. Parameters
are `P,L,E`; bounded variables are `a,b,p,q`. -/
def memCore : setLanguage.BoundedFormula (Fin 3) 4 :=
  (mem (bvar 3) (param 0)).imp
    ((Architecture.pairMem (bvar 3) (bvar 2) (param 1)).imp memWitness.ex.ex.ex)

/-- A bounded formula for one membership-forcing step. -/
def memStep : setLanguage.BoundedFormula (Fin 3) 3 :=
  memCore.all

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
/-- Exact realization semantics of the bounded membership step. -/
theorem realize_memStep (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (E a b p : M.carrier) :
    TernaryRealize M.carrier memStep
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, E] a b p ↔
      ForcesMemStepInternal ℙ E.1 a.1 b.1 p.1 := by
  unfold TernaryRealize ForcesMemStepInternal
  let _ := carrierStructure M.carrier
  simp [memStep, memCore, memWitness,
    Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_nodeMem M.transitive M.pair_mem, EqTriple]

/-- Ambient membership step with equality forcing read from `E`. -/
def ForcesMemGraphStep {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E a b p : ZFSet.{u}) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
    ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ b ∧
      ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ ℙ.le r q' ∧
        EqTriple a σ' r ∈ E

/-- Internal and ambient quantification agree for the membership step. -/
theorem forcesMemStepInternal_iff {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E : ZFSet.{u}) {a b : ZFSet.{u}} (_ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (p : ZFSet.{u}) :
    ForcesMemStepInternal ℙ E a b p ↔ ForcesMemGraphStep ℙ E a b p := by
  constructor
  · intro h q hqP hqp
    obtain ⟨σ', q', hσ'q', r, hrP, hrq, hrq', hE⟩ :=
      h ⟨q, ℙ.mem_carrier hqP⟩ hqP hqp
    exact ⟨σ'.1, q'.1, hσ'q', r.1, hrP, hrq, hrq', hE⟩
  · intro h q hqP hqp
    obtain ⟨σ', q', hσ'q', r, hrP, hrq, hrq', hE⟩ := h q.1 hqP hqp
    have hσ' := mem_carrier_of_pair_mem hb hσ'q'
    exact ⟨⟨σ', hσ'.1⟩, ⟨q', hσ'.2⟩, hσ'q', ⟨r, ℙ.mem_carrier hrP⟩,
      hrP, hrq, hrq', hE⟩

/-- Reindex the membership step into the positive-fixed-point context. -/
def memTripleStepMap : Fin 3 → PositiveInternal.Vars (Fin 3) ⊕ Fin 0 :=
  ![Sum.inl (Sum.inl (0 : Fin 3)),
    Sum.inl (Sum.inl (1 : Fin 3)),
    Sum.inl (Sum.inl (2 : Fin 3))]

/-- The membership step before adding its encoded triple. -/
def memTripleBase : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 3)) 3 :=
  memStep.relabel memTripleStepMap

/-- The membership step in context `[w,a,b,p]`. -/
def memTripleBody : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 3)) 4 :=
  memTripleBase.liftAt 1 0

/-- Positive one-step membership for triples `⟨⟨a,b⟩,p⟩`. The special
relation variable does not occur in this formula. -/
def memTripleStep : setLanguage.BoundedFormula (PositiveInternal.Vars (Fin 3)) 0 :=
  (isKPair (bvar (0 : Fin 4)) (bvar 1) (bvar 2) ⊓
    (isKPair (param (Sum.inr (0 : Fin 3))) (bvar 0) (bvar 3) ⊓
      (mem (bvar 3) (param (Sum.inl (0 : Fin 3))) ⊓ memTripleBody))).ex.ex.ex.ex

/-- The three static parameters `P,L,E`. -/
def memStaticParams {M : ZFCTransModel.{u}} (params : Fin (3 + 3) → M.carrier) :
    Fin 3 → M.carrier :=
  fun i => finParams params (Sum.inl i)

/-- Reindexing preserves the exact membership-step semantics. -/
theorem realize_memTripleBody (M : ZFCTransModel.{u})
    (params : Fin (3 + 3) → M.carrier) (z R w a b p : M.carrier) :
    let _ := carrierStructure M.carrier
    memTripleBody.Realize (stepEval (finParams params) z R) ![w, a, b, p] ↔
      TernaryRealize M.carrier memStep (memStaticParams params) a b p := by
  let _ := carrierStructure M.carrier
  change memTripleBody.Realize (stepEval (finParams params) z R) ![w, a, b, p] ↔
    memStep.Realize (memStaticParams params) ![a, b, p]
  rw [memTripleBody, FirstOrder.Language.BoundedFormula.realize_liftAt_one
    (Nat.zero_le 3)]
  have hxs : (![w, a, b, p] ∘ fun i : Fin 3 =>
      if (i : ℕ) < 0 then Fin.castSucc i else i.succ) = ![a, b, p] := by
    funext i
    fin_cases i <;> rfl
  rw [hxs, memTripleBase, FirstOrder.Language.BoundedFormula.realize_relabel]
  have heval :
      (Sum.elim (stepEval (finParams params) z R) (![a, b, p] ∘ Fin.castAdd 3) ∘
        memTripleStepMap) = memStaticParams params := by
    funext i
    fin_cases i <;> rfl
  have hbound : (![a, b, p] ∘ Fin.natAdd 0) = ![a, b, p] := by
    funext i
    fin_cases i <;> rfl
  rw [heval, hbound]

/-- Exact semantics of the positive graph-of-triples membership step. -/
theorem stepSat_memTripleStep (M : ZFCTransModel.{u})
    (params : Fin (3 + 3) → M.carrier) (z R : M.carrier) :
    StepSat memTripleStep (finParams params) z R ↔
      ∃ w a b p : M.carrier,
        w.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 ∧
        p.1 ∈ (memStaticParams params 0).1 ∧
        TernaryRealize M.carrier memStep (memStaticParams params) a b p := by
  let _ := carrierStructure M.carrier
  change memTripleStep.Realize (stepEval (finParams params) z R) ![] ↔ _
  simp only [memTripleStep, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_param]
  have h4 : ∀ w a b p : M.carrier,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![] w) a) b) p = ![w, a, b, p] := by
    intro w a b p
    funext i
    fin_cases i <;> rfl
  simp_rw [h4, realize_memTripleBody]
  simp only [realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
    (hpair := M.pair_mem), SetFormula.realize_bvar, SetFormula.realize_param]
  rfl

/-- Parameters `P,L,E`, dummy output/relation, and bounding set `A`. -/
def memParams {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E A : M.carrier) : Fin (3 + 3) → M.carrier :=
  Sum.elim ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, E] ![A, A, A] ∘
    finSumFinEquiv.symm

@[simp] theorem memStaticParams_zero {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (E A : M.carrier) :
    memStaticParams (memParams ℙ E A) 0 = ⟨ℙ.P, ℙ.P_mem⟩ := by
  rfl

@[simp] theorem memStaticParams_one {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (E A : M.carrier) :
    memStaticParams (memParams ℙ E A) 1 = ⟨ℙ.leGraph, ℙ.leGraph_mem⟩ := by
  rfl

@[simp] theorem memStaticParams_two {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (E A : M.carrier) :
    memStaticParams (memParams ℙ E A) 2 = E := by
  rfl

/-- The forcing specialization of the positive membership step. -/
theorem stepSat_memTripleStep_forcing {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E A z R : M.carrier) :
    StepSat memTripleStep (finParams (memParams ℙ E A)) z R ↔
      ∃ w a b p : M.carrier,
        w.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 ∧ p.1 ∈ ℙ.P ∧
        ForcesMemStepInternal ℙ E.1 a.1 b.1 p.1 := by
  rw [stepSat_memTripleStep]
  simp only [memStaticParams_zero]
  apply exists_congr
  intro w
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply exists_congr
  intro p
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => by
    have hparams : memStaticParams (memParams ℙ E A) =
        ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, E] := by
      funext i
      fin_cases i <;> rfl
    rw [hparams]
    exact realize_memStep M ℙ E a b p

/-- Ambient one-step predicate. There is deliberately no recursive graph
argument. -/
def MemTripleStepPred {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E z : ZFSet.{u}) : Prop :=
  ∃ a b p : ZFSet.{u}, z = EqTriple a b p ∧ p ∈ ℙ.P ∧
    ForcesMemGraphStep ℙ E a b p

/-- The corresponding constant separated one-step operator. -/
noncomputable def MemTripleStepSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (MemTripleStepPred ℙ E) A

/-- The generic internal step agrees with the ambient constant step for every
candidate relation `R`. -/
theorem stepSet_eq_memTripleStepSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E A R : M.carrier) :
    stepSet M memTripleStep (memParams ℙ E A) R = MemTripleStepSet ℙ E.1 A.1 := by
  apply ZFSet.ext
  intro z
  rw [mem_stepSet, MemTripleStepSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzA, hzM, hstep⟩
    obtain ⟨w, a, b, p, hw, hz, hpP, hstep⟩ :=
      (stepSat_memTripleStep_forcing ℙ E A ⟨z, hzM⟩ R).mp hstep
    refine ⟨hzA, a.1, b.1, p.1, ?_, hpP, ?_⟩
    · change z = ZFSet.pair w.1 p.1 at hz
      rw [hz, hw]
      rfl
    · exact (forcesMemStepInternal_iff ℙ E.1 a.2 b.2 p.1).mp hstep
  · rintro ⟨hzA, a, b, p, hz, hpP, hstep⟩
    have hzM : z ∈ M.carrier := M.transitive A.2 hzA
    have hwp : ZFSet.pair a b ∈ M.carrier ∧ p ∈ M.carrier := by
      apply carrier_components_of_pair (x := ZFSet.pair a b) (y := p) (z := z)
      · exact hz
      · exact hzM
    have hab : a ∈ M.carrier ∧ b ∈ M.carrier :=
      carrier_components_of_pair (x := a) (y := b) (z := ZFSet.pair a b) rfl hwp.1
    let w : M.carrier := ⟨ZFSet.pair a b, hwp.1⟩
    refine ⟨hzA, hzM, (stepSat_memTripleStep_forcing ℙ E A ⟨z, hzM⟩ R).mpr
      ⟨w, ⟨a, hab.1⟩, ⟨b, hab.2⟩, ⟨p, hwp.2⟩, rfl, hz, hpP, ?_⟩⟩
    exact (forcesMemStepInternal_iff ℙ E.1 hab.1 hab.2 p).mpr hstep

/-- Monotonicity is immediate because the step is constant. -/
theorem stepSet_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (E A R S : M.carrier) (_hRS : R.1 ⊆ S.1) :
    stepSet M memTripleStep (memParams ℙ E A) R ⊆
      stepSet M memTripleStep (memParams ℙ E A) S := by
  rw [stepSet_eq_memTripleStepSet, stepSet_eq_memTripleStepSet]

/-- The positive greatest fixed point is the unique fixed point of the
constant membership step. -/
theorem internalGreatestFixedPoint_memTripleStep {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (E A : M.carrier) :
    internalGreatestFixedPoint M memTripleStep (memParams ℙ E A) =
      MemTripleStepSet ℙ E.1 A.1 := by
  have h := internalGreatestFixedPoint_eq_stepSet M memTripleStep (memParams ℙ E A)
    (fun R S hRS => stepSet_mono ℙ E A R S hRS)
  exact h.trans (stepSet_eq_memTripleStepSet ℙ E A _)

/-- Every internal fixed point of the constant step is the canonical greatest
fixed point. -/
theorem eq_internalGreatestFixedPoint_of_fixed {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (E A F : M.carrier)
    (hF : F.1 = stepSet M memTripleStep (memParams ℙ E A) F) :
    F.1 = internalGreatestFixedPoint M memTripleStep (memParams ℙ E A) := by
  rw [hF, stepSet_eq_memTripleStepSet, internalGreatestFixedPoint_memTripleStep]

end PositiveMem
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveMem.realize_memStep
#print axioms ZFCForcingHL.PositiveMem.stepSet_eq_memTripleStepSet
#print axioms ZFCForcingHL.PositiveMem.internalGreatestFixedPoint_memTripleStep
#print axioms ZFCForcingHL.PositiveMem.eq_internalGreatestFixedPoint_of_fixed


namespace ZFCForcingHL
namespace PositiveMem

open FirstOrder
open SetFormula
open PositiveInternal
open PositiveTriples

universe u

/-- The intended graph of membership forcing on a prescribed domain. -/
noncomputable def MemForcingGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b p : ZFSet.{u},
    z = EqTriple a b p ∧ p ∈ ℙ.P ∧ forcesMem ℙ p a b) A

/-- Exact membership specification over a product domain. -/
theorem mem_memForcingGraph_eqDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) {z : ZFSet.{u}} :
    z ∈ MemForcingGraph ℙ (eqDomain ℙ N) ↔ ∃ a b p : ZFSet.{u},
      a ∈ N.1 ∧ b ∈ N.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesMem ℙ p a b := by
  rw [MemForcingGraph, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzA, a, b, p, rfl, hpP, hforce⟩
    obtain ⟨a', b', p', ha, hb, hp, heq⟩ := (mem_eqDomain ℙ N).mp hzA
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact ⟨a, b, p, ha, hb, hpP, rfl, hforce⟩
  · rintro ⟨a, b, p, ha, hb, hpP, rfl, hforce⟩
    exact ⟨(mem_eqDomain ℙ N).mpr ⟨a, b, p, ha, hb, hpP, rfl⟩,
      a, b, p, rfl, hpP, hforce⟩

/-- A convenient pointwise form of the equality-graph specification. -/
theorem mem_eqForcingGraph_eqDomain_of_mem {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (N : M.carrier) {a b p : ZFSet.{u}}
    (ha : a ∈ N.1) (hb : b ∈ N.1) (hp : p ∈ ℙ.P) :
    EqTriple a b p ∈ EqForcingGraph ℙ (eqDomain ℙ N) ↔ forcesEq ℙ p a b := by
  rw [mem_eqForcingGraph_eqDomain]
  constructor
  · rintro ⟨a', b', p', _, _, _, heq, hforce⟩
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact hforce
  · intro hforce
    exact ⟨a, b, p, ha, hb, hp, rfl, hforce⟩

/-- On a transitive domain the graph-based step is exactly `forcesMem`.
Transitivity is needed for the first component `σ'` of a pair in `b`. -/
theorem forcesMemGraphStep_eqDomain_iff {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) (hN : N.1.IsTransitive) {a b : ZFSet.{u}}
    (ha : a ∈ N.1) (hb : b ∈ N.1) (p : ZFSet.{u}) :
    ForcesMemGraphStep ℙ (EqForcingGraph ℙ (eqDomain ℙ N)) a b p ↔
      forcesMem ℙ p a b := by
  rw [forcesMem_def]
  constructor
  · intro h q hqP hqp
    obtain ⟨σ', q', hσ'q', r, hrP, hrq, hrq', hE⟩ := h q hqP hqp
    have hσ'N : σ' ∈ N.1 := namePred_mem_of_transitive hN hb ⟨q', hσ'q'⟩
    exact ⟨σ', q', hσ'q', r, hrP, hrq, hrq',
      (mem_eqForcingGraph_eqDomain_of_mem ℙ N ha hσ'N hrP).mp hE⟩
  · intro h q hqP hqp
    obtain ⟨σ', q', hσ'q', r, hrP, hrq, hrq', hforce⟩ := h q hqP hqp
    have hσ'N : σ' ∈ N.1 := namePred_mem_of_transitive hN hb ⟨q', hσ'q'⟩
    exact ⟨σ', q', hσ'q', r, hrP, hrq, hrq',
      (mem_eqForcingGraph_eqDomain_of_mem ℙ N ha hσ'N hrP).mpr hforce⟩

/-- The intended graph is the unique fixed point of the constant step. -/
theorem memForcingGraph_eq_step {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) (hN : N.1.IsTransitive) :
    MemForcingGraph ℙ (eqDomain ℙ N) =
      MemTripleStepSet ℙ (EqForcingGraph ℙ (eqDomain ℙ N)) (eqDomain ℙ N) := by
  apply ZFSet.ext
  intro z
  rw [MemForcingGraph, ZFSet.mem_sep, MemTripleStepSet, ZFSet.mem_sep]
  apply and_congr_right
  intro hzA
  obtain ⟨a, b, p, ha, hb, hp, hz⟩ := (mem_eqDomain ℙ N).mp hzA
  subst z
  constructor
  · rintro ⟨a', b', p', heq, hp', hforce⟩
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact ⟨a, b, p, rfl, hp',
      (forcesMemGraphStep_eqDomain_iff ℙ N hN ha hb p).mpr hforce⟩
  · rintro ⟨a', b', p', heq, hp', hstep⟩
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact ⟨a, b, p, rfl, hp',
      (forcesMemGraphStep_eqDomain_iff ℙ N hN ha hb p).mp hstep⟩

/-- The product domain as an internal set. -/
noncomputable def eqDomainCarrier {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) : M.carrier :=
  ⟨eqDomain ℙ N, by
    rw [eqDomain]
    exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem⟩

/-- The equality-forcing graph as an internal parameter. -/
noncomputable def eqGraphCarrier {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) (hN : N.1.IsTransitive) : M.carrier :=
  ⟨EqForcingGraph ℙ (eqDomain ℙ N), eqForcingGraph_eqDomain_mem ℙ N hN⟩

/-- The positive greatest fixed point is exactly membership forcing on the
transitive product domain. -/
theorem internalGreatestFixedPoint_memForcingGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (N : M.carrier) (hN : N.1.IsTransitive) :
    internalGreatestFixedPoint M memTripleStep
      (memParams ℙ (eqGraphCarrier ℙ N hN) (eqDomainCarrier ℙ N)) =
        MemForcingGraph ℙ (eqDomain ℙ N) := by
  calc
    _ = MemTripleStepSet ℙ (EqForcingGraph ℙ (eqDomain ℙ N)) (eqDomain ℙ N) :=
      internalGreatestFixedPoint_memTripleStep ℙ (eqGraphCarrier ℙ N hN)
        (eqDomainCarrier ℙ N)
    _ = MemForcingGraph ℙ (eqDomain ℙ N) := (memForcingGraph_eq_step ℙ N hN).symm

/-- Internality of the membership-forcing graph on every internal transitive
product domain. -/
theorem memForcingGraph_eqDomain_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (N : M.carrier) (hN : N.1.IsTransitive) :
    MemForcingGraph ℙ (eqDomain ℙ N) ∈ M.carrier := by
  rw [← internalGreatestFixedPoint_memForcingGraph ℙ N hN]
  exact internalGreatestFixedPoint_mem M memTripleStep _

end PositiveMem
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveMem.forcesMemGraphStep_eqDomain_iff
#print axioms ZFCForcingHL.PositiveMem.memForcingGraph_eq_step
#print axioms ZFCForcingHL.PositiveMem.internalGreatestFixedPoint_memForcingGraph
#print axioms ZFCForcingHL.PositiveMem.memForcingGraph_eqDomain_mem


namespace ZFCForcingHL
namespace PositiveMem

open FirstOrder
open SetFormula
open PositiveInternal
open PositiveTriples

universe u

/-- The membership-forcing graph restricted to names in `U,V`, using the
ambient graph on `(N×N)×P`. -/
noncomputable def uniformMemGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V N : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b p : ZFSet.{u}, a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧
    z = EqTriple a b p ∧ z ∈ MemForcingGraph ℙ (eqDomain ℙ N)) (eqDomain ℙ N)

/-- The uniform selector is internal by formula separation. -/
theorem uniformMemGraph_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V N : M.carrier) (hN : N.1.IsTransitive) :
    uniformMemGraph ℙ U V N ∈ M.carrier := by
  let G : M.carrier := ⟨MemForcingGraph ℙ (eqDomain ℙ N),
    memForcingGraph_eqDomain_mem ℙ N hN⟩
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (a := eqDomain ℙ N) (by
      rw [eqDomain]
      exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem)
    _ uniformTriplePredicate ![G, U, V, ⟨ℙ.P, ℙ.P_mem⟩]
  intro z _hzA
  rw [unaryRealize_uniformTriplePredicate]
  constructor
  · rintro ⟨w, a, b, p, hw, hz, ha, hb, hp, hzG⟩
    refine ⟨a.1, b.1, p.1, ha, hb, hp, ?_, hzG⟩
    change z.1 = ZFSet.pair w.1 p.1 at hz
    rw [hz, hw]
    rfl
  · rintro ⟨a, b, p, ha, hb, hp, hz, hzG⟩
    have hab : a ∈ M.carrier ∧ b ∈ M.carrier := by
      have hzM : z.1 ∈ M.carrier := M.transitive G.2 hzG
      have hwp := carrier_components_of_pair (x := ZFSet.pair a b) (y := p) hz hzM
      exact carrier_components_of_pair (x := a) (y := b) rfl hwp.1
    have hpM : p ∈ M.carrier := by
      have hzM : z.1 ∈ M.carrier := M.transitive G.2 hzG
      exact (carrier_components_of_pair (x := ZFSet.pair a b) (y := p) hz hzM).2
    have hwM : ZFSet.pair a b ∈ M.carrier := kuratowskiPair_mem M hab.1 hab.2
    refine ⟨⟨ZFSet.pair a b, hwM⟩, ⟨a, hab.1⟩, ⟨b, hab.2⟩, ⟨p, hpM⟩,
      rfl, hz, ha, hb, hp, hzG⟩

/-- Exact specification when `U,V` are contained in `N`. -/
theorem mem_uniformMemGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {U V N : M.carrier} (hUN : U.1 ⊆ N.1) (hVN : V.1 ⊆ N.1)
    {z : ZFSet.{u}} :
    z ∈ uniformMemGraph ℙ U V N ↔ ∃ a b p : ZFSet.{u},
      a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesMem ℙ p a b := by
  rw [uniformMemGraph, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, a, b, p, ha, hb, hp, rfl, hzG⟩
    obtain ⟨a', b', p', -, -, -, heq, hforce⟩ :=
      (mem_memForcingGraph_eqDomain ℙ N).mp hzG
    obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
    exact ⟨a, b, p, ha, hb, hp, rfl, hforce⟩
  · rintro ⟨a, b, p, ha, hb, hp, rfl, hforce⟩
    have hzG : EqTriple a b p ∈ MemForcingGraph ℙ (eqDomain ℙ N) :=
      (mem_memForcingGraph_eqDomain ℙ N).mpr
        ⟨a, b, p, hUN ha, hVN hb, hp, rfl, hforce⟩
    have hzA : EqTriple a b p ∈ eqDomain ℙ N :=
      (mem_eqDomain ℙ N).mpr ⟨a, b, p, hUN ha, hVN hb, hp, rfl⟩
    exact ⟨hzA, a, b, p, ha, hb, hp, rfl, hzG⟩

/-- Canonical uniform membership-forcing graph on arbitrary internal `U,V`. -/
noncomputable def uniformForcesMemGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : ZFSet.{u} :=
  uniformMemGraph ℙ U V (tcPair U V)

/-- The canonical uniform membership-forcing graph is internal. -/
theorem uniformForcesMemGraph_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : uniformForcesMemGraph ℙ U V ∈ M.carrier :=
  uniformMemGraph_mem ℙ U V (tcPair U V) (tcPair_transitive U V)

/-- Exact specification of the canonical uniform membership-forcing graph.
In particular the `p ∈ ℙ.P` conjunct prevents vacuous triples outside `P`. -/
theorem mem_uniformForcesMemGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {U V : M.carrier} {z : ZFSet.{u}} :
    z ∈ uniformForcesMemGraph ℙ U V ↔ ∃ a b p : ZFSet.{u},
      a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesMem ℙ p a b := by
  apply mem_uniformMemGraph ℙ (fun a ha => mem_tcPair_left ha)
    (fun b hb => mem_tcPair_right hb)

/-- Non-vacuity check: a condition in any triple of the uniform graph is an
actual element of the poset. -/
theorem condition_mem_of_mem_uniformForcesMemGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) {U V : M.carrier} {a b p : ZFSet.{u}}
    (h : EqTriple a b p ∈ uniformForcesMemGraph ℙ U V) : p ∈ ℙ.P := by
  obtain ⟨a', b', p', _, _, hp, heq, _⟩ :=
    (mem_uniformForcesMemGraph ℙ).mp h
  obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
  exact hp

end PositiveMem
end ZFCForcingHL

#print axioms ZFCForcingHL.PositiveMem.uniformMemGraph_mem
#print axioms ZFCForcingHL.PositiveMem.mem_uniformMemGraph
#print axioms ZFCForcingHL.PositiveMem.uniformForcesMemGraph_mem
#print axioms ZFCForcingHL.PositiveMem.mem_uniformForcesMemGraph
#print axioms ZFCForcingHL.PositiveMem.condition_mem_of_mem_uniformForcesMemGraph

namespace IndependentForcingAudit

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.PositiveTriples
open ZFCForcingHL.PositiveInternal
open ZFCForcingTruth

universe u

/-- The definitions of atomic forcing make both relations true outside the
set of conditions.  This is the disjunct needed by an honest global `FreeRep`. -/
theorem forcesEq_of_not_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p a b : ZFSet.{u}} (hp : p ∉ ℙ.P) : forcesEq ℙ p a b := by
  rw [forcesEq_def]
  constructor
  · intro σ q _hσq r _hrP hrp _hrq
    exact False.elim (hp (ℙ.le_right hrp))
  · intro σ' q' _hσ'q' r _hrP hrp _hrq'
    exact False.elim (hp (ℙ.le_right hrp))

theorem forcesMem_of_not_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p a b : ZFSet.{u}} (hp : p ∉ ℙ.P) : forcesMem ℙ p a b := by
  intro q _hqP hqp
  exact False.elim (hp (ℙ.le_right hqp))

/-- Soundness of membership in any internal greatest fixed point.  No closure
hypothesis on the bound is needed in this direction. -/
theorem forcesEq_of_mem_gfp {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : M.carrier) {z : ZFSet.{u}}
    (hz : z ∈ internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)) :
    ∀ {a b p : ZFSet.{u}}, z = EqTriple a b p → forcesEq ℙ p a b := by
  induction z using wf_eqTripleRel.induction with
  | h z ih =>
      intro a b p rfl
      let G : ZFSet.{u} := internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)
      have hGmem : G ∈ M.carrier := internalGreatestFixedPoint_mem M eqTripleStep
        (eqParams ℙ A)
      have hGfix : G = stepSet M eqTripleStep (eqParams ℙ A) ⟨G, hGmem⟩ :=
        internalGreatestFixedPoint_eq_stepSet M eqTripleStep (eqParams ℙ A)
          (fun R S hRS => stepSet_mono ℙ A R S hRS)
      have hzstep : EqTriple a b p ∈ EqTripleStepSet ℙ A.1 G := by
        rw [← stepSet_eq_eqTripleStepSet ℙ A ⟨G, hGmem⟩, ← hGfix]
        exact hz
      rw [EqTripleStepSet, ZFSet.mem_sep] at hzstep
      obtain ⟨_hzA, a', b', p', heq, hpP, hstep⟩ := hzstep
      obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
      rw [forcesEq_def]
      constructor
      · intro σ q hσq r hrP hrp hrq
        obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
          hstep.1 σ q hσq r hrP hrp hrq
        refine ⟨σ', q', hσ'q', s, hsP, hsr, hsq', ?_⟩
        exact ih (EqTriple σ σ' s)
          ⟨σ, σ', s, a, b, p, rfl, rfl,
            Prod.Lex.left (b₁ := σ') (b₂ := b) ⟨q, hσq⟩⟩ hs rfl
      · intro σ' q' hσ'q' r hrP hrp hrq'
        obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
          hstep.2 σ' q' hσ'q' r hrP hrp hrq'
        refine ⟨σ, q, hσq, s, hsP, hsr, hsq, ?_⟩
        exact ih (EqTriple σ σ' s)
          ⟨σ, σ', s, a, b, p, rfl, rfl,
            Prod.Lex.left (b₁ := σ') (b₂ := b) ⟨q, hσq⟩⟩ hs rfl

/-- Completeness: every true internal equality-forcing triple occurs in the
internal greatest fixed point on an explicitly constructed closed bound. -/
theorem mem_gfp_of_forcesEq {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p a b : M.carrier) (hp : p.1 ∈ ℙ.P) (hforce : forcesEq ℙ p.1 a.1 b.1) :
    ∃ A : M.carrier,
      EqTriple a.1 b.1 p.1 ∈
        internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) := by
  let U : M.carrier := ⟨{a.1}, singleton_mem M a.2⟩
  let V : M.carrier := ⟨{b.1}, singleton_mem M b.2⟩
  let N : M.carrier := tcPair U V
  let A : M.carrier := ⟨eqDomain ℙ N, by
    rw [eqDomain]
    exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem⟩
  have haU : a.1 ∈ U.1 := by simp [U]
  have hbV : b.1 ∈ V.1 := by simp [V]
  have haN : a.1 ∈ N.1 := mem_tcPair_left haU
  have hbN : b.1 ∈ N.1 := mem_tcPair_right hbV
  have hzA : EqTriple a.1 b.1 p.1 ∈ A.1 :=
    (mem_eqDomain ℙ N).mpr ⟨a.1, b.1, p.1, haN, hbN, hp, rfl⟩
  have hzGraph : EqTriple a.1 b.1 p.1 ∈ EqForcingGraph ℙ A.1 := by
    rw [EqForcingGraph, ZFSet.mem_sep]
    exact ⟨hzA, a.1, b.1, p.1, rfl, hp, hforce⟩
  refine ⟨A, ?_⟩
  exact (mem_internalGreatestFixedPoint_eqForcingGraph ℙ A
    (eqTripleClosed_eqDomain ℙ N (tcPair_transitive U V)) _).mpr hzGraph

/-- Soundness of the direct membership step when its equality graph is any
internal equality greatest fixed point.  In particular, no transitivity or
closure assumption on `A` is needed in this direction. -/
theorem forcesMem_of_graphStep_gfp {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : M.carrier) {a b p : ZFSet.{u}}
    (h : PositiveMem.ForcesMemGraphStep ℙ
      (internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)) a b p) :
    forcesMem ℙ p a b := by
  rw [forcesMem_def]
  intro q hqP hqp
  obtain ⟨σ', q', hσ'q', r, hrP, hrq, hrq', hE⟩ := h q hqP hqp
  exact ⟨σ', q', hσ'q', r, hrP, hrq, hrq', forcesEq_of_mem_gfp ℙ A hE rfl⟩

/-- Completeness of the same direct step on a closed product domain. -/
theorem graphStep_gfp_of_forcesMem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p a b : M.carrier) (hforce : forcesMem ℙ p.1 a.1 b.1) :
    ∃ A : M.carrier, PositiveMem.ForcesMemGraphStep ℙ
      (internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)) a.1 b.1 p.1 := by
  let U : M.carrier := ⟨{a.1}, singleton_mem M a.2⟩
  let V : M.carrier := ⟨{b.1}, singleton_mem M b.2⟩
  let N : M.carrier := tcPair U V
  let A : M.carrier := ⟨eqDomain ℙ N, by
    rw [eqDomain]
    exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem⟩
  have haN : a.1 ∈ N.1 := mem_tcPair_left (by simp [U])
  have hbN : b.1 ∈ N.1 := mem_tcPair_right (by simp [V])
  have hclosed : EqTripleClosed ℙ A.1 :=
    eqTripleClosed_eqDomain ℙ N (tcPair_transitive U V)
  have hEq : internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) =
      EqForcingGraph ℙ A.1 := by
    apply ZFSet.ext
    intro z
    exact mem_internalGreatestFixedPoint_eqForcingGraph ℙ A hclosed z
  refine ⟨A, ?_⟩
  rw [hEq]
  exact (PositiveMem.forcesMemGraphStep_eqDomain_iff ℙ N
    (tcPair_transitive U V) haN hbN p.1).mpr hforce

/-- Relabel the greatest-fixed-point formula to the context `[A,z]`.
The two ordinary parameters are `P,L`; all three special parameters are `A`
(the first two are dummies in `eqParams`). -/
def gfpBoundMap : PositiveInternal.Vars (Fin 2) → (Fin 2 ⊕ Fin 3) ⊕ Fin 1
  | .inl i => .inl (.inl i)
  | .inr _ => .inr 0

/-- `greatestFixedPointFormula` with bound variables `[A,z]`. -/
def gfpMemberFormula : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 2 :=
  (greatestFixedPointFormula eqTripleStep).relabel gfpBoundMap

/-- In context `[A,z,w]`, say `w = ⟨a,b⟩` and `z = ⟨w,p⟩`. -/
def tripleBody : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 3 :=
  SetFormula.isKPair (SetFormula.bvar 2)
      (SetFormula.param (.inr 1)) (SetFormula.param (.inr 2)) ⊓
    SetFormula.isKPair (SetFormula.bvar 1)
      (SetFormula.bvar 2) (SetFormula.param (.inr 0))

/-- In context `[A,z]`, identify `z` with the forcing triple `(a,b,p)`. -/
def tripleFormula : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 2 :=
  tripleBody.ex

/-- Existence of an internal bound whose greatest fixed point contains the
forcing triple. -/
def atomicPositiveFormula : FreeFormula 2 3 :=
  (tripleFormula ⊓ gfpMemberFormula).ex.ex

/-- The condition is outside `P` (the first ordinary parameter). -/
def outsideConditionFormula : FreeFormula 2 3 :=
  (SetFormula.mem (SetFormula.param (.inr 0))
    (SetFormula.param (.inl 0))).not

/-- A global formula for equality forcing, including the vacuously true case
outside the poset. -/
def eqFreeFormula : FreeFormula 2 3 :=
  outsideConditionFormula ⊔ atomicPositiveFormula

/-- Static parameters used by `eqFreeFormula`. -/
def eqStaticParams {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    Fin 2 → M.carrier :=
  ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]

theorem realize_gfpMemberFormula {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (args : Fin 3 → M.carrier) (A z : M.carrier) :
    let _ := carrierStructure M.carrier
    gfpMemberFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔
      z.1 ∈ internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) := by
  let _ := carrierStructure M.carrier
  change (gfpMemberFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔ _)
  rw [gfpMemberFormula, FirstOrder.Language.BoundedFormula.realize_relabel]
  have hxs : (![A, z] ∘ Fin.natAdd 1) = ![z] := by
    funext i
    fin_cases i
    rfl
  rw [hxs]
  have heval :
      Sum.elim (Sum.elim (eqStaticParams ℙ) args)
          (![A, z] ∘ Fin.castAdd 1) ∘ gfpBoundMap =
        finParams (eqParams ℙ A) := by
    funext a
    cases a with
    | inl i => fin_cases i <;> rfl
    | inr j => fin_cases j <;> rfl
  rw [heval]
  exact (unaryRealize_greatestFixedPointFormula M.transitive eqTripleStep
    (finParams (eqParams ℙ A)) z).trans
      (mem_internalGreatestFixedPoint eqTripleStep (eqParams ℙ A)).symm

theorem realize_tripleFormula {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (args : Fin 3 → M.carrier) (A z : M.carrier) :
    let _ := carrierStructure M.carrier
    tripleFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔
      z.1 = EqTriple (args 1).1 (args 2).1 (args 0).1 := by
  let _ := carrierStructure M.carrier
  simp only [tripleFormula, tripleBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, snoc_double,
    SetFormula.realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
      (hpair := M.pair_mem), SetFormula.realize_bvar, SetFormula.realize_param]
  constructor
  · rintro ⟨w, hw, hz⟩
    change w.1 = ZFSet.pair (args 1).1 (args 2).1 at hw
    change z.1 = ZFSet.pair w.1 (args 0).1 at hz
    rw [hz, hw]
    rfl
  · intro hz
    refine ⟨⟨ZFSet.pair (args 1).1 (args 2).1,
      kuratowskiPair_mem M (args 1).2 (args 2).2⟩, rfl, ?_⟩
    change z.1 = ZFSet.pair (ZFSet.pair (args 1).1 (args 2).1) (args 0).1
    exact hz

theorem freeRealize_atomicPositiveFormula {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (args : Fin 3 → M.carrier) :
    FreeRealize atomicPositiveFormula (eqStaticParams ℙ) args ↔
      ∃ A : M.carrier,
        EqTriple (args 1).1 (args 2).1 (args 0).1 ∈
          internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) := by
  let _ := carrierStructure M.carrier
  change ((tripleFormula ⊓ gfpMemberFormula).ex.ex).Realize
    (Sum.elim (eqStaticParams ℙ) args) ![] ↔ _
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  have h1 : ∀ A : M.carrier,
      Fin.snoc (![] : Fin 0 → M.carrier) A = ![A] := by
    intro A
    funext i
    fin_cases i
    rfl
  simp_rw [h1, snoc_single]
  apply exists_congr
  intro A
  constructor
  · rintro ⟨z, hz⟩
    have ht : tripleFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔
        z.1 = EqTriple (args 1).1 (args 2).1 (args 0).1 :=
      realize_tripleFormula ℙ args A z
    have hg : gfpMemberFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔
        z.1 ∈ internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) :=
      realize_gfpMemberFormula ℙ args A z
    rw [ht, hg] at hz
    obtain ⟨hzeq, hz⟩ := hz
    rwa [hzeq] at hz
  · intro hz
    let z : M.carrier := ⟨EqTriple (args 1).1 (args 2).1 (args 0).1,
      kuratowskiPair_mem M (kuratowskiPair_mem M (args 1).2 (args 2).2) (args 0).2⟩
    refine ⟨z, ?_⟩
    have ht : tripleFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔
        z.1 = EqTriple (args 1).1 (args 2).1 (args 0).1 :=
      realize_tripleFormula ℙ args A z
    have hg : gfpMemberFormula.Realize (Sum.elim (eqStaticParams ℙ) args) ![A, z] ↔
        z.1 ∈ internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) :=
      realize_gfpMemberFormula ℙ args A z
    rw [ht, hg]
    exact ⟨rfl, hz⟩

theorem freeRealize_eqFreeFormula {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (args : Fin 3 → M.carrier) :
    FreeRealize (eqFreeFormula) (eqStaticParams ℙ) args ↔
      ((args 0).1 ∉ ℙ.P ∨ ∃ A : M.carrier,
        EqTriple (args 1).1 (args 2).1 (args 0).1 ∈
          internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)) := by
  let _ := carrierStructure M.carrier
  change (outsideConditionFormula ⊔ atomicPositiveFormula).Realize
    (Sum.elim (eqStaticParams ℙ) args) ![] ↔ _
  rw [FirstOrder.Language.BoundedFormula.realize_sup]
  change (((args 0).1 ∉ ℙ.P) ∨
    FreeRealize atomicPositiveFormula (eqStaticParams ℙ) args) ↔ _
  rw [freeRealize_atomicPositiveFormula]

/-- The acquired positive equality graph yields a genuine global `FreeRep`.
There is no genericity, Truth, `NameClosed`, Choice, or uniformity premise. -/
noncomputable def forcesEqFreeRep {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1) where
  m := 2
  formula := eqFreeFormula
  params := eqStaticParams ℙ
  spec := by
    intro args
    rw [freeRealize_eqFreeFormula]
    by_cases hp : (args 0).1 ∈ ℙ.P
    · constructor
      · rintro (hpnot | ⟨A, hA⟩)
        · exact False.elim (hpnot hp)
        · exact forcesEq_of_mem_gfp ℙ A hA rfl
      · intro hforce
        exact Or.inr (mem_gfp_of_forcesEq ℙ (args 0) (args 1) (args 2) hp hforce)
    · exact iff_of_true (Or.inl hp) (forcesEq_of_not_mem ℙ hp)

#print axioms IndependentForcingAudit.forcesEq_of_not_mem
#print axioms IndependentForcingAudit.forcesMem_of_not_mem
#print axioms IndependentForcingAudit.forcesEq_of_mem_gfp
#print axioms IndependentForcingAudit.mem_gfp_of_forcesEq
#print axioms IndependentForcingAudit.forcesMem_of_graphStep_gfp
#print axioms IndependentForcingAudit.graphStep_gfp_of_forcesMem
#print axioms IndependentForcingAudit.realize_gfpMemberFormula
#print axioms IndependentForcingAudit.realize_tripleFormula
#print axioms IndependentForcingAudit.freeRealize_atomicPositiveFormula
#print axioms IndependentForcingAudit.freeRealize_eqFreeFormula
#print axioms IndependentForcingAudit.forcesEqFreeRep

end IndependentForcingAudit

set_option maxHeartbeats 800000

set_option maxRecDepth 3000

namespace ZFCForcingHL.PositiveTriples.DirectMem

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingTheorem
open ZFCForcingTruth

universe u

/-- The direct membership-forcing clause, with equality forcing read from the
graph parameter `G = ⟨P,L,G⟩`.  Bounded variables are `a,b,p`. -/
def forcesMemGraphCore : setLanguage.BoundedFormula (Fin 3) 3 :=
  ((mem (bvar 3) (param 0)).imp
    ((Architecture.pairMem (bvar 3) (bvar 2) (param 1)).imp
      (show setLanguage.BoundedFormula (Fin 3) 7 from
        (Architecture.pairMem (bvar 4) (bvar 5) (bvar 1) ⊓
          (mem (bvar 6) (param 0) ⊓
            (Architecture.pairMem (bvar 6) (bvar 3) (param 1) ⊓
              (Architecture.pairMem (bvar 6) (bvar 5) (param 1) ⊓
                nodeMem (bvar 0) (bvar 4) (bvar 6) (param 2)))))).ex.ex.ex)).all

/-- Exact internal semantics of the direct clause. -/
theorem realize_forcesMemGraphCore (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (G a b p : M.carrier) :
    TernaryRealize M.carrier forcesMemGraphCore
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, G] a b p ↔
      ∀ q : M.carrier, q.1 ∈ ℙ.P → ℙ.le q.1 p.1 →
        ∃ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ b.1 ∧
          ∃ r : M.carrier, r.1 ∈ ℙ.P ∧ ℙ.le r.1 q.1 ∧ ℙ.le r.1 q'.1 ∧
            EqTriple a.1 σ'.1 r.1 ∈ G.1 := by
  unfold TernaryRealize
  let _ := carrierStructure M.carrier
  simp [forcesMemGraphCore, Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_nodeMem M.transitive M.pair_mem, EqTriple]


/-- The direct clause in the context `[z,w,a,b,p]` of an encoded triple. -/
def forcesMemGraphBody : setLanguage.BoundedFormula (Fin 3) 5 :=
  forcesMemGraphCore.liftAt 2 0

/-- Separation predicate for encoded triples. -/
def forcesMemTriplePredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  (isKPair (bvar (1 : Fin 5)) (bvar 2) (bvar 3) ⊓
    (isKPair (bvar 0) (bvar 1) (bvar 4) ⊓
      (mem (bvar 4) (param (0 : Fin 3)) ⊓ forcesMemGraphBody))).ex.ex.ex.ex

theorem realize_forcesMemGraphBody (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (G z w a b p : M.carrier) :
    let _ := carrierStructure M.carrier
    forcesMemGraphBody.Realize
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, G] ![z, w, a, b, p] ↔
      TernaryRealize M.carrier forcesMemGraphCore
        ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, G] a b p := by
  let _ := carrierStructure M.carrier
  change forcesMemGraphBody.Realize
    ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, G] ![z, w, a, b, p] ↔ _
  rw [forcesMemGraphBody, FirstOrder.Language.BoundedFormula.realize_liftAt (Nat.zero_le 3)]
  have hxs : (![z, w, a, b, p] ∘ fun i : Fin 3 =>
      if (i : ℕ) < 0 then Fin.castAdd 2 i else Fin.addNat i 2) = ![a, b, p] := by
    funext i
    fin_cases i <;> rfl
  rw [hxs]
  rfl

/-- Semantics of the encoded-triple separation predicate. -/
theorem unaryRealize_forcesMemTriplePredicate (M : ZFCTransModel.{u})
    (ℙ : ForcingPoset M) (G z : M.carrier) :
    UnaryRealize M.carrier forcesMemTriplePredicate
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, G] z ↔
      ∃ w a b p : M.carrier,
        w.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 ∧ p.1 ∈ ℙ.P ∧
        ∀ q : M.carrier, q.1 ∈ ℙ.P → ℙ.le q.1 p.1 →
          ∃ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ b.1 ∧
            ∃ r : M.carrier, r.1 ∈ ℙ.P ∧ ℙ.le r.1 q.1 ∧ ℙ.le r.1 q'.1 ∧
              EqTriple a.1 σ'.1 r.1 ∈ G.1 := by
  let _ := carrierStructure M.carrier
  unfold UnaryRealize
  simp only [forcesMemTriplePredicate, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param]
  have h5 : ∀ w a b p : M.carrier,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![z] w) a) b) p = ![z, w, a, b, p] := by
    intro w a b p
    funext i
    fin_cases i <;> rfl
  simp_rw [h5, realize_forcesMemGraphBody, realize_forcesMemGraphCore]
  simp only [realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
    (hpair := M.pair_mem), SetFormula.realize_bvar]
  rfl


/-- Injectivity of the triple encoding. -/
theorem eqTriple_inj {a b p c d q : ZFSet.{u}}
    (h : EqTriple a b p = EqTriple c d q) : a = c ∧ b = d ∧ p = q := by
  obtain ⟨hnode, hpq⟩ := ZFSet.pair_inj.mp h
  obtain ⟨hac, hbd⟩ := ZFSet.pair_inj.mp hnode
  exact ⟨hac, hbd, hpq⟩

/-- The bounding domain `(U × V) × P` for membership-forcing triples. -/
noncomputable def memDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : ZFSet.{u} :=
  internalProd M (internalProd_mem M U.2 V.2) ℙ.P_mem

theorem memDomain_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : memDomain ℙ U V ∈ M.carrier := by
  rw [memDomain]
  exact internalProd_mem M (internalProd_mem M U.2 V.2) ℙ.P_mem

theorem mem_memDomain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) {z : ZFSet.{u}} :
    z ∈ memDomain ℙ U V ↔ ∃ a b p : ZFSet.{u},
      a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p := by
  rw [memDomain, mem_internalProd]
  constructor
  · intro hz
    obtain ⟨w, hw, p, hp, hz⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨a, ha, b, hb, hw⟩ := ZFSet.mem_prod.mp ((mem_internalProd M U.2 V.2).mp hw)
    refine ⟨a, b, p, ha, hb, hp, ?_⟩
    rw [hz, hw]
    rfl
  · rintro ⟨a, b, p, ha, hb, hp, rfl⟩
    apply ZFSet.mem_prod.mpr
    refine ⟨ZFSet.pair a b, ?_, p, hp, rfl⟩
    exact (mem_internalProd M U.2 V.2).mpr (ZFSet.mem_prod.mpr ⟨a, ha, b, hb, rfl⟩)

/-- The intended uniform membership-forcing graph. -/
noncomputable def uniformForcesMemGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b p : ZFSet.{u},
    a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesMem ℙ p a b)
    (memDomain ℙ U V)

/-- Internality by direct formula separation using only the already constructed
uniform equality-forcing graph. -/
theorem uniformForcesMemGraph_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (U V : M.carrier) : uniformForcesMemGraph ℙ U V ∈ M.carrier := by
  let G : M.carrier := ⟨uniformForcesEqGraph ℙ U (tcPair V V),
    uniformForcesEqGraph_mem ℙ U (tcPair V V)⟩
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (memDomain_mem ℙ U V) _
    forcesMemTriplePredicate ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, G]
  intro z hzD
  rw [unaryRealize_forcesMemTriplePredicate]
  obtain ⟨a₀, b₀, p₀, ha₀, hb₀, hp₀, hz₀⟩ := (mem_memDomain ℙ U V).mp hzD
  constructor
  · rintro ⟨w, a, b, p, hw, hz, hp, hclause⟩
    have hzabc : z.1 = EqTriple a.1 b.1 p.1 := by
      rw [hz, hw]
      rfl
    obtain ⟨haeq, hbeq, hpeq⟩ := eqTriple_inj (hzabc.symm.trans hz₀)
    subst a₀
    subst b₀
    subst p₀
    refine ⟨a.1, b.1, p.1, ha₀, hb₀, hp, hzabc, ?_⟩
    rw [forcesMem_def]
    intro q hqP hqp
    obtain ⟨σ', q', hpair, r, hrP, hrq, hrq', hrG⟩ :=
      hclause ⟨q, ℙ.mem_carrier hqP⟩ hqP hqp
    refine ⟨σ'.1, q'.1, hpair, r.1, hrP, hrq, hrq', ?_⟩
    obtain ⟨a', σ'', r', ha', hσ'', hr', heq, hforce⟩ :=
      (mem_uniformForcesEqGraph ℙ (U := U) (V := tcPair V V)
        (z := EqTriple a.1 σ'.1 r.1)).mp hrG
    obtain ⟨haa, hss, hrr⟩ := eqTriple_inj heq
    subst a'
    subst σ''
    subst r'
    exact hforce
  · rintro ⟨a, b, p, ha, hb, hp, hz, hforce⟩
    have haM : a ∈ M.carrier := M.transitive U.2 ha
    have hbM : b ∈ M.carrier := M.transitive V.2 hb
    have hpM : p ∈ M.carrier := ℙ.mem_carrier hp
    have hwM : ZFSet.pair a b ∈ M.carrier := kuratowskiPair_mem M haM hbM
    refine ⟨⟨ZFSet.pair a b, hwM⟩, ⟨a, haM⟩, ⟨b, hbM⟩, ⟨p, hpM⟩,
      rfl, ?_, hp, ?_⟩
    · rw [hz]
      rfl
    intro q hqP hqp
    obtain ⟨σ', q', hpair, r, hrP, hrq, hrq', heq⟩ :=
      (forcesMem_def ℙ p a b).mp hforce q.1 hqP hqp
    have hc := mem_carrier_of_pair_mem hbM hpair
    have hσN : σ' ∈ (tcPair V V).1 :=
      namePred_mem_of_transitive (tcPair_transitive V V)
        (mem_tcPair_left (V := V) hb) ⟨q', hpair⟩
    have hrG : EqTriple a σ' r ∈ uniformForcesEqGraph ℙ U (tcPair V V) :=
      (mem_uniformForcesEqGraph ℙ (U := U) (V := tcPair V V)
        (z := EqTriple a σ' r)).mpr ⟨a, σ', r, ha, hσN, hrP, rfl, heq⟩
    exact ⟨⟨σ', hc.1⟩, ⟨q', hc.2⟩, hpair, ⟨r, ℙ.mem_carrier hrP⟩,
      hrP, hrq, hrq', hrG⟩

/-- Exact specification of the direct uniform membership-forcing graph. -/
theorem mem_uniformForcesMemGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {U V : M.carrier} {z : ZFSet.{u}} :
    z ∈ uniformForcesMemGraph ℙ U V ↔ ∃ a b p : ZFSet.{u},
      a ∈ U.1 ∧ b ∈ V.1 ∧ p ∈ ℙ.P ∧ z = EqTriple a b p ∧ forcesMem ℙ p a b := by
  rw [uniformForcesMemGraph, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨a, b, p, ha, hb, hp, rfl, hforce⟩
    exact ⟨(mem_memDomain ℙ U V).mpr ⟨a, b, p, ha, hb, hp, rfl⟩,
      a, b, p, ha, hb, hp, rfl, hforce⟩


/-- Outside the set of conditions both atomic forcing relations are true. -/
theorem forcesEq_of_not_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p a b : ZFSet.{u}} (hp : p ∉ ℙ.P) : forcesEq ℙ p a b := by
  rw [forcesEq_def]
  constructor
  · intro σ q _hσq r _hrP hrp _hrq
    exact False.elim (hp (ℙ.le_right hrp))
  · intro σ' q' _hσ'q' r _hrP hrp _hrq'
    exact False.elim (hp (ℙ.le_right hrp))

theorem forcesMem_of_not_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p a b : ZFSet.{u}} (hp : p ∉ ℙ.P) : forcesMem ℙ p a b := by
  intro q _hqP hqp
  exact False.elim (hp (ℙ.le_right hqp))

/-- Soundness of membership in any internal greatest fixed point. -/
theorem forcesEq_of_mem_gfp {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : M.carrier) {z : ZFSet.{u}}
    (hz : z ∈ PositiveInternal.internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)) :
    ∀ {a b p : ZFSet.{u}}, z = EqTriple a b p → forcesEq ℙ p a b := by
  induction z using wf_eqTripleRel.induction with
  | h z ih =>
      intro a b p rfl
      let G : ZFSet.{u} := PositiveInternal.internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)
      have hGmem : G ∈ M.carrier := PositiveInternal.internalGreatestFixedPoint_mem M eqTripleStep
        (eqParams ℙ A)
      have hGfix : G = PositiveInternal.stepSet M eqTripleStep (eqParams ℙ A) ⟨G, hGmem⟩ :=
        PositiveInternal.internalGreatestFixedPoint_eq_stepSet M eqTripleStep (eqParams ℙ A)
          (fun R S hRS => stepSet_mono ℙ A R S hRS)
      have hzstep : EqTriple a b p ∈ EqTripleStepSet ℙ A.1 G := by
        rw [← stepSet_eq_eqTripleStepSet ℙ A ⟨G, hGmem⟩, ← hGfix]
        exact hz
      rw [EqTripleStepSet, ZFSet.mem_sep] at hzstep
      obtain ⟨_hzA, a', b', p', heq, hpP, hstep⟩ := hzstep
      obtain ⟨hnode, rfl⟩ := ZFSet.pair_inj.mp heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hnode
      rw [forcesEq_def]
      constructor
      · intro σ q hσq r hrP hrp hrq
        obtain ⟨σ', q', hσ'q', s, hsP, hsr, hsq', hs⟩ :=
          hstep.1 σ q hσq r hrP hrp hrq
        refine ⟨σ', q', hσ'q', s, hsP, hsr, hsq', ?_⟩
        exact ih (EqTriple σ σ' s)
          ⟨σ, σ', s, a, b, p, rfl, rfl,
            Prod.Lex.left (b₁ := σ') (b₂ := b) ⟨q, hσq⟩⟩ hs rfl
      · intro σ' q' hσ'q' r hrP hrp hrq'
        obtain ⟨σ, q, hσq, s, hsP, hsr, hsq, hs⟩ :=
          hstep.2 σ' q' hσ'q' r hrP hrp hrq'
        refine ⟨σ, q, hσq, s, hsP, hsr, hsq, ?_⟩
        exact ih (EqTriple σ σ' s)
          ⟨σ, σ', s, a, b, p, rfl, rfl,
            Prod.Lex.left (b₁ := σ') (b₂ := b) ⟨q, hσq⟩⟩ hs rfl

/-- Every true internal equality-forcing triple occurs in some internal GFP. -/
theorem mem_gfp_of_forcesEq {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p a b : M.carrier) (hp : p.1 ∈ ℙ.P) (hforce : forcesEq ℙ p.1 a.1 b.1) :
    ∃ A : M.carrier, EqTriple a.1 b.1 p.1 ∈
      PositiveInternal.internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) := by
  let U : M.carrier := ⟨{a.1}, singleton_mem M a.2⟩
  let V : M.carrier := ⟨{b.1}, singleton_mem M b.2⟩
  let N : M.carrier := tcPair U V
  let A : M.carrier := ⟨eqDomain ℙ N, by
    rw [eqDomain]
    exact internalProd_mem M (internalProd_mem M N.2 N.2) ℙ.P_mem⟩
  have haU : a.1 ∈ U.1 := by simp [U]
  have hbV : b.1 ∈ V.1 := by simp [V]
  have haN : a.1 ∈ N.1 := mem_tcPair_left haU
  have hbN : b.1 ∈ N.1 := mem_tcPair_right hbV
  have hzA : EqTriple a.1 b.1 p.1 ∈ A.1 :=
    (mem_eqDomain ℙ N).mpr ⟨a.1, b.1, p.1, haN, hbN, hp, rfl⟩
  have hzGraph : EqTriple a.1 b.1 p.1 ∈ EqForcingGraph ℙ A.1 := by
    rw [EqForcingGraph, ZFSet.mem_sep]
    exact ⟨hzA, a.1, b.1, p.1, rfl, hp, hforce⟩
  refine ⟨A, ?_⟩
  exact (mem_internalGreatestFixedPoint_eqForcingGraph ℙ A
    (eqTripleClosed_eqDomain ℙ N (tcPair_transitive U V)) _).mpr hzGraph

/-- Reindex the finite GFP parameters `P,L,A,A,A`, leaving `a,b,p,A` in the
bounded context and the tested triple as the GFP's own final variable. -/
def eqGfpMap : Fin 5 → Fin 2 ⊕ Fin 4 :=
  ![.inl 0, .inl 1, .inr 3, .inr 3, .inr 3]

def eqGfpAt : setLanguage.BoundedFormula (Fin 2) 5 :=
  (PositiveInternal.greatestFixedPointFormulaFin eqTripleStep).relabel eqGfpMap

theorem realize_eqGfpAt (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (a b p A z : M.carrier) :
    let _ := carrierStructure M.carrier
    eqGfpAt.Realize ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
      ![a, b, p, A, z] ↔
      z.1 ∈ PositiveInternal.internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) := by
  let _ := carrierStructure M.carrier
  dsimp only
  rw [eqGfpAt, FirstOrder.Language.BoundedFormula.realize_relabel]
  have hparams :
      (Sum.elim ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
        (![a, b, p, A, z] ∘ Fin.castAdd 1) ∘ eqGfpMap) = eqParams ℙ A := by
    funext i
    fin_cases i <;> rfl
  have hxs : (![a, b, p, A, z] ∘ Fin.natAdd 4) = ![z] := by
    funext i
    fin_cases i
    rfl
  rw [hparams, hxs]
  change UnaryRealize M.carrier (PositiveInternal.greatestFixedPointFormulaFin eqTripleStep)
    (eqParams ℙ A) z ↔ _
  rw [PositiveInternal.unaryRealize_greatestFixedPointFormulaFin M.transitive]
  exact (PositiveInternal.mem_internalGreatestFixedPoint eqTripleStep (eqParams ℙ A)).symm


/-- Global equality forcing, in bounded context `[a,b,p]`.  The first disjunct
is essential because atomic equality forcing is true outside `P`. -/
def forcesEqFreeCore : setLanguage.BoundedFormula (Fin 2) 3 :=
  (mem (bvar 2) (param (0 : Fin 2))).not ⊔
    (((isKPair (bvar (5 : Fin 6)) (bvar 0) (bvar 1) ⊓
      isKPair (bvar 4) (bvar 5) (bvar 2)) ⊓
        eqGfpAt.liftAt 1 5).ex.ex.ex)

theorem ternaryRealize_forcesEqFreeCore (M : ZFCTransModel.{u})
    (ℙ : ForcingPoset M) (a b p : M.carrier) :
    TernaryRealize M.carrier forcesEqFreeCore
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] a b p ↔
      p.1 ∉ ℙ.P ∨ ∃ A : M.carrier, EqTriple a.1 b.1 p.1 ∈
        PositiveInternal.internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A) := by
  unfold TernaryRealize
  let _ := carrierStructure M.carrier
  simp only [forcesEqFreeCore, FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param,
    snoc_triple, snoc_quad, snoc_quint,
    realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive)
      (hpair := M.pair_mem), FirstOrder.Language.BoundedFormula.realize_liftAt_one_self]
  have hvec (A z w : M.carrier) :
      (![a, b, p, A, z, w] ∘ Fin.castSucc) = ![a, b, p, A, z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hvec, realize_eqGfpAt]
  constructor
  · rintro (hp | ⟨A, z, w, ⟨hw, hz⟩, hgfp⟩)
    · exact Or.inl hp
    · refine Or.inr ⟨A, ?_⟩
      change w.1 = ZFSet.pair a.1 b.1 at hw
      change z.1 = ZFSet.pair w.1 p.1 at hz
      change ZFSet.pair (ZFSet.pair a.1 b.1) p.1 ∈
        PositiveInternal.internalGreatestFixedPoint M eqTripleStep (eqParams ℙ A)
      rw [← hw, ← hz]
      exact hgfp
  · rintro (hp | ⟨A, hgfp⟩)
    · exact Or.inl hp
    · have hGmem := PositiveInternal.internalGreatestFixedPoint_mem M eqTripleStep
        (eqParams ℙ A)
      have hzM : EqTriple a.1 b.1 p.1 ∈ M.carrier := M.transitive hGmem hgfp
      have hwM : ZFSet.pair a.1 b.1 ∈ M.carrier := kuratowskiPair_mem M a.2 b.2
      exact Or.inr ⟨A, ⟨EqTriple a.1 b.1 p.1, hzM⟩, ⟨ZFSet.pair a.1 b.1, hwM⟩,
        ⟨rfl, rfl⟩, hgfp⟩

/-- The formula represents exactly equality forcing. -/
theorem forcesEq_iff_ternaryRealize_forcesEqFreeCore (M : ZFCTransModel.{u})
    (ℙ : ForcingPoset M) (a b p : M.carrier) :
    TernaryRealize M.carrier forcesEqFreeCore
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] a b p ↔
      forcesEq ℙ p.1 a.1 b.1 := by
  rw [ternaryRealize_forcesEqFreeCore]
  constructor
  · rintro (hp | ⟨A, hgfp⟩)
    · exact forcesEq_of_not_mem ℙ hp
    · exact forcesEq_of_mem_gfp ℙ A hgfp rfl
  · intro hforce
    by_cases hp : p.1 ∈ ℙ.P
    · exact Or.inr (mem_gfp_of_forcesEq ℙ p a b hp hforce)
    · exact Or.inl hp


/-- Auxiliary equality representation in bounded order `(a,b,p)`. -/
def forcesEqRepAux {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    FreeRep M 3 (fun args => forcesEq ℙ (args 2).1 (args 0).1 (args 1).1) where
  m := 2
  formula := forcesEqFreeCore.toFormula
  params := ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
  spec := by
    intro args
    have ha : args = ![args 0, args 1, args 2] := by
      funext i
      fin_cases i <;> rfl
    rw [freeRealize_toFormula, ha]
    exact forcesEq_iff_ternaryRealize_forcesEqFreeCore M ℙ (args 0) (args 1) (args 2)

/-- Global free representation of atomic equality forcing, with arguments in
the required order `(p,a,b)`. -/
def forcesEqFreeRep {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1) :=
  let E := forcesEqRepAux ℙ
  { m := E.m
    formula := compile 0 E.formula
      (Sum.elim (fun i => .inl (.inl i))
        (fun j => .inl (![Sum.inr 1, Sum.inr 2, Sum.inr 0] j)))
    params := E.params
    spec := by
      intro args
      let _ := carrierStructure M.carrier
      apply UniformRepresentation.realize_compile_rep E _ _ _ ![args 1, args 2, args 0]
      funext z
      cases z with
      | inl i => rfl
      | inr j => fin_cases j <;> rfl }


/-- Direct membership forcing with an arbitrary free representation `E` of the
equality-forcing relation.  Parameters are `E.params` followed by `P,L`. -/
def forcesMemFreeCore {M : ZFCTransModel.{u}} {F : (Fin 3 → M.carrier) → Prop}
    (E : FreeRep M 3 F) : setLanguage.BoundedFormula (Fin (E.m + 2)) 3 :=
  ((mem (bvar 3) (param (Fin.natAdd E.m 0))).imp
    ((Architecture.pairMem (bvar 3) (bvar 2) (param (Fin.natAdd E.m 1))).imp
      (show setLanguage.BoundedFormula (Fin (E.m + 2)) 7 from
        (Architecture.pairMem (bvar 4) (bvar 5) (bvar 1) ⊓
          (mem (bvar 6) (param (Fin.natAdd E.m 0)) ⊓
            (Architecture.pairMem (bvar 6) (bvar 3) (param (Fin.natAdd E.m 1)) ⊓
              (Architecture.pairMem (bvar 6) (bvar 5) (param (Fin.natAdd E.m 1)) ⊓
                compile 7 E.formula
                  (UniformRepresentation.contextForceVars E 2 7 6 0 4)))))).ex.ex.ex)).all

theorem realize_forcesMemFreeCore {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F) (a b p : M.carrier) :
    TernaryRealize M.carrier (forcesMemFreeCore E)
      (Fin.append E.params ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]) a b p ↔
      ∀ q : M.carrier, q.1 ∈ ℙ.P → ℙ.le q.1 p.1 →
        ∃ σ' q' : M.carrier, ZFSet.pair σ'.1 q'.1 ∈ b.1 ∧
          ∃ r : M.carrier, r.1 ∈ ℙ.P ∧ ℙ.le r.1 q.1 ∧ ℙ.le r.1 q'.1 ∧
            F ![r, a, σ'] := by
  unfold TernaryRealize
  let _ := carrierStructure M.carrier
  have hf (q σ' q' r : M.carrier) :
      (compile 7 E.formula (UniformRepresentation.contextForceVars E 2 7 6 0 4)).Realize
        (Fin.append E.params ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩])
        ![a, b, p, q, σ', q', r] ↔ F ![r, a, σ'] := by
    apply UniformRepresentation.realize_contextForce E 6 0 4
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] ![a, b, p, q, σ', q', r]
    · rfl
    · rfl
    · rfl
  have h7 (q σ' q' r : M.carrier) :
      Fin.snoc ![a, b, p, q, σ', q'] r = ![a, b, p, q, σ', q', r] := by
    funext i
    fin_cases i <;> rfl
  simp only [forcesMemFreeCore, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_bvar, SetFormula.realize_param,
    snoc_triple, snoc_quad, snoc_quint, h7,
    Architecture.realize_pairMem M.transitive M.pair_mem]
  simp_rw [hf]
  simp [Fin.append_right]

/-- The direct formula represents membership forcing, including outside `P`. -/
theorem forcesMem_iff_ternaryRealize_forcesMemFreeCore {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F)
    (hE : ∀ r a σ' : M.carrier, F ![r, a, σ'] ↔ forcesEq ℙ r.1 a.1 σ'.1)
    (a b p : M.carrier) :
    TernaryRealize M.carrier (forcesMemFreeCore E)
      (Fin.append E.params ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]) a b p ↔
      forcesMem ℙ p.1 a.1 b.1 := by
  rw [realize_forcesMemFreeCore, forcesMem_def]
  constructor
  · intro h q hqP hqp
    obtain ⟨σ', q', hpair, r, hrP, hrq, hrq', hf⟩ :=
      h ⟨q, ℙ.mem_carrier hqP⟩ hqP hqp
    exact ⟨σ'.1, q'.1, hpair, r.1, hrP, hrq, hrq', (hE r a σ').mp hf⟩
  · intro h q hqP hqp
    obtain ⟨σ', q', hpair, r, hrP, hrq, hrq', hf⟩ := h q.1 hqP hqp
    have hc := mem_carrier_of_pair_mem b.2 hpair
    exact ⟨⟨σ', hc.1⟩, ⟨q', hc.2⟩, hpair, ⟨r, ℙ.mem_carrier hrP⟩,
      hrP, hrq, hrq', (hE ⟨r, ℙ.mem_carrier hrP⟩ a ⟨σ', hc.1⟩).mpr hf⟩


/-- Auxiliary membership representation in bounded order `(a,b,p)`. -/
def forcesMemRepAux {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    FreeRep M 3 (fun args => forcesMem ℙ (args 2).1 (args 0).1 (args 1).1) where
  m := (forcesEqFreeRep ℙ).m + 2
  formula := (forcesMemFreeCore (forcesEqFreeRep ℙ)).toFormula
  params := Fin.append (forcesEqFreeRep ℙ).params
    ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
  spec := by
    intro args
    have ha : args = ![args 0, args 1, args 2] := by
      funext i
      fin_cases i <;> rfl
    rw [freeRealize_toFormula, ha]
    exact forcesMem_iff_ternaryRealize_forcesMemFreeCore ℙ (forcesEqFreeRep ℙ)
      (fun _ _ _ => Iff.rfl) (args 0) (args 1) (args 2)

/-- Global free representation of atomic membership forcing, with arguments in
the required order `(p,a,b)`. -/
def forcesMemFreeRep {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1) :=
  let E := forcesMemRepAux ℙ
  { m := E.m
    formula := compile 0 E.formula
      (Sum.elim (fun i => .inl (.inl i))
        (fun j => .inl (![Sum.inr 1, Sum.inr 2, Sum.inr 0] j)))
    params := E.params
    spec := by
      intro args
      let _ := carrierStructure M.carrier
      apply UniformRepresentation.realize_compile_rep E _ _ _ ![args 1, args 2, args 0]
      funext z
      cases z with
      | inl i => rfl
      | inr j => fin_cases j <;> rfl }

end ZFCForcingHL.PositiveTriples.DirectMem

#print axioms ZFCForcingHL.PositiveTriples.DirectMem.uniformForcesMemGraph_mem
#print axioms ZFCForcingHL.PositiveTriples.DirectMem.mem_uniformForcesMemGraph
#print axioms ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep
#print axioms ZFCForcingHL.PositiveTriples.DirectMem.forcesMemFreeRep

namespace ZFCForcingTruth.ForcesInduction

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth.UniformRepresentation

universe u

/-- A term denotes either an appended parameter or a non-condition free argument. -/
def termVar {m k n : ℕ} (t : setLanguage.Term (Fin k ⊕ Fin n)) :
    Fin (m + k) ⊕ Fin (n + 1) :=
  match t with
  | .var (.inl j) => .inl (Fin.natAdd m j)
  | .var (.inr j) => .inr j.succ
  | .func f _ => Empty.elim f

/-- The value of a term in the appended parameters and free arguments. -/
def termValue {M : ZFCTransModel.{u}} {k n : ℕ}
    (π : Fin k → M.carrier) (args : Fin (n + 1) → M.carrier)
    (t : setLanguage.Term (Fin k ⊕ Fin n)) : M.carrier :=
  match t with
  | .var (.inl j) => π j
  | .var (.inr j) => args j.succ
  | .func f _ => Empty.elim f

theorem eval_termVar {M : ZFCTransModel.{u}} {m k n : ℕ}
    (params : Fin m → M.carrier) (π : Fin k → M.carrier)
    (args : Fin (n + 1) → M.carrier)
    (t : setLanguage.Term (Fin k ⊕ Fin n)) :
    Sum.elim (Fin.append params π) args (termVar (m := m) t) = termValue π args t := by
  cases t with
  | var i =>
      cases i with
      | inl j => exact Fin.append_right params π j
      | inr j => rfl
  | func f _ => exact Empty.elim f

@[simp] theorem val_termValue {M : ZFCTransModel.{u}} {k n : ℕ}
    (π : Fin k → M.carrier) (args : Fin (n + 1) → M.carrier)
    (t : setLanguage.Term (Fin k ⊕ Fin n)) :
    (termValue π args t).1 =
      nameOfTerm (fun j => (π j).1) (fun j => (args j.succ).1) t := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact Empty.elim f

/-- Variable map for an atomic forcing relation, with its condition first. -/
def atomicVars {M : ZFCTransModel.{u}} {k n : ℕ}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F)
    (t₁ t₂ : setLanguage.Term (Fin k ⊕ Fin n)) :
    Fin E.m ⊕ Fin 3 → (Fin (E.m + k) ⊕ Fin (n + 1)) ⊕ Fin 0 :=
  Sum.elim (fun i => .inl (.inl (Fin.castAdd k i)))
    ![.inl (.inr 0), .inl (termVar t₁), .inl (termVar t₂)]

/-- Compile an atomic ternary representation along two name-valued terms. -/
def atomicTermRep {M : ZFCTransModel.{u}} {k n : ℕ}
    {F : (Fin 3 → M.carrier) → Prop} (E : FreeRep M 3 F)
    (π : Fin k → M.carrier) (t₁ t₂ : setLanguage.Term (Fin k ⊕ Fin n)) :
    FreeRep M (n + 1) (fun args =>
      F ![args 0, termValue π args t₁, termValue π args t₂]) where
  m := E.m + k
  formula := compile 0 E.formula (atomicVars E t₁ t₂)
  params := Fin.append E.params π
  spec := by
    intro args
    let _ := carrierStructure M.carrier
    apply realize_compile_rep E _ _ _
      ![args 0, termValue π args t₁, termValue π args t₂]
    funext z
    cases z with
    | inl i => exact Fin.append_left E.params π i
    | inr j =>
        fin_cases j
        · rfl
        · exact eval_termVar E.params π args t₁
        · exact eval_termVar E.params π args t₂

/-- Parameters for the implication case: both recursive representations, then `P`
and the order graph. -/
def impParams {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) : Fin (A.m + B.m + 2) → M.carrier :=
  Fin.append (Fin.append A.params B.params)
    ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]

/-- Index of a left-recursive parameter in the implication context. -/
def impAParam {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) (i : Fin A.m) : Fin (A.m + B.m + 2) :=
  Fin.castAdd 2 (Fin.castAdd B.m i)

/-- Index of a right-recursive parameter in the implication context. -/
def impBParam {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) (i : Fin B.m) : Fin (A.m + B.m + 2) :=
  Fin.castAdd 2 (Fin.natAdd A.m i)

/-- Index of the parameter `P` in the implication context. -/
def impPParam {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) : Fin (A.m + B.m + 2) :=
  Fin.natAdd (A.m + B.m) 0

/-- Index of the order-graph parameter in the implication context. -/
def impLeParam {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) : Fin (A.m + B.m + 2) :=
  Fin.natAdd (A.m + B.m) 1

/-- Put the left recursive representation below a new condition `q`. -/
def impAVars {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) :
    Fin A.m ⊕ Fin (n + 1) → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (impAParam A B i)))
    (fun j => Fin.cases (.inr 0) (fun l => .inl (.inr l.succ)) j)

/-- Put the right recursive representation below a new condition `q`. -/
def impBVars {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) :
    Fin B.m ⊕ Fin (n + 1) → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (impBParam A B i)))
    (fun j => Fin.cases (.inr 0) (fun l => .inl (.inr l.succ)) j)

/-- Variables for `q ∈ P` in the implication context. -/
def impPVars {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) :
    Fin 0 ⊕ Fin 2 → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => Fin.elim0 i) ![.inr 0, .inl (.inl (impPParam A B))]

/-- Variables for `⟨q,p⟩ ∈ leGraph` in the implication context. -/
def impLeVars {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) :
    Fin 0 ⊕ Fin 3 → (Fin (A.m + B.m + 2) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => Fin.elim0 i)
    ![.inr 0, .inl (.inr 0), .inl (.inl (impLeParam A B))]

/-- First-order rendering of the defining clause for forcing an implication. -/
def impFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) :
    FreeFormula (A.m + B.m + 2) (n + 1) :=
  (((compile 1 (membershipRep M).formula (impPVars A B)).imp
    ((compile 1 (pairMembershipRep M).formula (impLeVars A B)).imp
      ((compile 1 A.formula (impAVars A B)).imp
        (compile 1 B.formula (impBVars A B))))).all)

/-- The implication case of the uniform formula-forcing representation. -/
def impForcesRep {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ ψ : setLanguage.BoundedFormula (Fin k) n} {π : Fin k → ZFSet.{u}}
    (A : FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (B : FreeRep M (n + 1) (ForcesRelation ℙ ψ π)) :
    FreeRep M (n + 1) (ForcesRelation ℙ (.imp φ ψ) π) where
  m := A.m + B.m + 2
  formula := impFormula A B
  params := impParams A B
  spec := by
    intro args
    let _ := carrierStructure M.carrier
    have empty_snoc (q : M.carrier) :
        Fin.snoc (![] : Fin 0 → M.carrier) q = ![q] := by
      funext i
      fin_cases i
      rfl
    have hP (q : M.carrier) :
        (compile 1 (membershipRep M).formula (impPVars A B)).Realize
          (Sum.elim (impParams A B) args) ![q] ↔ q.1 ∈ ℙ.P := by
      apply realize_compile_rep (membershipRep M) _ _ _ ![q, ⟨ℙ.P, ℙ.P_mem⟩]
      funext z
      cases z with
      | inl i => exact Fin.elim0 i
      | inr j =>
          fin_cases j
          · rfl
          · exact Fin.append_right (Fin.append A.params B.params)
              ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] 0
    have hLe (q : M.carrier) :
        (compile 1 (pairMembershipRep M).formula (impLeVars A B)).Realize
          (Sum.elim (impParams A B) args) ![q] ↔ ℙ.le q.1 (args 0).1 := by
      apply realize_compile_rep (pairMembershipRep M) _ _ _
        ![q, args 0, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
      funext z
      cases z with
      | inl i => exact Fin.elim0 i
      | inr j =>
          fin_cases j
          · rfl
          · rfl
          · exact Fin.append_right (Fin.append A.params B.params)
              ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] 1
    have hA (q : M.carrier) :
        (compile 1 A.formula (impAVars A B)).Realize
          (Sum.elim (impParams A B) args) ![q] ↔
            Forces ℙ q.1 φ π (fun i => (args i.succ).1) := by
      have h := realize_compile_rep A (impAVars A B)
        (Sum.elim (impParams A B) args) ![q]
        (Fin.cases q (fun l => args l.succ)) (by
          funext z
          cases z with
          | inl i =>
              exact (Fin.append_left (Fin.append A.params B.params)
                ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
                (Fin.castAdd B.m i)).trans (Fin.append_left A.params B.params i)
          | inr j =>
              refine Fin.cases ?_ (fun l => ?_) j
              · rfl
              · rfl)
      exact h
    have hB (q : M.carrier) :
        (compile 1 B.formula (impBVars A B)).Realize
          (Sum.elim (impParams A B) args) ![q] ↔
            Forces ℙ q.1 ψ π (fun i => (args i.succ).1) := by
      have h := realize_compile_rep B (impBVars A B)
        (Sum.elim (impParams A B) args) ![q]
        (Fin.cases q (fun l => args l.succ)) (by
          funext z
          cases z with
          | inl i =>
              exact (Fin.append_left (Fin.append A.params B.params)
                ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
                (Fin.natAdd A.m i)).trans (Fin.append_right A.params B.params i)
          | inr j =>
              refine Fin.cases ?_ (fun l => ?_) j
              · rfl
              · rfl)
      exact h
    simp only [FreeRealize, impFormula, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, empty_snoc]
    simp_rw [hP, hLe, hA, hB]
    simp only [ForcesRelation, Forces]
    change (∀ q : M.carrier, q.1 ∈ ℙ.P → ℙ.le q.1 (args 0).1 →
      Forces ℙ q.1 φ π (fun i => (args i.succ).1) →
      Forces ℙ q.1 ψ π (fun i => (args i.succ).1)) ↔
      ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q (args 0).1 →
        Forces ℙ q φ π (fun i => (args i.succ).1) →
        Forces ℙ q ψ π (fun i => (args i.succ).1)
    constructor
    · intro h q hqP hqle hqφ
      have hqM : q ∈ M.carrier := M.transitive ℙ.P_mem hqP
      exact h ⟨q, hqM⟩ hqP hqle hqφ
    · intro h q hqP hqle hqφ
      exact h q.1 hqP hqle hqφ

/-- Parameters for the universal-quantifier case. -/
def allParams {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ : setLanguage.BoundedFormula (Fin k) (n + 1)} {π : Fin k → ZFSet.{u}}
    (N : FreeRep M 1 (fun args => IsPName ℙ (args 0).1))
    (A : FreeRep M (n + 1 + 1) (ForcesRelation ℙ φ π)) : Fin (N.m + A.m) → M.carrier :=
  Fin.append N.params A.params

/-- Variables for the hereditary-name test below the new name `τ`. -/
def allNVars {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ : setLanguage.BoundedFormula (Fin k) (n + 1)} {π : Fin k → ZFSet.{u}}
    (N : FreeRep M 1 (fun args => IsPName ℙ (args 0).1))
    (A : FreeRep M (n + 1 + 1) (ForcesRelation ℙ φ π)) :
    Fin N.m ⊕ Fin 1 → (Fin (N.m + A.m) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (Fin.castAdd A.m i))) (fun _ => .inr 0)

/-- Variables for the body below the new name `τ`; earlier arguments stay free. -/
def allAVars {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ : setLanguage.BoundedFormula (Fin k) (n + 1)} {π : Fin k → ZFSet.{u}}
    (N : FreeRep M 1 (fun args => IsPName ℙ (args 0).1))
    (A : FreeRep M (n + 1 + 1) (ForcesRelation ℙ φ π)) :
    Fin A.m ⊕ Fin (n + 1 + 1) → (Fin (N.m + A.m) ⊕ Fin (n + 1)) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl (Fin.natAdd N.m i)))
    (fun j => Fin.cases (.inl (.inr 0))
      (fun l => Fin.lastCases (.inr 0) (fun t => .inl (.inr t.succ)) l) j)

/-- First-order rendering of the defining clause for forcing a universal formula. -/
def allFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ : setLanguage.BoundedFormula (Fin k) (n + 1)} {π : Fin k → ZFSet.{u}}
    (N : FreeRep M 1 (fun args => IsPName ℙ (args 0).1))
    (A : FreeRep M (n + 1 + 1) (ForcesRelation ℙ φ π)) : FreeFormula (N.m + A.m) (n + 1) :=
  (((compile 1 N.formula (allNVars N A)).imp
    (compile 1 A.formula (allAVars N A))).all)

/-- The universal-quantifier case of the uniform formula-forcing representation. -/
def allForcesRep {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {k n : ℕ} {φ : setLanguage.BoundedFormula (Fin k) (n + 1)} {π : Fin k → ZFSet.{u}}
    (N : FreeRep M 1 (fun args => IsPName ℙ (args 0).1))
    (A : FreeRep M (n + 1 + 1) (ForcesRelation ℙ φ π)) :
    FreeRep M (n + 1) (ForcesRelation ℙ (.all φ) π) where
  m := N.m + A.m
  formula := allFormula N A
  params := allParams N A
  spec := by
    intro args
    let _ := carrierStructure M.carrier
    have empty_snoc (τ : M.carrier) :
        Fin.snoc (![] : Fin 0 → M.carrier) τ = ![τ] := by
      funext i
      fin_cases i
      rfl
    have hN (τ : M.carrier) :
        (compile 1 N.formula (allNVars N A)).Realize
          (Sum.elim (allParams N A) args) ![τ] ↔ IsPName ℙ τ.1 := by
      apply realize_compile_rep N _ _ _ ![τ]
      funext z
      cases z with
      | inl i => exact Fin.append_left N.params A.params i
      | inr j =>
          fin_cases j
          rfl
    let bodyArgs (τ : M.carrier) : Fin (n + 1 + 1) → M.carrier :=
      Fin.cases (args 0) (Fin.snoc (fun l => args l.succ) τ)
    have hA (τ : M.carrier) :
        (compile 1 A.formula (allAVars N A)).Realize
          (Sum.elim (allParams N A) args) ![τ] ↔
            Forces ℙ (args 0).1 φ π
              (Fin.snoc (fun i => (args i.succ).1) τ.1) := by
      have h := realize_compile_rep A (allAVars N A)
        (Sum.elim (allParams N A) args) ![τ] (bodyArgs τ) (by
          funext z
          cases z with
          | inl i => exact Fin.append_right N.params A.params i
          | inr j =>
              refine Fin.cases ?_ (fun l => ?_) j
              · rfl
              · refine Fin.lastCases ?_ (fun t => ?_) l
                · simp only [Function.comp_apply, Sum.elim_inr, allAVars, Fin.cases_succ,
                    Fin.lastCases_last, bodyArgs, Fin.snoc_last, Matrix.cons_val_zero]
                · simp only [Function.comp_apply, Sum.elim_inr, Sum.elim_inl, allAVars,
                    Fin.cases_succ, Fin.lastCases_castSucc, bodyArgs, Fin.snoc_castSucc])
      simpa [ForcesRelation, bodyArgs, val_snoc] using h
    simp only [FreeRealize, allFormula, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, empty_snoc]
    simp_rw [hN, hA]
    simp only [ForcesRelation, Forces]
    constructor
    · intro h τ hτM hτN
      exact h ⟨τ, hτM⟩ hτN
    · intro h τ hτN
      exact h τ.1 τ.2 hτN

/-- Uniform free representation of forcing, by induction on the bounded formula. -/
noncomputable def forcesFreeRep {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (eq : FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1))
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1)) :
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
        FreeRep M (n + 1) (ForcesRelation ℙ φ π) := by
  intro k n φ
  induction φ with
  | falsum =>
      intro π _hπ
      exact {
        m := 0
        formula := .falsum
        params := fun i => Fin.elim0 i
        spec := by
          intro _args
          simp [FreeRealize, ForcesRelation, Forces,
            FirstOrder.Language.BoundedFormula.Realize] }
  | equal t₁ t₂ =>
      intro π hπ
      let πM : Fin k → M.carrier := fun j => ⟨π j, (hπ j).1⟩
      let A := atomicTermRep eq πM t₁ t₂
      refine { m := A.m, formula := A.formula, params := A.params, spec := ?_ }
      intro args
      simpa [A, πM, ForcesRelation, Forces] using A.spec args
  | rel R ts =>
      cases R with
      | mem =>
          intro π hπ
          let πM : Fin k → M.carrier := fun j => ⟨π j, (hπ j).1⟩
          let A := atomicTermRep mem πM (ts 0) (ts 1)
          refine { m := A.m, formula := A.formula, params := A.params, spec := ?_ }
          intro args
          simpa [A, πM, ForcesRelation, Forces] using A.spec args
  | imp φ ψ ihφ ihψ =>
      intro π hπ
      exact impForcesRep (ihφ π hπ) (ihψ π hπ)
  | all φ ih =>
      intro π hπ
      exact allForcesRep (internalIsPNameRep ℙ) (ih π hπ)

/-- Assemble uniform formula forcing from exactly the two atomic free graphs. -/
noncomputable def uniformRepresentationOfAtomic {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (eq : FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1))
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1)) :
    UniformRepresentation ℙ :=
  UniformRepresentation.ofGraphs eq mem (forcesFreeRep eq mem)

/-- FTH from the two atomic free graphs; no Truth, genericity, hsep, or choice
premise occurs in this theorem. -/
theorem forcingTheoremHoldsOfAtomic {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (eq : FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1))
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1)) :
    ForcingTheoremHolds ℙ :=
  (uniformRepresentationOfAtomic eq mem).forcingTheoremHolds

end ZFCForcingTruth.ForcesInduction

#print axioms ZFCForcingTruth.ForcesInduction.forcesFreeRep
#print axioms ZFCForcingTruth.ForcesInduction.uniformRepresentationOfAtomic
#print axioms ZFCForcingTruth.ForcesInduction.forcingTheoremHoldsOfAtomic

namespace ZFCForcingTruth.ForcesInduction

open FirstOrder
open ZFCForcingHL

universe u

/-- Uniform representation with the acquired equality graph and an explicitly
supplied global membership-forcing representation. -/
noncomputable def uniformRepresentationOfMem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1)) :
    UniformRepresentation ℙ :=
  uniformRepresentationOfAtomic (ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep ℙ) mem

/-- FTH with only the global membership-forcing representation left explicit. -/
theorem forcingTheoremHolds_of_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1)) :
    ForcingTheoremHolds ℙ :=
  forcingTheoremHoldsOfAtomic (ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep ℙ) mem

/-- The effective uniform representation for every forcing poset on a ZFC
transitive model.  No `NameClosed`, genericity, Truth, choice, hsep, rank-bound,
or uniform-definability hypothesis is supplied. -/
noncomputable def uniformRepresentation {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    UniformRepresentation ℙ :=
  uniformRepresentationOfAtomic
    (ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep ℙ)
    (ZFCForcingHL.PositiveTriples.DirectMem.forcesMemFreeRep ℙ)

/-- The forcing theorem holds for every `M` and every forcing poset on `M`. -/
theorem forcingTheoremHolds {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    ForcingTheoremHolds ℙ :=
  (uniformRepresentation ℙ).forcingTheoremHolds

end ZFCForcingTruth.ForcesInduction

#print axioms ZFCForcingTruth.ForcesInduction.uniformRepresentationOfMem
#print axioms ZFCForcingTruth.ForcesInduction.forcingTheoremHolds_of_mem
#print axioms ZFCForcingTruth.ForcesInduction.uniformRepresentation
#print axioms ZFCForcingTruth.ForcesInduction.forcingTheoremHolds

namespace RankHierarchy

open FirstOrder
open ZFCForcingHL

universe u

/-- The value at an ordinal in a hierarchy approximant: it consists of the
internal subsets of values at strictly smaller ordinals. -/
def LevelStep (M : ZFCTransModel.{u}) (α f V : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ V ↔ z ∈ M.carrier ∧
    ∃ β W : ZFSet.{u}, β ∈ α ∧ ZFSet.pair β W ∈ f ∧ z ⊆ W

/-- A functional graph with domain exactly `δ`, recursively computing the
relativized cumulative hierarchy. -/
def IsHierarchyApprox (M : ZFCTransModel.{u}) (δ f : M.carrier) : Prop :=
  (∀ z : M.carrier, z.1 ∈ f.1 → ∃ α V : M.carrier,
    z.1 = ZFSet.pair α.1 V.1) ∧
  (∀ α V W : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
    ZFSet.pair α.1 W.1 ∈ f.1 → V = W) ∧
  (∀ α : M.carrier, α.1 ∈ δ.1 ↔ ∃ V : M.carrier,
    ZFSet.pair α.1 V.1 ∈ f.1) ∧
  (∀ α V : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
    LevelStep M α.1 f.1 V.1)

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open InternalNames.SetFormula (subset)

/-- Every entry of a graph is an ordered pair. -/
def entries : setLanguage.BoundedFormula (Fin 0) 2 :=
  ((mem (bvar 2) (bvar 1)).imp
    (isKPair (bvar 2) (bvar 3) (bvar 4)).ex.ex).all

/-- A graph is functional. -/
def functional : setLanguage.BoundedFormula (Fin 0) 2 :=
  (((pairMem (bvar 2) (bvar 3) (bvar 1)) ⊓
      (pairMem (bvar 2) (bvar 4) (bvar 1))).imp
    (eq (bvar 3) (bvar 4))).all.all.all

/-- The domain of the graph in bounded variable `1` is exactly the set in
bounded variable `0`. -/
def domainExact : setLanguage.BoundedFormula (Fin 0) 2 :=
  ((mem (bvar 2) (bvar 0)).iff
    ((pairMem (bvar 2) (bvar 3) (bvar 1)).ex)).all

/-- The recursive equation at bounded variables `2 = α`, `1 = f`, and
`3 = V`. -/
def recursive : setLanguage.BoundedFormula (Fin 0) 2 :=
  ((pairMem (bvar 2) (bvar 3) (bvar 1)).imp
    (((mem (bvar 4) (bvar 3)).iff
      ((mem (bvar 5) (bvar 2)) ⊓
        (pairMem (bvar 5) (bvar 6) (bvar 1) ⊓
          subset (bvar 4) (bvar 6))).ex.ex)).all).all.all

/-- First-order representation of `IsHierarchyApprox`. -/
def hierarchyApprox : setLanguage.BoundedFormula (Fin 0) 2 :=
  entries ⊓ (functional ⊓ (domainExact ⊓ recursive))

/-- Parameters are `α, f`; the distinguished variable is `z`.  This is the
right-hand side of the hierarchy recursion equation. -/
def levelWitness : setLanguage.BoundedFormula (Fin 2) 1 :=
  ((mem (bvar 1) (param 0)) ⊓
    (pairMem (bvar 1) (bvar 2) (param 1) ⊓
      subset (bvar 0) (bvar 2))).ex.ex

end SetFormula

section Semantics

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- The step equation is equally well expressed with quantifiers over the
carrier. -/
theorem levelStep_iff_internal {α f V : M.carrier} :
    LevelStep M α.1 f.1 V.1 ↔
      ∀ z : M.carrier, z.1 ∈ V.1 ↔
        ∃ β W : M.carrier, β.1 ∈ α.1 ∧
          ZFSet.pair β.1 W.1 ∈ f.1 ∧ z.1 ⊆ W.1 := by
  constructor
  · intro h z
    rw [h z.1]
    simp only [z.2, true_and]
    constructor
    · rintro ⟨β, W, hβ, hpair, hsub⟩
      have hβM : β ∈ M.carrier := M.transitive α.2 hβ
      have hWM : W ∈ M.carrier :=
        (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
      exact ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hsub⟩
    · rintro ⟨β, W, hβ, hpair, hsub⟩
      exact ⟨β.1, W.1, hβ, hpair, hsub⟩
  · intro h z
    constructor
    · intro hz
      have hzM : z ∈ M.carrier := M.transitive V.2 hz
      obtain ⟨β, W, hβ, hpair, hsub⟩ := (h ⟨z, hzM⟩).mp hz
      exact ⟨hzM, β.1, W.1, hβ, hpair, hsub⟩
    · rintro ⟨hzM, β, W, hβ, hpair, hsub⟩
      have hβM : β ∈ M.carrier := M.transitive α.2 hβ
      have hWM : W ∈ M.carrier :=
        (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
      exact (h ⟨z, hzM⟩).mpr ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hsub⟩

theorem realize_subset_carrier {α : Type} {n : ℕ} {v : α → M.carrier}
    {xs : Fin n → M.carrier} (s t : ZFCForcingHL.SetFormula.Term α n) :
    (InternalNames.SetFormula.subset s t).Realize v xs ↔
      (s.realize (Sum.elim v xs)).1 ⊆ (t.realize (Sum.elim v xs)).1 :=
  InternalNames.realize_subset_of_mem M.transitive s t (s.realize (Sum.elim v xs)).2

/-- Semantics of the hierarchy-witness formula. -/
theorem unaryRealize_levelWitness (params : Fin 2 → M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier SetFormula.levelWitness params z ↔
      ∃ β W : M.carrier, β.1 ∈ (params 0).1 ∧
        ZFSet.pair β.1 W.1 ∈ (params 1).1 ∧ z.1 ⊆ W.1 := by
  change (SetFormula.levelWitness.Realize params ![z] ↔ _)
  simp [SetFormula.levelWitness,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_subset_carrier]


/-- Semantics of the entry-shape conjunct. -/
theorem realize_entries (δ f : M.carrier) :
    (SetFormula.entries.Realize (fun i => Fin.elim0 i) ![δ, f]) ↔
      ∀ z : M.carrier, z.1 ∈ f.1 → ∃ α V : M.carrier,
        z.1 = ZFSet.pair α.1 V.1 := by
  simp [SetFormula.entries,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]

/-- Semantics of the functionality conjunct. -/
theorem realize_functional (δ f : M.carrier) :
    (SetFormula.functional.Realize (fun i => Fin.elim0 i) ![δ, f]) ↔
      ∀ α V W : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
        ZFSet.pair α.1 W.1 ∈ f.1 → V = W := by
  simp [SetFormula.functional,
    Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the exact-domain conjunct. -/
theorem realize_domainExact (δ f : M.carrier) :
    (SetFormula.domainExact.Realize (fun i => Fin.elim0 i) ![δ, f]) ↔
      ∀ α : M.carrier, α.1 ∈ δ.1 ↔ ∃ V : M.carrier,
        ZFSet.pair α.1 V.1 ∈ f.1 := by
  simp [SetFormula.domainExact,
    Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the recursive conjunct. -/
theorem realize_recursive (δ f : M.carrier) :
    (SetFormula.recursive.Realize (fun i => Fin.elim0 i) ![δ, f]) ↔
      ∀ α V : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
        LevelStep M α.1 f.1 V.1 := by
  simp only [SetFormula.recursive,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_bvar,
    Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_subset_carrier]

  apply forall_congr'; intro α
  apply forall_congr'; intro V
  apply imp_congr_right; intro _
  exact (levelStep_iff_internal M).symm

/-- Semantics of the complete approximant formula. -/
theorem binaryRealize_hierarchyApprox (δ f : M.carrier) :
    BinaryRealize M.carrier SetFormula.hierarchyApprox (fun i => Fin.elim0 i) δ f ↔
      IsHierarchyApprox M δ f := by
  change (SetFormula.hierarchyApprox.Realize (fun i => Fin.elim0 i) ![δ, f] ↔ _)
  simp only [SetFormula.hierarchyApprox,
    FirstOrder.Language.BoundedFormula.realize_inf,
    realize_entries, realize_functional, realize_domainExact, realize_recursive]
  rfl

end Semantics

section Construction

variable (M : ZFCTransModel.{u})

/-- A power set containing every possible value of the hierarchy step. -/
noncomputable def levelBound (f : M.carrier) : ZFSet.{u} :=
  internalPowerset M f.1.sUnion.sUnion.sUnion
    (M.union_mem (M.union_mem (M.union_mem f.2)))

theorem levelBound_mem (f : M.carrier) : levelBound M f ∈ M.carrier :=
  internalPowerset_mem M _

theorem mem_levelBound_of_pair_subset {f : M.carrier} {β W z : ZFSet.{u}}
    (hpair : ZFSet.pair β W ∈ f.1) (hzM : z ∈ M.carrier) (hsub : z ⊆ W) :
    z ∈ levelBound M f := by
  have hW : W ∈ f.1.sUnion.sUnion := by
    rw [ZFSet.mem_sUnion]
    refine ⟨{β, W}, ?_, by simp⟩
    rw [ZFSet.mem_sUnion]
    exact ⟨ZFSet.pair β W, hpair, by simp [ZFSet.pair]⟩
  apply (mem_internalPowerset M _).mpr
  exact ⟨hzM, fun x hx => ZFSet.mem_sUnion.mpr ⟨W, hW, hsub hx⟩⟩

/-- The uniquely determined value of one hierarchy step. -/
noncomputable def levelValue (α f : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ β W : ZFSet.{u}, β ∈ α.1 ∧
    ZFSet.pair β W ∈ f.1 ∧ z ⊆ W) (levelBound M f)

theorem levelValue_mem (α f : M.carrier) : levelValue M α f ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (levelBound_mem M f)
    (fun z => ∃ β W : ZFSet.{u}, β ∈ α.1 ∧
      ZFSet.pair β W ∈ f.1 ∧ z ⊆ W) SetFormula.levelWitness
    ![α, f]
  intro z _hz
  rw [unaryRealize_levelWitness]
  constructor
  · rintro ⟨β, W, hβ, hpair, hsub⟩
    exact ⟨β.1, W.1, hβ, hpair, hsub⟩
  · rintro ⟨β, W, hβ, hpair, hsub⟩
    have hβM : β ∈ M.carrier := M.transitive α.2 hβ
    have hWM : W ∈ M.carrier :=
      (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
    exact ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hsub⟩

@[simp] theorem mem_levelValue {α f : M.carrier} {z : ZFSet.{u}} :
    z ∈ levelValue M α f ↔ z ∈ M.carrier ∧
      ∃ β W : ZFSet.{u}, β ∈ α.1 ∧
        ZFSet.pair β W ∈ f.1 ∧ z ⊆ W := by
  rw [levelValue, ZFSet.mem_sep]
  constructor
  · intro hz
    have hzM : z ∈ M.carrier :=
      (mem_internalPowerset M _).mp hz.1 |>.1
    exact ⟨hzM, hz.2⟩
  · rintro ⟨hzM, β, W, hβ, hpair, hsub⟩
    exact ⟨mem_levelBound_of_pair_subset M hpair hzM hsub, β, W, hβ, hpair, hsub⟩

theorem levelStep_levelValue (α f : M.carrier) :
    LevelStep M α.1 f.1 (levelValue M α f) := by
  intro z
  exact mem_levelValue M

theorem levelStep_unique {α f V W : ZFSet.{u}}
    (hV : LevelStep M α f V) (hW : LevelStep M α f W) : V = W := by
  apply ZFSet.ext
  intro z
  rw [hV z, hW z]

theorem levelStep_congr {α f g V : ZFSet.{u}}
    (h : ∀ β W : ZFSet.{u}, β ∈ α →
      (ZFSet.pair β W ∈ f ↔ ZFSet.pair β W ∈ g)) :
    LevelStep M α f V ↔ LevelStep M α g V := by
  apply forall_congr'
  intro z
  apply iff_congr
  · exact Iff.rfl
  · apply and_congr_right
    intro _hzM
    exact exists_congr fun β => exists_congr fun W =>
      and_congr_right fun hβ => and_congr (h β W hβ) Iff.rfl

/-- The empty graph is the unique approximant at zero. -/
theorem isHierarchyApprox_empty :
    IsHierarchyApprox M ⟨∅, empty_mem M⟩ ⟨∅, empty_mem M⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z.1 hz)
  · intro α V W h
    exact False.elim (ZFSet.notMem_empty _ h)
  · intro α
    simp only [ZFSet.notMem_empty, false_iff]
    rintro ⟨V, h⟩
    exact h.elim
  · intro α V h
    exact False.elim (ZFSet.notMem_empty _ h)

/-- Add the value at a new largest ordinal to an approximant. -/
noncomputable def extendHierarchy (β f : M.carrier) : M.carrier where
  val := insert (ZFSet.pair β.1 (levelValue M β f)) f.1
  property := by
    rw [ZFSet.insert_eq]
    exact union_pair_mem M
      (singleton_mem M (kuratowskiPair_mem M β.2 (levelValue_mem M β f))) f.2

@[simp] theorem mem_extendHierarchy {β f : M.carrier} {z : ZFSet.{u}} :
    z ∈ (extendHierarchy M β f).1 ↔
      z = ZFSet.pair β.1 (levelValue M β f) ∨ z ∈ f.1 :=
  ZFSet.mem_insert_iff

theorem levelStep_extendHierarchy_old {β f : M.carrier}
    (_hβord : ZFSet.IsOrdinal β.1) {α V : ZFSet.{u}} (hαβ : α ∈ β.1) :
    LevelStep M α f.1 V ↔ LevelStep M α (extendHierarchy M β f).1 V := by
  apply levelStep_congr
  intro γ W hγα
  constructor
  · intro h
    exact ZFSet.mem_insert_of_mem _ h
  · intro h
    rcases (mem_extendHierarchy M).mp h with heq | hold
    · obtain ⟨hγ, _⟩ := ZFSet.pair_inj.mp heq
      subst γ
      exact False.elim (ZFSet.mem_wf.asymmetric _ _ hγα hαβ)
    · exact hold

theorem levelStep_extendHierarchy_new (β f : M.carrier) :
    LevelStep M β.1 (extendHierarchy M β f).1 (levelValue M β f) := by
  refine (levelStep_congr M ?_).mp (levelStep_levelValue M β f)
  intro γ W hγβ
  constructor
  · intro h
    exact ZFSet.mem_insert_of_mem _ h
  · intro h
    rcases (mem_extendHierarchy M).mp h with heq | hold
    · obtain ⟨hγ, _⟩ := ZFSet.pair_inj.mp heq
      subst γ
      exact False.elim (ZFSet.mem_irrefl _ hγβ)
    · exact hold

/-- One successor step of hierarchy recursion, with no codomain bound. -/
theorem isHierarchyApprox_extend {β f : M.carrier}
    (hβord : ZFSet.IsOrdinal β.1) (hf : IsHierarchyApprox M β f) :
    IsHierarchyApprox M ⟨insert β.1 β.1, by
      rw [ZFSet.insert_eq]
      exact union_pair_mem M (singleton_mem M β.2) β.2⟩
      (extendHierarchy M β f) := by
  have hno : ∀ W : M.carrier, ZFSet.pair β.1 W.1 ∉ f.1 := by
    intro W h
    have hββ := (hf.2.2.1 β).mpr ⟨W, h⟩
    exact ZFSet.mem_irrefl _ hββ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases (mem_extendHierarchy M).mp hz with heq | hold
    · exact ⟨β, ⟨levelValue M β f, levelValue_mem M β f⟩, heq⟩
    · exact hf.1 z hold
  · intro α V W hV hW
    rcases (mem_extendHierarchy M).mp hV with hVe | hVo <;>
      rcases (mem_extendHierarchy M).mp hW with hWe | hWo
    · obtain ⟨hα, hV'⟩ := ZFSet.pair_inj.mp hVe
      obtain ⟨hα', hW'⟩ := ZFSet.pair_inj.mp hWe
      apply Subtype.ext
      exact hV'.trans hW'.symm
    · obtain ⟨hα, _⟩ := ZFSet.pair_inj.mp hVe
      rw [hα] at hWo
      exact False.elim (hno W hWo)
    · obtain ⟨hα, _⟩ := ZFSet.pair_inj.mp hWe
      rw [hα] at hVo
      exact False.elim (hno V hVo)
    · exact hf.2.1 α V W hVo hWo
  · intro α
    constructor
    · intro hα
      rcases ZFSet.mem_insert_iff.mp hα with heq | hold
      · rw [heq]
        exact ⟨⟨levelValue M β f, levelValue_mem M β f⟩,
          (mem_extendHierarchy M).mpr (Or.inl rfl)⟩
      · obtain ⟨V, hV⟩ := (hf.2.2.1 α).mp hold
        exact ⟨V, ZFSet.mem_insert_of_mem _ hV⟩
    · rintro ⟨V, hV⟩
      rcases (mem_extendHierarchy M).mp hV with heq | hold
      · obtain ⟨hα, _⟩ := ZFSet.pair_inj.mp heq
        rw [hα]
        exact ZFSet.mem_insert _ _
      · exact ZFSet.mem_insert_of_mem _ ((hf.2.2.1 α).mpr ⟨V, hold⟩)
  · intro α V hV
    rcases (mem_extendHierarchy M).mp hV with heq | hold
    · obtain ⟨hα, hV'⟩ := ZFSet.pair_inj.mp heq
      rw [hα, hV']
      exact levelStep_extendHierarchy_new M β f
    · have hαβ := (hf.2.2.1 α).mpr ⟨V, hold⟩
      exact (levelStep_extendHierarchy_old M hβord hαβ).mp (hf.2.2.2 α V hold)

end Construction

section Uniqueness

variable (M : ZFCTransModel.{u})

/-- Values of hierarchy approximants agree wherever their ordinal domains
overlap. -/
theorem hierarchyApprox_value_unique {δ ε f g : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1) (hεord : ZFSet.IsOrdinal ε.1)
    (hf : IsHierarchyApprox M δ f) (hg : IsHierarchyApprox M ε g) :
    ∀ x : ZFSet.{u}, x ∈ M.carrier → x ∈ δ.1 → x ∈ ε.1 →
      ∀ V W : M.carrier, ZFSet.pair x V.1 ∈ f.1 →
        ZFSet.pair x W.1 ∈ g.1 → V = W := by
  intro x
  refine wf_rankLt.induction (C := fun x => x ∈ M.carrier →
    x ∈ δ.1 → x ∈ ε.1 → ∀ V W : M.carrier,
      ZFSet.pair x V.1 ∈ f.1 → ZFSet.pair x W.1 ∈ g.1 → V = W) x ?_
  intro x ih hxM hxδ hxε V W hV hW
  let xc : M.carrier := ⟨x, hxM⟩
  have hsV := hf.2.2.2 xc V hV
  have hsW := hg.2.2.2 xc W hW
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  rw [hsV z, hsW z]
  constructor
  · rintro ⟨hzM, β, A, hβx, hβA, hsub⟩
    have hβM : β ∈ M.carrier := M.transitive hxM hβx
    have hβδ : β ∈ δ.1 := hδord.mem_trans hβx hxδ
    have hβε : β ∈ ε.1 := hεord.mem_trans hβx hxε
    let βc : M.carrier := ⟨β, hβM⟩
    let Ac : M.carrier := ⟨A, (mem_carrier_of_pair_mem (M := M) f.2 hβA).2⟩
    obtain ⟨B, hβB⟩ := (hg.2.2.1 βc).mp hβε
    have heq := ih β (ZFSet.rank_lt_of_mem hβx) hβM hβδ hβε Ac B hβA hβB
    have hval : A = B.1 := congrArg Subtype.val heq
    exact ⟨hzM, β, B.1, hβx, hβB, by rwa [← hval]⟩
  · rintro ⟨hzM, β, B, hβx, hβB, hsub⟩
    have hβM : β ∈ M.carrier := M.transitive hxM hβx
    have hβδ : β ∈ δ.1 := hδord.mem_trans hβx hxδ
    have hβε : β ∈ ε.1 := hεord.mem_trans hβx hxε
    let βc : M.carrier := ⟨β, hβM⟩
    let Bc : M.carrier := ⟨B, (mem_carrier_of_pair_mem (M := M) g.2 hβB).2⟩
    obtain ⟨A, hβA⟩ := (hf.2.2.1 βc).mp hβδ
    have heq := ih β (ZFSet.rank_lt_of_mem hβx) hβM hβδ hβε A Bc hβA hβB
    have hval : A.1 = B := congrArg Subtype.val heq
    exact ⟨hzM, β, A.1, hβx, hβA, by rwa [hval]⟩

/-- An ordinal has at most one hierarchy approximant. -/
theorem hierarchyApprox_unique {δ f g : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1)
    (hf : IsHierarchyApprox M δ f) (hg : IsHierarchyApprox M δ g) : f = g := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive f.2 hz
    obtain ⟨α, V, rfl⟩ := hf.1 ⟨z, hzM⟩ hz
    have hαδ : α.1 ∈ δ.1 := (hf.2.2.1 α).mpr ⟨V, hz⟩
    obtain ⟨W, hW⟩ := (hg.2.2.1 α).mp hαδ
    have heq := hierarchyApprox_value_unique M hδord hδord hf hg α.1 α.2 hαδ hαδ V W hz hW
    simpa [heq] using hW
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive g.2 hz
    obtain ⟨α, V, rfl⟩ := hg.1 ⟨z, hzM⟩ hz
    have hαδ : α.1 ∈ δ.1 := (hg.2.2.1 α).mpr ⟨V, hz⟩
    obtain ⟨W, hW⟩ := (hf.2.2.1 α).mp hαδ
    have heq := hierarchyApprox_value_unique M hδord hδord hf hg α.1 α.2 hαδ hαδ W V hW hz
    simpa [heq] using hW

end Uniqueness

section Limits

variable (M : ZFCTransModel.{u})

/-- The union of a collected family of approximants. -/
noncomputable def unionApprox (G : M.carrier) : M.carrier :=
  ⟨G.1.sUnion, M.union_mem G.2⟩

@[simp] theorem mem_unionApprox {G : M.carrier} {z : ZFSet.{u}} :
    z ∈ (unionApprox M G).1 ↔ ∃ f : ZFSet.{u}, f ∈ G.1 ∧ z ∈ f :=
  ZFSet.mem_sUnion

/-- At a limit ordinal, the union of the approximants supplied by internal
Replacement is the approximant on the whole ordinal. -/
theorem isHierarchyApprox_union {δ G : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1)
    (hδlimit : ∀ β : ZFSet.{u}, β ∈ δ.1 → insert β β ∈ δ.1)
    (hGspec : ∀ f : M.carrier, f.1 ∈ G.1 →
      ∃ α : M.carrier, α.1 ∈ δ.1 ∧ IsHierarchyApprox M α f)
    (hGcover : ∀ α : M.carrier, α.1 ∈ δ.1 →
      ∃ f : M.carrier, f.1 ∈ G.1 ∧ IsHierarchyApprox M α f) :
    IsHierarchyApprox M δ (unionApprox M G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨f, hfG, hzf⟩ := (mem_unionApprox M).mp hz
    let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
    obtain ⟨α, _hαδ, hf⟩ := hGspec fc hfG
    exact hf.1 z hzf
  · intro α V W hV hW
    obtain ⟨f, hfG, hVf⟩ := (mem_unionApprox M).mp hV
    let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
    obtain ⟨β, hβδ, hf⟩ := hGspec fc hfG
    obtain ⟨g, hgG, hWg⟩ := (mem_unionApprox M).mp hW
    let gc : M.carrier := ⟨g, M.transitive G.2 hgG⟩
    obtain ⟨ε, hεδ, hg⟩ := hGspec gc hgG
    have hαβ : α.1 ∈ β.1 := (hf.2.2.1 α).mpr ⟨V, hVf⟩
    have hαε : α.1 ∈ ε.1 := (hg.2.2.1 α).mpr ⟨W, hWg⟩
    exact hierarchyApprox_value_unique M (hδord.mem hβδ) (hδord.mem hεδ)
      hf hg α.1 α.2 hαβ hαε V W hVf hWg
  · intro α
    constructor
    · intro hαδ
      have hsucc : insert α.1 α.1 ∈ δ.1 := hδlimit α.1 hαδ
      let β : M.carrier := ⟨insert α.1 α.1, M.transitive δ.2 hsucc⟩
      obtain ⟨f, hfG, hf⟩ := hGcover β hsucc
      obtain ⟨V, hV⟩ := (hf.2.2.1 α).mp (ZFSet.mem_insert _ _)
      exact ⟨V, (mem_unionApprox M).mpr ⟨f.1, hfG, hV⟩⟩
    · rintro ⟨V, hV⟩
      obtain ⟨f, hfG, hVf⟩ := (mem_unionApprox M).mp hV
      let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
      obtain ⟨β, hβδ, hf⟩ := hGspec fc hfG
      have hαβ : α.1 ∈ β.1 := (hf.2.2.1 α).mpr ⟨V, hVf⟩
      exact hδord.mem_trans hαβ hβδ
  · intro α V hV
    obtain ⟨f, hfG, hVf⟩ := (mem_unionApprox M).mp hV
    let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
    obtain ⟨β, hβδ, hf⟩ := hGspec fc hfG
    have hαβ : α.1 ∈ β.1 := (hf.2.2.1 α).mpr ⟨V, hVf⟩
    have hs := hf.2.2.2 α V hVf
    refine (levelStep_congr M ?_).mp hs
    intro γ W hγα
    constructor
    · intro h
      exact (mem_unionApprox M).mpr ⟨f, hfG, h⟩
    · intro hU
      obtain ⟨g, hgG, hγW⟩ := (mem_unionApprox M).mp hU
      let gc : M.carrier := ⟨g, M.transitive G.2 hgG⟩
      obtain ⟨ε, hεδ, hg⟩ := hGspec gc hgG
      have hγM : γ ∈ M.carrier := M.transitive α.2 hγα
      let γc : M.carrier := ⟨γ, hγM⟩
      let Wc : M.carrier := ⟨W, (mem_carrier_of_pair_mem (M := M) gc.2 hγW).2⟩
      have hβord : ZFSet.IsOrdinal β.1 := hδord.mem hβδ
      have hγβ : γ ∈ β.1 := hβord.mem_trans hγα hαβ
      obtain ⟨B, hγB⟩ := (hf.2.2.1 γc).mp hγβ
      have hγε : γ ∈ ε.1 := (hg.2.2.1 γc).mpr ⟨Wc, hγW⟩
      have heq := hierarchyApprox_value_unique M hβord (hδord.mem hεδ)
        hf hg γ hγM hγβ hγε B Wc hγB hγW
      have hval : B.1 = W := congrArg Subtype.val heq
      rwa [← hval]

end Limits

section Existence

variable (M : ZFCTransModel.{u})

/-- Internal Replacement yields a hierarchy approximant on every internal
ordinal.  No pre-existing rank bound or codomain is used. -/
theorem hierarchyApprox_exists_unique_raw (x : ZFSet.{u}) :
    ∀ (hxM : x ∈ M.carrier) (_hxord : ZFSet.IsOrdinal x),
      ∃! f : M.carrier, IsHierarchyApprox M ⟨x, hxM⟩ f := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hxM hxord
    by_cases hx0 : x = ∅
    · subst x
      refine ⟨⟨∅, empty_mem M⟩, isHierarchyApprox_empty M, ?_⟩
      intro g hg
      exact hierarchyApprox_unique M hxord hg (isHierarchyApprox_empty M)
    · by_cases hsucc : ∃ β : ZFSet.{u}, x = insert β β
      · obtain ⟨β, rfl⟩ := hsucc
        have hβx : β ∈ insert β β := ZFSet.mem_insert _ _
        have hβM : β ∈ M.carrier := M.transitive hxM hβx
        have hβord : ZFSet.IsOrdinal β := hxord.mem hβx
        obtain ⟨f, hf, _hunique⟩ :=
          ih β (ZFSet.rank_lt_of_mem hβx) hβM hβord
        refine ⟨extendHierarchy M ⟨β, hβM⟩ f,
          isHierarchyApprox_extend M hβord hf, ?_⟩
        intro g hg
        exact hierarchyApprox_unique M hxord hg (isHierarchyApprox_extend M hβord hf)
      · have hlimit : ∀ β : ZFSet.{u}, β ∈ x → insert β β ∈ x := by
          intro β hβx
          have hβord : ZFSet.IsOrdinal β := hxord.mem hβx
          have hsub : insert β β ⊆ x := by
            intro y hy
            rcases ZFSet.mem_insert_iff.mp hy with rfl | hyβ
            · exact hβx
            · exact hxord.mem_trans hyβ hβx
          rcases ((ZFSet.isOrdinal_succ hβord).subset_iff_eq_or_mem hxord).mp hsub with
            heq | hmem
          · exact False.elim (hsucc ⟨β, heq.symm⟩)
          · exact hmem
        have hfun : ∀ α : M.carrier, α.1 ∈ x →
            ∃! f : M.carrier, BinaryRealize M.carrier SetFormula.hierarchyApprox
              (fun i => Fin.elim0 i) α f := by
          intro α hαx
          have hαord : ZFSet.IsOrdinal α.1 := hxord.mem hαx
          obtain ⟨f, hf, huniq⟩ :=
            ih α.1 (ZFSet.rank_lt_of_mem hαx) α.2 hαord
          refine ⟨f, (binaryRealize_hierarchyApprox M α f).mpr hf, ?_⟩
          intro g hg
          exact huniq g ((binaryRealize_hierarchyApprox M α g).mp hg)
        obtain ⟨G, hGM, hGspec⟩ := M.replacement SetFormula.hierarchyApprox
          (fun i => Fin.elim0 i) hxM hfun
        let GC : M.carrier := ⟨G, hGM⟩
        have hGspec' : ∀ f : M.carrier, f.1 ∈ GC.1 →
            ∃ α : M.carrier, α.1 ∈ x ∧ IsHierarchyApprox M α f := by
          intro f hfG
          obtain ⟨α, hαx, hform⟩ := (hGspec f).mp hfG
          exact ⟨α, hαx, (binaryRealize_hierarchyApprox M α f).mp hform⟩
        have hGcover : ∀ α : M.carrier, α.1 ∈ x →
            ∃ f : M.carrier, f.1 ∈ GC.1 ∧ IsHierarchyApprox M α f := by
          intro α hαx
          have hαord : ZFSet.IsOrdinal α.1 := hxord.mem hαx
          obtain ⟨f, hf, _huniq⟩ :=
            ih α.1 (ZFSet.rank_lt_of_mem hαx) α.2 hαord
          have hfG : f.1 ∈ GC.1 := (hGspec f).mpr
            ⟨α, hαx, (binaryRealize_hierarchyApprox M α f).mpr hf⟩
          exact ⟨f, hfG, hf⟩
        refine ⟨unionApprox M GC,
          isHierarchyApprox_union M hxord hlimit hGspec' hGcover, ?_⟩
        intro g hg
        exact hierarchyApprox_unique M hxord hg
          (isHierarchyApprox_union M hxord hlimit hGspec' hGcover)

/-- Packaged existence and uniqueness on an internal ordinal. -/
theorem hierarchyApprox_exists_unique (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) :
    ∃! f : M.carrier, IsHierarchyApprox M δ f :=
  hierarchyApprox_exists_unique_raw M δ.1 δ.2 hδord

end Existence

section Levels

variable (M : ZFCTransModel.{u})

/-- The canonical approximant supplied by existence and uniqueness. -/
noncomputable def canonicalApprox (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) : M.carrier :=
  Classical.choose (hierarchyApprox_exists_unique M δ hδord).exists

theorem canonicalApprox_spec (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) :
    IsHierarchyApprox M δ (canonicalApprox M δ hδord) :=
  Classical.choose_spec (hierarchyApprox_exists_unique M δ hδord).exists

/-- The values of any hierarchy approximant have exactly the expected rank
characterization. -/
theorem mem_levelValue_rank_of_approx {δ f : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1) (hf : IsHierarchyApprox M δ f) :
    ∀ α : ZFSet.{u}, ∀ hαM : α ∈ M.carrier,
      ZFSet.IsOrdinal α → α ⊆ δ.1 →
      ∀ z : ZFSet.{u}, z ∈ levelValue M ⟨α, hαM⟩ f ↔
        z ∈ M.carrier ∧ ZFSet.rank z < ZFSet.rank α := by
  intro α
  refine wf_rankLt.induction (C := fun α => ∀ hαM : α ∈ M.carrier,
    ZFSet.IsOrdinal α → α ⊆ δ.1 →
    ∀ z : ZFSet.{u}, z ∈ levelValue M ⟨α, hαM⟩ f ↔
      z ∈ M.carrier ∧ ZFSet.rank z < ZFSet.rank α) α ?_
  intro α ih hαM hαord hαsub z
  constructor
  · intro hz
    obtain ⟨hzM, β, W, hβα, hβW, hsub⟩ := (mem_levelValue M).mp hz
    have hβM : β ∈ M.carrier := M.transitive hαM hβα
    have hβδ : β ∈ δ.1 := hαsub hβα
    have hβsub : β ⊆ δ.1 := hδord.subset_of_mem hβδ
    let βc : M.carrier := ⟨β, hβM⟩
    let Wc : M.carrier := ⟨W, (mem_carrier_of_pair_mem (M := M) f.2 hβW).2⟩
    have hWval : W = levelValue M βc f :=
      levelStep_unique M (hf.2.2.2 βc Wc hβW) (levelStep_levelValue M βc f)
    have hWrank : ZFSet.rank W ≤ ZFSet.rank β := by
      rw [hWval]
      apply ZFSet.rank_le_iff.mpr
      intro y hy
      exact ((ih β (ZFSet.rank_lt_of_mem hβα) hβM (hαord.mem hβα) hβsub y).mp hy).2
    refine ⟨hzM, ?_⟩
    exact (ZFSet.rank_mono hsub).trans_lt (hWrank.trans_lt (ZFSet.rank_lt_of_mem hβα))
  · rintro ⟨hzM, hrank⟩
    let β : ZFSet.{u} := (ZFSet.rank z).toZFSet
    have hβα : β ∈ α := by
      rw [← hαord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hrank
    have hβM : β ∈ M.carrier := M.transitive hαM hβα
    have hβδ : β ∈ δ.1 := hαsub hβα
    have hβsub : β ⊆ δ.1 := hδord.subset_of_mem hβδ
    let βc : M.carrier := ⟨β, hβM⟩
    obtain ⟨W, hβW⟩ := (hf.2.2.1 βc).mp hβδ
    have hWval : W.1 = levelValue M βc f :=
      levelStep_unique M (hf.2.2.2 βc W hβW) (levelStep_levelValue M βc f)
    have hsub : z ⊆ W.1 := by
      intro y hy
      have hyM : y ∈ M.carrier := M.transitive hzM hy
      have hyrank : ZFSet.rank y < ZFSet.rank β := by
        rw [show ZFSet.rank β = ZFSet.rank z from Ordinal.rank_toZFSet _]
        exact ZFSet.rank_lt_of_mem hy
      have hyV := (ih β (ZFSet.rank_lt_of_mem hβα) hβM (hαord.mem hβα) hβsub y).mpr ⟨hyM, hyrank⟩
      rwa [← hWval] at hyV
    exact (mem_levelValue M).mpr ⟨hzM, β, W.1, hβα, hβW, hsub⟩

/-- The internal cumulative hierarchy exists on every internal ordinal. -/
theorem hasVonNeumannLevels :
    ZFCForcingTheorem.NeemanReplacement.HasVonNeumannLevels M := by
  intro δ hδ
  let δc : M.carrier := ⟨δ, hδ.1⟩
  let f := canonicalApprox M δc hδ.2
  refine ⟨levelValue M δc f, levelValue_mem M δc f, ?_⟩
  intro η
  exact mem_levelValue_rank_of_approx M hδ.2 (canonicalApprox_spec M δc hδ.2)
    δ hδ.1 hδ.2 (fun _ h => h) η

end Levels

section MinimalCandidates

open ZFCForcingTruth

variable (M : ZFCTransModel.{u})

namespace SetFormula

open ZFCForcingHL.SetFormula
open InternalNames.SetFormula (allMem isTransitive)

/-- A first-order formula for von Neumann ordinals. -/
def isOrdinalAt {β : Type} {n : ℕ} (t : ZFCForcingHL.SetFormula.Term β n) :
    setLanguage.BoundedFormula β n :=
  isTransitive t ⊓ allMem t (isTransitive (newVar n))

/-- Put a binary free relation in a unary context, with the first argument
stored after its static parameters and the second as the bounded variable. -/
def unaryVars {m : ℕ} : Fin m ⊕ Fin 2 → Fin (m + 1) ⊕ Fin 1 :=
  fun a => match a with
    | .inl i => .inl (Fin.castAdd 1 i)
    | .inr i => (![.inl (Fin.natAdd m 0), .inr 0] :
        Fin 2 → Fin (m + 1) ⊕ Fin 1) i

/-- Identity instantiation of a binary free relation in a binary context. -/
def binaryVars {m : ℕ} : Fin m ⊕ Fin 2 → Fin m ⊕ Fin 2 :=
  fun a => match a with
    | .inl i => .inl i
    | .inr i => .inr i

/-- Instantiate the second argument by the third bounded variable. -/
def smallerVars {m : ℕ} : Fin m ⊕ Fin 2 → Fin m ⊕ Fin 3 :=
  fun a => match a with
    | .inl i => .inl i
    | .inr i => (![.inr 0, .inr 2] : Fin 2 → Fin m ⊕ Fin 3) i

/-- The output is the first bounded variable, the input the second. -/
def leastCandidate {m : ℕ} (ψ : FreeFormula m 2) :
    setLanguage.BoundedFormula (Fin m) 2 :=
  isOrdinalAt (bvar 1) ⊓
    ((compile 2 ψ binaryVars) ⊓
      (((mem (bvar 2) (bvar 1)).imp (compile 3 ψ smallerVars).not)).all)

end SetFormula

section FormulaSemantics

variable {WR : (Fin 2 → M.carrier) → Prop} (R : FreeRep M 2 WR)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem realize_isTransitive_carrier {β : Type} {n : ℕ} {v : β → M.carrier}
    {xs : Fin n → M.carrier} (t : ZFCForcingHL.SetFormula.Term β n) :
    (InternalNames.SetFormula.isTransitive t).Realize v xs ↔
      (t.realize (Sum.elim v xs)).1.IsTransitive :=
  InternalNames.realize_isTransitive_of_mem M.transitive t
    (t.realize (Sum.elim v xs)).2

theorem realize_isOrdinalAt {β : Type} {n : ℕ} {v : β → M.carrier}
    (xs : Fin n → M.carrier) (t : ZFCForcingHL.SetFormula.Term β n) :
    (SetFormula.isOrdinalAt t).Realize v xs ↔
      ZFSet.IsOrdinal (t.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.isOrdinalAt,
    FirstOrder.Language.BoundedFormula.realize_inf,
    InternalNames.realize_allMem, realize_isTransitive_carrier,
    SetFormula.realize_newVar]
  rw [show (∀ a : M.carrier, a.1 ∈ (t.realize (Sum.elim v xs)).1 →
      (a.1).IsTransitive) ↔
      ∀ y : ZFSet.{u}, y ∈ (t.realize (Sum.elim v xs)).1 →
        y.IsTransitive by
    constructor
    · intro h y hy
      exact h ⟨y, M.transitive (t.realize (Sum.elim v xs)).2 hy⟩ hy
    · intro h a ha
      exact h a.1 ha]
  exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.symm


theorem realize_candidateUnary (e β : M.carrier) :
    (compile 1 R.formula SetFormula.unaryVars).Realize
      (Fin.append R.params ![e]) ![β] ↔ WR ![e, β] := by
  have hc := realize_compile R.formula SetFormula.unaryVars
    (Fin.append R.params ![e]) ![β]
  change (compile 1 R.formula SetFormula.unaryVars).Realize
    (Fin.append R.params ![e]) ![β] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (Fin.append R.params ![e]) ![β] ∘ SetFormula.unaryVars =
      Sum.elim R.params ![e, β] := by
    funext a
    cases a with
    | inl i => simp [SetFormula.unaryVars]
    | inr i => fin_cases i <;> simp [SetFormula.unaryVars]
  rw [hv]
  exact R.spec ![e, β]

theorem realize_candidateBinary (e α : M.carrier) :
    (compile 2 R.formula SetFormula.binaryVars).Realize R.params ![e, α] ↔
      WR ![e, α] := by
  have hc := realize_compile R.formula SetFormula.binaryVars R.params ![e, α]
  change (compile 2 R.formula SetFormula.binaryVars).Realize R.params ![e, α] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim R.params ![e, α] ∘ SetFormula.binaryVars =
      Sum.elim R.params ![e, α] := by
    funext a
    cases a <;> rfl
  rw [hv]
  exact R.spec ![e, α]

theorem realize_candidateSmaller (e α β : M.carrier) :
    (compile 3 R.formula SetFormula.smallerVars).Realize R.params ![e, α, β] ↔
      WR ![e, β] := by
  have hc := realize_compile R.formula SetFormula.smallerVars R.params ![e, α, β]
  change (compile 3 R.formula SetFormula.smallerVars).Realize R.params ![e, α, β] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim R.params ![e, α, β] ∘ SetFormula.smallerVars =
      Sum.elim R.params ![e, β] := by
    funext a
    cases a with
    | inl i => rfl
    | inr i => fin_cases i <;> simp [SetFormula.smallerVars]
  rw [hv]
  exact R.spec ![e, β]

/-- Semantic form of a least candidate. -/
def IsLeastCandidate (WR : (Fin 2 → M.carrier) → Prop) (e α : M.carrier) : Prop :=
  ZFSet.IsOrdinal α.1 ∧ WR ![e, α] ∧
    ∀ β : M.carrier, β.1 ∈ α.1 → ¬ WR ![e, β]

theorem binaryRealize_leastCandidate (e α : M.carrier) :
    BinaryRealize M.carrier (SetFormula.leastCandidate R.formula) R.params e α ↔
      IsLeastCandidate M WR e α := by
  change ((SetFormula.leastCandidate R.formula).Realize R.params ![e, α] ↔ _)
  simp [SetFormula.leastCandidate, realize_isOrdinalAt,
    realize_candidateBinary, realize_candidateSmaller, IsLeastCandidate]

end FormulaSemantics

/-- The successor ordinal as a carrier element. -/
noncomputable def succCarrier (α : M.carrier) : M.carrier where
  val := insert α.1 α.1
  property := by
    rw [ZFSet.insert_eq]
    exact union_pair_mem M (singleton_mem M α.2) α.2

/-- Candidates below one known candidate, used to get a least one by
Foundation. -/
noncomputable def candidateSet {WR : (Fin 2 → M.carrier) → Prop}
    (R : FreeRep M 2 WR) (e α : M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem (compile 1 R.formula SetFormula.unaryVars)
    (Fin.append R.params ![e]) (succCarrier M α).2)

theorem candidateSet_mem {WR : (Fin 2 → M.carrier) → Prop}
    (R : FreeRep M 2 WR) (e α : M.carrier) : candidateSet M R e α ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem (compile 1 R.formula SetFormula.unaryVars)
    (Fin.append R.params ![e]) (succCarrier M α).2)).1

theorem candidateSet_spec {WR : (Fin 2 → M.carrier) → Prop}
    (R : FreeRep M 2 WR) (e α β : M.carrier) :
    β.1 ∈ candidateSet M R e α ↔ β.1 ∈ insert α.1 α.1 ∧ WR ![e, β] := by
  rw [candidateSet, (Classical.choose_spec (M.sep_mem
    (compile 1 R.formula SetFormula.unaryVars) (Fin.append R.params ![e])
    (succCarrier M α).2)).2 β]
  exact and_congr_right fun _ => realize_candidateUnary M R e β

/-- Every nonempty class of ordinal candidates represented by a `FreeRep` has
an internally definable least element. -/
theorem leastCandidate_exists_unique {WR : (Fin 2 → M.carrier) → Prop}
    (R : FreeRep M 2 WR) (e : M.carrier)
    (hex : ∃ α : M.carrier, ZFSet.IsOrdinal α.1 ∧ WR ![e, α]) :
    ∃! α : M.carrier, IsLeastCandidate M WR e α := by
  obtain ⟨α, hαord, hαW⟩ := hex
  have hαC : α.1 ∈ candidateSet M R e α :=
    (candidateSet_spec M R e α α).mpr ⟨ZFSet.mem_insert _ _, hαW⟩
  have hne : candidateSet M R e α ≠ ∅ := by
    intro he
    rw [he] at hαC
    exact ZFSet.notMem_empty _ hαC
  obtain ⟨m, hmC, hmin⟩ := ZFSet.regularity _ hne
  have hmM : m ∈ M.carrier := M.transitive (candidateSet_mem M R e α) hmC
  let mc : M.carrier := ⟨m, hmM⟩
  have hmdata := (candidateSet_spec M R e α mc).mp hmC
  have hmord : ZFSet.IsOrdinal m := by
    rcases ZFSet.mem_insert_iff.mp hmdata.1 with heq | hmα
    · change ZFSet.IsOrdinal mc.1
      rw [heq]
      exact hαord
    · exact hαord.mem hmα
  have hleast : IsLeastCandidate M WR e mc := by
    refine ⟨hmord, hmdata.2, ?_⟩
    intro β hβm hβW
    have hβα : β.1 ∈ insert α.1 α.1 :=
      (ZFSet.isOrdinal_succ hαord).mem_trans hβm hmdata.1
    have hβC : β.1 ∈ candidateSet M R e α :=
      (candidateSet_spec M R e α β).mpr ⟨hβα, hβW⟩
    have hβinter : β.1 ∈ candidateSet M R e α ∩ m :=
      ZFSet.mem_inter.mpr ⟨hβC, hβm⟩
    rw [hmin] at hβinter
    exact ZFSet.notMem_empty _ hβinter
  refine ⟨mc, hleast, ?_⟩
  intro γ hγ
  obtain hmem | heq | hmem := ZFSet.IsOrdinal.mem_trichotomous hmord hγ.1
  · exact False.elim (hγ.2.2 mc hmem hleast.2.1)
  · exact Subtype.ext heq.symm
  · exact False.elim (hleast.2.2 γ hmem hγ.2.1)

/-- Collect all least candidates by genuine internal Replacement. -/
theorem collectLeastCandidates {WR : (Fin 2 → M.carrier) → Prop}
    (R : FreeRep M 2 WR) {A : M.carrier}
    (hex : ∀ e : M.carrier, e.1 ∈ A.1 →
      ∃ α : M.carrier, ZFSet.IsOrdinal α.1 ∧ WR ![e, α]) :
    ∃ D : M.carrier,
      (∀ α : M.carrier, α.1 ∈ D.1 → ZFSet.IsOrdinal α.1) ∧
      ∀ e : M.carrier, e.1 ∈ A.1 →
        ∃ α : M.carrier, α.1 ∈ D.1 ∧ WR ![e, α] := by
  have hfun : ∀ e : M.carrier, e.1 ∈ A.1 →
      ∃! α : M.carrier, BinaryRealize M.carrier
        (SetFormula.leastCandidate R.formula) R.params e α := by
    intro e he
    obtain ⟨α, hα, huniq⟩ := leastCandidate_exists_unique M R e (hex e he)
    refine ⟨α, (binaryRealize_leastCandidate M R e α).mpr hα, ?_⟩
    intro β hβ
    exact huniq β ((binaryRealize_leastCandidate M R e β).mp hβ)
  obtain ⟨D, hDM, hDspec⟩ := M.replacement (SetFormula.leastCandidate R.formula)
    R.params A.2 hfun
  let DC : M.carrier := ⟨D, hDM⟩
  refine ⟨DC, ?_, ?_⟩
  · intro α hαD
    obtain ⟨e, _heA, hform⟩ := (hDspec α).mp hαD
    exact ((binaryRealize_leastCandidate M R e α).mp hform).1
  · intro e heA
    obtain ⟨α, hα, _huniq⟩ := leastCandidate_exists_unique M R e (hex e heA)
    refine ⟨α, (hDspec α).mpr ⟨e, heA, (binaryRealize_leastCandidate M R e α).mpr hα⟩,
      hα.2.1⟩

/-- A union of a set of ordinals is an ordinal. -/
theorem isOrdinal_sUnion {D : ZFSet.{u}}
    (hD : ∀ α : ZFSet.{u}, α ∈ D → ZFSet.IsOrdinal α) :
    ZFSet.IsOrdinal D.sUnion := by
  constructor
  · intro x hx y hy
    obtain ⟨α, hαD, hxα⟩ := ZFSet.mem_sUnion.mp hx
    exact ZFSet.mem_sUnion_of_mem ((hD α hαD).mem_trans hy hxα) hαD
  · intro y z w hyz hzw hw
    obtain ⟨α, hαD, hwα⟩ := ZFSet.mem_sUnion.mp hw
    exact (hD α hαD).mem_trans' hyz hzw hwα

end MinimalCandidates

section CumulativeCover

open ZFCForcingTruth

variable (M : ZFCTransModel.{u})

/-- The binary relation `y ∈ V_α`, using a hierarchy approximant as the
first-order certificate. -/
def MemLevelRelation (args : Fin 2 → M.carrier) : Prop :=
  ∃ f : M.carrier, IsHierarchyApprox M (args 1) f ∧
    (args 0).1 ∈ levelValue M (args 1) f

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Variables for an approximant in the context `(y,α,f)`. -/
def memLevelApproxVars : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 3 :=
  fun a => match a with
    | .inl i => .inl (Fin.elim0 i)
    | .inr i => (![.inr 1, .inr 2] : Fin 2 → Fin 0 ⊕ Fin 3) i

/-- Variables for the level witness in the context `(y,α,f)`. -/
def memLevelWitnessVars : Fin 2 ⊕ Fin 1 → Fin 0 ⊕ Fin 3 :=
  fun a => match a with
    | .inl i => (![.inr 1, .inr 2] : Fin 2 → Fin 0 ⊕ Fin 3) i
    | .inr _ => .inr 0

/-- First-order certificate for `MemLevelRelation`. -/
def memLevel : setLanguage.BoundedFormula (Fin 0) 2 :=
  ((compile 3 RankHierarchy.SetFormula.hierarchyApprox.toFormula memLevelApproxVars) ⊓
    (compile 3 RankHierarchy.SetFormula.levelWitness.toFormula memLevelWitnessVars)).ex

end SetFormula

section MemLevelSemantics

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem realize_memLevelApprox (y α f : M.carrier) :
    (compile 3 RankHierarchy.SetFormula.hierarchyApprox.toFormula SetFormula.memLevelApproxVars).Realize
      (fun i => Fin.elim0 i) ![y, α, f] ↔ IsHierarchyApprox M α f := by
  have hc := realize_compile RankHierarchy.SetFormula.hierarchyApprox.toFormula SetFormula.memLevelApproxVars
    (fun i => Fin.elim0 i) ![y, α, f]
  change (compile 3 RankHierarchy.SetFormula.hierarchyApprox.toFormula SetFormula.memLevelApproxVars).Realize
    (fun i => Fin.elim0 i) ![y, α, f] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (fun i => Fin.elim0 i) ![y, α, f] ∘
      SetFormula.memLevelApproxVars = Sum.elim (fun i => Fin.elim0 i) ![α, f] := by
    funext a
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i => fin_cases i <;> simp [SetFormula.memLevelApproxVars]
  rw [hv]
  exact (freeRealize_toFormula RankHierarchy.SetFormula.hierarchyApprox (fun i => Fin.elim0 i) ![α, f]).trans
    (binaryRealize_hierarchyApprox M α f)

theorem realize_memLevelWitness (y α f : M.carrier) :
    (compile 3 RankHierarchy.SetFormula.levelWitness.toFormula SetFormula.memLevelWitnessVars).Realize
      (fun i => Fin.elim0 i) ![y, α, f] ↔ y.1 ∈ levelValue M α f := by
  have hc := realize_compile RankHierarchy.SetFormula.levelWitness.toFormula SetFormula.memLevelWitnessVars
    (fun i => Fin.elim0 i) ![y, α, f]
  change (compile 3 RankHierarchy.SetFormula.levelWitness.toFormula SetFormula.memLevelWitnessVars).Realize
    (fun i => Fin.elim0 i) ![y, α, f] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (fun i => Fin.elim0 i) ![y, α, f] ∘
      SetFormula.memLevelWitnessVars = Sum.elim ![α, f] ![y] := by
    funext a
    cases a with
    | inl i => fin_cases i <;> simp [SetFormula.memLevelWitnessVars]
    | inr i => fin_cases i; simp [SetFormula.memLevelWitnessVars]
  rw [hv]
  refine (freeRealize_toFormula RankHierarchy.SetFormula.levelWitness ![α, f] ![y]).trans ?_
  change UnaryRealize M.carrier SetFormula.levelWitness ![α, f] y ↔ _
  rw [unaryRealize_levelWitness]
  constructor
  · rintro ⟨β, W, hβ, hpair, hsub⟩
    exact (mem_levelValue M).mpr ⟨y.2, β.1, W.1, hβ, hpair, hsub⟩
  · intro hy
    obtain ⟨_hyM, β, W, hβ, hpair, hsub⟩ := (mem_levelValue M).mp hy
    have hβM : β ∈ M.carrier := M.transitive α.2 hβ
    have hWM : W ∈ M.carrier :=
      (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
    exact ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hsub⟩

set_option maxHeartbeats 800000 in
theorem binaryRealize_memLevel (y α : M.carrier) :
    BinaryRealize M.carrier SetFormula.memLevel (fun i => Fin.elim0 i) y α ↔
      MemLevelRelation M ![y, α] := by
  simp only [BinaryRealize, SetFormula.memLevel, MemLevelRelation,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingTruth.snoc_double, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact exists_congr fun f =>
    and_congr (realize_memLevelApprox M y α f) (realize_memLevelWitness M y α f)

end MemLevelSemantics

/-- A genuine `FreeRep` for membership in a cumulative level. -/
def memLevelRep : FreeRep M 2 (MemLevelRelation M) :=
  freeRepOfBounded SetFormula.memLevel (fun i => Fin.elim0 i) (by
    intro args
    have ha : args = ![args 0, args 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    exact binaryRealize_memLevel M (args 0) (args 1))

/-- Every internal set lies in an internal cumulative level.  The proof uses
well-founded induction and collects least levels of the members by the generic
`collectLeastCandidates` theorem. -/
theorem exists_memLevel_raw (x : ZFSet.{u}) :
    ∀ hxM : x ∈ M.carrier, ∃ α : M.carrier,
      ZFSet.IsOrdinal α.1 ∧ MemLevelRelation M ![⟨x, hxM⟩, α] := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hxM
    let xc : M.carrier := ⟨x, hxM⟩
    obtain ⟨D, hDord, hDcover⟩ := collectLeastCandidates M (memLevelRep M)
      (A := xc) (by
        intro y hyx
        exact ih y.1 (ZFSet.rank_lt_of_mem hyx) y.2)
    have hδord : ZFSet.IsOrdinal D.1.sUnion := by
      apply isOrdinal_sUnion
      intro α hαD
      exact hDord ⟨α, M.transitive D.2 hαD⟩ hαD
    let δ : M.carrier := ⟨D.1.sUnion, M.union_mem D.2⟩
    let fδ := canonicalApprox M δ hδord
    have hfδ : IsHierarchyApprox M δ fδ := canonicalApprox_spec M δ hδord
    have hxsub : x ⊆ levelValue M δ fδ := by
      intro y hyx
      let yc : M.carrier := ⟨y, M.transitive hxM hyx⟩
      obtain ⟨α, hαD, fα, hfα, hyV⟩ := hDcover yc hyx
      have hαord : ZFSet.IsOrdinal α.1 := hDord α hαD
      have hyrankα : ZFSet.rank y < ZFSet.rank α.1 :=
        ((mem_levelValue_rank_of_approx M hαord hfα α.1 α.2 hαord
          (fun _ h => h) y).mp hyV).2
      have hαsub : α.1 ⊆ δ.1 := by
        intro β hβα
        exact ZFSet.mem_sUnion_of_mem hβα hαD
      have hyrankδ : ZFSet.rank y < ZFSet.rank δ.1 :=
        hyrankα.trans_le (ZFSet.rank_mono hαsub)
      exact (mem_levelValue_rank_of_approx M hδord hfδ δ.1 δ.2 hδord
        (fun _ h => h) y).mpr ⟨yc.2, hyrankδ⟩
    let F := extendHierarchy M δ fδ
    refine ⟨succCarrier M δ, ZFSet.isOrdinal_succ hδord, F,
      isHierarchyApprox_extend M hδord hfδ, ?_⟩
    exact (mem_levelValue M).mpr
      ⟨hxM, δ.1, levelValue M δ fδ, ZFSet.mem_insert _ _,
        (mem_extendHierarchy M).mpr (Or.inl rfl), hxsub⟩

/-- Packaged cumulative coverage on the carrier. -/
theorem exists_memLevel (x : M.carrier) :
    ∃ α : M.carrier, ZFSet.IsOrdinal α.1 ∧ MemLevelRelation M ![x, α] :=
  exists_memLevel_raw M x.1 x.2

end CumulativeCover

section DefaultCandidates

open ZFCForcingTruth

variable (M : ZFCTransModel.{u})

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- First-order emptiness of a term. -/
def isEmptyAt {β : Type} {n : ℕ} (t : ZFCForcingHL.SetFormula.Term β n) :
    setLanguage.BoundedFormula β n :=
  (mem (newVar n) (lift t)).not.all

/-- Add a zero default when there is no good candidate at any ordinal. -/
def withDefault {m : ℕ} (ψ : FreeFormula m 2) :
    setLanguage.BoundedFormula (Fin m) 2 :=
  (compile 2 ψ binaryVars) ⊔
    (isEmptyAt (bvar 1) ⊓ (compile 3 ψ smallerVars).not.all)

end SetFormula

section DefaultSemantics

variable {WR : (Fin 2 → M.carrier) → Prop} (R : FreeRep M 2 WR)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem realize_isEmptyAt {β : Type} {n : ℕ} {v : β → M.carrier}
    {xs : Fin n → M.carrier} (t : ZFCForcingHL.SetFormula.Term β n) :
    (SetFormula.isEmptyAt t).Realize v xs ↔
      (t.realize (Sum.elim v xs)).1 = ∅ := by
  simp only [SetFormula.isEmptyAt,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_not,
    SetFormula.realize_mem, SetFormula.realize_lift, SetFormula.realize_newVar]
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    exact h ⟨z, M.transitive (t.realize (Sum.elim v xs)).2 hz⟩ hz
  · intro he z hz
    rw [he] at hz
    exact ZFSet.notMem_empty _ hz

/-- The good candidate or the zero default relation. -/
def WithDefaultRelation (WR : (Fin 2 → M.carrier) → Prop)
    (args : Fin 2 → M.carrier) : Prop :=
  WR args ∨ (args 1).1 = ∅ ∧ ∀ β : M.carrier, ¬ WR ![args 0, β]

theorem binaryRealize_withDefault (e α : M.carrier) :
    BinaryRealize M.carrier (SetFormula.withDefault R.formula) R.params e α ↔
      WithDefaultRelation M WR ![e, α] := by
  change ((SetFormula.withDefault R.formula).Realize R.params ![e, α] ↔ _)
  simp [SetFormula.withDefault, realize_candidateBinary,
    realize_candidateSmaller, realize_isEmptyAt, WithDefaultRelation]

end DefaultSemantics

/-- Package the defaulting construction as a `FreeRep`. -/
def withDefaultRep {WR : (Fin 2 → M.carrier) → Prop}
    (R : FreeRep M 2 WR) : FreeRep M 2 (WithDefaultRelation M WR) :=
  freeRepOfBounded (SetFormula.withDefault R.formula) R.params (by
    intro args
    have ha : args = ![args 0, args 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    exact binaryRealize_withDefault M R (args 0) (args 1))

end DefaultCandidates

section RankBound

open ZFCForcingTruth

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
variable {k : ℕ} (φ : setLanguage.BoundedFormula (Fin k) 2)
variable (π : Fin k → ZFSet.{u})

/-- An output name at a cumulative level. -/
def GoodOutputRelation (args : Fin 2 → M.carrier) : Prop :=
  ∃ ρ p η : M.carrier, (args 0).1 = ZFSet.pair ρ.1 p.1 ∧
    IsPName ℙ η.1 ∧ Forces ℙ p.1 φ π ![ρ.1, η.1] ∧
    MemLevelRelation M ![η, args 1]

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Variables for ternary forcing in `(e,α,ρ,p,η)`. -/
def goodForcesVars {mF mN mL : ℕ} : Fin mF ⊕ Fin 3 →
    Fin ((mF + mN) + mL) ⊕ Fin 5 :=
  fun a => match a with
    | .inl i => .inl (Fin.castAdd mL (Fin.castAdd mN i))
    | .inr i => (![.inr 3, .inr 2, .inr 4] : Fin 3 →
        Fin ((mF + mN) + mL) ⊕ Fin 5) i

/-- Variables for the hereditary-name predicate in `(e,α,ρ,p,η)`. -/
def goodNameVars {mF mN mL : ℕ} : Fin mN ⊕ Fin 1 →
    Fin ((mF + mN) + mL) ⊕ Fin 5 :=
  fun a => match a with
    | .inl i => .inl (Fin.castAdd mL (Fin.natAdd mF i))
    | .inr _ => .inr 4

/-- Variables for level membership in `(e,α,ρ,p,η)`. -/
def goodLevelVars {mF mN mL : ℕ} : Fin mL ⊕ Fin 2 →
    Fin ((mF + mN) + mL) ⊕ Fin 5 :=
  fun a => match a with
    | .inl i => .inl (Fin.natAdd (mF + mN) i)
    | .inr i => (![.inr 4, .inr 1] : Fin 2 →
        Fin ((mF + mN) + mL) ⊕ Fin 5) i

/-- Body of the good-output relation. -/
def goodOutputBody {mF mN mL : ℕ} (ψF : FreeFormula mF 3)
    (ψN : FreeFormula mN 1) (ψL : FreeFormula mL 2) :
    setLanguage.BoundedFormula (Fin ((mF + mN) + mL)) 5 :=
  isKPair (bvar 0) (bvar 2) (bvar 3) ⊓
    ((compile 5 ψN goodNameVars) ⊓
      ((compile 5 ψF goodForcesVars) ⊓ (compile 5 ψL goodLevelVars)))

/-- Existential output-name certificate. -/
def goodOutput {mF mN mL : ℕ} (ψF : FreeFormula mF 3)
    (ψN : FreeFormula mN 1) (ψL : FreeFormula mL 2) :
    setLanguage.BoundedFormula (Fin ((mF + mN) + mL)) 2 :=
  (goodOutputBody ψF ψN ψL).ex.ex.ex

end SetFormula

section GoodOutputSemantics

variable (F : FreeRep M 3 (ForcesRelation ℙ φ π))

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- Combined static parameters for the three representations. -/
def goodOutputParams : Fin ((F.m + (internalIsPNameRep ℙ).m) + (memLevelRep M).m) →
    M.carrier :=
  Fin.append (Fin.append F.params (internalIsPNameRep ℙ).params) (memLevelRep M).params

theorem realize_goodForces (e α ρ p η : M.carrier) :
    (compile 5 F.formula SetFormula.goodForcesVars).Realize
      (goodOutputParams φ π F) ![e, α, ρ, p, η] ↔
        Forces ℙ p.1 φ π ![ρ.1, η.1] := by
  have hc := realize_compile F.formula SetFormula.goodForcesVars
    (goodOutputParams φ π F) ![e, α, ρ, p, η]
  change (compile 5 F.formula SetFormula.goodForcesVars).Realize
    (goodOutputParams φ π F) ![e, α, ρ, p, η] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (goodOutputParams φ π F) ![e, α, ρ, p, η] ∘
      SetFormula.goodForcesVars = Sum.elim F.params ![p, ρ, η] := by
    funext a
    cases a with
    | inl i => simp [SetFormula.goodForcesVars, goodOutputParams]
    | inr i => fin_cases i <;> simp [SetFormula.goodForcesVars]
  rw [hv]
  have h := F.spec ![p, ρ, η]
  change _ ↔ Forces ℙ p.1 φ π
    (fun i => ((![p, ρ, η] : Fin 3 → M.carrier) i.succ).1) at h
  have hvec : (fun i => ((![p, ρ, η] : Fin 3 → M.carrier) i.succ).1) =
      ![ρ.1, η.1] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at h
  exact h

theorem realize_goodName (e α ρ p η : M.carrier) :
    (compile 5 (internalIsPNameRep ℙ).formula SetFormula.goodNameVars).Realize
      (goodOutputParams φ π F) ![e, α, ρ, p, η] ↔ IsPName ℙ η.1 := by
  have hc := realize_compile (internalIsPNameRep ℙ).formula SetFormula.goodNameVars
    (goodOutputParams φ π F) ![e, α, ρ, p, η]
  change (compile 5 (internalIsPNameRep ℙ).formula SetFormula.goodNameVars).Realize
    (goodOutputParams φ π F) ![e, α, ρ, p, η] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (goodOutputParams φ π F) ![e, α, ρ, p, η] ∘
      SetFormula.goodNameVars = Sum.elim (internalIsPNameRep ℙ).params ![η] := by
    funext a
    cases a with
    | inl i => simp [SetFormula.goodNameVars, goodOutputParams]
    | inr i => fin_cases i; simp [SetFormula.goodNameVars]
  rw [hv]
  exact (internalIsPNameRep ℙ).spec ![η]

theorem realize_goodLevel (e α ρ p η : M.carrier) :
    (compile 5 (memLevelRep M).formula SetFormula.goodLevelVars).Realize
      (goodOutputParams φ π F) ![e, α, ρ, p, η] ↔
        MemLevelRelation M ![η, α] := by
  have hc := realize_compile (memLevelRep M).formula SetFormula.goodLevelVars
    (goodOutputParams φ π F) ![e, α, ρ, p, η]
  change (compile 5 (memLevelRep M).formula SetFormula.goodLevelVars).Realize
    (goodOutputParams φ π F) ![e, α, ρ, p, η] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (goodOutputParams φ π F) ![e, α, ρ, p, η] ∘
      SetFormula.goodLevelVars = Sum.elim (memLevelRep M).params ![η, α] := by
    funext a
    cases a with
    | inl i => simp [SetFormula.goodLevelVars, goodOutputParams]
    | inr i => fin_cases i <;> simp [SetFormula.goodLevelVars]
  rw [hv]
  exact (memLevelRep M).spec ![η, α]

theorem realize_goodOutputBody (e α ρ p η : M.carrier) :
    (SetFormula.goodOutputBody F.formula (internalIsPNameRep ℙ).formula
      (memLevelRep M).formula).Realize (goodOutputParams φ π F)
      ![e, α, ρ, p, η] ↔
      (e.1 = ZFSet.pair ρ.1 p.1 ∧ IsPName ℙ η.1 ∧
        Forces ℙ p.1 φ π ![ρ.1, η.1] ∧ MemLevelRelation M ![η, α]) := by
  simp [SetFormula.goodOutputBody,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    realize_goodForces, realize_goodName, realize_goodLevel]

theorem binaryRealize_goodOutput (e α : M.carrier) :
    BinaryRealize M.carrier
      (SetFormula.goodOutput F.formula (internalIsPNameRep ℙ).formula
        (memLevelRep M).formula) (goodOutputParams φ π F) e α ↔
      GoodOutputRelation (ℙ := ℙ) φ π ![e, α] := by
  simp only [BinaryRealize, SetFormula.goodOutput, GoodOutputRelation,
    FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingTruth.snoc_double, ZFCForcingTruth.snoc_triple,
    ZFCForcingTruth.snoc_quad, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact exists_congr fun ρ => exists_congr fun p => exists_congr fun η =>
    realize_goodOutputBody φ π F e α ρ p η

end GoodOutputSemantics

/-- The good-output relation is first-order representable from just the given
formula-forcing representation. -/
def goodOutputRep (F : FreeRep M 3 (ForcesRelation ℙ φ π)) :
    FreeRep M 2 (GoodOutputRelation (ℙ := ℙ) φ π) :=
  freeRepOfBounded
    (SetFormula.goodOutput F.formula (internalIsPNameRep ℙ).formula
      (memLevelRep M).formula) (goodOutputParams φ π F) (by
    intro args
    have ha : args = ![args 0, args 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    exact binaryRealize_goodOutput φ π F (args 0) (args 1))

/-- Candidates with the zero default for inputs having no output name. -/
def outputCandidateRep (F : FreeRep M 3 (ForcesRelation ℙ φ π)) :
    FreeRep M 2 (WithDefaultRelation M (GoodOutputRelation (ℙ := ℙ) φ π)) :=
  withDefaultRep M (goodOutputRep φ π F)

/-- Every input has either a good output level or the zero default. -/
theorem outputCandidate_exists (e : M.carrier) :
    ∃ α : M.carrier, ZFSet.IsOrdinal α.1 ∧
      WithDefaultRelation M (GoodOutputRelation (ℙ := ℙ) φ π) ![e, α] := by
  classical
  by_cases h : ∃ ρ p η : M.carrier, e.1 = ZFSet.pair ρ.1 p.1 ∧
      IsPName ℙ η.1 ∧ Forces ℙ p.1 φ π ![ρ.1, η.1]
  · obtain ⟨ρ, p, η, he, hηN, hforce⟩ := h
    obtain ⟨α, hαord, hlevel⟩ := exists_memLevel M η
    exact ⟨α, hαord, Or.inl ⟨ρ, p, η, he, hηN, hforce, hlevel⟩⟩
  · let zero : M.carrier := ⟨∅, empty_mem M⟩
    refine ⟨zero, ZFSet.isOrdinal_empty, Or.inr ⟨rfl, ?_⟩⟩
    intro β hgood
    obtain ⟨ρ, p, η, he, hηN, hforce, _hlevel⟩ := hgood
    exact h ⟨ρ, p, η, he, hηN, hforce⟩

/-- Neeman's rank bound for one binary formula, from its genuine `FreeRep`.
No global uniformity wrapper, Truth instance, generic filter, or Choice is
used. -/
theorem pNameRankBound_of_forcesRep (F : FreeRep M 3 (ForcesRelation ℙ φ π))
    {A : ZFSet.{u}} (hA : A ∈ M.carrier) :
    ∃ δ : ZFSet.{u}, IsInternalOrdinal M δ ∧
      ∀ ρ p : ZFSet.{u}, ρ ∈ A → p ∈ ℙ.P →
        (∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
          Forces ℙ p φ π ![ρ, η]) →
        ∃ η : ZFSet.{u}, η ∈ M.carrier ∧ IsPName ℙ η ∧
          ZFSet.rank η < ZFSet.rank δ ∧ Forces ℙ p φ π ![ρ, η] := by
  classical
  let AC : M.carrier := ⟨A, hA⟩
  let EC : M.carrier := ⟨internalProd M hA ℙ.P_mem, internalProd_mem M hA ℙ.P_mem⟩
  obtain ⟨D, hDord, hDcover⟩ := collectLeastCandidates M (outputCandidateRep φ π F)
    (A := EC) (fun e _he => outputCandidate_exists φ π e)
  have hδord : ZFSet.IsOrdinal D.1.sUnion := by
    apply isOrdinal_sUnion
    intro α hαD
    exact hDord ⟨α, M.transitive D.2 hαD⟩ hαD
  refine ⟨D.1.sUnion, ⟨M.union_mem D.2, hδord⟩, ?_⟩
  intro ρ p hρ hp hex
  let ρc : M.carrier := ⟨ρ, M.transitive hA hρ⟩
  let pc : M.carrier := ⟨p, ℙ.mem_carrier hp⟩
  let e : M.carrier := ⟨ZFSet.pair ρ p, pair_mem_pair M ρc.2 pc.2⟩
  have heE : e.1 ∈ EC.1 := by
    exact (mem_internalProd M hA ℙ.P_mem).mpr
      (ZFSet.pair_mem_prod.mpr ⟨hρ, hp⟩)
  obtain ⟨α, hαD, hcand⟩ := hDcover e heE
  rcases hcand with hgood | hdefault
  · obtain ⟨ρ', p', η, hepair, hηN, hforce, f, hf, hηlevel⟩ := hgood
    have heq : ZFSet.pair ρ p = ZFSet.pair ρ'.1 p'.1 := hepair
    obtain ⟨hρeq, hpeq⟩ := ZFSet.pair_inj.mp heq
    rw [← hρeq, ← hpeq] at hforce
    have hαord : ZFSet.IsOrdinal α.1 := hDord α hαD
    have hrankα : ZFSet.rank η.1 < ZFSet.rank α.1 :=
      ((mem_levelValue_rank_of_approx M hαord hf α.1 α.2 hαord
        (fun _ h => h) η.1).mp hηlevel).2
    have hαsub : α.1 ⊆ D.1.sUnion := by
      intro β hβα
      exact ZFSet.mem_sUnion_of_mem hβα hαD
    exact ⟨η.1, η.2, hηN, hrankα.trans_le (ZFSet.rank_mono hαsub), hforce⟩
  · obtain ⟨_hαzero, hno⟩ := hdefault
    obtain ⟨η, hηM, hηN, hforce⟩ := hex
    let ηc : M.carrier := ⟨η, hηM⟩
    obtain ⟨β, _hβord, hlevel⟩ := exists_memLevel M ηc
    have hgood : GoodOutputRelation (ℙ := ℙ) φ π ![e, β] :=
      ⟨ρc, pc, ηc, rfl, hηN, hforce, hlevel⟩
    exact False.elim (hno β hgood)

end RankBound

end RankHierarchy

namespace RankHierarchy.NeemanClosure

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem.NeemanReplacement

universe u

/-- The effective Neeman rank bound for every forcing poset on a transitive
ZFC carrier. -/
theorem pNameRankBound {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    PNameRankBound ℙ := by
  intro k φ π hπ A hA
  exact RankHierarchy.pNameRankBound_of_forcesRep φ π
    ((ZFCForcingTruth.ForcesInduction.uniformRepresentation ℙ).forces φ π hπ) hA

/-- Internal hereditary-name levels follow from the newly constructed
cumulative hierarchy and the canonical bounded `IsPName` formula. -/
theorem hasPNameLevels {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    HasPNameLevels ℙ := by
  apply pNameLevels_of_vonNeumann (RankHierarchy.hasVonNeumannLevels M)
  refine ⟨InternalNames.SetFormula.isPName, ?_⟩
  intro η
  exact (InternalNames.isPName_iff_unaryRealize M ℙ η).symm

/-- The output-name collection required by Neeman Replacement, now discharged
without an external family or Choice. -/
theorem pNameOutputCollection {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    PNameOutputCollection ℙ :=
  outputCollection_of_rankBound (pNameRankBound ℙ) (hasPNameLevels ℙ)

end RankHierarchy.NeemanClosure

#print axioms RankHierarchy.hasVonNeumannLevels
#print axioms RankHierarchy.exists_memLevel
#print axioms RankHierarchy.pNameRankBound_of_forcesRep
#print axioms RankHierarchy.NeemanClosure.pNameRankBound
#print axioms RankHierarchy.NeemanClosure.hasPNameLevels
#print axioms RankHierarchy.NeemanClosure.pNameOutputCollection

namespace ZFCForcingIntegration

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem
open ZFCForcingTruth

universe u

namespace UniformRepresentation

open SetFormula

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}

/-- In the context `z,w,ρ,η,p`, put the condition and the two names of a
binary forcing relation in the positions `p,ρ,η`. -/
def binaryForcingVars {k : ℕ} (R : UniformRepresentation ℙ)
    (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) :
    let rep := R.forces φ π hπ
    Fin rep.m ⊕ Fin 3 → Fin rep.m ⊕ Fin 5 :=
  fun a => match a with
    | .inl i => .inl i
    | .inr i => .inr (![4, 2, 3] i)

/-- A unary formula selecting triples `⟨⟨ρ,η⟩,p⟩` which belong to the
uniform graph of a binary forcing formula. -/
def binaryForcingFormula {k : ℕ} (R : UniformRepresentation ℙ)
    (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) :
    setLanguage.BoundedFormula (Fin (R.forces φ π hπ).m) 1 :=
  (isKPair (bvar (1 : Fin 5)) (bvar 2) (bvar 3) ⊓
    (isKPair (bvar 0) (bvar 1) (bvar 4) ⊓
      compile 5 (R.forces φ π hπ).formula
        (binaryForcingVars R φ π hπ))).ex.ex.ex.ex

/-- Exact semantics of `binaryForcingFormula`; in particular there is no
restriction of the forcing relation to a condition predicate added here. -/
theorem unaryRealize_binaryForcingFormula {k : ℕ}
    (R : UniformRepresentation ℙ)
    (φ : setLanguage.BoundedFormula (Fin k) 2)
    (π : Fin k → ZFSet.{u}) (hπ : InternalNames ℙ π) (z : M.carrier) :
    UnaryRealize M.carrier (binaryForcingFormula R φ π hπ)
      (R.forces φ π hπ).params z ↔
      ∃ ρ η p : M.carrier,
        z.1 = ZFSet.pair (ZFSet.pair ρ.1 η.1) p.1 ∧
          Forces ℙ p.1 φ π ![ρ.1, η.1] := by
  let rep := R.forces φ π hπ
  let _ := carrierStructure M.carrier
  have hforce (w ρ η p : M.carrier) :
      (compile 5 rep.formula (binaryForcingVars R φ π hπ)).Realize
        rep.params ![z, w, ρ, η, p] ↔ Forces ℙ p.1 φ π ![ρ.1, η.1] := by
    have hc := realize_compile rep.formula (binaryForcingVars R φ π hπ)
      rep.params ![z, w, ρ, η, p]
    change (compile 5 rep.formula (binaryForcingVars R φ π hπ)).Realize
      rep.params ![z, w, ρ, η, p] ↔ _ at hc
    rw [hc]
    have hvars : Sum.elim rep.params ![z, w, ρ, η, p] ∘
        binaryForcingVars R φ π hπ = Sum.elim rep.params ![p, ρ, η] := by
      funext a
      cases a with
      | inl i => simp [binaryForcingVars]
      | inr i => fin_cases i <;> simp [binaryForcingVars]
    rw [hvars]
    have hargs : (fun i => ((![p, ρ, η] : Fin 3 → M.carrier) i.succ).1) =
        ![ρ.1, η.1] := by
      funext i
      fin_cases i <;> rfl
    simpa only [FreeRealize, ForcesRelation, hargs, Matrix.cons_val_zero] using
      rep.spec ![p, ρ, η]
  have hforce' (w ρ η p : M.carrier) :
      (compile 5 (R.forces φ π hπ).formula (binaryForcingVars R φ π hπ)).Realize
        (R.forces φ π hπ).params ![z, w, ρ, η, p] ↔
          Forces ℙ p.1 φ π ![ρ.1, η.1] := hforce w ρ η p
  unfold UnaryRealize
  simp only [binaryForcingFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  have h5 : ∀ w ρ η p : M.carrier,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![z] w) ρ) η) p =
        ![z, w, ρ, η, p] := by
    intro w ρ η p
    funext i
    fin_cases i <;> rfl
  simp_rw [h5]
  simp only [realize_isKPair_carrier (C := M.carrier)
    (htrans := M.transitive) (hpair := M.pair_mem), realize_bvar]
  simp_rw [hforce']
  constructor
  · rintro ⟨w, ρ, η, p, hw, hz, hF⟩
    change w.1 = ZFSet.pair ρ.1 η.1 at hw
    change z.1 = ZFSet.pair w.1 p.1 at hz
    exact ⟨ρ, η, p, by rw [hz, hw], hF⟩
  · rintro ⟨ρ, η, p, hz, hF⟩
    exact ⟨⟨ZFSet.pair ρ.1 η.1, pair_mem_pair M ρ.2 η.2⟩, ρ, η, p,
      rfl, hz, hF⟩

/-- The same bounded representation which gives unary graphs also gives the
ternary graphs required by Neeman Replacement.  Only internal Separation in
`M` is used. -/
theorem uniformBinary (R : UniformRepresentation ℙ) :
    ZFCForcingTheorem.NeemanReplacement.UniformBinaryForcing ℙ := by
  intro k φ π hπ A D hA hD
  let c := internalProd M (internalProd_mem M hA hD) ℙ.P_mem
  let predC : ZFSet.{u} → Prop := fun z => ∃ ρ η p : M.carrier,
    z = ZFSet.pair (ZFSet.pair ρ.1 η.1) p.1 ∧ Forces ℙ p.1 φ π ![ρ.1, η.1]
  have hc : c ∈ M.carrier := internalProd_mem M (internalProd_mem M hA hD) ℙ.P_mem
  have hsem : ∀ z : M.carrier, z.1 ∈ c →
      (UnaryRealize M.carrier (binaryForcingFormula R φ π hπ)
        (R.forces φ π hπ).params z ↔ predC z.1) := by
    intro z _hz
    simpa [predC] using unaryRealize_binaryForcingFormula R φ π hπ z
  have hmem : ZFSet.sep predC c ∈ M.carrier :=
    ZFCForcingTheorem.sep_mem_of_unaryRealize hc predC
      (binaryForcingFormula R φ π hπ) (R.forces φ π hπ).params hsem
  have heq : ZFCForcingTheorem.NeemanReplacement.binaryForcingSet ℙ φ π A D =
      ZFSet.sep predC c := by
    apply ZFSet.ext
    intro z
    rw [ZFCForcingTheorem.NeemanReplacement.mem_binaryForcingSet, ZFSet.mem_sep]
    constructor
    · rintro ⟨ρ, η, p, hρ, hη, hp, rfl, hF⟩
      have hρM : ρ ∈ M.carrier := M.transitive hA hρ
      have hηM : η ∈ M.carrier := M.transitive hD hη
      have hpM : p ∈ M.carrier := ℙ.mem_carrier hp
      have hinner : ZFSet.pair ρ η ∈ internalProd M hA hD :=
        (mem_internalProd M hA hD).mpr (ZFSet.pair_mem_prod.mpr ⟨hρ, hη⟩)
      have hz : ZFSet.pair (ZFSet.pair ρ η) p ∈ c :=
        (mem_internalProd M (internalProd_mem M hA hD) ℙ.P_mem).mpr
          (ZFSet.pair_mem_prod.mpr ⟨hinner, hp⟩)
      exact ⟨hz, ⟨⟨ρ, hρM⟩, ⟨η, hηM⟩, ⟨p, hpM⟩, rfl, hF⟩⟩
    · rintro ⟨hz, ρ, η, p, rfl, hF⟩
      have hprod := ZFSet.pair_mem_prod.mp
        ((mem_internalProd M (internalProd_mem M hA hD) ℙ.P_mem).mp hz)
      have hinner := ZFSet.pair_mem_prod.mp ((mem_internalProd M hA hD).mp hprod.1)
      exact ⟨ρ.1, η.1, p.1, hinner.1, hinner.2, hprod.2, rfl, hF⟩
  rw [heq]
  exact hmem

end UniformRepresentation

end ZFCForcingIntegration

#print axioms ZFCForcingIntegration.UniformRepresentation.unaryRealize_binaryForcingFormula
#print axioms ZFCForcingIntegration.UniformRepresentation.uniformBinary

namespace ZFCForcingIntegration

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem
open ZFCForcingTruth

universe u

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- All fields preceding Choice in the name extension.  The output collection
is an explicit argument, not a hidden global premise. -/
def preChoiceModel (R : UniformRepresentation ℙ)
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G) : PreChoiceModel.{u} where
  carrier := mgCarrier ℙ G
  transitive := fun hx hy => mgCarrier_transitive hx hy
  pair_mem := fun ha hb => pair_mem_mgCarrier hG.one_mem ha hb
  union_mem := fun ha => union_mem_mgCarrier hG ha
  sep_mem := ZFCForcingTheorem.sep_mem_mgCarrier_of_uniform
    R.forcingTheoremHolds hG R.uniformUnary
  powerset_mem := fun hx => powerset_mem_mgCarrier_of_uniform
    R.forcingTheoremHolds R.uniformForcingDefinability hG hx
  replacement := ZFCForcingTheorem.NeemanReplacement.internalReplacement_of_uniformBinary
    R.forcingTheoremHolds (UniformRepresentation.uniformBinary R) C hG

/-- Integration of the residual ZFC fields.  This is intentionally named
`of_remaining_data`: the output collection and well-orderable injections are
still visible inputs, so this theorem alone is not the unconditional goal. -/
theorem pNameGenericExtension_of_remaining_data (hN : NameClosed ℙ)
    (R : UniformRepresentation ℙ)
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) : PNameGenericExtension ℙ G :=
  let N := preChoiceModel R C hG
  { generic := hG
    names := hN
    union_mem := N.union_mem
    sep_mem := N.sep_mem
    powerset_mem := N.powerset_mem
    replacement := N.replacement
    choice := internalChoice_of_wellOrderableInjections N W }

/-- The integrated record gives a genuine forcing extension of its packaged
model, not merely an existential assertion unrelated to the constructed data. -/
theorem forcingExtends_of_remaining_data (hN : NameClosed ℙ)
    (R : UniformRepresentation ℙ)
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) :
    ForcingExtends M
      (pNameGenericExtension_of_remaining_data hN R C hG W).toZFCTransModel :=
  forcingExtends_mgModel _

end ZFCForcingIntegration

#print axioms ZFCForcingIntegration.preChoiceModel
#print axioms ZFCForcingIntegration.pNameGenericExtension_of_remaining_data
#print axioms ZFCForcingIntegration.forcingExtends_of_remaining_data

namespace ZFCForcingIntegration

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem
open ZFCForcingTruth

universe u

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- Public integration from the primitive free graphs.  No
`UniformRepresentation` is assumed; it is constructed internally by `ofGraphs`.
The two remaining non-graph inputs are still deliberately explicit. -/
theorem pNameGenericExtension_of_graphs_and_remaining_data (hN : NameClosed ℙ)
    (eq : FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1))
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1))
    (forces : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
      FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) : PNameGenericExtension ℙ G :=
  pNameGenericExtension_of_remaining_data hN
    (ZFCForcingTruth.UniformRepresentation.ofGraphs eq mem forces) C hG W

/-- Final relation for the model built directly from the primitive graphs. -/
theorem forcingExtends_of_graphs_and_remaining_data (hN : NameClosed ℙ)
    (eq : FreeRep M 3 (fun args => forcesEq ℙ (args 0).1 (args 1).1 (args 2).1))
    (mem : FreeRep M 3 (fun args => forcesMem ℙ (args 0).1 (args 1).1 (args 2).1))
    (forces : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}), InternalNames ℙ π →
      FreeRep M (n + 1) (ForcesRelation ℙ φ π))
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) :
    ForcingExtends M
      (pNameGenericExtension_of_graphs_and_remaining_data
        hN eq mem forces C hG W).toZFCTransModel :=
  forcingExtends_mgModel _

end ZFCForcingIntegration

#print axioms ZFCForcingIntegration.pNameGenericExtension_of_graphs_and_remaining_data
#print axioms ZFCForcingIntegration.forcingExtends_of_graphs_and_remaining_data

namespace ZFCForcingIntegration

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem
open ZFCForcingTruth

universe u

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- The effective uniform representation: both atomic graphs and the formula
induction are concrete constructions, not premises. -/
noncomputable def canonicalUniformRepresentation (ℙ : ForcingPoset M) :
    UniformRepresentation ℙ :=
  ZFCForcingTruth.ForcesInduction.uniformRepresentation ℙ

/-- Effective forcing theorem for every ground model and internal forcing
poset. No `NameClosed`, genericity, Choice, or rank hypothesis is needed. -/
theorem forcingTheoremHolds (ℙ : ForcingPoset M) : ForcingTheoremHolds ℙ :=
  (canonicalUniformRepresentation ℙ).forcingTheoremHolds

/-- The pre-Choice model with only Replacement's collection input left. -/
noncomputable def preChoiceModel_of_outputCollection
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G) : PreChoiceModel.{u} :=
  preChoiceModel (canonicalUniformRepresentation ℙ) C hG

/-- Generic-extension integration after the two still-independent producers.
This theorem does not assert that those producers have already been supplied. -/
theorem pNameGenericExtension_of_outputCollection_and_wellOrderableInjections
    (hN : NameClosed ℙ)
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) : PNameGenericExtension ℙ G :=
  pNameGenericExtension_of_remaining_data hN (canonicalUniformRepresentation ℙ) C hG W

/-- The exact forcing-extension relation for the preceding integrated model. -/
theorem forcingExtends_of_outputCollection_and_wellOrderableInjections
    (hN : NameClosed ℙ)
    (C : ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) :
    ForcingExtends M
      (pNameGenericExtension_of_outputCollection_and_wellOrderableInjections
        hN C hG W).toZFCTransModel :=
  forcingExtends_mgModel _

/-- Neeman's output collection is now an effective theorem for every poset,
not an assumed rank bound or an external choice of output names. -/
theorem canonicalOutputCollection (ℙ : ForcingPoset M) :
    ZFCForcingTheorem.NeemanReplacement.PNameOutputCollection ℙ :=
  RankHierarchy.NeemanClosure.pNameOutputCollection ℙ

/-- Every field before Choice is now constructed without residual premises. -/
noncomputable def canonicalPreChoiceModel (hG : IsMGenericFilter ℙ G) :
    PreChoiceModel.{u} :=
  preChoiceModel_of_outputCollection (canonicalOutputCollection ℙ) hG

/-- Integration with only the Choice producer left explicit. -/
theorem pNameGenericExtension_of_wellOrderableInjections (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) : PNameGenericExtension ℙ G :=
  pNameGenericExtension_of_outputCollection_and_wellOrderableInjections
    hN (canonicalOutputCollection ℙ) hG W

/-- The exact forcing-extension model when Choice is supplied by internal
well-orderable injections. -/
theorem forcingExtends_of_wellOrderableInjections (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) :
    ForcingExtends M
      (pNameGenericExtension_of_wellOrderableInjections hN hG W).toZFCTransModel :=
  forcingExtends_mgModel _

end ZFCForcingIntegration

#print axioms ZFCForcingIntegration.canonicalUniformRepresentation
#print axioms ZFCForcingIntegration.forcingTheoremHolds
#print axioms ZFCForcingIntegration.preChoiceModel_of_outputCollection
#print axioms ZFCForcingIntegration.pNameGenericExtension_of_outputCollection_and_wellOrderableInjections
#print axioms ZFCForcingIntegration.forcingExtends_of_outputCollection_and_wellOrderableInjections
#print axioms ZFCForcingIntegration.canonicalOutputCollection
#print axioms ZFCForcingIntegration.canonicalPreChoiceModel
#print axioms ZFCForcingIntegration.pNameGenericExtension_of_wellOrderableInjections
#print axioms ZFCForcingIntegration.forcingExtends_of_wellOrderableInjections

namespace ZFCForcingIntegration.ChoicePackaging

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem
open ZFCForcingTruth

universe u

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- Complete the canonical pre-Choice model directly from internal Choice. -/
theorem pNameGenericExtension_of_internalChoice (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G)
    (hchoice : InternalChoice (mgCarrier ℙ G)) : PNameGenericExtension ℙ G :=
  let N := ZFCForcingIntegration.canonicalPreChoiceModel hG
  { generic := hG
    names := hN
    union_mem := N.union_mem
    sep_mem := N.sep_mem
    powerset_mem := N.powerset_mem
    replacement := N.replacement
    choice := hchoice }

/-- The model completed from internal Choice is a genuine forcing extension. -/
theorem forcingExtends_of_internalChoice (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G)
    (hchoice : InternalChoice (mgCarrier ℙ G)) :
    ForcingExtends M
      (pNameGenericExtension_of_internalChoice hN hG hchoice).toZFCTransModel :=
  forcingExtends_mgModel _

/-- Bundle the canonical `W`-interface as a model with the exact name carrier. -/
theorem exists_forcingExtends_of_wellOrderableInjections (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G)
    (W : WellOrderableInjections (mgCarrier ℙ G)) :
    ∃ N : ZFCTransModel.{u},
      ForcingExtends M N ∧ N.carrier = mgCarrier ℙ G := by
  let E := ZFCForcingIntegration.pNameGenericExtension_of_wellOrderableInjections
    hN hG W
  exact ⟨E.toZFCTransModel, forcingExtends_mgModel E, rfl⟩

/-- Bundle the direct Choice interface in the same existential form. -/
theorem exists_forcingExtends_of_internalChoice (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G)
    (hchoice : InternalChoice (mgCarrier ℙ G)) :
    ∃ N : ZFCTransModel.{u},
      ForcingExtends M N ∧ N.carrier = mgCarrier ℙ G := by
  let E := pNameGenericExtension_of_internalChoice hN hG hchoice
  exact ⟨E.toZFCTransModel, forcingExtends_of_internalChoice hN hG hchoice, rfl⟩

/-! An effective positive control on the genuine singleton generic filter.
The full-carrier Choice fact below is deliberately special to this control;
it is not used by either general packaging theorem above. -/

/-- Name closure is immediate over the full ambient carrier. -/
theorem trivialFullNameClosed : NameClosed (trivialPoset fullZFCTransModel.{u}) where
  checkName_mem := fun _ => mem_fullZFCTransModel _
  gName_mem := mem_fullZFCTransModel _

/-- Internal Choice on the full trivial name extension, transported along its
proved carrier equality. -/
theorem trivialFullInternalChoice :
    InternalChoice (mgCarrier (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u})) := by
  rw [mgCarrier_eq_univ_of_full _ (trivialPoset_generic fullZFCTransModel).one_mem]
  exact fullZFCTransModel.choice

/-- Over the full ambient model, an internal well-order on `a` and the
identity graph `ZFSet.map id a` give the injection required by `W`.  This is a
positive-control construction, not a claim about an arbitrary subcarrier. -/
theorem fullModelWellOrderableInjections :
    WellOrderableInjections fullZFCTransModel.{u}.carrier := by
  let _ : ZFSet.Definable₁ (id : ZFSet.{u} → ZFSet.{u}) :=
    Classical.allZFSetDefinable _
  intro a ha
  obtain ⟨s, hs⟩ := fullZFCTransModel.choice ha
  refine ⟨a, s, ZFSet.map id a, ha, hs, mem_fullZFCTransModel _, ?_, ?_⟩
  · exact ZFSet.map_isFunc.mpr (fun _ hz => hz)
  · intro x₁ hx₁ x₂ _hx₂ i h₁ h₂
    obtain ⟨z₁, _hz₁, he₁⟩ := ZFSet.mem_map.mp h₁
    obtain ⟨z₂, _hz₂, he₂⟩ := ZFSet.mem_map.mp h₂
    have hp₁ := ZFSet.pair_inj.mp he₁
    have hp₂ := ZFSet.pair_inj.mp he₂
    exact hp₁.1.symm.trans (hp₁.2.trans (hp₂.2.symm.trans hp₂.1))

/-- The identity-graph control transported to the genuine trivial generic. -/
theorem trivialFullWellOrderableInjections :
    WellOrderableInjections (mgCarrier (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u})) := by
  rw [mgCarrier_eq_univ_of_full _ (trivialPoset_generic fullZFCTransModel).one_mem]
  exact fullModelWellOrderableInjections

/-- The original canonical `W` wrapper on an effective generic filter. -/
theorem trivialFullExtensionW :
    PNameGenericExtension (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u}) :=
  ZFCForcingIntegration.pNameGenericExtension_of_wellOrderableInjections
    trivialFullNameClosed (trivialPoset_generic fullZFCTransModel)
    trivialFullWellOrderableInjections

/-- The original canonical `ForcingExtends` wrapper on the same generic. -/
theorem trivialFullForcingExtendsW :
    ForcingExtends fullZFCTransModel.{u} trivialFullExtensionW.toZFCTransModel :=
  ZFCForcingIntegration.forcingExtends_of_wellOrderableInjections
    trivialFullNameClosed (trivialPoset_generic fullZFCTransModel)
    trivialFullWellOrderableInjections

/-- The direct Choice interface instantiated on an effective generic filter. -/
theorem trivialFullExtension :
    PNameGenericExtension (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u}) :=
  pNameGenericExtension_of_internalChoice trivialFullNameClosed
    (trivialPoset_generic fullZFCTransModel) trivialFullInternalChoice

/-- The effective control really yields `ForcingExtends`, not just a bundle of
closure fields. -/
theorem trivialFullForcingExtends :
    ForcingExtends fullZFCTransModel.{u} trivialFullExtension.toZFCTransModel :=
  forcingExtends_of_internalChoice trivialFullNameClosed
    (trivialPoset_generic fullZFCTransModel) trivialFullInternalChoice

/-- As expected for this positive control, the packaged extension is the full
ambient model. -/
theorem trivialFullExtension_eq :
    trivialFullExtension.toZFCTransModel = fullZFCTransModel.{u} :=
  zfcTransModel_ext
    (mgCarrier_eq_univ_of_full _ (trivialPoset_generic fullZFCTransModel).one_mem)

end ZFCForcingIntegration.ChoicePackaging

#print axioms ZFCForcingIntegration.ChoicePackaging.pNameGenericExtension_of_internalChoice
#print axioms ZFCForcingIntegration.ChoicePackaging.forcingExtends_of_internalChoice
#print axioms ZFCForcingIntegration.ChoicePackaging.exists_forcingExtends_of_wellOrderableInjections
#print axioms ZFCForcingIntegration.ChoicePackaging.fullModelWellOrderableInjections
#print axioms ZFCForcingIntegration.ChoicePackaging.trivialFullWellOrderableInjections
#print axioms ZFCForcingIntegration.ChoicePackaging.trivialFullExtensionW
#print axioms ZFCForcingIntegration.ChoicePackaging.trivialFullForcingExtendsW
#print axioms ZFCForcingIntegration.ChoicePackaging.trivialFullExtension
#print axioms ZFCForcingIntegration.ChoicePackaging.trivialFullForcingExtends
#print axioms ZFCForcingIntegration.ChoicePackaging.trivialFullExtension_eq

namespace ZFCForcingAudit

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula

universe u

namespace SetFormula

/-- The distinguished set is an ordered pair with equal coordinates in the
sole parameter. -/
def diagonalPredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  ((((mem (bvar (1 : Fin 3)) (param (0 : Fin 1))) ⊓
    (mem (bvar (2 : Fin 3)) (param 0))) ⊓
    isKPair (bvar (0 : Fin 3)) (bvar 1) (bvar 2)) ⊓
    eq (bvar (1 : Fin 3)) (bvar 2)).ex.ex

end SetFormula

/-- The identity graph on a set, as a set of Kuratowski pairs. -/
noncomputable def identityGraph (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => x = y) a a

@[simp] theorem mem_identityGraph {a z : ZFSet.{u}} :
    z ∈ identityGraph a ↔ ∃ x ∈ a, z = ZFSet.pair x x := by
  rw [identityGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, _hy, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, x, hx, rfl, rfl⟩

section PreChoice

variable (N : PreChoiceModel.{u})

theorem unaryRealize_diagonalPredicate {a : ZFSet.{u}} (ha : a ∈ N.carrier)
    (z : N.carrier) :
    UnaryRealize N.carrier SetFormula.diagonalPredicate ![⟨a, ha⟩] z ↔
      ∃ x : N.carrier, x.1 ∈ a ∧ z.1 = ZFSet.pair x.1 x.1 := by
  let _ := carrierStructure N.carrier
  change (SetFormula.diagonalPredicate.Realize ![⟨a, ha⟩] ![z] ↔ _)
  rw [SetFormula.diagonalPredicate]
  simp_rw [FirstOrder.Language.BoundedFormula.realize_ex]
  constructor
  · rintro ⟨x, y, hxy⟩
    rw [FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_inf,
      SetFormula.realize_isKPair_carrier _ _ _ N.transitive N.pair_mem,
      SetFormula.realize_eq] at hxy
    refine ⟨x, ?_, ?_⟩
    · have h := (SetFormula.realize_mem _ _).mp hxy.1.1.1
      simpa using h
    · have hz : z.1 = ZFSet.pair x.1 y.1 := by simpa using hxy.1.2
      have heq : x = y := by simpa using hxy.2
      simpa [heq] using hz
  · rintro ⟨x, hxa, hz⟩
    refine ⟨x, x, ?_⟩
    rw [FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_inf,
      SetFormula.realize_isKPair_carrier _ _ _ N.transitive N.pair_mem,
      SetFormula.realize_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · apply (SetFormula.realize_mem _ _).mpr
      simpa using hxa
    · apply (SetFormula.realize_mem _ _).mpr
      simpa using hxa
    · simpa using hz
    · rfl

/-- Formula separation puts the identity graph in every pre-Choice carrier. -/
theorem identityGraph_mem {a : ZFSet.{u}} (ha : a ∈ N.carrier) :
    identityGraph a ∈ N.carrier := by
  obtain ⟨b, hb, hspec⟩ := N.sep_mem SetFormula.diagonalPredicate
    ![⟨a, ha⟩] (N.pairBound_mem ha ha)
  have heq : b = identityGraph a := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzM := N.transitive hb hz
      obtain ⟨_hzbound, hform⟩ := (hspec ⟨z, hzM⟩).mp hz
      obtain ⟨x, hxa, hx⟩ := (unaryRealize_diagonalPredicate N ha ⟨z, hzM⟩).mp hform
      exact mem_identityGraph.mpr ⟨x.1, hxa, hx⟩
    · intro hz
      obtain ⟨x, hxa, rfl⟩ := mem_identityGraph.mp hz
      have hxM := N.transitive ha hxa
      have hpairM := N.kuratowskiPair_mem hxM hxM
      apply (hspec ⟨ZFSet.pair x x, hpairM⟩).mpr
      refine ⟨N.pair_mem_pairBound ha ha hxa hxa, ?_⟩
      exact (unaryRealize_diagonalPredicate N ha _).mpr ⟨⟨x, hxM⟩, hxa, rfl⟩
  rwa [← heq]

@[simp] theorem pair_mem_identityGraph {a x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ identityGraph a ↔ x ∈ a ∧ x = y := by
  rw [mem_identityGraph]
  constructor
  · rintro ⟨z, hz, heq⟩
    obtain ⟨hxz, hyz⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hxz ▸ hz, hxz.trans hyz.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem isFunc_identityGraph (a : ZFSet.{u}) :
    ZFSet.IsFunc a a (identityGraph a) := by
  constructor
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_identityGraph.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hx⟩
  · intro x hx
    refine ⟨x, mem_identityGraph.mpr ⟨x, hx, rfl⟩, ?_⟩
    intro y hxy
    exact ((pair_mem_identityGraph.mp hxy).2).symm

theorem identityGraph_injective {a : ZFSet.{u}} :
    ∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a →
      ∀ i : ZFSet.{u}, ZFSet.pair x₁ i ∈ identityGraph a →
        ZFSet.pair x₂ i ∈ identityGraph a → x₁ = x₂ := by
  intro x₁ _hx₁ x₂ _hx₂ i h₁ h₂
  exact (pair_mem_identityGraph.mp h₁).2.trans (pair_mem_identityGraph.mp h₂).2.symm

/-- `WellOrderableInjections` is not a weaker surrogate for Choice: Choice
implies it by taking the identity graph into the already well-ordered set. -/
theorem wellOrderableInjections_of_internalChoice
    (hchoice : InternalChoice N.carrier) : WellOrderableInjections N.carrier := by
  intro a ha
  obtain ⟨s, hs⟩ := hchoice ha
  exact ⟨a, s, identityGraph a, ha, hs, identityGraph_mem N ha,
    isFunc_identityGraph a, identityGraph_injective⟩

theorem wellOrderableInjections_iff_internalChoice :
    WellOrderableInjections N.carrier ↔ InternalChoice N.carrier := by
  constructor
  · exact internalChoice_of_wellOrderableInjections N
  · exact wellOrderableInjections_of_internalChoice N

/-- Separation from an externally stated predicate, given a genuine bounded
formula representing it on the ambient internal bound. -/
theorem sep_mem_of_unaryRealize {a : ZFSet.{u}} (ha : a ∈ N.carrier)
    (pred : ZFSet.{u} → Prop) {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 1) (params : Fin n → N.carrier)
    (hrep : ∀ z : N.carrier, z.1 ∈ a →
      (UnaryRealize N.carrier φ params z ↔ pred z.1)) :
    ZFSet.sep pred a ∈ N.carrier := by
  obtain ⟨b, hb, hspec⟩ := N.sep_mem φ params ha
  have heq : b = ZFSet.sep pred a := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzM := N.transitive hb hz
      obtain ⟨hza, hform⟩ := (hspec ⟨z, hzM⟩).mp hz
      exact ZFSet.mem_sep.mpr ⟨hza, (hrep ⟨z, hzM⟩ hza).mp hform⟩
    · intro hz
      obtain ⟨hza, hpred⟩ := ZFSet.mem_sep.mp hz
      have hzM := N.transitive ha hza
      exact (hspec ⟨z, hzM⟩).mpr ⟨hza, (hrep ⟨z, hzM⟩ hza).mpr hpred⟩
  rwa [← heq]

/-- The graph assigning to each point its least preimage under `f`, where
`s` is the order on the domain of `f`. -/
noncomputable def leastPreimageGraph (f s a d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x α => ZFSet.pair α x ∈ f ∧
    ∀ β : ZFSet.{u}, ZFSet.pair β x ∈ f → ZFSet.pair α β ∈ s) a d

@[simp] theorem mem_leastPreimageGraph {f s a d x α : ZFSet.{u}} :
    ZFSet.pair x α ∈ leastPreimageGraph f s a d ↔
      x ∈ a ∧ α ∈ d ∧ ZFSet.pair α x ∈ f ∧
        ∀ β : ZFSet.{u}, ZFSet.pair β x ∈ f → ZFSet.pair α β ∈ s := by
  rw [leastPreimageGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, α', hα, heq, hfx, hmin⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hx, hα, hfx, hmin⟩
  · rintro ⟨hx, hα, hfx, hmin⟩
    exact ⟨x, hx, α, hα, rfl, hfx, hmin⟩

namespace SetFormula

/-- The distinguished set is mapped by parameter `0` to parameter `1`. -/
def fiberPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  Architecture.pairMem (bvar 0) (param 1) (param 0)

/-- The distinguished set is `⟨x,α⟩`, where `α` is the least `f`-preimage
of `x`. Parameters are `f,s,a,d`; the last two bound `x` and `α`. -/
def leastPreimagePredicate : setLanguage.BoundedFormula (Fin 4) 1 :=
  (((((mem (bvar (1 : Fin 3)) (param 2)) ⊓
      (mem (bvar (2 : Fin 3)) (param 3))) ⊓
      isKPair (bvar 0) (bvar 1) (bvar 2)) ⊓
      Architecture.pairMem (bvar 2) (bvar 1) (param 0)) ⊓
    (((Architecture.pairMem (bvar (3 : Fin 4)) (bvar 1) (param 0)).imp
      (Architecture.pairMem (bvar 2) (bvar 3) (param 1))).all)).ex.ex

end SetFormula

theorem unaryRealize_fiberPredicate {f x : ZFSet.{u}}
    (hf : f ∈ N.carrier) (hx : x ∈ N.carrier) (z : N.carrier) :
    UnaryRealize N.carrier SetFormula.fiberPredicate ![⟨f, hf⟩, ⟨x, hx⟩] z ↔
      ZFSet.pair z.1 x ∈ f := by
  let _ := carrierStructure N.carrier
  change ((Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 1)
    (SetFormula.param 0)).Realize ![⟨f, hf⟩, ⟨x, hx⟩] ![z] ↔ _)
  rw [Architecture.realize_pairMem N.transitive N.pair_mem]
  rfl

theorem unaryRealize_leastPreimagePredicate {f s a d : ZFSet.{u}}
    (hf : f ∈ N.carrier) (hs : s ∈ N.carrier)
    (ha : a ∈ N.carrier) (hd : d ∈ N.carrier) (z : N.carrier) :
    UnaryRealize N.carrier SetFormula.leastPreimagePredicate
      ![⟨f, hf⟩, ⟨s, hs⟩, ⟨a, ha⟩, ⟨d, hd⟩] z ↔
      ∃ x α : N.carrier, x.1 ∈ a ∧ α.1 ∈ d ∧ z.1 = ZFSet.pair x.1 α.1 ∧
        ZFSet.pair α.1 x.1 ∈ f ∧ ∀ β : N.carrier,
          ZFSet.pair β.1 x.1 ∈ f → ZFSet.pair α.1 β.1 ∈ s := by
  let _ := carrierStructure N.carrier
  change (SetFormula.leastPreimagePredicate.Realize
    ![⟨f, hf⟩, ⟨s, hs⟩, ⟨a, ha⟩, ⟨d, hd⟩] ![z] ↔ _)
  simp [SetFormula.leastPreimagePredicate,
    Architecture.realize_pairMem N.transitive N.pair_mem,
    SetFormula.realize_isKPair_carrier _ _ _ N.transitive N.pair_mem]
  aesop

theorem leastPreimageGraph_mem {f s a d : ZFSet.{u}}
    (hf : f ∈ N.carrier) (hs : s ∈ N.carrier)
    (ha : a ∈ N.carrier) (hd : d ∈ N.carrier)
    (hfunc : ZFSet.IsFunc d a f) :
    leastPreimageGraph f s a d ∈ N.carrier := by
  let pred : ZFSet.{u} → Prop := fun z => ∃ x α : N.carrier,
    x.1 ∈ a ∧ α.1 ∈ d ∧ z = ZFSet.pair x.1 α.1 ∧
      ZFSet.pair α.1 x.1 ∈ f ∧ ∀ β : N.carrier,
        ZFSet.pair β.1 x.1 ∈ f → ZFSet.pair α.1 β.1 ∈ s
  have hsep := sep_mem_of_unaryRealize N (N.pairBound_mem ha hd) pred
    SetFormula.leastPreimagePredicate ![⟨f, hf⟩, ⟨s, hs⟩, ⟨a, ha⟩, ⟨d, hd⟩]
    (fun z _hz => unaryRealize_leastPreimagePredicate N hf hs ha hd z)
  have heq : ZFSet.sep pred (N.pairBound a d ha hd) = leastPreimageGraph f s a d := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨_hzbound, x, α, hxa, hαd, rfl, hfx, hmin⟩ := ZFSet.mem_sep.mp hz
      apply mem_leastPreimageGraph.mpr
      refine ⟨hxa, hαd, hfx, ?_⟩
      intro β hβx
      have hβd : β ∈ d := (ZFSet.pair_mem_prod.mp (hfunc.1 hβx)).1
      exact hmin ⟨β, N.transitive hd hβd⟩ hβx
    · intro hz
      rw [leastPreimageGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨x, hx, α, hα, rfl, hfx, hmin⟩ := hz
      apply ZFSet.mem_sep.mpr
      have hxM := N.transitive ha hx
      have hαM := N.transitive hd hα
      refine ⟨N.pair_mem_pairBound ha hd hx hα, ⟨x, hxM⟩, ⟨α, hαM⟩,
        hx, hα, rfl, hfx, ?_⟩
      intro β hβx
      exact hmin β.1 hβx
  rwa [← heq]

/-- The fibre of a graph over `x`, internally separated from its domain. -/
noncomputable def graphFiber (f x d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun β => ZFSet.pair β x ∈ f) d

@[simp] theorem mem_graphFiber {f x d β : ZFSet.{u}} :
    β ∈ graphFiber f x d ↔ β ∈ d ∧ ZFSet.pair β x ∈ f := ZFSet.mem_sep

theorem graphFiber_mem {f x d : ZFSet.{u}}
    (hf : f ∈ N.carrier) (hx : x ∈ N.carrier) (hd : d ∈ N.carrier) :
    graphFiber f x d ∈ N.carrier := by
  exact sep_mem_of_unaryRealize N hd (fun β => ZFSet.pair β x ∈ f)
    SetFormula.fiberPredicate ![⟨f, hf⟩, ⟨x, hx⟩]
    (fun z _hz => unaryRealize_fiberPredicate N hf hx z)

/-- A surjection from an internally well-ordered domain has an internal
least-preimage section. In particular, the fibres used by `least` are proved
internal rather than selected by external Choice. -/
theorem isFunc_leastPreimageGraph {f s a d : ZFSet.{u}}
    (hf : f ∈ N.carrier) (hs : IsInternalWellOrder N.carrier d s)
    (ha : a ∈ N.carrier) (hd : d ∈ N.carrier)
    (hfunc : ZFSet.IsFunc d a f) (hsurj : CHGraphs.GraphSurjective f a) :
    ZFSet.IsFunc a d (leastPreimageGraph f s a d) := by
  constructor
  · intro z hz
    rw [leastPreimageGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, α, hα, rfl, _hfx, _hmin⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hα⟩
  · intro x hxa
    obtain ⟨α, hαx⟩ := hsurj x hxa
    have hαd : α ∈ d := (ZFSet.pair_mem_prod.mp (hfunc.1 hαx)).1
    have hxM := N.transitive ha hxa
    have hbM : graphFiber f x d ∈ N.carrier := graphFiber_mem N hf hxM hd
    have hbsub : graphFiber f x d ⊆ d := fun β hβ => (mem_graphFiber.mp hβ).1
    have hbne : graphFiber f x d ≠ ∅ := by
      intro he
      have hαb : α ∈ graphFiber f x d := mem_graphFiber.mpr ⟨hαd, hαx⟩
      rw [he] at hαb
      exact ZFSet.notMem_empty α hαb
    obtain ⟨m, hmb, hmin⟩ := hs.least (graphFiber f x d) hbM hbsub hbne
    obtain ⟨hmd, hmx⟩ := mem_graphFiber.mp hmb
    refine ⟨m, mem_leastPreimageGraph.mpr ⟨hxa, hmd, hmx, ?_⟩, ?_⟩
    · intro β hβx
      have hβd : β ∈ d := (ZFSet.pair_mem_prod.mp (hfunc.1 hβx)).1
      exact hmin β (mem_graphFiber.mpr ⟨hβd, hβx⟩)
    · intro β hβgraph
      obtain ⟨_hxa, hβd, hβx, hβmin⟩ := mem_leastPreimageGraph.mp hβgraph
      apply hs.antisymm hβd hmd
      · exact hβmin m hmx
      · exact hmin β (mem_graphFiber.mpr ⟨hβd, hβx⟩)

theorem leastPreimageGraph_injective {f s a d : ZFSet.{u}}
    (hfunc : ZFSet.IsFunc d a f) :
    ∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a →
      ∀ i : ZFSet.{u}, ZFSet.pair x₁ i ∈ leastPreimageGraph f s a d →
        ZFSet.pair x₂ i ∈ leastPreimageGraph f s a d → x₁ = x₂ := by
  intro x₁ _hx₁ x₂ _hx₂ i h₁ h₂
  have hi₁ := (mem_leastPreimageGraph.mp h₁).2.2.1
  have hi₂ := (mem_leastPreimageGraph.mp h₂).2.2.1
  exact isFunc_value_unique' hfunc hi₁ hi₂

/-- Exact sufficient interface isolated by the audit: every internal set is
the surjective image of an internally well-ordered internal set. -/
def InternalWellOrderedSurjections (C : Set ZFSet.{u}) : Prop :=
  ∀ {a : ZFSet.{u}}, a ∈ C → ∃ d s f : ZFSet.{u},
    d ∈ C ∧ IsInternalWellOrder C d s ∧ f ∈ C ∧ ZFSet.IsFunc d a f ∧
      CHGraphs.GraphSurjective f a

theorem wellOrderableInjections_of_internalWellOrderedSurjections
    (H : InternalWellOrderedSurjections N.carrier) :
    WellOrderableInjections N.carrier := by
  intro a ha
  obtain ⟨d, s, f, hd, hs, hf, hfunc, hsurj⟩ := H ha
  exact ⟨d, s, leastPreimageGraph f s a d, hd, hs,
    leastPreimageGraph_mem N hf hs.relation_mem ha hd hfunc,
    isFunc_leastPreimageGraph N hf hs ha hd hfunc hsurj,
    leastPreimageGraph_injective hfunc⟩

theorem internalChoice_of_internalWellOrderedSurjections
    (H : InternalWellOrderedSurjections N.carrier) : InternalChoice N.carrier :=
  internalChoice_of_wellOrderableInjections N
    (wellOrderableInjections_of_internalWellOrderedSurjections N H)

/-- The non-strict membership order on an ordinal. -/
noncomputable def ordinalOrderGraph (δ : ZFSet.{u}) : ZFSet.{u} :=
  wellOrderGraph δ (fun x y => x = y ∨ Subrel (· ∈ ·) (· ∈ δ) x y)

theorem mem_ordinalOrderGraph {δ z : ZFSet.{u}} :
    z ∈ ordinalOrderGraph δ ↔ ∃ x ∈ δ, ∃ y ∈ δ,
      z = ZFSet.pair x y ∧ (x = y ∨ x ∈ y) := by
  rw [ordinalOrderGraph, wellOrderGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, rfl, h⟩
    refine ⟨x, hx, y, hy, rfl, ?_⟩
    rcases h hx hy with he | hm
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr hm
  · rintro ⟨x, hx, y, hy, rfl, h⟩
    refine ⟨x, hx, y, hy, rfl, ?_⟩
    intro _ _
    rcases h with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr hm

namespace SetFormula

/-- Formula for the non-strict membership order on parameter `0`. -/
def ordinalOrderPredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  (((((mem (bvar (1 : Fin 3)) (param 0)) ⊓
      (mem (bvar (2 : Fin 3)) (param 0))) ⊓
      isKPair (bvar 0) (bvar 1) (bvar 2)) ⊓
      (eq (bvar (1 : Fin 3)) (bvar 2) ⊔
        mem (bvar 1) (bvar 2)))).ex.ex

end SetFormula

theorem unaryRealize_ordinalOrderPredicate {δ : ZFSet.{u}}
    (hδ : δ ∈ N.carrier) (z : N.carrier) :
    UnaryRealize N.carrier SetFormula.ordinalOrderPredicate ![⟨δ, hδ⟩] z ↔
      ∃ x y : N.carrier, x.1 ∈ δ ∧ y.1 ∈ δ ∧ z.1 = ZFSet.pair x.1 y.1 ∧
        (x.1 = y.1 ∨ x.1 ∈ y.1) := by
  let _ := carrierStructure N.carrier
  change (SetFormula.ordinalOrderPredicate.Realize ![⟨δ, hδ⟩] ![z] ↔ _)
  simp [SetFormula.ordinalOrderPredicate,
    SetFormula.realize_isKPair_carrier _ _ _ N.transitive N.pair_mem]
  aesop

theorem ordinalOrderGraph_mem {δ : ZFSet.{u}} (hδ : δ ∈ N.carrier) :
    ordinalOrderGraph δ ∈ N.carrier := by
  let pred : ZFSet.{u} → Prop := fun z => ∃ x y : N.carrier,
    x.1 ∈ δ ∧ y.1 ∈ δ ∧ z = ZFSet.pair x.1 y.1 ∧ (x.1 = y.1 ∨ x.1 ∈ y.1)
  have hsep := sep_mem_of_unaryRealize N (N.pairBound_mem hδ hδ) pred
    SetFormula.ordinalOrderPredicate ![⟨δ, hδ⟩]
    (fun z _hz => unaryRealize_ordinalOrderPredicate N hδ z)
  have heq : ZFSet.sep pred (N.pairBound δ δ hδ hδ) = ordinalOrderGraph δ := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨_hzbound, x, y, hx, hy, rfl, hrel⟩ := ZFSet.mem_sep.mp hz
      exact mem_ordinalOrderGraph.mpr ⟨x.1, hx, y.1, hy, rfl, hrel⟩
    · intro hz
      obtain ⟨x, hx, y, hy, rfl, hrel⟩ := mem_ordinalOrderGraph.mp hz
      have hxM := N.transitive hδ hx
      have hyM := N.transitive hδ hy
      apply ZFSet.mem_sep.mpr
      exact ⟨N.pair_mem_pairBound hδ hδ hx hy,
        ⟨x, hxM⟩, ⟨y, hyM⟩, hx, hy, rfl, hrel⟩
  rwa [← heq]

/-- The ordinal order needs no Choice and its `least` clause applies to every
new internal subset, not only to ground subsets. -/
theorem isInternalWellOrder_ordinalOrderGraph {δ : ZFSet.{u}}
    (hδ : δ ∈ N.carrier) (hord : ZFSet.IsOrdinal δ) :
    IsInternalWellOrder N.carrier δ (ordinalOrderGraph δ) := by
  let _ : IsWellOrder ↥δ (Subrel (· ∈ ·) (· ∈ δ)) := hord.isWellOrder
  exact isInternalWellOrder_wellOrderGraph N.carrier δ
    (Subrel (· ∈ ·) (· ∈ δ)) (ordinalOrderGraph_mem N hδ)

end PreChoice

/-- The exact additional fact needed to enlarge the carrier of an internal
well-order: external well-foundedness on the subtype of the domain. The order
fields are inherited; only the `least` proof changes. -/
theorem isInternalWellOrder_of_wellFounded {C C' : Set ZFSet.{u}} {d s : ZFSet.{u}}
    (hs : IsInternalWellOrder C d s) (hs' : s ∈ C')
    (hwf : WellFounded (fun x y : ↥d => ZFSet.pair x.1 y.1 ∈ s)) :
    IsInternalWellOrder C' d s where
  relation_mem := hs'
  subset_prod := hs.subset_prod
  refl := hs.refl
  antisymm := hs.antisymm
  trans := hs.trans
  total := hs.total
  least := by
    intro b _hb hba hbne
    obtain ⟨x, hx⟩ : ∃ x : ZFSet.{u}, x ∈ b := by
      by_contra h
      push Not at h
      exact hbne ((ZFSet.eq_empty _).mpr h)
    let t : Set ↥d := {z | z.1 ∈ b}
    have ht : t.Nonempty := ⟨⟨x, hba hx⟩, hx⟩
    obtain ⟨m, hm, hmin⟩ := hwf.has_min t ht
    refine ⟨m.1, hm, ?_⟩
    intro y hy
    have hyd : y ∈ d := hba hy
    rcases hs.total m.2 hyd with hmy | hym
    · exact hmy
    · by_cases heq : y = m.1
      · subst y
        exact hs.refl m.1 m.2
      · exact False.elim (hmin ⟨y, hyd⟩ hy hym)

#print axioms ZFCForcingAudit.isInternalWellOrder_of_wellFounded

/-- A hereditary name for the Kuratowski ordered pair, rather than merely the
unordered pair supplied by `upName`. -/
noncomputable def kuratowskiName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (σ τ : ZFSet.{u}) : ZFSet.{u} :=
  upName ℙ (upName ℙ σ σ) (upName ℙ σ τ)

theorem isPName_kuratowskiName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {σ τ : ZFSet.{u}} (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    IsPName ℙ (kuratowskiName ℙ σ τ) :=
  isPName_upName (isPName_upName hσ hσ) (isPName_upName hσ hτ)

theorem kuratowskiName_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M.carrier) (hτ : τ ∈ M.carrier) :
    kuratowskiName ℙ σ τ ∈ M.carrier :=
  upName_mem (upName_mem hσ hσ) (upName_mem hσ hτ)

theorem valG_kuratowskiName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (σ τ : ZFSet.{u}) :
    valG G (kuratowskiName ℙ σ τ) = ZFSet.pair (valG G σ) (valG G τ) := by
  simp [kuratowskiName, valG_upName hone, ZFSet.pair]

#print axioms ZFCForcingAudit.kuratowskiName_mem
#print axioms ZFCForcingAudit.valG_kuratowskiName
#print axioms ZFCForcingAudit.identityGraph_mem
#print axioms ZFCForcingAudit.isInternalWellOrder_ordinalOrderGraph
#print axioms ZFCForcingAudit.leastPreimageGraph_mem
#print axioms ZFCForcingAudit.isFunc_leastPreimageGraph
#print axioms ZFCForcingAudit.wellOrderableInjections_of_internalWellOrderedSurjections
#print axioms ZFCForcingAudit.internalChoice_of_internalWellOrderedSurjections
#print axioms ZFCForcingAudit.wellOrderableInjections_of_internalChoice
#print axioms ZFCForcingAudit.wellOrderableInjections_iff_internalChoice

end ZFCForcingAudit

/-! ## Unconditional Choice and the completed generic extension -/

/-! Integrated from the independently verified `ChoiceCheck` construction. -/


set_option warningAsError true

namespace ChoiceCheck

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem

universe u

/-- A hereditary name for the Kuratowski ordered pair of the values of two names. -/
noncomputable def kpName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (σ τ : ZFSet.{u}) : ZFSet.{u} :=
  upName ℙ (upName ℙ σ σ) (upName ℙ σ τ)

theorem isPName_kpName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {σ τ : ZFSet.{u}} (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    IsPName ℙ (kpName ℙ σ τ) :=
  isPName_upName (isPName_upName hσ hσ) (isPName_upName hσ hτ)

theorem kpName_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M.carrier) (hτ : τ ∈ M.carrier) :
    kpName ℙ σ τ ∈ M.carrier :=
  upName_mem (upName_mem hσ hσ) (upName_mem hσ hτ)

theorem valG_kpName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (σ τ : ZFSet.{u}) :
    valG G (kpName ℙ σ τ) = ZFSet.pair (valG G σ) (valG G τ) := by
  simp [kpName, valG_upName hone, ZFSet.pair]

/-- The entry of a name whose value will be the pair `(σ, valG G σ)`. -/
noncomputable def evaluationEntryName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (σ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (kpName ℙ (checkName ℙ σ) σ) ℙ.one

theorem isPName_of_mem_evaluationEntryName {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {σ z : ZFSet.{u}}
    (hσ : IsPName ℙ σ) (hz : z = evaluationEntryName ℙ σ) :
    ∃ η p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair η p ∧ IsPName ℙ η := by
  refine ⟨kpName ℙ (checkName ℙ σ) σ, ℙ.one, ℙ.one_mem, hz, ?_⟩
  exact isPName_kpName (isPName_checkName ℙ σ) hσ

theorem valG_evaluationEntryName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (σ : ZFSet.{u}) :
    valG G (kpName ℙ (checkName ℙ σ) σ) = ZFSet.pair σ (valG G σ) := by
  rw [valG_kpName hone, valG_checkName ℙ hone]

/-- Exact specification of a single ground name for the local evaluation graph. -/
def IsLocalEvaluationName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D H : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ H ↔ ∃ σ : ZFSet.{u}, σ ∈ D ∧
    z = evaluationEntryName ℙ σ

theorem isPName_of_isLocalEvaluationName {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {D H : ZFSet.{u}}
    (hD : ∀ σ ∈ D, IsPName ℙ σ) (hH : IsLocalEvaluationName ℙ D H) :
    IsPName ℙ H := by
  apply IsPName.intro
  intro z hz
  obtain ⟨σ, hσD, rfl⟩ := (hH z).mp hz
  exact isPName_of_mem_evaluationEntryName (hD σ hσD) rfl

theorem mem_valG_localEvaluationName {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G)
    {D H z : ZFSet.{u}} (hH : IsLocalEvaluationName ℙ D H) :
    z ∈ valG G H ↔ ∃ σ : ZFSet.{u}, σ ∈ D ∧
      z = ZFSet.pair σ (valG G σ) := by
  constructor
  · intro hz
    obtain ⟨η, p, hp, hpG, rfl⟩ := mem_valG.mp hz
    obtain ⟨σ, hσD, he⟩ := (hH _).mp hp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨σ, hσD, valG_evaluationEntryName hone σ⟩
  · rintro ⟨σ, hσD, rfl⟩
    exact mem_valG.mpr ⟨kpName ℙ (checkName ℙ σ) σ, ℙ.one,
      (hH _).mpr ⟨σ, hσD, rfl⟩, hone, (valG_evaluationEntryName hone σ).symm⟩

/-- The same unordered-pair name construction with an explicit condition. -/
noncomputable def upNameWith (o σ τ : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair σ o, ZFSet.pair τ o}

/-- Ordered-pair names with an explicit condition. -/
noncomputable def kpNameWith (o σ τ : ZFSet.{u}) : ZFSet.{u} :=
  upNameWith o (upNameWith o σ σ) (upNameWith o σ τ)

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- `z` is the unordered-pair name of `a,b` with condition `o`. -/
def isUpNameWith {α : Type} {n : ℕ} (z a b o : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((isKPair (lift (newVar n)) (lift (lift a)) (lift (lift o)) ⊓
      isKPair (newVar (n + 1)) (lift (lift b)) (lift (lift o))) ⊓
    isPair (lift (lift z)) (lift (newVar n)) (newVar (n + 1))).ex.ex

/-- A finite formula for one entry of the local evaluation-graph name.
The parameter `F` is a graph of `checkName`; no valuation relation occurs. -/
def evaluationEntryFormula {α : Type} {n : ℕ}
    (σ z F o : Term α n) : setLanguage.BoundedFormula α n :=
  (pairMem (lift (lift (lift (lift σ))))
      (lift (lift (lift (newVar n)))) (lift (lift (lift (lift F)))) ⊓
    (isUpNameWith (lift (lift (newVar (n + 1))))
        (lift (lift (lift (newVar n)))) (lift (lift (lift (newVar n))))
        (lift (lift (lift (lift o)))) ⊓
      (isUpNameWith (lift (newVar (n + 2)))
          (lift (lift (lift (newVar n)))) (lift (lift (lift (lift σ))))
          (lift (lift (lift (lift o)))) ⊓
        (isUpNameWith (newVar (n + 3)) (lift (lift (newVar (n + 1))))
            (lift (newVar (n + 2))) (lift (lift (lift (lift o)))) ⊓
          isKPair (lift (lift (lift (lift z)))) (newVar (n + 3))
            (lift (lift (lift (lift o)))))))).ex.ex.ex.ex

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_isUpNameWith
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (z a b o : Term α n) :
    (isUpNameWith z a b o).Realize v xs ↔
      (z.realize (Sum.elim v xs)).1 =
        upNameWith (o.realize (Sum.elim v xs)).1
          (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 := by
  have hp (x y : C) : ZFSet.pair x.1 y.1 ∈ C := by
    have hs : ({x.1} : ZFSet.{u}) ∈ C := by simpa using hpair x.2 x.2
    simpa [ZFSet.pair] using hpair hs (hpair x.2 y.2)
  simp only [isUpNameWith, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  simp_rw [ZFCForcingHL.SetFormula.realize_isKPair_carrier (C := C)
      (htrans := htrans) (hpair := hpair),
    ZFCForcingHL.SetFormula.realize_isPair]
  simp only [SetFormula.realize_lift, SetFormula.realize_newVar]
  constructor
  · rintro ⟨a', b', ⟨ha, hb⟩, hz⟩
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      have hwC : w ∈ C := htrans (z.realize (Sum.elim v xs)).2 hw
      have h := (hz ⟨w, hwC⟩).mp hw
      simpa [upNameWith, ha, hb] using h
    · intro hw
      have hw' : w = ZFSet.pair (a.realize (Sum.elim v xs)).1
          (o.realize (Sum.elim v xs)).1 ∨
        w = ZFSet.pair (b.realize (Sum.elim v xs)).1
          (o.realize (Sum.elim v xs)).1 := by
        simpa [upNameWith] using hw
      rcases hw' with rfl | rfl
      · exact (hz ⟨_, hp _ _⟩).mpr (Or.inl ha.symm)
      · exact (hz ⟨_, hp _ _⟩).mpr (Or.inr hb.symm)
  · intro hz
    refine ⟨⟨ZFSet.pair (a.realize (Sum.elim v xs)).1
        (o.realize (Sum.elim v xs)).1, hp _ _⟩,
      ⟨ZFSet.pair (b.realize (Sum.elim v xs)).1
        (o.realize (Sum.elim v xs)).1, hp _ _⟩, ⟨rfl, rfl⟩, ?_⟩
    intro w
    rw [hz]
    simp [upNameWith]

theorem realize_evaluationEntryFormula
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (σ z F o : Term α n) :
    (evaluationEntryFormula σ z F o).Realize v xs ↔
      ∃ c : C, ZFSet.pair (σ.realize (Sum.elim v xs)).1 c.1 ∈
          (F.realize (Sum.elim v xs)).1 ∧
        (z.realize (Sum.elim v xs)).1 =
          ZFSet.pair (kpNameWith (o.realize (Sum.elim v xs)).1 c.1
            (σ.realize (Sum.elim v xs)).1) (o.realize (Sum.elim v xs)).1 := by
  simp only [evaluationEntryFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  simp_rw [realize_pairMem htrans hpair, realize_isUpNameWith htrans hpair,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier (C := C)
      (htrans := htrans) (hpair := hpair)]
  simp only [SetFormula.realize_lift, SetFormula.realize_newVar]
  have hp (x y : C) : ZFSet.pair x.1 y.1 ∈ C := by
    have hs : ({x.1} : ZFSet.{u}) ∈ C := by simpa using hpair x.2 x.2
    simpa [ZFSet.pair] using hpair hs (hpair x.2 y.2)
  constructor
  · rintro ⟨c, u, v, w, hgraph, hu, hv, hw, hz⟩
    refine ⟨c, hgraph, ?_⟩
    simp only [kpNameWith]
    rw [hz, hw, hu, hv]
  · rintro ⟨c, hgraph, hz⟩
    let u : C := ⟨upNameWith (o.realize (Sum.elim v xs)).1 c.1 c.1,
      hpair (hp _ _) (hp _ _)⟩
    let v' : C := ⟨upNameWith (o.realize (Sum.elim v xs)).1 c.1
      (σ.realize (Sum.elim v xs)).1, hpair (hp _ _) (hp _ _)⟩
    let w : C := ⟨kpNameWith (o.realize (Sum.elim v xs)).1 c.1
      (σ.realize (Sum.elim v xs)).1, hpair (hp u _) (hp v' _)⟩
    refine ⟨c, u, v', w, hgraph, rfl, rfl, rfl, hz⟩

end Semantics

end SetFormula

/-- Internal Replacement collects the local evaluation-graph name from any
functional ground graph which computes `checkName` on `D`. -/
theorem exists_localEvaluationName_of_checkGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) {D F : ZFSet.{u}}
    (hD : D ∈ M.carrier) (hF : F ∈ M.carrier)
    (hfun : ∀ σ ∈ D, ∀ c d : ZFSet.{u},
      ZFSet.pair σ c ∈ F → ZFSet.pair σ d ∈ F → c = d)
    (hcheck : ∀ σ ∈ D, ZFSet.pair σ (checkName ℙ σ) ∈ F) :
    ∃ H : ZFSet.{u}, H ∈ M.carrier ∧ IsLocalEvaluationName ℙ D H := by
  let params : Fin 2 → M.carrier := ![⟨F, hF⟩, ⟨ℙ.one, ℙ.one_mem_carrier⟩]
  let ψ : setLanguage.BoundedFormula (Fin 2) 2 := SetFormula.evaluationEntryFormula
    (ZFCForcingHL.SetFormula.bvar (n := 2) 0)
    (ZFCForcingHL.SetFormula.bvar (n := 2) 1)
    (ZFCForcingHL.SetFormula.param (n := 2) 0)
    (ZFCForcingHL.SetFormula.param (n := 2) 1)
  have hsem (σ z : M.carrier) :
      BinaryRealize M.carrier ψ params σ z ↔
        ∃ c : M.carrier, ZFSet.pair σ.1 c.1 ∈ F ∧
          z.1 = ZFSet.pair (kpNameWith ℙ.one c.1 σ.1) ℙ.one := by
    simpa [ψ, params, BinaryRealize] using
      SetFormula.realize_evaluationEntryFormula (C := M.carrier)
        M.transitive M.pair_mem
        (ZFCForcingHL.SetFormula.bvar (n := 2) 0)
        (ZFCForcingHL.SetFormula.bvar (n := 2) 1)
        (ZFCForcingHL.SetFormula.param (n := 2) 0)
        (ZFCForcingHL.SetFormula.param (n := 2) 1)
        (v := params) (xs := ![σ, z])
  have hfun' : ∀ σ : M.carrier, σ.1 ∈ D →
      ∃! z : M.carrier, BinaryRealize M.carrier ψ params σ z := by
    intro σ hσD
    have hc := hcheck σ.1 hσD
    have hcM : checkName ℙ σ.1 ∈ M.carrier :=
      (mem_carrier_of_pair_mem hF hc).2
    let z : M.carrier := ⟨ZFSet.pair (kpNameWith ℙ.one (checkName ℙ σ.1) σ.1) ℙ.one,
      kuratowskiPair_mem M (kpName_mem (by
        have := (mem_carrier_of_pair_mem hF hc).2
        exact this) σ.2) ℙ.one_mem_carrier⟩
    refine ⟨z, (hsem σ z).mpr ⟨⟨checkName ℙ σ.1, hcM⟩, hc, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨c, hσc, hwz⟩ := (hsem σ w).mp hw
    have hcc : c.1 = checkName ℙ σ.1 := by
      exact hfun σ.1 hσD c.1 (checkName ℙ σ.1) hσc hc
    apply Subtype.ext
    rw [hwz, hcc]
  obtain ⟨H, hHM, hspec⟩ := M.replacement ψ params hD hfun'
  refine ⟨H, hHM, ?_⟩
  intro z
  rw [mem_replacement_iff_ambient M.transitive hHM hspec]
  constructor
  · rintro ⟨hzM, σ, hσD, hform⟩
    obtain ⟨c, hσc, hz⟩ := (hsem σ ⟨z, hzM⟩).mp hform
    have hcc : c.1 = checkName ℙ σ.1 := by
      exact hfun σ.1 hσD c.1 (checkName ℙ σ.1) hσc (hcheck σ.1 hσD)
    refine ⟨σ.1, hσD, ?_⟩
    change z = ZFSet.pair (kpNameWith ℙ.one c.1 σ.1) ℙ.one at hz
    rw [hz, hcc]
    rfl
  · rintro ⟨σ, hσD, rfl⟩
    have hσM : σ ∈ M.carrier := M.transitive hD hσD
    have hc := hcheck σ hσD
    have hcM : checkName ℙ σ ∈ M.carrier := (mem_carrier_of_pair_mem hF hc).2
    have hzM : evaluationEntryName ℙ σ ∈ M.carrier := by
      exact kuratowskiPair_mem M (kpName_mem hcM hσM) ℙ.one_mem_carrier
    refine ⟨hzM, ⟨⟨σ, hσM⟩, hσD, ?_⟩⟩
    exact (hsem ⟨σ, hσM⟩ ⟨evaluationEntryName ℙ σ, hzM⟩).mpr
      ⟨⟨checkName ℙ σ, hcM⟩, hc, rfl⟩

namespace CheckRecursion

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open InternalNames.SetFormula (allMem exMem)

/-- Validity depends only on values read at predecessors of `x`. -/
def ValidOn (C : Set ZFSet.{u}) (A B₀ x f : ZFSet.{u}) : Prop :=
  x ∈ A ∧ ∀ w : C, w.1 ∈ x → ∀ v : C,
    ZFSet.pair w.1 v.1 ∈ f → v.1 ∈ B₀

/-- The two inclusions characterizing the recursive output. -/
def EntriesOn (C : Set ZFSet.{u}) (x f y o : ZFSet.{u}) : Prop :=
  (∀ t : C, t.1 ∈ y → ∃ w : C, w.1 ∈ x ∧ ∃ v : C,
      ZFSet.pair w.1 v.1 ∈ f ∧ t.1 = ZFSet.pair v.1 o) ∧
    ∀ w : C, w.1 ∈ x → ∀ v : C, ZFSet.pair w.1 v.1 ∈ f →
      ZFSet.pair v.1 o ∈ y

namespace SetFormula

/-- Values at members of `x` are bounded by `B₀`. -/
def valid {α : Type} {n : ℕ} (x f A B₀ : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem x A ⊓ allMem x
    ((pairMem (lift (newVar n)) (newVar (n + 1)) (lift (lift f))).imp
      (mem (newVar (n + 1)) (lift (lift B₀)))).all

/-- The entry predicate used for Separation on a bounding product. -/
def generatedEntry {α : Type} {n : ℕ} (t x f o : Term α n) :
    setLanguage.BoundedFormula α n :=
  exMem x
    ((pairMem (lift (newVar n)) (newVar (n + 1))
        (lift (lift f))) ⊓
      isKPair (lift (lift t)) (newVar (n + 1))
        (lift (lift o))).ex

/-- Both inclusions for the recursive output. -/
def entries {α : Type} {n : ℕ} (x f y o : Term α n) :
    setLanguage.BoundedFormula α n :=
  allMem y (generatedEntry (newVar n) (lift x) (lift f) (lift o)) ⊓
    allMem x
      ((pairMem (lift (newVar n)) (newVar (n + 1)) (lift (lift f))).imp
        (pairMem (newVar (n + 1)) (lift (lift o)) (lift (lift y)))).all

/-- Static parameters are `A,B₀,o,∅`; distinguished variables are `x,f,y`. -/
def step : setLanguage.BoundedFormula (Fin 4 ⊕ Fin 3) 0 :=
  (valid (param (Sum.inr 0)) (param (Sum.inr 1))
      (param (Sum.inl 0)) (param (Sum.inl 1)) ⊓
    entries (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2))
      (param (Sum.inl 2))) ⊔
    ((valid (param (Sum.inr 0)) (param (Sum.inr 1))
        (param (Sum.inl 0)) (param (Sum.inl 1))).not ⊓
      eq (param (Sum.inr 2)) (param (Sum.inl 3)))

end SetFormula

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_valid
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (x f A B₀ : Term α n) :
    (SetFormula.valid x f A B₀).Realize v xs ↔
      ValidOn C (A.realize (Sum.elim v xs)).1 (B₀.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.valid, ValidOn,
    realize_pairMem htrans hpair]

theorem realize_generatedEntry
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (t x f o : Term α n) :
    (SetFormula.generatedEntry t x f o).Realize v xs ↔
      ∃ w : C, w.1 ∈ (x.realize (Sum.elim v xs)).1 ∧ ∃ u : C,
        ZFSet.pair w.1 u.1 ∈ (f.realize (Sum.elim v xs)).1 ∧
        (t.realize (Sum.elim v xs)).1 = ZFSet.pair u.1
          (o.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.generatedEntry, realize_pairMem htrans hpair,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier (C := C)
      (htrans := htrans) (hpair := hpair)]

theorem realize_entries
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (x f y o : Term α n) :
    (SetFormula.entries x f y o).Realize v xs ↔
      EntriesOn C (x.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 (o.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.entries, EntriesOn, realize_generatedEntry htrans hpair,
    realize_pairMem htrans hpair]

end Semantics

/-- Membership restricted to an internal set. -/
noncomputable def membershipRelation (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun w x => w ∈ x) A A

@[simp] theorem mem_membershipRelation {A w x : ZFSet.{u}} :
    ZFSet.pair w x ∈ membershipRelation A ↔ w ∈ A ∧ x ∈ A ∧ w ∈ x := by
  rw [membershipRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨w, hw, x, hx, he, hmem⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hw, hx, hmem⟩
  · rintro ⟨hw, hx, hmem⟩
    exact ⟨w, hw, x, hx, rfl, hmem⟩

section Model

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem membershipRelation_mem (A : M.carrier) : membershipRelation A.1 ∈ M.carrier := by
  exact ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    A.2 A.2 (fun w x => w ∈ x)
    (ZFCForcingHL.SetFormula.mem
      (ZFCForcingHL.SetFormula.bvar (n := 2) 1)
      (ZFCForcingHL.SetFormula.bvar (n := 2) 0)) (fun i => Fin.elim0 i)
    (by intro σ p; simp [BinaryRealize])

/-- Semantics of the complete recursion step. -/
theorem stepRealize_step (A B₀ o e x f y : M.carrier) :
    InternalRecursion.StepRealize M.carrier SetFormula.step ![A, B₀, o, e] x f y ↔
      (ValidOn M.carrier A.1 B₀.1 x.1 f.1 ∧ EntriesOn M.carrier x.1 f.1 y.1 o.1) ∨
      (¬ ValidOn M.carrier A.1 B₀.1 x.1 f.1 ∧ y = e) := by
  simp [InternalRecursion.StepRealize, SetFormula.step,
    realize_valid M.transitive M.pair_mem, realize_entries M.transitive M.pair_mem]

theorem entriesOn_unique {x f y z o : ZFSet.{u}} (hy : y ∈ M.carrier)
    (hz : z ∈ M.carrier) (hyE : EntriesOn M.carrier x f y o)
    (hzE : EntriesOn M.carrier x f z o) : y = z := by
  apply ZFSet.ext
  intro t
  constructor
  · intro ht
    obtain ⟨w, hwx, v, hvf, rfl⟩ := hyE.1 ⟨t, M.transitive hy ht⟩ ht
    exact hzE.2 w hwx v hvf
  · intro ht
    obtain ⟨w, hwx, v, hvf, rfl⟩ := hzE.1 ⟨t, M.transitive hz ht⟩ ht
    exact hyE.2 w hwx v hvf

theorem step_unique (A B₀ o e B : M.carrier) :
    InternalRecursion.StepUnique M SetFormula.step ![A, B₀, o, e] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_step] at hy hz
  rcases hy with ⟨hv, hyE⟩ | ⟨hnv, hye⟩
  · rcases hz with ⟨_hv, hzE⟩ | ⟨hnv', hze⟩
    · apply Subtype.ext
      exact entriesOn_unique M y.2 z.2 hyE hzE
    · exact False.elim (hnv' hv)
  · rcases hz with ⟨hv, _hzE⟩ | ⟨_hnv', hze⟩
    · exact False.elim (hnv hv)
    · apply Subtype.ext
      rw [hye, hze]

theorem step_extensional (A B₀ o e : M.carrier) (hA : A.1.IsTransitive) :
    InternalRecursion.StepExtensional M SetFormula.step ![A, B₀, o, e]
      ⟨membershipRelation A.1, membershipRelation_mem M A⟩ := by
  intro x f g y hagree
  by_cases hxA : x.1 ∈ A.1
  · have hR {w : M.carrier} (hwx : w.1 ∈ x.1) :
        ZFSet.pair w.1 x.1 ∈ membershipRelation A.1 := by
      exact mem_membershipRelation.mpr ⟨hA.mem_trans hwx hxA, hxA, hwx⟩
    have hvalid : ValidOn M.carrier A.1 B₀.1 x.1 f.1 ↔
        ValidOn M.carrier A.1 B₀.1 x.1 g.1 := by
      constructor
      · rintro ⟨hxA', hv⟩
        refine ⟨hxA', fun w hwx v hvg => ?_⟩
        exact hv w hwx v ((hagree w v (hR hwx)).mpr hvg)
      · rintro ⟨hxA', hv⟩
        refine ⟨hxA', fun w hwx v hvf => ?_⟩
        exact hv w hwx v ((hagree w v (hR hwx)).mp hvf)
    have hentries : EntriesOn M.carrier x.1 f.1 y.1 o.1 ↔
        EntriesOn M.carrier x.1 g.1 y.1 o.1 := by
      constructor
      · rintro ⟨hforward, hbackward⟩
        refine ⟨?_, ?_⟩
        · intro t ht
          obtain ⟨w, hwx, v, hvf, ht⟩ := hforward t ht
          exact ⟨w, hwx, v, (hagree w v (hR hwx)).mp hvf, ht⟩
        · intro w hwx v hvg
          exact hbackward w hwx v ((hagree w v (hR hwx)).mpr hvg)
      · rintro ⟨hforward, hbackward⟩
        refine ⟨?_, ?_⟩
        · intro t ht
          obtain ⟨w, hwx, v, hvg, ht⟩ := hforward t ht
          exact ⟨w, hwx, v, (hagree w v (hR hwx)).mpr hvg, ht⟩
        · intro w hwx v hvf
          exact hbackward w hwx v ((hagree w v (hR hwx)).mp hvf)
    rw [stepRealize_step, stepRealize_step, hvalid, hentries]
  · have hf : ¬ ValidOn M.carrier A.1 B₀.1 x.1 f.1 := fun h => hxA h.1
    have hg : ¬ ValidOn M.carrier A.1 B₀.1 x.1 g.1 := fun h => hxA h.1
    rw [stepRealize_step, stepRealize_step]
    simp [hf, hg]


/-- The internal set bounding every entry of a valid recursive output. -/
noncomputable def entryBound (B₀ o : M.carrier) : ZFSet.{u} :=
  internalProd M B₀.2 (singleton_mem M o.2)

theorem entryBound_mem (B₀ o : M.carrier) : entryBound M B₀ o ∈ M.carrier :=
  internalProd_mem M B₀.2 (singleton_mem M o.2)

theorem pair_mem_entryBound {B₀ o : M.carrier} {v : ZFSet.{u}}
    (hv : v ∈ B₀.1) : ZFSet.pair v o.1 ∈ entryBound M B₀ o := by
  apply (mem_internalProd M B₀.2 (singleton_mem M o.2)).mpr
  exact ZFSet.pair_mem_prod.mpr ⟨hv, by simp⟩

/-- The internal power set containing every valid recursive output. -/
noncomputable def stepCodomain (B₀ o : M.carrier) : M.carrier :=
  ⟨internalPowerset M (entryBound M B₀ o) (entryBound_mem M B₀ o),
    internalPowerset_mem M (entryBound_mem M B₀ o)⟩

theorem step_total (A B₀ o : M.carrier) :
    InternalRecursion.StepTotal M SetFormula.step
      ![A, B₀, o, ⟨∅, empty_mem M⟩] (stepCodomain M B₀ o) := by
  intro x f
  by_cases hv : ValidOn M.carrier A.1 B₀.1 x.1 f.1
  · let pred : ZFSet.{u} → Prop := fun t => ∃ w : M.carrier, w.1 ∈ x.1 ∧
      ∃ v : M.carrier, ZFSet.pair w.1 v.1 ∈ f.1 ∧ t = ZFSet.pair v.1 o.1
    let ψ : setLanguage.BoundedFormula (Fin 3) 1 :=
      SetFormula.generatedEntry (ZFCForcingHL.SetFormula.bvar (n := 1) 0)
        (ZFCForcingHL.SetFormula.param (n := 1) 0)
        (ZFCForcingHL.SetFormula.param (n := 1) 1)
        (ZFCForcingHL.SetFormula.param (n := 1) 2)
    let params : Fin 3 → M.carrier := ![x, f, o]
    have hsem (t : M.carrier) : UnaryRealize M.carrier ψ params t ↔ pred t.1 := by
      simpa [ψ, params, pred, UnaryRealize] using
        realize_generatedEntry (C := M.carrier) M.transitive M.pair_mem
          (ZFCForcingHL.SetFormula.bvar (n := 1) 0)
          (ZFCForcingHL.SetFormula.param (n := 1) 0)
          (ZFCForcingHL.SetFormula.param (n := 1) 1)
          (ZFCForcingHL.SetFormula.param (n := 1) 2)
          (v := params) (xs := ![t])
    let yset : ZFSet.{u} := ZFSet.sep pred (entryBound M B₀ o)
    have hyM : yset ∈ M.carrier := by
      exact ZFCForcingTheorem.sep_mem_of_unaryRealize (entryBound_mem M B₀ o)
        pred ψ params (fun t _ht => hsem t)
    let y : M.carrier := ⟨yset, hyM⟩
    have hyB : y.1 ∈ (stepCodomain M B₀ o).1 := by
      apply (mem_internalPowerset M (entryBound_mem M B₀ o)).mpr
      refine ⟨hyM, ?_⟩
      intro t ht
      exact (ZFSet.mem_sep.mp ht).1
    refine ⟨y, hyB, (stepRealize_step M A B₀ o ⟨∅, empty_mem M⟩ x f y).mpr ?_⟩
    apply Or.inl
    refine ⟨hv, ?_⟩
    constructor
    · intro t ht
      exact (ZFSet.mem_sep.mp ht).2
    · intro w hwx v hvf
      apply ZFSet.mem_sep.mpr
      refine ⟨pair_mem_entryBound M (hv.2 w hwx v hvf), ?_⟩
      exact ⟨w, hwx, v, hvf, rfl⟩
  · let y : M.carrier := ⟨∅, empty_mem M⟩
    have hyB : y.1 ∈ (stepCodomain M B₀ o).1 := by
      apply (mem_internalPowerset M (entryBound_mem M B₀ o)).mpr
      refine ⟨empty_mem M, ?_⟩
      intro t ht
      exact False.elim (ZFSet.notMem_empty t ht)
    refine ⟨y, hyB, (stepRealize_step M A B₀ o ⟨∅, empty_mem M⟩ x f y).mpr ?_⟩
    exact Or.inr ⟨hv, rfl⟩


theorem membershipRelation_wf (A : M.carrier) :
    WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈
      (⟨membershipRelation A.1, membershipRelation_mem M A⟩ : M.carrier).1) := by
  apply Subrelation.wf (r := InvImage (· < ·) ZFSet.rank) ?_ wf_rankLt
  intro x y hxy
  exact ZFSet.rank_lt_of_mem (mem_membershipRelation.mp hxy).2.2

theorem membershipRelation_subset (A : M.carrier) :
    (⟨membershipRelation A.1, membershipRelation_mem M A⟩ : M.carrier).1 ⊆
      ZFSet.prod A.1 A.1 := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl, _hxy⟩ := ZFSet.mem_pairSep.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

/-- Internal well-founded recursion computes the graph of `checkName` on a
transitive internal set, with a uniform internal bound for its values. -/
theorem exists_checkNameGraph_on (ℙ : ForcingPoset M) (A B₀ : M.carrier)
    (hA : A.1.IsTransitive)
    (hcover : ∀ z ∈ A.1, checkName ℙ z ∈ B₀.1) :
    ∃ F : ZFSet.{u}, F ∈ M.carrier ∧
      ZFSet.IsFunc A.1 (stepCodomain M B₀ ⟨ℙ.one, ℙ.one_mem_carrier⟩).1 F ∧
      ∀ x ∈ A.1, ZFSet.pair x (checkName ℙ x) ∈ F := by
  let o : M.carrier := ⟨ℙ.one, ℙ.one_mem_carrier⟩
  let e : M.carrier := ⟨∅, empty_mem M⟩
  let R : M.carrier := ⟨membershipRelation A.1, membershipRelation_mem M A⟩
  obtain ⟨F, hFfunc, hFrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.step ![A, B₀, o, e] A (stepCodomain M B₀ o) R
    (membershipRelation_wf M A) (step_extensional M A B₀ o e hA)
    (step_unique M A B₀ o e (stepCodomain M B₀ o)) (step_total M A B₀ o)
    (membershipRelation_subset M A)
  have hval : ∀ x : ZFSet.{u}, ∀ hxM : x ∈ M.carrier, x ∈ A.1 →
      ZFSet.pair x (checkName ℙ x) ∈ F.1 := by
    intro x
    induction x using wf_rankLt.induction with
    | h x ih =>
      intro hxM hxA
      let xc : M.carrier := ⟨x, hxM⟩
      obtain ⟨y, hyF, _huniq⟩ := hFfunc.2 x hxA
      have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem F.2 hyF).2
      let yc : M.carrier := ⟨y, hyM⟩
      have value_eq {w v : M.carrier} (hwx : w.1 ∈ x)
          (hvf : ZFSet.pair w.1 v.1 ∈ F.1) : v.1 = checkName ℙ w.1 := by
        have hwA : w.1 ∈ A.1 := hA.mem_trans hwx hxA
        have hwF : ZFSet.pair w.1 (checkName ℙ w.1) ∈ F.1 :=
          ih w.1 (ZFSet.rank_lt_of_mem hwx) w.2 hwA
        obtain ⟨k, _hk, huniq⟩ := hFfunc.2 w.1 hwA
        exact (huniq v.1 hvf).trans (huniq (checkName ℙ w.1) hwF).symm
      have hv : ValidOn M.carrier A.1 B₀.1 x F.1 := by
        refine ⟨hxA, fun w hwx v hvf => ?_⟩
        rw [value_eq hwx hvf]
        exact hcover w.1 (hA.mem_trans hwx hxA)
      have hs := hFrec xc yc hyF
      rw [stepRealize_step] at hs
      rcases hs with ⟨_hv, he⟩ | ⟨hnv, _hye⟩
      · have hy_eq : y = checkName ℙ x := by
          apply ZFSet.ext
          intro z
          constructor
          · intro hz
            obtain ⟨w, hwx, v, hvf, hz⟩ := he.1 ⟨z, M.transitive hyM hz⟩ hz
            change z = ZFSet.pair v.1 o.1 at hz
            rw [hz, value_eq hwx hvf]
            exact mem_checkName.mpr ⟨w.1, hwx, rfl⟩
          · intro hz
            obtain ⟨w, hwx, hz⟩ := mem_checkName.mp hz
            have hwM : w ∈ M.carrier := M.transitive hxM hwx
            have hwA : w ∈ A.1 := hA.mem_trans hwx hxA
            have hwF : ZFSet.pair w (checkName ℙ w) ∈ F.1 :=
              ih w (ZFSet.rank_lt_of_mem hwx) hwM hwA
            have hcM : checkName ℙ w ∈ M.carrier :=
              M.transitive B₀.2 (hcover w hwA)
            have hpair := he.2 ⟨w, hwM⟩ hwx ⟨checkName ℙ w, hcM⟩ hwF
            rw [hz]
            exact hpair
        rwa [hy_eq] at hyF
      · exact False.elim (hnv hv)
  exact ⟨F.1, F.2, hFfunc, fun x hx => hval x (M.transitive A.2 hx) hx⟩


theorem rank_lt_of_memLevel (x δ : M.carrier) (hδ : ZFSet.IsOrdinal δ.1)
    (h : RankHierarchy.MemLevelRelation M ![x, δ]) : ZFSet.rank x.1 < ZFSet.rank δ.1 := by
  obtain ⟨f, hf, hx⟩ := h
  change x.1 ∈ RankHierarchy.levelValue M δ f at hx
  exact ((RankHierarchy.mem_levelValue_rank_of_approx M hδ hf δ.1 δ.2 hδ
    (fun _ h => h) x.1).mp hx).2

/-- A name level bounds every canonical name whose argument lies in `A`. -/
theorem exists_checkName_bound (ℙ : ForcingPoset M) (hN : NameClosed ℙ)
    (A : M.carrier) :
    ∃ B₀ : M.carrier, ∀ z ∈ A.1, checkName ℙ z ∈ B₀.1 := by
  have hcA : checkName ℙ A.1 ∈ M.carrier := hN.checkName_mem A.2
  obtain ⟨δ, hδord, hlevel⟩ := RankHierarchy.exists_memLevel M
    ⟨checkName ℙ A.1, hcA⟩
  obtain ⟨B₀, hB₀M, hB₀⟩ := RankHierarchy.NeemanClosure.hasPNameLevels ℙ δ.1
    ⟨δ.2, hδord⟩
  let Bc : M.carrier := ⟨B₀, hB₀M⟩
  refine ⟨Bc, fun z hzA => (hB₀ (checkName ℙ z)).mpr ⟨?_, isPName_checkName ℙ z, ?_⟩⟩
  · exact hN.checkName_mem (M.transitive A.2 hzA)
  · have hmem : ZFSet.pair (checkName ℙ z) ℙ.one ∈ checkName ℙ A.1 :=
      mem_checkName.mpr ⟨z, hzA, rfl⟩
    exact (rank_lt_of_pair_mem hmem).trans
      (rank_lt_of_memLevel M ⟨checkName ℙ A.1, hcA⟩ δ hδord hlevel)

/-- The complete local evaluation-name producer, with only the ground
name-closure hypothesis already present in the integration theorem. -/
theorem exists_localEvaluationName (ℙ : ForcingPoset M) (hN : NameClosed ℙ)
    (D : ZFSet.{u}) (hD : D ∈ M.carrier) :
    ∃ H : ZFSet.{u}, H ∈ M.carrier ∧ IsLocalEvaluationName ℙ D H := by
  let A : M.carrier := ⟨InternalNames.internalTransitiveClosure M D hD,
    InternalNames.internalTransitiveClosure_carrier M D hD⟩
  have hA : A.1.IsTransitive :=
    InternalNames.isTransitive_internalTransitiveClosure M D hD
  obtain ⟨B₀, hcover⟩ := exists_checkName_bound M ℙ hN A
  obtain ⟨F, hFM, hFfunc, hFcheck⟩ :=
    exists_checkNameGraph_on M ℙ A B₀ hA hcover
  apply exists_localEvaluationName_of_checkGraph ℙ hD hFM (fun σ hσD c d hc hd =>
    isFunc_value_unique' hFfunc hc hd)
  intro σ hσD
  apply hFcheck σ
  exact hA.mem_trans hσD (InternalNames.mem_internalTransitiveClosure M D hD)

end Model

end CheckRecursion

end ChoiceCheck

/-! Integrated from the independently verified `ChoiceDirect` construction. -/


set_option warningAsError true

namespace ChoiceDirect

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem

universe u

/-- Ground elements which some extension of `p` forces into `ρ`.
This is a ground subset of `D`; its internality is an explicit input below. -/
noncomputable def candidateSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D ρ p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ q : ZFSet.{u}, q ∈ ℙ.P ∧ ℙ.le q p ∧
    forcesMem ℙ q (checkName ℙ x) ρ) D

/-- Conditions which force a specified member and exclude every strictly
smaller ground member at every extension. -/
def IsGoodCondition {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D r ρ q : ZFSet.{u}) : Prop :=
  ∃ m ∈ D, forcesMem ℙ q (checkName ℙ m) ρ ∧
    ∀ x ∈ D, ZFSet.pair x m ∈ r → x ≠ m →
      ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s q →
        ¬ forcesMem ℙ s (checkName ℙ x) ρ

noncomputable def goodConditions {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D r ρ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (IsGoodCondition ℙ D r ρ) ℙ.P

@[simp] theorem mem_candidateSet {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D ρ p x : ZFSet.{u}} :
    x ∈ candidateSet ℙ D ρ p ↔ x ∈ D ∧ ∃ q : ZFSet.{u},
      q ∈ ℙ.P ∧ ℙ.le q p ∧ forcesMem ℙ q (checkName ℙ x) ρ := by
  rw [candidateSet, ZFSet.mem_sep]

@[simp] theorem mem_goodConditions {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D r ρ q : ZFSet.{u}} :
    q ∈ goodConditions ℙ D r ρ ↔ q ∈ ℙ.P ∧ IsGoodCondition ℙ D r ρ q := by
  rw [goodConditions, ZFSet.mem_sep]

/-- Truth for membership of a ground element, using its canonical name. -/
theorem forcesMem_checkName_iff {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ) (hG : IsMGenericFilter ℙ G)
    (hN : NameClosed ℙ) {ρ x : ZFSet.{u}} (hρM : ρ ∈ M.carrier)
    (hρN : IsPName ℙ ρ) (hxM : x ∈ M.carrier) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p (checkName ℙ x) ρ) ↔
      x ∈ valG G ρ := by
  have hπ : InternalNames ℙ ![ρ] := by
    intro i
    fin_cases i
    exact ⟨hρM, hρN⟩
  have hxs : InternalNames ℙ ![checkName ℙ x] := by
    intro i
    fin_cases i
    exact ⟨hN.checkName_mem hxM, isPName_checkName ℙ x⟩
  have h := H.truth hG (SetFormula.memBoundParam (0 : Fin 1)) ![ρ]
    ![checkName ℙ x] hπ hxs
  simpa [Forces, RealizeVal, SetFormula.memBoundParam, SetFormula.mem,
    SetFormula.param, SetFormula.bvar, nameOfTerm,
    FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula,
    valG_checkName ℙ hG.one_mem x] using h

/-- A ground well-order finds a least element in a new subset, provided the
two ground candidate/condition collections are internal.  The proof applies
`least` only to `candidateSet ℙ D ρ q`, a subset of the ground set `D`. -/
theorem exists_least_of_ground_wellOrder {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (hG : IsMGenericFilter ℙ G) (hN : NameClosed ℙ) {D r ρ : ZFSet.{u}}
    (hDM : D ∈ M.carrier) (hρM : ρ ∈ M.carrier) (hρN : IsPName ℙ ρ)
    (hs : IsInternalWellOrder M.carrier D r)
    (hC : ∀ q : ZFSet.{u}, q ∈ ℙ.P → candidateSet ℙ D ρ q ∈ M.carrier)
    (hGood : goodConditions ℙ D r ρ ∈ M.carrier)
    (hsub : valG G ρ ⊆ D) (hne : valG G ρ ≠ ∅) :
    ∃ m ∈ valG G ρ, ∀ x ∈ valG G ρ, ZFSet.pair m x ∈ r := by
  obtain ⟨x, hxρ⟩ : ∃ x : ZFSet.{u}, x ∈ valG G ρ := by
    by_contra h
    push Not at h
    exact hne ((ZFSet.eq_empty _).mpr h)
  have hxD : x ∈ D := hsub hxρ
  have hxM : x ∈ M.carrier := M.transitive hDM hxD
  obtain ⟨p, hpG, hpF⟩ :=
    (forcesMem_checkName_iff H hG hN hρM hρN hxM).mpr hxρ
  have hpP : p ∈ ℙ.P := hG.subset hpG
  have hdense : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
      ∃ q' : ZFSet.{u}, q' ∈ ℙ.P ∧ ℙ.le q' q ∧
        IsGoodCondition ℙ D r ρ q' := by
    intro q hqP hqp
    have hqF : forcesMem ℙ q (checkName ℙ x) ρ :=
      forcesMem_mono ℙ hpP hpF hqP hqp
    have hxC : x ∈ candidateSet ℙ D ρ q :=
      mem_candidateSet.mpr ⟨hxD, q, hqP, ℙ.le_refl' hqP, hqF⟩
    have hCne : candidateSet ℙ D ρ q ≠ ∅ := by
      intro he
      rw [he] at hxC
      exact ZFSet.notMem_empty _ hxC
    obtain ⟨m, hmC, hmin⟩ := hs.least (candidateSet ℙ D ρ q)
      (hC q hqP) (fun _ hz => (mem_candidateSet.mp hz).1) hCne
    obtain ⟨hmD, q', hq'P, hq'q, hmF⟩ := mem_candidateSet.mp hmC
    refine ⟨q', hq'P, hq'q, m, hmD, hmF, ?_⟩
    intro y hyD hyrm hyn s hsP hsq' hyF
    have hyC : y ∈ candidateSet ℙ D ρ q :=
      mem_candidateSet.mpr ⟨hyD, s, hsP, ℙ.le_trans' hsP hq'P hqP hsq' hq'q, hyF⟩
    have hmy : ZFSet.pair m y ∈ r := hmin y hyC
    have hym : y = m := hs.antisymm hyD hmD hyrm hmy
    exact hyn hym
  obtain ⟨q, hqG, m, hmD, hmF, hmin⟩ :=
    ZFCForcingTruth.UniformRepresentation.exists_mem_of_denseBelow_sep hG hpG
      (show ZFSet.sep (IsGoodCondition ℙ D r ρ) ℙ.P ∈ M.carrier from hGood)
      hdense
  have hmM : m ∈ M.carrier := M.transitive hDM hmD
  have hmρ : m ∈ valG G ρ :=
    (forcesMem_checkName_iff H hG hN hρM hρN hmM).mp ⟨q, hqG, hmF⟩
  refine ⟨m, hmρ, ?_⟩
  intro y hyρ
  have hyD : y ∈ D := hsub hyρ
  have hyM : y ∈ M.carrier := M.transitive hDM hyD
  rcases hs.total hmD hyD with hmy | hym
  · exact hmy
  · by_cases heq : y = m
    · subst y
      exact hs.refl m hmD
    · exfalso
      obtain ⟨p', hp'G, hp'F⟩ :=
        (forcesMem_checkName_iff H hG hN hρM hρN hyM).mpr hyρ
      obtain ⟨s, hsG, hsq, hsp'⟩ := hG.compatible hqG hp'G
      have hsP : s ∈ ℙ.P := hG.subset hsG
      have hsF : forcesMem ℙ s (checkName ℙ y) ρ :=
        forcesMem_mono ℙ (hG.subset hp'G) hp'F hsP hsp'
      exact hmin y hyD hym heq s hsP hsq hsF

/-- The ground graph of membership forcing on a prescribed set of names. -/
noncomputable def groundMemForcingGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (B ρ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun c q => forcesMem ℙ q c ρ) B ℙ.P

theorem groundMemForcingGraph_mem {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (R : ZFCForcingTruth.UniformRepresentation ℙ)
    {B ρ : ZFSet.{u}} (hB : B ∈ M.carrier) (hρM : ρ ∈ M.carrier)
    (hρN : IsPName ℙ ρ) : groundMemForcingGraph ℙ B ρ ∈ M.carrier := by
  have hπ : InternalNames ℙ ![ρ] := by
    intro i
    fin_cases i
    exact ⟨hρM, hρN⟩
  have h := R.uniformUnary (SetFormula.memBoundParam (0 : Fin 1)) ![ρ] hπ hB
  simpa [groundMemForcingGraph, Forces, SetFormula.memBoundParam,
    SetFormula.mem, SetFormula.param, SetFormula.bvar, nameOfTerm,
    FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula] using h

@[simp] theorem pair_mem_groundMemForcingGraph {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {B ρ c q : ZFSet.{u}} :
    ZFSet.pair c q ∈ groundMemForcingGraph ℙ B ρ ↔
      c ∈ B ∧ q ∈ ℙ.P ∧ forcesMem ℙ q c ρ := by
  rw [groundMemForcingGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨c', hcB, q', hqP, he, hf⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hcB, hqP, hf⟩
  · rintro ⟨hcB, hqP, hf⟩
    exact ⟨c, hcB, q, hqP, rfl, hf⟩

/-- Parameters are a `checkName` graph `F`, the membership-forcing graph `K`,
`leGraph`, and the condition `p`.  Bounded variables are `x,c,q`. -/
def candidateBody : setLanguage.BoundedFormula (Fin 4) 3 :=
  ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 0) (SetFormula.bvar 1)
      (SetFormula.param 0) ⊓
    (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 2)
      (SetFormula.param 1) ⊓
      ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 2) (SetFormula.param 3)
        (SetFormula.param 2))

def candidateFormula : setLanguage.BoundedFormula (Fin 4) 1 :=
  candidateBody.ex.ex

theorem unaryRealize_candidateFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 4 → C) (x : C) :
    UnaryRealize C candidateFormula params x ↔
      ∃ c q : C, ZFSet.pair x.1 c.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 q.1 ∈ (params 1).1 ∧
        ZFSet.pair q.1 (params 3).1 ∈ (params 2).1 := by
  let _ := carrierStructure C
  change (candidateFormula.Realize params ![x] ↔ _)
  simp [candidateFormula, candidateBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

/-- Candidate internality from a functional ground graph of `checkName`. -/
theorem candidateSet_mem_of_checkGraph {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (R : ZFCForcingTruth.UniformRepresentation ℙ)
    {D F B ρ p : ZFSet.{u}} (hD : D ∈ M.carrier) (hF : F ∈ M.carrier)
    (hB : B ∈ M.carrier) (hρM : ρ ∈ M.carrier) (hρN : IsPName ℙ ρ)
    (hpP : p ∈ ℙ.P) (hfun : ZFSet.IsFunc D B F)
    (hcheck : ∀ x ∈ D, ZFSet.pair x (checkName ℙ x) ∈ F) :
    candidateSet ℙ D ρ p ∈ M.carrier := by
  let K := groundMemForcingGraph ℙ B ρ
  have hK : K ∈ M.carrier := groundMemForcingGraph_mem R hB hρM hρN
  let params : Fin 4 → M.carrier :=
    ![⟨F, hF⟩, ⟨K, hK⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, ℙ.mem_carrier hpP⟩]
  have hsep : ZFSet.sep (fun x => ∃ c q : ZFSet.{u}, ZFSet.pair x c ∈ F ∧
      ZFSet.pair c q ∈ K ∧ ℙ.le q p) D ∈ M.carrier := by
    apply ZFCForcingTheorem.sep_mem_of_unaryRealize hD
      (fun x => ∃ c q : ZFSet.{u}, ZFSet.pair x c ∈ F ∧
        ZFSet.pair c q ∈ K ∧ ℙ.le q p) candidateFormula params
    intro x _hxD
    rw [unaryRealize_candidateFormula M.transitive M.pair_mem]
    constructor
    · rintro ⟨c, q, hxc, hcq, hqp⟩
      exact ⟨c.1, q.1, hxc, hcq, hqp⟩
    · rintro ⟨c, q, hxc, hcq, hqp⟩
      have hcM : c ∈ M.carrier := (mem_carrier_of_pair_mem hF hxc).2
      have hqM : q ∈ M.carrier := (mem_carrier_of_pair_mem hK hcq).2
      exact ⟨⟨c, hcM⟩, ⟨q, hqM⟩, hxc, hcq, hqp⟩
  have heq : candidateSet ℙ D ρ p = ZFSet.sep (fun x => ∃ c q : ZFSet.{u},
      ZFSet.pair x c ∈ F ∧ ZFSet.pair c q ∈ K ∧ ℙ.le q p) D := by
    apply ZFSet.ext
    intro x
    rw [mem_candidateSet, ZFSet.mem_sep]
    constructor
    · rintro ⟨hxD, q, hqP, hqp, hf⟩
      have hc := hcheck x hxD
      refine ⟨hxD, checkName ℙ x, q, hc, ?_, hqp⟩
      exact pair_mem_groundMemForcingGraph.mpr
        ⟨(isFunc_pair_mem hfun hc).2, hqP, hf⟩
    · rintro ⟨hxD, c, q, hxc, hcq, hqp⟩
      obtain ⟨hcB, hqP, hf⟩ := pair_mem_groundMemForcingGraph.mp hcq
      have hcc : c = checkName ℙ x := by
        obtain ⟨k, _hk, huniq⟩ := hfun.2 x hxD
        exact (huniq c hxc).trans (huniq (checkName ℙ x) (hcheck x hxD)).symm
      subst c
      exact ⟨hxD, q, hqP, hqp, hf⟩
  rw [heq]
  exact hsep

/-- Parameters for the good-condition formula are `F,K,r,leGraph,D,P`.
Bounded variables in the core are `q,m,c`. -/
def goodBase : setLanguage.BoundedFormula (Fin 6) 3 :=
  SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 4) ⊓
    (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 2)
      (SetFormula.param 0) ⊓
      ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 2) (SetFormula.bvar 0)
        (SetFormula.param 1))

/-- With variables `q,m,c,x,d,s`, no strictly smaller `x` can be forced at
any extension `s` of `q`. -/
def goodSmallerBody : setLanguage.BoundedFormula (Fin 6) 3 :=
  ((SetFormula.mem (SetFormula.bvar 3) (SetFormula.param 4) ⊓
    (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 3) (SetFormula.bvar 4)
      (SetFormula.param 0) ⊓
      (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 3) (SetFormula.bvar 1)
        (SetFormula.param 2) ⊓
        (SetFormula.eq (SetFormula.bvar 3) (SetFormula.bvar 1)).not))).imp
    ((SetFormula.mem (SetFormula.bvar 5) (SetFormula.param 5)).imp
      ((ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 5) (SetFormula.bvar 0)
        (SetFormula.param 3)).imp
        (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 4) (SetFormula.bvar 5)
          (SetFormula.param 1)).not))).all.all.all

def goodCore : setLanguage.BoundedFormula (Fin 6) 3 :=
  goodBase ⊓ goodSmallerBody

def goodFormula : setLanguage.BoundedFormula (Fin 6) 1 :=
  goodCore.ex.ex

theorem unaryRealize_goodFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 6 → C) (q : C) :
    UnaryRealize C goodFormula params q ↔
      ∃ m c : C, m.1 ∈ (params 4).1 ∧ ZFSet.pair m.1 c.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 q.1 ∈ (params 1).1 ∧
        ∀ x d s : C, (x.1 ∈ (params 4).1 ∧ ZFSet.pair x.1 d.1 ∈ (params 0).1 ∧
          ZFSet.pair x.1 m.1 ∈ (params 2).1 ∧ x ≠ m) →
          s.1 ∈ (params 5).1 → ZFSet.pair s.1 q.1 ∈ (params 3).1 →
          ZFSet.pair d.1 s.1 ∉ (params 1).1 := by
  let _ := carrierStructure C
  change (goodFormula.Realize params ![q] ↔ _)
  simp [goodFormula, goodCore, goodBase, goodSmallerBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]
  constructor
  · rintro ⟨m, ⟨hmD, c, hmc, hcM, hcq⟩, hmM, hmin⟩
    exact ⟨m, hmD, hmM, c, hmc, hcq, hcM, hmin⟩
  · rintro ⟨m, hmD, hmM, c, hmc, hcq, hcM, hmin⟩
    exact ⟨m, ⟨hmD, c, hmc, hcM, hcq⟩, hmM, hmin⟩

/-- Good-condition internality from the same functional `checkName` graph. -/
theorem goodConditions_mem_of_checkGraph {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (R : ZFCForcingTruth.UniformRepresentation ℙ)
    {D F B r ρ : ZFSet.{u}} (hD : D ∈ M.carrier) (hF : F ∈ M.carrier)
    (hB : B ∈ M.carrier) (hr : r ∈ M.carrier) (hρM : ρ ∈ M.carrier)
    (hρN : IsPName ℙ ρ) (hfun : ZFSet.IsFunc D B F)
    (hcheck : ∀ x ∈ D, ZFSet.pair x (checkName ℙ x) ∈ F) :
    goodConditions ℙ D r ρ ∈ M.carrier := by
  let K := groundMemForcingGraph ℙ B ρ
  have hK : K ∈ M.carrier := groundMemForcingGraph_mem R hB hρM hρN
  let params : Fin 6 → M.carrier :=
    ![⟨F, hF⟩, ⟨K, hK⟩, ⟨r, hr⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨D, hD⟩, ⟨ℙ.P, ℙ.P_mem⟩]
  have hsep : ZFSet.sep (fun q => ∃ m c : ZFSet.{u}, m ∈ D ∧
      ZFSet.pair m c ∈ F ∧ ZFSet.pair c q ∈ K ∧
      ∀ x d s : ZFSet.{u}, (x ∈ D ∧ ZFSet.pair x d ∈ F ∧
        ZFSet.pair x m ∈ r ∧ x ≠ m) → s ∈ ℙ.P → ℙ.le s q →
        ZFSet.pair d s ∉ K) ℙ.P ∈ M.carrier := by
    apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _ goodFormula params
    intro q _hqP
    rw [unaryRealize_goodFormula M.transitive M.pair_mem]
    constructor
    · rintro ⟨m, c, hmD, hmc, hcq, hmin⟩
      exact ⟨m.1, c.1, hmD, hmc, hcq, fun x d s hdata hsP hsq => by
        have hxM : x ∈ M.carrier := M.transitive hD hdata.1
        have hdM : d ∈ M.carrier := (mem_carrier_of_pair_mem hF hdata.2.1).2
        have hsM : s ∈ M.carrier := ℙ.mem_carrier hsP
        exact hmin ⟨x, hxM⟩ ⟨d, hdM⟩ ⟨s, hsM⟩
          ⟨hdata.1, hdata.2.1, hdata.2.2.1, by
            intro he
            exact hdata.2.2.2 (congrArg Subtype.val he)⟩ hsP hsq⟩
    · rintro ⟨m, c, hmD, hmc, hcq, hmin⟩
      have hmM : m ∈ M.carrier := M.transitive hD hmD
      have hcM : c ∈ M.carrier := (mem_carrier_of_pair_mem hF hmc).2
      refine ⟨⟨m, hmM⟩, ⟨c, hcM⟩, hmD, hmc, hcq, ?_⟩
      intro x d s hdata hsP hsq
      exact hmin x.1 d.1 s.1
        ⟨hdata.1, hdata.2.1, hdata.2.2.1, by
          intro he
          exact hdata.2.2.2 (Subtype.ext he)⟩ hsP hsq
  have heq : goodConditions ℙ D r ρ = ZFSet.sep (fun q => ∃ m c : ZFSet.{u},
      m ∈ D ∧ ZFSet.pair m c ∈ F ∧ ZFSet.pair c q ∈ K ∧
      ∀ x d s : ZFSet.{u}, (x ∈ D ∧ ZFSet.pair x d ∈ F ∧
        ZFSet.pair x m ∈ r ∧ x ≠ m) → s ∈ ℙ.P → ℙ.le s q →
        ZFSet.pair d s ∉ K) ℙ.P := by
    apply ZFSet.ext
    intro q
    rw [mem_goodConditions, ZFSet.mem_sep]
    apply and_congr_right
    intro hqP
    constructor
    · rintro ⟨m, hmD, hmF, hmin⟩
      have hc := hcheck m hmD
      refine ⟨m, checkName ℙ m, hmD, hc, ?_, ?_⟩
      · exact pair_mem_groundMemForcingGraph.mpr
          ⟨(isFunc_pair_mem hfun hc).2, hqP, hmF⟩
      · intro x d s hdata hsP hsq hds
        obtain ⟨hdB, hsP', hforce⟩ := pair_mem_groundMemForcingGraph.mp hds
        have hdd : d = checkName ℙ x := by
          obtain ⟨k, _hk, huniq⟩ := hfun.2 x hdata.1
          exact (huniq d hdata.2.1).trans
            (huniq (checkName ℙ x) (hcheck x hdata.1)).symm
        subst d
        exact hmin x hdata.1 hdata.2.2.1 hdata.2.2.2 s hsP hsq hforce
    · rintro ⟨m, c, hmD, hmc, hcq, hmin⟩
      obtain ⟨hcB, hqP', hmF⟩ := pair_mem_groundMemForcingGraph.mp hcq
      have hcc : c = checkName ℙ m := by
        obtain ⟨k, _hk, huniq⟩ := hfun.2 m hmD
        exact (huniq c hmc).trans (huniq (checkName ℙ m) (hcheck m hmD)).symm
      subst c
      refine ⟨m, hmD, hmF, ?_⟩
      intro x hxD hxm hxmne s hsP hsq hforce
      exact hmin x (checkName ℙ x) s
        ⟨hxD, hcheck x hxD, hxm, hxmne⟩ hsP hsq
        (pair_mem_groundMemForcingGraph.mpr
          ⟨(isFunc_pair_mem hfun (hcheck x hxD)).2, hsP, hforce⟩)
  rw [heq]
  exact hsep

/-- The exact residual ground-collection input needed to preserve one ground
well-order.  It does not contain an enumeration, an evaluation graph, or a
well-order on the generic carrier. -/
def GroundWellOrderPreservationData {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (D r : ZFSet.{u}) : Prop :=
  ∀ ρ : ZFSet.{u}, ρ ∈ M.carrier → IsPName ℙ ρ →
    (∀ q : ZFSet.{u}, q ∈ ℙ.P → candidateSet ℙ D ρ q ∈ M.carrier) ∧
      goodConditions ℙ D r ρ ∈ M.carrier

/-- A ground internal well-order remains an internal well-order in the generic
carrier once the two formula-separation obligations above are available.
In particular, its `least` clause now covers new subsets of `D`. -/
theorem isInternalWellOrder_mgCarrier_of_ground {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (hG : IsMGenericFilter ℙ G) (hN : NameClosed ℙ) {D r : ZFSet.{u}}
    (hDM : D ∈ M.carrier) (hs : IsInternalWellOrder M.carrier D r)
    (hdata : GroundWellOrderPreservationData ℙ D r) :
    IsInternalWellOrder (mgCarrier ℙ G) D r where
  relation_mem := subset_mgCarrier hN hG.one_mem hs.relation_mem
  subset_prod := hs.subset_prod
  refl := hs.refl
  antisymm := hs.antisymm
  trans := hs.trans
  total := hs.total
  least := by
    intro b hbM hba hbne
    obtain ⟨ρ, hρM, hρN, rfl⟩ := hbM
    obtain ⟨hC, hGood⟩ := hdata ρ hρM hρN
    exact exists_least_of_ground_wellOrder H hG hN hDM hρM hρN hs
      hC hGood hba hbne

/-- All ground-collection obligations for preservation follow from one
functional ground graph of `checkName` on `D`. -/
theorem groundWellOrderPreservationData_of_checkGraph {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (R : ZFCForcingTruth.UniformRepresentation ℙ)
    {D F B r : ZFSet.{u}} (hD : D ∈ M.carrier) (hF : F ∈ M.carrier)
    (hB : B ∈ M.carrier) (hr : r ∈ M.carrier) (hfun : ZFSet.IsFunc D B F)
    (hcheck : ∀ x ∈ D, ZFSet.pair x (checkName ℙ x) ∈ F) :
    GroundWellOrderPreservationData ℙ D r := by
  intro ρ hρM hρN
  exact ⟨fun _ hqP => candidateSet_mem_of_checkGraph R hD hF hB hρM hρN
      hqP hfun hcheck,
    goodConditions_mem_of_checkGraph R hD hF hB hr hρM hρN hfun hcheck⟩

/-- Ground well-orders lift to the generic carrier from a local functional
`checkName` graph, with no evaluation relation or enumeration assumption. -/
theorem isInternalWellOrder_mgCarrier_of_checkGraph {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (H : ForcingTheoremHolds ℙ)
    (R : ZFCForcingTruth.UniformRepresentation ℙ)
    (hG : IsMGenericFilter ℙ G) (hN : NameClosed ℙ) {D F B r : ZFSet.{u}}
    (hD : D ∈ M.carrier) (hF : F ∈ M.carrier) (hB : B ∈ M.carrier)
    (hs : IsInternalWellOrder M.carrier D r) (hfun : ZFSet.IsFunc D B F)
    (hcheck : ∀ x ∈ D, ZFSet.pair x (checkName ℙ x) ∈ F) :
    IsInternalWellOrder (mgCarrier ℙ G) D r :=
  isInternalWellOrder_mgCarrier_of_ground H hG hN hD hs
    (groundWellOrderPreservationData_of_checkGraph R hD hF hB hs.relation_mem
      hfun hcheck)

#print axioms ChoiceDirect.forcesMem_checkName_iff
#print axioms ChoiceDirect.exists_least_of_ground_wellOrder
#print axioms ChoiceDirect.isInternalWellOrder_mgCarrier_of_ground
#print axioms ChoiceDirect.candidateSet_mem_of_checkGraph
#print axioms ChoiceDirect.goodConditions_mem_of_checkGraph
#print axioms ChoiceDirect.isInternalWellOrder_mgCarrier_of_checkGraph

end ChoiceDirect

/-! Integrated from the independently verified `CoverFiber` construction. -/


set_option warningAsError true

namespace CoverFiber

open FirstOrder
open ZFCForcingHL

universe u

/-- A formula for the graph of the least-fibre section of `f : d → a`.
Parameters are `f` and the order graph `s`.  The output is the ordered pair
`⟨x,i⟩`, where `i` is `s`-least among the `f`-preimages of `x`. -/
def leastSectionPairFormula : setLanguage.BoundedFormula (Fin 2) 2 :=
  (SetFormula.isKPair (SetFormula.lift (SetFormula.bvar 1))
      (SetFormula.lift (SetFormula.bvar 0)) (SetFormula.newVar 2) ⊓
    (Architecture.pairMem (SetFormula.newVar 2)
        (SetFormula.lift (SetFormula.bvar 0)) (SetFormula.lift (SetFormula.param 0)) ⊓
      ((Architecture.pairMem (SetFormula.newVar 3)
          (SetFormula.lift (SetFormula.lift (SetFormula.bvar 0)))
          (SetFormula.lift (SetFormula.lift (SetFormula.param 0)))).imp
        (Architecture.pairMem (SetFormula.lift (SetFormula.newVar 2))
          (SetFormula.newVar 3) (SetFormula.lift (SetFormula.lift (SetFormula.param 1))))).all)).ex

/-- Unary formula for a fibre, with parameters `f,x`. -/
def fibreFormula : setLanguage.BoundedFormula (Fin 2) 1 :=
  Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 1) (SetFormula.param 0)

theorem binaryRealize_leastSectionPairFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 2 → C) (x y : C) :
    BinaryRealize C leastSectionPairFormula params x y ↔
      ∃ i : C, y.1 = ZFSet.pair x.1 i.1 ∧
        ZFSet.pair i.1 x.1 ∈ (params 0).1 ∧
        ∀ j : C, ZFSet.pair j.1 x.1 ∈ (params 0).1 →
          ZFSet.pair i.1 j.1 ∈ (params 1).1 := by
  let _ := carrierStructure C
  change (leastSectionPairFormula.Realize params ![x, y] ↔ _)
  simp [leastSectionPairFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    SetFormula.realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair),
    Architecture.realize_pairMem (C := C) htrans hpair,
    SetFormula.newVar, SetFormula.lift, SetFormula.bvar, SetFormula.param]

theorem unaryRealize_fibreFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 2 → C) (z : C) :
    UnaryRealize C fibreFormula params z ↔
      ZFSet.pair z.1 (params 1).1 ∈ (params 0).1 := by
  let _ := carrierStructure C
  change (fibreFormula.Realize params ![z] ↔ _)
  simpa [fibreFormula] using
    (Architecture.realize_pairMem (C := C) (v := params) (xs := ![z]) htrans hpair
      (SetFormula.bvar 0) (SetFormula.param 1) (SetFormula.param 0))

/-- A surjective internal graph from an internally well-ordered set has an
internal injective least-fibre section.  This uses no Choice: the least clause
is applied only to fibres made internal by formula Separation. -/
theorem exists_leastSectionInjection_of_cover (N : PreChoiceModel.{u})
    {a d b f s : ZFSet.{u}} (ha : a ∈ N.carrier) (hd : d ∈ N.carrier)
    (hfM : f ∈ N.carrier) (hf : ZFSet.IsFunc d b f)
    (hsurj : ∀ x ∈ a, ∃ i, ZFSet.pair i x ∈ f)
    (hs : IsInternalWellOrder N.carrier d s) :
    ∃ g : ZFSet.{u}, g ∈ N.carrier ∧ ZFSet.IsFunc a d g ∧
      ∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a →
        ∀ i : ZFSet.{u}, ZFSet.pair x₁ i ∈ g → ZFSet.pair x₂ i ∈ g → x₁ = x₂ := by
  let params : Fin 2 → N.carrier := ![⟨f, hfM⟩, ⟨s, hs.relation_mem⟩]
  have hsem (x y : N.carrier) :
      BinaryRealize N.carrier leastSectionPairFormula params x y ↔
        ∃ i : N.carrier, y.1 = ZFSet.pair x.1 i.1 ∧
          ZFSet.pair i.1 x.1 ∈ f ∧
          ∀ j : N.carrier, ZFSet.pair j.1 x.1 ∈ f → ZFSet.pair i.1 j.1 ∈ s := by
    simpa [params] using binaryRealize_leastSectionPairFormula N.transitive N.pair_mem params x y
  have hfun : ∀ x : N.carrier, x.1 ∈ a → ∃! y : N.carrier,
      BinaryRealize N.carrier leastSectionPairFormula params x y := by
    intro x hxa
    let fibreParams : Fin 2 → N.carrier := ![⟨f, hfM⟩, x]
    obtain ⟨b, hbM, hb⟩ := N.sep_mem fibreFormula fibreParams hd
    have hbspec (z : N.carrier) : z.1 ∈ b ↔ z.1 ∈ d ∧ ZFSet.pair z.1 x.1 ∈ f := by
      rw [hb z]
      rw [unaryRealize_fibreFormula N.transitive N.pair_mem]
      rfl
    have hbd : b ⊆ d := by
      intro z hzb
      have hzM : z ∈ N.carrier := N.transitive hbM hzb
      exact ((hbspec ⟨z, hzM⟩).mp hzb).1
    have hbne : b ≠ ∅ := by
      obtain ⟨i, hix⟩ := hsurj x.1 hxa
      have hid : i ∈ d := CHGraphs.pair_mem_left hf hix
      have hiM : i ∈ N.carrier := N.transitive hd hid
      intro hbe
      have hib : i ∈ b := (hbspec ⟨i, hiM⟩).mpr ⟨hid, hix⟩
      rw [hbe] at hib
      exact ZFSet.notMem_empty i hib
    obtain ⟨m, hmb, hmin⟩ := hs.least b hbM hbd hbne
    have hmM : m ∈ N.carrier := N.transitive hbM hmb
    have hmdata := (hbspec ⟨m, hmM⟩).mp hmb
    let y : N.carrier := ⟨ZFSet.pair x.1 m, N.kuratowskiPair_mem x.2 hmM⟩
    have hy : BinaryRealize N.carrier leastSectionPairFormula params x y := by
      apply (hsem x y).mpr
      refine ⟨⟨m, hmM⟩, rfl, hmdata.2, ?_⟩
      intro j hjx
      have hjd : j.1 ∈ d := CHGraphs.pair_mem_left hf hjx
      exact hmin j.1 ((hbspec j).mpr ⟨hjd, hjx⟩)
    refine ⟨y, hy, ?_⟩
    intro y' hy'
    obtain ⟨i, hyeq, hix, himin⟩ := (hsem x y').mp hy'
    have hid : i.1 ∈ d := CHGraphs.pair_mem_left hf hix
    have hmi : ZFSet.pair m i.1 ∈ s := hmin i.1 ((hbspec i).mpr ⟨hid, hix⟩)
    have him : ZFSet.pair i.1 m ∈ s := himin ⟨m, hmM⟩ hmdata.2
    have heq : i.1 = m := hs.antisymm hid hmdata.1 him hmi
    apply Subtype.ext
    rw [hyeq, heq]
  obtain ⟨g, hgM, hg⟩ := N.replacement leastSectionPairFormula params ha hfun
  have hgspec (y : N.carrier) : y.1 ∈ g ↔ ∃ x : N.carrier, x.1 ∈ a ∧
      ∃ i : N.carrier, y.1 = ZFSet.pair x.1 i.1 ∧
        ZFSet.pair i.1 x.1 ∈ f ∧
        ∀ j : N.carrier, ZFSet.pair j.1 x.1 ∈ f → ZFSet.pair i.1 j.1 ∈ s := by
    rw [hg y]
    constructor
    · rintro ⟨x, hxa, hxy⟩
      exact ⟨x, hxa, (hsem x y).mp hxy⟩
    · rintro ⟨x, hxa, hxy⟩
      exact ⟨x, hxa, (hsem x y).mpr hxy⟩
  have hmem_of_pair {x i : ZFSet.{u}} (hx : x ∈ a) (hxi : ZFSet.pair x i ∈ g) :
      ZFSet.pair i x ∈ f ∧ i ∈ d := by
    have hpairM : ZFSet.pair x i ∈ N.carrier := N.transitive hgM hxi
    obtain ⟨x', hx'a, i', heq, hif, _⟩ := (hgspec ⟨ZFSet.pair x i, hpairM⟩).mp hxi
    have hp := ZFSet.pair_inj.mp heq
    have hxx : x = x'.1 := hp.1
    have hii : i = i'.1 := hp.2
    subst x
    subst i
    exact ⟨hif, CHGraphs.pair_mem_left hf hif⟩
  refine ⟨g, hgM, ?_, ?_⟩
  · constructor
    · intro z hz
      have hzM : z ∈ N.carrier := N.transitive hgM hz
      obtain ⟨x, hxa, i, heq, hif, _⟩ := (hgspec ⟨z, hzM⟩).mp hz
      have hid : i.1 ∈ d := CHGraphs.pair_mem_left hf hif
      change z = ZFSet.pair x.1 i.1 at heq
      rw [heq]
      exact ZFSet.pair_mem_prod.mpr ⟨hxa, hid⟩
    · intro x hxa
      have hxM : x ∈ N.carrier := N.transitive ha hxa
      obtain ⟨y, hy, huniq⟩ := hfun ⟨x, hxM⟩ hxa
      obtain ⟨i, hyi, _⟩ := (hsem ⟨x, hxM⟩ y).mp hy
      change y.1 = ZFSet.pair x i.1 at hyi
      refine ⟨i.1, ?_, ?_⟩
      · change ZFSet.pair x i.1 ∈ g
        rw [← hyi]
        exact (hg y).mpr ⟨⟨x, hxM⟩, hxa, hy⟩
      · intro z hz
        have hpairM : ZFSet.pair x z ∈ N.carrier := N.transitive hgM hz
        let zz : N.carrier := ⟨ZFSet.pair x z, hpairM⟩
        obtain ⟨x', hx'a, j, heq, hjf, hjmin⟩ := (hgspec zz).mp hz
        change ZFSet.pair x z = ZFSet.pair x'.1 j.1 at heq
        have hxx : x = x'.1 := (ZFSet.pair_inj.mp heq).1
        have hx' : x' = ⟨x, hxM⟩ := Subtype.ext hxx.symm
        subst x'
        have hform : BinaryRealize N.carrier leastSectionPairFormula params ⟨x, hxM⟩ zz :=
          (hsem ⟨x, hxM⟩ zz).mpr ⟨j, heq, hjf, hjmin⟩
        have heq' := congrArg Subtype.val (huniq zz hform)
        exact (ZFSet.pair_inj.mp (heq'.trans hyi)).2
  · intro x₁ hx₁ x₂ hx₂ i h₁ h₂
    exact isFunc_value_unique' hf (hmem_of_pair hx₁ h₁).1 (hmem_of_pair hx₂ h₂).1

end CoverFiber

/-! Integrated from the independently verified `Assembly` construction. -/


set_option warningAsError true

namespace ChoiceAssembly

open FirstOrder
open ZFCForcingHL
open ZFCForcingTheorem

universe u

/-- Uniform functional graphs for canonical names on every ground set. -/
def CheckNameGraphs {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ D : ZFSet.{u}, D ∈ M.carrier → ∃ F B : ZFSet.{u},
    F ∈ M.carrier ∧ B ∈ M.carrier ∧ ZFSet.IsFunc D B F ∧
      ∀ x ∈ D, ZFSet.pair x (checkName ℙ x) ∈ F

/-- The local evaluation relation is a total functional graph on its name
 domain.  The codomain is the second-coordinate bound obtained from the
 relation itself; no global evaluation relation is used. -/
theorem isFunc_localEvaluation {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) {D H : ZFSet.{u}}
    (hH : ChoiceCheck.IsLocalEvaluationName ℙ D H) :
    ZFSet.IsFunc D (valG G H).sUnion.sUnion (valG G H) := by
  constructor
  · intro z hz
    obtain ⟨σ, hσD, rfl⟩ := (ChoiceCheck.mem_valG_localEvaluationName hone hH).mp hz
    have hy : valG G σ ∈ (valG G H).sUnion.sUnion := by
      apply ZFSet.mem_sUnion.mpr
      refine ⟨{σ, valG G σ}, ?_, by simp⟩
      apply ZFSet.mem_sUnion.mpr
      refine ⟨ZFSet.pair σ (valG G σ), ?_, by simp [ZFSet.pair]⟩
      exact (ChoiceCheck.mem_valG_localEvaluationName hone hH).mpr ⟨σ, hσD, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨hσD, hy⟩
  · intro σ hσD
    refine ⟨valG G σ, (ChoiceCheck.mem_valG_localEvaluationName hone hH).mpr
      ⟨σ, hσD, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨σ', hσ'D, he⟩ := (ChoiceCheck.mem_valG_localEvaluationName hone hH).mp hy
    obtain ⟨hσ, hy⟩ := ZFSet.pair_inj.mp he
    subst σ'
    exact hy

/-- The only remaining premise is the ground `checkName` graph collection.
Everything else, including `least` on new fibres, is proved. -/
theorem wellOrderableInjections_of_checkNameGraphs {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hN : NameClosed ℙ) (hgraphs : ChoiceAssembly.CheckNameGraphs ℙ) :
    WellOrderableInjections (mgCarrier ℙ G) := by
  intro a ha
  obtain ⟨τ, hτM, hτN, rfl⟩ := ha
  let D := pNameDomain τ hτM hτN
  have hDM : D ∈ M.carrier := pNameDomain_mem hτM hτN
  obtain ⟨F, B, hFM, hBM, hfun, hcheck⟩ := hgraphs D hDM
  obtain ⟨s, hsM⟩ := M.choice hDM
  have hs : IsInternalWellOrder (mgCarrier ℙ G) D s :=
    ChoiceDirect.isInternalWellOrder_mgCarrier_of_checkGraph
      (ZFCForcingIntegration.forcingTheoremHolds ℙ)
      (ZFCForcingIntegration.canonicalUniformRepresentation ℙ)
      hG hN hDM hFM hBM hsM hfun hcheck
  obtain ⟨H, hHM, hH⟩ := ChoiceCheck.exists_localEvaluationName_of_checkGraph
    ℙ hDM hFM (fun σ _hσ c d hc hd => isFunc_value_unique' hfun hc hd) hcheck
  have hHN : IsPName ℙ H := ChoiceCheck.isPName_of_isLocalEvaluationName
    (fun σ hσ => (pNameDomain_names hτM hτN σ hσ).2) hH
  have hEM : valG G H ∈ mgCarrier ℙ G := val_mem_mgCarrier hHM hHN
  let N := ZFCForcingIntegration.canonicalPreChoiceModel hG
  have haN : valG G τ ∈ N.carrier := val_mem_mgCarrier hτM hτN
  have hDN : D ∈ N.carrier := subset_mgCarrier hN hG.one_mem hDM
  have hEN : valG G H ∈ N.carrier := hEM
  have hfunc : ZFSet.IsFunc D (valG G H).sUnion.sUnion (valG G H) :=
    isFunc_localEvaluation hG.one_mem hH
  have hcover : ∀ x ∈ valG G τ, ∃ σ, ZFSet.pair σ x ∈ valG G H := by
    intro x hx
    obtain ⟨σ, hσD, rfl⟩ := pNameDomain_covers_val hτM hτN hx
    exact ⟨σ, (ChoiceCheck.mem_valG_localEvaluationName hG.one_mem hH).mpr
      ⟨σ, hσD, rfl⟩⟩
  obtain ⟨g, hgM, hg, hinj⟩ := CoverFiber.exists_leastSectionInjection_of_cover
    N haN hDN hEN hfunc hcover hs
  exact ⟨D, s, g, hDN, hs, hgM, hg, hinj⟩

/-- Direct `InternalChoice` from the same ground graph collection. -/
theorem internalChoice_of_checkNameGraphs {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hN : NameClosed ℙ) (hgraphs : ChoiceAssembly.CheckNameGraphs ℙ) :
    InternalChoice (mgCarrier ℙ G) :=
  internalChoice_of_wellOrderableInjections
    (ZFCForcingIntegration.canonicalPreChoiceModel hG)
    (wellOrderableInjections_of_checkNameGraphs hG hN hgraphs)

/-- End-to-end generic-extension packaging from the sole graph premise. -/
theorem pNameGenericExtension_of_checkNameGraphs {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) (hgraphs : ChoiceAssembly.CheckNameGraphs ℙ) :
    PNameGenericExtension ℙ G :=
  ZFCForcingIntegration.pNameGenericExtension_of_wellOrderableInjections hN hG
    (wellOrderableInjections_of_checkNameGraphs hG hN hgraphs)

/-- The corresponding forcing-extension theorem. -/
theorem forcingExtends_of_checkNameGraphs {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) (hgraphs : ChoiceAssembly.CheckNameGraphs ℙ) :
    ForcingExtends M
      (pNameGenericExtension_of_checkNameGraphs hN hG hgraphs).toZFCTransModel :=
  ZFCForcingIntegration.forcingExtends_of_wellOrderableInjections hN hG
    (wellOrderableInjections_of_checkNameGraphs hG hN hgraphs)

/-- Canonical external graph and codomain of `checkName` on a set. -/
noncomputable def canonicalCheckGraph {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : ↥D => ZFSet.pair x.1 (checkName ℙ x.1))

noncomputable def canonicalCheckCodomain {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : ↥D => checkName ℙ x.1)

theorem mem_canonicalCheckGraph {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D z : ZFSet.{u}} : z ∈ canonicalCheckGraph ℙ D ↔
      ∃ x ∈ D, z = ZFSet.pair x (checkName ℙ x) := by
  rw [canonicalCheckGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem mem_canonicalCheckCodomain {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D z : ZFSet.{u}} : z ∈ canonicalCheckCodomain ℙ D ↔
      ∃ x ∈ D, z = checkName ℙ x := by
  rw [canonicalCheckCodomain, ZFSet.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem isFunc_canonicalCheckGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ZFSet.{u}) : ZFSet.IsFunc D (canonicalCheckCodomain ℙ D)
      (canonicalCheckGraph ℙ D) := by
  constructor
  · intro z hz
    obtain ⟨x, hxD, rfl⟩ := mem_canonicalCheckGraph.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hxD, mem_canonicalCheckCodomain.mpr ⟨x, hxD, rfl⟩⟩
  · intro x hxD
    refine ⟨checkName ℙ x, mem_canonicalCheckGraph.mpr ⟨x, hxD, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨x', hx'D, he⟩ := mem_canonicalCheckGraph.mp hy
    obtain ⟨hxx, hy⟩ := ZFSet.pair_inj.mp he
    subst x'
    exact hy

/-- Over the full ambient model the canonical graphs are internal for free. -/
theorem fullCheckNameGraphs (ℙ : ForcingPoset fullZFCTransModel.{u}) :
    ChoiceAssembly.CheckNameGraphs ℙ := by
  intro D _hD
  exact ⟨canonicalCheckGraph ℙ D, canonicalCheckCodomain ℙ D,
    mem_fullZFCTransModel _, mem_fullZFCTransModel _,
    isFunc_canonicalCheckGraph ℙ D, fun x hxD => mem_canonicalCheckGraph.mpr ⟨x, hxD, rfl⟩⟩

/-- The recursive `ChoiceCheck` construction gives all canonical-name graphs,
using only the pointwise `NameClosed` field.  The graph on `TC(D)` is restricted
 to `D` by formula Separation on the internal product. -/
theorem checkNameGraphs {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (hN : NameClosed ℙ) : ChoiceAssembly.CheckNameGraphs ℙ := by
  intro D hD
  let A : M.carrier := ⟨InternalNames.internalTransitiveClosure M D hD,
    InternalNames.internalTransitiveClosure_carrier M D hD⟩
  have hA : A.1.IsTransitive :=
    InternalNames.isTransitive_internalTransitiveClosure M D hD
  have hDA : ∀ x ∈ D, x ∈ A.1 := by
    intro x hxD
    exact hA.mem_trans hxD (InternalNames.mem_internalTransitiveClosure M D hD)
  obtain ⟨B₀, hcover⟩ := ChoiceCheck.CheckRecursion.exists_checkName_bound M ℙ hN A
  obtain ⟨F, hFM, hFfunc, hFcheck⟩ :=
    ChoiceCheck.CheckRecursion.exists_checkNameGraph_on M ℙ A B₀ hA hcover
  let B : M.carrier := ChoiceCheck.CheckRecursion.stepCodomain M B₀
    ⟨ℙ.one, ℙ.one_mem_carrier⟩
  let φ : setLanguage.BoundedFormula (Fin 1) 1 :=
    SetFormula.mem (SetFormula.bvar 0) (SetFormula.param 0)
  obtain ⟨R, hRM, hR⟩ := M.sep_mem φ ![⟨F, hFM⟩]
    (internalProd_mem M hD B.2)
  have hRspec (z : M.carrier) : z.1 ∈ R ↔
      z.1 ∈ ZFSet.prod D B.1 ∧ z.1 ∈ F := by
    rw [hR z, mem_internalProd M hD B.2]
    rfl
  have hfunc : ZFSet.IsFunc D B.1 R := by
    constructor
    · intro z hzR
      have hzM : z ∈ M.carrier := M.transitive hRM hzR
      exact ((hRspec ⟨z, hzM⟩).mp hzR).1
    · intro x hxD
      obtain ⟨y, hyF, huniq⟩ := hFfunc.2 x (hDA x hxD)
      have hyB : y ∈ B.1 := (isFunc_pair_mem hFfunc hyF).2
      have hxyM : ZFSet.pair x y ∈ M.carrier := M.transitive hFM hyF
      have hxyR : ZFSet.pair x y ∈ R :=
        (hRspec ⟨ZFSet.pair x y, hxyM⟩).mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hxD, hyB⟩, hyF⟩
      refine ⟨y, hxyR, ?_⟩
      intro z hzR
      have hxzM : ZFSet.pair x z ∈ M.carrier := M.transitive hRM hzR
      exact huniq z ((hRspec ⟨ZFSet.pair x z, hxzM⟩).mp hzR).2
  refine ⟨R, B.1, hRM, B.2, hfunc, ?_⟩
  intro x hxD
  have hxc : ZFSet.pair x (checkName ℙ x) ∈ F := hFcheck x (hDA x hxD)
  have hcB : checkName ℙ x ∈ B.1 := (isFunc_pair_mem hFfunc hxc).2
  have hxcM : ZFSet.pair x (checkName ℙ x) ∈ M.carrier := M.transitive hFM hxc
  exact (hRspec ⟨ZFSet.pair x (checkName ℙ x), hxcM⟩).mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨hxD, hcB⟩, hxc⟩

/-- Unconditional well-orderable injections for every generic extension. -/
theorem wellOrderableInjections {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G) :
    WellOrderableInjections (mgCarrier ℙ G) :=
  wellOrderableInjections_of_checkNameGraphs hG hN (checkNameGraphs ℙ hN)

/-- Unconditional internal Choice for every generic extension. -/
theorem internalChoice {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G) :
    InternalChoice (mgCarrier ℙ G) :=
  internalChoice_of_checkNameGraphs hG hN (checkNameGraphs ℙ hN)

/-- Unconditional completion of the canonical generic extension. -/
theorem pNameGenericExtension {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G) :
    PNameGenericExtension ℙ G :=
  pNameGenericExtension_of_checkNameGraphs hN hG (checkNameGraphs ℙ hN)

/-- Unconditional forcing-extension theorem. -/
theorem forcingExtends {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G) :
    ForcingExtends M (pNameGenericExtension hN hG).toZFCTransModel :=
  forcingExtends_of_checkNameGraphs hN hG (checkNameGraphs ℙ hN)

/-- Effective control on the genuine singleton generic filter. -/
theorem trivialFullWellOrderableInjections_via_denseLeast :
    WellOrderableInjections (mgCarrier (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u})) :=
  wellOrderableInjections_of_checkNameGraphs (trivialPoset_generic fullZFCTransModel)
    ZFCForcingIntegration.ChoicePackaging.trivialFullNameClosed (fullCheckNameGraphs _)

/-- Effective generic-extension control on the genuine singleton filter. -/
theorem trivialFullPNameGenericExtension :
    PNameGenericExtension (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u}) :=
  pNameGenericExtension ZFCForcingIntegration.ChoicePackaging.trivialFullNameClosed
    (trivialPoset_generic fullZFCTransModel)

/-- Effective forcing-extension control on the same genuine singleton filter. -/
theorem trivialFullForcingExtends :
    ForcingExtends fullZFCTransModel.{u}
      (trivialFullPNameGenericExtension.{u}).toZFCTransModel :=
  forcingExtends ZFCForcingIntegration.ChoicePackaging.trivialFullNameClosed
    (trivialPoset_generic fullZFCTransModel)

#print axioms ChoiceAssembly.trivialFullPNameGenericExtension
#print axioms ChoiceAssembly.trivialFullForcingExtends
#print axioms ChoiceAssembly.wellOrderableInjections_of_checkNameGraphs
#print axioms ChoiceAssembly.internalChoice_of_checkNameGraphs
#print axioms ChoiceAssembly.pNameGenericExtension_of_checkNameGraphs
#print axioms ChoiceAssembly.forcingExtends_of_checkNameGraphs
#print axioms ChoiceCheck.CheckRecursion.exists_checkNameGraph_on
#print axioms ChoiceCheck.CheckRecursion.exists_checkName_bound
#print axioms ChoiceCheck.CheckRecursion.exists_localEvaluationName
#print axioms ChoiceAssembly.checkNameGraphs
#print axioms ChoiceAssembly.wellOrderableInjections
#print axioms ChoiceAssembly.internalChoice
#print axioms ChoiceAssembly.pNameGenericExtension
#print axioms ChoiceAssembly.forcingExtends
#print axioms ChoiceAssembly.trivialFullWellOrderableInjections_via_denseLeast

end ChoiceAssembly
