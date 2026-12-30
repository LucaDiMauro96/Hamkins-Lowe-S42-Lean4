import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem
import Standalone.HL.ZFCCohenLevy
import Standalone.HL.HamkinsLoweUnconditional

set_option warningAsError true

/-!
# Internal constructibility and bounded semantics

The module proves bounded absoluteness, internal formula/tuple codes and their
injectivity, the `Def` recursion with unique canonical levels and forcing
absoluteness, closed `V_eq_L` sentences from a satisfaction code, internal
regularity of `ω₁` and `ω₂`, the constructible carrier and its cardinal
identities, and the successor-cardinal interface for every Hartogs stage.
Source-level aliases for all used Hamkins–Löwe modules are collected in
`Standalone/HL` without changing the canonical roots.

`UniformSatisfactionFormula` remains the first syntactic gap. The remaining
arithmetic gap is the square injection for Hartogs stages `n ≥ 2`; general
successor regularity is reduced to that code. No unconditional `V_eq_L`,
full constructible-controls theorem, or `True` stub is asserted.
-/

namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL

universe u

/-- Explicit relativization to a fixed internal set is absolute between nested
transitive models.  This does not assert absoluteness of an unrelativized
first-order formula. -/
theorem realize_relativize_iff_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (W : M.carrier) :
    ∀ {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
      (v : Fin m → W.1) (xs : Fin n → W.1),
      let _ := carrierStructure M.carrier
      (relativize φ).Realize (liftParams W v) (liftBound W xs) ↔
        let _ := carrierStructure N.carrier
        (relativize φ).Realize
          (liftParams (M := N) ⟨W.1, hMN W.2⟩ v)
          (liftBound (M := N) ⟨W.1, hMN W.2⟩ xs) := by
  intro m n φ v xs
  exact (realize_relativize W φ v xs).trans
    (realize_relativize (M := N) ⟨W.1, hMN W.2⟩ φ v xs).symm

/-- Forcing extensions preserve satisfaction after explicit relativization to
one fixed ground-model set. -/
theorem realize_relativize_forcingExtends_iff {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) (W : M.carrier) {m n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n)
    (v : Fin m → W.1) (xs : Fin n → W.1) :
    let _ := carrierStructure M.carrier
    (relativize φ).Realize (liftParams W v) (liftBound W xs) ↔
      let _ := carrierStructure N.carrier
      (relativize φ).Realize
        (liftParams (M := N) ⟨W.1, h.carrier_subset W.2⟩ v)
        (liftBound (M := N) ⟨W.1, h.carrier_subset W.2⟩ xs) :=
  realize_relativize_iff_of_subset h.carrier_subset W φ v xs

end HamkinsLoweUnconditional.Constructibility

namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL

/-- Unary form of `realize_relativize_iff_of_subset`. -/
theorem unaryRealize_relativize_iff_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (W : M.carrier) {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1)
    (v : Fin m → W.1) (x : W.1) :
    UnaryRealize M.carrier (relativize φ) (liftParams W v) (liftElem W x) ↔
      UnaryRealize N.carrier (relativize φ)
        (liftParams (M := N) ⟨W.1, hMN W.2⟩ v)
        (liftElem (M := N) ⟨W.1, hMN W.2⟩ x) := by
  exact (unaryRealize_relativize W φ v x).trans
    (unaryRealize_relativize (M := N) ⟨W.1, hMN W.2⟩ φ v x).symm

/-- Unary relativized satisfaction is preserved by forcing extensions. -/
theorem unaryRealize_relativize_forcingExtends_iff {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) (W : M.carrier) {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1)
    (v : Fin m → W.1) (x : W.1) :
    UnaryRealize M.carrier (relativize φ) (liftParams W v) (liftElem W x) ↔
      UnaryRealize N.carrier (relativize φ)
        (liftParams (M := N) ⟨W.1, h.carrier_subset W.2⟩ v)
        (liftElem (M := N) ⟨W.1, h.carrier_subset W.2⟩ x) :=
  unaryRealize_relativize_iff_of_subset h.carrier_subset W φ v x

#print axioms realize_relativize_iff_of_subset
#print axioms realize_relativize_forcingExtends_iff
#print axioms unaryRealize_relativize_iff_of_subset
#print axioms unaryRealize_relativize_forcingExtends_iff

end HamkinsLoweUnconditional.Constructibility

namespace HamkinsLoweUnconditional.Constructibility.DeltaZero

open FirstOrder
open ZFCForcingHL

/-- The inclusion of a smaller transitive carrier into a larger one. -/
def embedCarrier {M N : ZFCTransModel.{u}} (hMN : M.carrier ⊆ N.carrier)
    (x : M.carrier) : N.carrier :=
  ⟨x.1, hMN x.2⟩

@[simp] theorem include_val {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (x : M.carrier) :
    (embedCarrier hMN x).1 = x.1 := rfl

/-- The genuinely bounded (`Delta_0`) fragment of the first-order syntax.
The final constructor is the existing bounded quantifier `allMem`; there is
no constructor for an unrestricted `all`. -/
inductive IsDelta0 {α : Type} : ∀ {n : ℕ},
    setLanguage.BoundedFormula α n → Prop
  | falsum {n : ℕ} : IsDelta0 (.falsum : setLanguage.BoundedFormula α n)
  | equal {n : ℕ} (t₁ t₂ : SetFormula.Term α n) :
      IsDelta0 (.equal t₁ t₂)
  | rel {n k : ℕ} (R : setLanguage.Relations k)
      (ts : Fin k → SetFormula.Term α n) : IsDelta0 (.rel R ts)
  | imp {n : ℕ} {φ ψ : setLanguage.BoundedFormula α n} :
      IsDelta0 φ → IsDelta0 ψ → IsDelta0 (φ.imp ψ)
  | allMem {n : ℕ} (s : SetFormula.Term α n)
      {φ : setLanguage.BoundedFormula α (n + 1)} :
      IsDelta0 φ → IsDelta0 (InternalNames.SetFormula.allMem s φ)
  | exMem {n : ℕ} (s : SetFormula.Term α n)
      {φ : setLanguage.BoundedFormula α (n + 1)} :
      IsDelta0 φ → IsDelta0 (InternalNames.SetFormula.exMem s φ)

/-- Evaluation of a term commutes with inclusion of transitive carriers. -/
theorem realize_includeTerm {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) {α : Type} {n : ℕ}
    (t : SetFormula.Term α n) (v : α → M.carrier) (xs : Fin n → M.carrier) :
    let _ := carrierStructure M.carrier
    let _ := carrierStructure N.carrier
    (t.realize (Sum.elim (fun i => embedCarrier hMN (v i))
      (fun i => embedCarrier hMN (xs i)))).1 = (t.realize (Sum.elim v xs)).1 := by
  let _ := carrierStructure M.carrier
  let _ := carrierStructure N.carrier
  induction t with
  | var x => cases x <;> rfl
  | func f ts ih => exact Empty.elim f

/-- Inclusion commutes with extension of a bounded assignment. -/
theorem include_snoc {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) {n : ℕ}
    (xs : Fin n → M.carrier) (a : M.carrier) :
    (fun i : Fin (n + 1) => embedCarrier hMN
      ((Fin.snoc xs a : Fin (n + 1) → M.carrier) i)) =
      Fin.snoc (fun i => embedCarrier hMN (xs i)) (embedCarrier hMN a) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- `Delta_0` satisfaction is absolute between nested transitive ZFC models.
This theorem does not apply to an arbitrary `BoundedFormula`: unbounded
quantifiers are excluded by `IsDelta0`. -/
theorem realize_isDelta0_iff_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) {α : Type} :
    ∀ {n : ℕ} (φ : setLanguage.BoundedFormula α n)
      (v : α → M.carrier) (xs : Fin n → M.carrier), IsDelta0 φ →
      let _ := carrierStructure M.carrier
      let _ := carrierStructure N.carrier
      φ.Realize v xs ↔
        φ.Realize (fun i => embedCarrier hMN (v i)) (fun i => embedCarrier hMN (xs i)) := by
  intro n φ v xs hφ
  induction hφ with
  | falsum =>
      rfl
  | equal t₁ t₂ =>
      let _ := carrierStructure M.carrier
      let _ := carrierStructure N.carrier
      have h₁ := realize_includeTerm hMN t₁ v xs
      have h₂ := realize_includeTerm hMN t₂ v xs
      change t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) ↔
        t₁.realize (Sum.elim (fun i => embedCarrier hMN (v i))
          (fun i => embedCarrier hMN (xs i))) =
        t₂.realize (Sum.elim (fun i => embedCarrier hMN (v i))
          (fun i => embedCarrier hMN (xs i)))
      simp only [Subtype.ext_iff, h₁, h₂]
  | rel R ts =>
      let _ := carrierStructure M.carrier
      let _ := carrierStructure N.carrier
      cases R
      have h₀ := realize_includeTerm hMN (ts 0) v xs
      have h₁ := realize_includeTerm hMN (ts 1) v xs
      change ((ts 0).realize (Sum.elim v xs)).1 ∈
          ((ts 1).realize (Sum.elim v xs)).1 ↔
        ((ts 0).realize (Sum.elim (fun i => embedCarrier hMN (v i))
          (fun i => embedCarrier hMN (xs i)))).1 ∈
        ((ts 1).realize (Sum.elim (fun i => embedCarrier hMN (v i))
          (fun i => embedCarrier hMN (xs i)))).1
      rw [h₀, h₁]
  | imp hφ hψ ihφ ihψ =>
      simp only [FirstOrder.Language.BoundedFormula.realize_imp]
      exact Iff.imp (ihφ xs) (ihψ xs)
  | @allMem n s φ hbody ih =>
      let _ := carrierStructure M.carrier
      let _ := carrierStructure N.carrier
      simp only [InternalNames.realize_allMem]
      have hs := realize_includeTerm hMN s v xs
      rw [hs]
      constructor
      · intro h a ha
        have haM : a.1 ∈ M.carrier :=
          M.transitive (s.realize (Sum.elim v xs)).2 ha
        let aM : M.carrier := ⟨a.1, haM⟩
        have haEq : embedCarrier hMN aM = a := Subtype.ext rfl
        have hr := (ih (Fin.snoc xs aM)).mp (h aM ha)
        simpa only [include_snoc, haEq] using hr
      · intro h a ha
        apply (ih (Fin.snoc xs a)).mpr
        simpa only [include_snoc] using h (embedCarrier hMN a) ha
  | @exMem n s φ hbody ih =>
      let _ := carrierStructure M.carrier
      let _ := carrierStructure N.carrier
      simp only [InternalNames.realize_exMem]
      have hs := realize_includeTerm hMN s v xs
      rw [hs]
      constructor
      · rintro ⟨a, ha, hr⟩
        refine ⟨embedCarrier hMN a, ha, ?_⟩
        simpa only [include_snoc] using (ih (Fin.snoc xs a)).mp hr
      · rintro ⟨a, ha, hr⟩
        have haM : a.1 ∈ M.carrier :=
          M.transitive (s.realize (Sum.elim v xs)).2 ha
        let aM : M.carrier := ⟨a.1, haM⟩
        have haEq : embedCarrier hMN aM = a := Subtype.ext rfl
        refine ⟨aM, ha, (ih (Fin.snoc xs aM)).mpr ?_⟩
        simpa only [include_snoc, haEq] using hr

/-- Forcing extensions preserve and reflect `Delta_0` satisfaction on ground
assignments. -/
theorem realize_isDelta0_forcingExtends_iff {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) {α : Type} {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (v : α → M.carrier)
    (xs : Fin n → M.carrier) (hφ : IsDelta0 φ) :
    let _ := carrierStructure M.carrier
    let _ := carrierStructure N.carrier
    φ.Realize v xs ↔
      φ.Realize (fun i => embedCarrier h.carrier_subset (v i))
        (fun i => embedCarrier h.carrier_subset (xs i)) :=
  realize_isDelta0_iff_of_subset h.carrier_subset φ v xs hφ

namespace IsDelta0

/-- Boolean negation stays in the bounded fragment. -/
protected theorem not {α : Type} {n : ℕ} {φ : setLanguage.BoundedFormula α n}
    (h : IsDelta0 φ) : IsDelta0 φ.not :=
  .imp h .falsum

/-- Conjunction stays in the bounded fragment. -/
protected theorem inf {α : Type} {n : ℕ} {φ ψ : setLanguage.BoundedFormula α n}
    (hφ : IsDelta0 φ) (hψ : IsDelta0 ψ) : IsDelta0 (φ ⊓ ψ) :=
  (hφ.imp hψ.not).not

/-- Disjunction stays in the bounded fragment. -/
protected theorem sup {α : Type} {n : ℕ} {φ ψ : setLanguage.BoundedFormula α n}
    (hφ : IsDelta0 φ) (hψ : IsDelta0 ψ) : IsDelta0 (φ ⊔ ψ) :=
  hφ.not.imp hψ

/-- Biimplication stays in the bounded fragment. -/
protected theorem iff {α : Type} {n : ℕ} {φ ψ : setLanguage.BoundedFormula α n}
    (hφ : IsDelta0 φ) (hψ : IsDelta0 ψ) : IsDelta0 (φ.iff ψ) :=
  (hφ.imp hψ).inf (hψ.imp hφ)

end IsDelta0

#print axioms realize_includeTerm
#print axioms realize_isDelta0_iff_of_subset
#print axioms realize_isDelta0_forcingExtends_iff

end HamkinsLoweUnconditional.Constructibility.DeltaZero


open FirstOrder
open ZFCForcingHL
open HamkinsLoweComplete

universe u

namespace ConstructibilitySemanticCheck

/-- Every set belonging to a countable transitive model is externally countable. -/
theorem countable_of_mem_ctm (M : CTM.{u}) {κ : ZFSet.{u}}
    (hκ : κ ∈ M.1.carrier) : (κ : Set ZFSet.{u}).Countable := by
  apply M.2.mono
  intro x hx
  exact M.1.transitive hκ hx

/-- Mathlib's external theorem confirms the usual ZFC argument only; an internal
`ZFCTransModel` theorem cannot be obtained by applying this to a CTM ordinal. -/
example (o : Ordinal.{u}) : (Cardinal.aleph (o + 1)).IsRegular :=
  Cardinal.isRegular_aleph_add_one o

#check HamkinsLoweUnconditional.Constructibility.isConstructible_forcing_mono
#check HamkinsLoweUnconditional.Constructibility.VEqualsL
#check IsInternalOmega1
#check IsInternalOmega2
#check HamkinsLoweUnconditional.CollapseButtons.IsInternalInitialOrdinal

#print axioms countable_of_mem_ctm
#print axioms Cardinal.isRegular_aleph_add_one

end ConstructibilitySemanticCheck


namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL

/-- The `Def` recursion determines each value extensionally. -/
theorem lLevelStep_unique {M : ZFCTransModel.{u}} {α f V W : ZFSet.{u}}
    (hV : LLevelStep M α f V) (hW : LLevelStep M α f W) : V = W := by
  apply ZFSet.ext
  intro z
  rw [hV z, hW z]

/-- Only entries below `α` occur in the recursion equation. -/
theorem lLevelStep_congr {M : ZFCTransModel.{u}} {α f g V : ZFSet.{u}}
    (h : ∀ β W : ZFSet.{u}, β ∈ α →
      (ZFSet.pair β W ∈ f ↔ ZFSet.pair β W ∈ g)) :
    LLevelStep M α f V ↔ LLevelStep M α g V := by
  apply forall_congr'
  intro z
  apply iff_congr
  · exact Iff.rfl
  · apply and_congr_right
    intro _hzM
    exact exists_congr fun β => exists_congr fun W =>
      and_congr_right fun hβ => and_congr (h β W hβ) Iff.rfl

/-- The same power-set bound as for the rank hierarchy contains every
`Def`-candidate: definability over `W` includes `z ⊆ W`. -/
theorem mem_rankLevelBound_of_definableOver {M : ZFCTransModel.{u}}
    {f : M.carrier} {β W z : ZFSet.{u}}
    (hpair : ZFSet.pair β W ∈ f.1) (hzM : z ∈ M.carrier)
    (hdef : DefinableOver W z) : z ∈ RankHierarchy.levelBound M f :=
  RankHierarchy.mem_levelBound_of_pair_subset M hpair hzM hdef.1

/-- The empty graph is the unique approximant at zero. -/
theorem isLHierarchyApprox_empty (M : ZFCTransModel.{u}) :
    IsLHierarchyApprox M ⟨∅, empty_mem M⟩ ⟨∅, empty_mem M⟩ := by
  refine ⟨ZFSet.isOrdinal_empty, ?_, ?_, ?_, ?_⟩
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

/-- Values of two constructible-hierarchy approximants agree on the overlap
of their ordinal domains. -/
theorem lHierarchyApprox_value_unique {M : ZFCTransModel.{u}}
    {δ ε f g : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1) (hεord : ZFSet.IsOrdinal ε.1)
    (hf : IsLHierarchyApprox M δ f) (hg : IsLHierarchyApprox M ε g) :
    ∀ x : ZFSet.{u}, x ∈ M.carrier → x ∈ δ.1 → x ∈ ε.1 →
      ∀ V W : M.carrier, ZFSet.pair x V.1 ∈ f.1 →
        ZFSet.pair x W.1 ∈ g.1 → V = W := by
  intro x
  refine wf_rankLt.induction (C := fun x => x ∈ M.carrier →
    x ∈ δ.1 → x ∈ ε.1 → ∀ V W : M.carrier,
      ZFSet.pair x V.1 ∈ f.1 → ZFSet.pair x W.1 ∈ g.1 → V = W) x ?_
  intro x ih hxM hxδ hxε V W hV hW
  let xc : M.carrier := ⟨x, hxM⟩
  have hsV := hf.recursive xc V hV
  have hsW := hg.recursive xc W hW
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  rw [hsV z, hsW z]
  constructor
  · rintro ⟨hzM, β, A, hβx, hβA, hdef⟩
    have hβM : β ∈ M.carrier := M.transitive hxM hβx
    have hβδ : β ∈ δ.1 := hδord.mem_trans hβx hxδ
    have hβε : β ∈ ε.1 := hεord.mem_trans hβx hxε
    let βc : M.carrier := ⟨β, hβM⟩
    let Ac : M.carrier :=
      ⟨A, (mem_carrier_of_pair_mem (M := M) f.2 hβA).2⟩
    obtain ⟨B, hβB⟩ := (hg.domainExact βc).mp hβε
    have heq := ih β (ZFSet.rank_lt_of_mem hβx) hβM hβδ hβε Ac B hβA hβB
    have hval : A = B.1 := congrArg Subtype.val heq
    exact ⟨hzM, β, B.1, hβx, hβB, by rwa [← hval]⟩
  · rintro ⟨hzM, β, B, hβx, hβB, hdef⟩
    have hβM : β ∈ M.carrier := M.transitive hxM hβx
    have hβδ : β ∈ δ.1 := hδord.mem_trans hβx hxδ
    have hβε : β ∈ ε.1 := hεord.mem_trans hβx hxε
    let βc : M.carrier := ⟨β, hβM⟩
    let Bc : M.carrier :=
      ⟨B, (mem_carrier_of_pair_mem (M := M) g.2 hβB).2⟩
    obtain ⟨A, hβA⟩ := (hf.domainExact βc).mp hβδ
    have heq := ih β (ZFSet.rank_lt_of_mem hβx) hβM hβδ hβε A Bc hβA hβB
    have hval : A.1 = B := congrArg Subtype.val heq
    exact ⟨hzM, β, A.1, hβx, hβA, by rwa [hval]⟩

/-- An ordinal has at most one constructible-hierarchy approximant. -/
theorem lHierarchyApprox_unique {M : ZFCTransModel.{u}} {δ f g : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1)
    (hf : IsLHierarchyApprox M δ f) (hg : IsLHierarchyApprox M δ g) : f = g := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive f.2 hz
    obtain ⟨α, V, rfl⟩ := hf.entries ⟨z, hzM⟩ hz
    have hαδ : α.1 ∈ δ.1 := (hf.domainExact α).mpr ⟨V, hz⟩
    obtain ⟨W, hW⟩ := (hg.domainExact α).mp hαδ
    have heq := lHierarchyApprox_value_unique hδord hδord hf hg
      α.1 α.2 hαδ hαδ V W hz hW
    simpa [heq] using hW
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive g.2 hz
    obtain ⟨α, V, rfl⟩ := hg.entries ⟨z, hzM⟩ hz
    have hαδ : α.1 ∈ δ.1 := (hg.domainExact α).mpr ⟨V, hz⟩
    obtain ⟨W, hW⟩ := (hf.domainExact α).mp hαδ
    have heq := lHierarchyApprox_value_unique hδord hδord hf hg
      α.1 α.2 hαδ hαδ W V hW hz
    simpa [heq] using hW

/-- A binary internal formula represents `DefinableOver` on one model. -/
def DefinableOverRep (M : ZFCTransModel.{u})
    (φ : setLanguage.BoundedFormula (Fin 0) 2) : Prop :=
  ∀ W z : M.carrier,
    BinaryRealize M.carrier φ (fun i => Fin.elim0 i) W z ↔ DefinableOver W.1 z.1

/-- Variable map placing the binary `DefinableOver` formula in the context
`(z,β,W)`: its arguments `(W,z)` become bound variables `(2,0)`. -/
def definableOverVars : Fin 0 ⊕ Fin 2 → Fin 2 ⊕ Fin 3
  | .inl i => Fin.elim0 i
  | .inr i => ![Sum.inr (2 : Fin 3), Sum.inr (0 : Fin 3)] i

/-- The `DefinableOver W z` conjunct in the context `(z,β,W)`. -/
def definableOverAt (φ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.BoundedFormula (Fin 2) 3 :=
  ZFCForcingTruth.compile 3 φ.toFormula definableOverVars

theorem realize_definableOverAt {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (params : Fin 2 → M.carrier) (xs : Fin 3 → M.carrier) :
    let _ := carrierStructure M.carrier
    (definableOverAt φ).Realize params xs ↔ DefinableOver (xs 2).1 (xs 0).1 := by
  let _ := carrierStructure M.carrier
  change (definableOverAt φ).Realize params xs ↔ DefinableOver (xs 2).1 (xs 0).1
  rw [definableOverAt]
  have hc := ZFCForcingTruth.realize_compile φ.toFormula definableOverVars params xs
  change (ZFCForcingTruth.compile 3 φ.toFormula definableOverVars).Realize
    params xs ↔ _ at hc
  rw [hc]
  have hv : Sum.elim params xs ∘ definableOverVars =
      Sum.elim (fun i : Fin 0 => Fin.elim0 i) ![xs 2, xs 0] := by
    funext a
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i => fin_cases i <;> rfl
  rw [hv]
  exact (ZFCForcingTruth.freeRealize_toFormula φ (fun i => Fin.elim0 i)
    ![xs 2, xs 0]).trans (hφ (xs 2) (xs 0))

/-- Parameters are `α, f`; the distinguished variable is `z`.  This is the
right-hand side of the `Def` recursion equation. -/
def lLevelWitness (φ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.BoundedFormula (Fin 2) 1 :=
  ((SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 0)) ⊓
    (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 2)
      (SetFormula.param 1) ⊓ definableOverAt φ)).ex.ex

theorem unaryRealize_lLevelWitness {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (params : Fin 2 → M.carrier) (z : M.carrier) :
    UnaryRealize M.carrier (lLevelWitness φ) params z ↔
      ∃ β W : M.carrier, β.1 ∈ (params 0).1 ∧
        ZFSet.pair β.1 W.1 ∈ (params 1).1 ∧ DefinableOver W.1 z.1 := by
  let _ := carrierStructure M.carrier
  change ((lLevelWitness φ).Realize params ![z] ↔ _)
  simp [lLevelWitness, FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_definableOverAt φ hφ]

/-- The uniquely determined value of one `Def` recursion step. -/
noncomputable def lLevelValue (M : ZFCTransModel.{u})
    (_φ : setLanguage.BoundedFormula (Fin 0) 2) (α f : M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ β W : ZFSet.{u}, β ∈ α.1 ∧
    ZFSet.pair β W ∈ f.1 ∧ DefinableOver W z) (RankHierarchy.levelBound M f)

theorem lLevelValue_mem {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (α f : M.carrier) : lLevelValue M φ α f ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (RankHierarchy.levelBound_mem M f)
    (fun z => ∃ β W : ZFSet.{u}, β ∈ α.1 ∧
      ZFSet.pair β W ∈ f.1 ∧ DefinableOver W z) (lLevelWitness φ) ![α, f]
  intro z _hz
  rw [unaryRealize_lLevelWitness φ hφ]
  constructor
  · rintro ⟨β, W, hβ, hpair, hdef⟩
    exact ⟨β.1, W.1, hβ, hpair, hdef⟩
  · rintro ⟨β, W, hβ, hpair, hdef⟩
    have hβM : β ∈ M.carrier := M.transitive α.2 hβ
    have hWM : W ∈ M.carrier :=
      (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
    exact ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hdef⟩

@[simp] theorem mem_lLevelValue {M : ZFCTransModel.{u}}
    {φ : setLanguage.BoundedFormula (Fin 0) 2} {α f : M.carrier} {z : ZFSet.{u}} :
    z ∈ lLevelValue M φ α f ↔ z ∈ M.carrier ∧
      ∃ β W : ZFSet.{u}, β ∈ α.1 ∧
        ZFSet.pair β W ∈ f.1 ∧ DefinableOver W z := by
  rw [lLevelValue, ZFSet.mem_sep]
  constructor
  · intro hz
    have hzM : z ∈ M.carrier :=
      (mem_internalPowerset M _).mp hz.1 |>.1
    exact ⟨hzM, hz.2⟩
  · rintro ⟨hzM, β, W, hβ, hpair, hdef⟩
    exact ⟨mem_rankLevelBound_of_definableOver hpair hzM hdef, β, W, hβ, hpair, hdef⟩

theorem lLevelStep_lLevelValue {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (α f : M.carrier) :
    LLevelStep M α.1 f.1 (lLevelValue M φ α f) := by
  intro z
  exact mem_lLevelValue

/-- Add the value at a new largest ordinal to an approximant. -/
noncomputable def extendLHierarchy {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (β f : M.carrier) : M.carrier where
  val := insert (ZFSet.pair β.1 (lLevelValue M φ β f)) f.1
  property := by
    rw [ZFSet.insert_eq]
    exact union_pair_mem M
      (singleton_mem M (kuratowskiPair_mem M β.2 (lLevelValue_mem φ hφ β f))) f.2

@[simp] theorem mem_extendLHierarchy {M : ZFCTransModel.{u}}
    {φ : setLanguage.BoundedFormula (Fin 0) 2} {hφ : DefinableOverRep M φ}
    {β f : M.carrier} {z : ZFSet.{u}} :
    z ∈ (extendLHierarchy φ hφ β f).1 ↔
      z = ZFSet.pair β.1 (lLevelValue M φ β f) ∨ z ∈ f.1 :=
  ZFSet.mem_insert_iff

theorem lLevelStep_extendLHierarchy_old {M : ZFCTransModel.{u}}
    {φ : setLanguage.BoundedFormula (Fin 0) 2} {hφ : DefinableOverRep M φ}
    {β f : M.carrier} (_hβord : ZFSet.IsOrdinal β.1) {α V : ZFSet.{u}}
    (hαβ : α ∈ β.1) :
    LLevelStep M α f.1 V ↔ LLevelStep M α (extendLHierarchy φ hφ β f).1 V := by
  apply lLevelStep_congr
  intro γ W hγα
  constructor
  · intro h
    exact ZFSet.mem_insert_of_mem _ h
  · intro h
    rcases mem_extendLHierarchy.mp h with heq | hold
    · obtain ⟨hγ, _⟩ := ZFSet.pair_inj.mp heq
      subst γ
      exact False.elim (ZFSet.mem_wf.asymmetric _ _ hγα hαβ)
    · exact hold

theorem lLevelStep_extendLHierarchy_new {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (β f : M.carrier) :
    LLevelStep M β.1 (extendLHierarchy φ hφ β f).1 (lLevelValue M φ β f) := by
  refine (lLevelStep_congr (M := M) ?_).mp (lLevelStep_lLevelValue φ β f)
  intro γ W hγβ
  constructor
  · intro h
    exact ZFSet.mem_insert_of_mem _ h
  · intro h
    rcases mem_extendLHierarchy.mp h with heq | hold
    · obtain ⟨hγ, _⟩ := ZFSet.pair_inj.mp heq
      subst γ
      exact False.elim (ZFSet.mem_irrefl _ hγβ)
    · exact hold

/-- One successor step of the `Def` recursion. -/
theorem isLHierarchyApprox_extend {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    {β f : M.carrier} (hβord : ZFSet.IsOrdinal β.1)
    (hf : IsLHierarchyApprox M β f) :
    IsLHierarchyApprox M ⟨insert β.1 β.1, by
      rw [ZFSet.insert_eq]
      exact union_pair_mem M (singleton_mem M β.2) β.2⟩
      (extendLHierarchy φ hφ β f) := by
  have hno : ∀ W : M.carrier, ZFSet.pair β.1 W.1 ∉ f.1 := by
    intro W h
    have hββ := (hf.domainExact β).mpr ⟨W, h⟩
    exact ZFSet.mem_irrefl _ hββ
  refine ⟨ZFSet.isOrdinal_succ hβord, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_extendLHierarchy.mp hz with heq | hold
    · exact ⟨β, ⟨lLevelValue M φ β f, lLevelValue_mem φ hφ β f⟩, heq⟩
    · exact hf.entries z hold
  · intro α V W hV hW
    rcases mem_extendLHierarchy.mp hV with hVe | hVo <;>
      rcases mem_extendLHierarchy.mp hW with hWe | hWo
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
    · exact hf.functional α V W hVo hWo
  · intro α
    constructor
    · intro hα
      rcases ZFSet.mem_insert_iff.mp hα with heq | hold
      · rw [heq]
        exact ⟨⟨lLevelValue M φ β f, lLevelValue_mem φ hφ β f⟩,
          mem_extendLHierarchy.mpr (Or.inl rfl)⟩
      · obtain ⟨V, hV⟩ := (hf.domainExact α).mp hold
        exact ⟨V, ZFSet.mem_insert_of_mem _ hV⟩
    · rintro ⟨V, hV⟩
      rcases mem_extendLHierarchy.mp hV with heq | hold
      · obtain ⟨hα, _⟩ := ZFSet.pair_inj.mp heq
        rw [hα]
        exact ZFSet.mem_insert _ _
      · exact ZFSet.mem_insert_of_mem _ ((hf.domainExact α).mpr ⟨V, hold⟩)
  · intro α V hV
    rcases mem_extendLHierarchy.mp hV with heq | hold
    · obtain ⟨hα, hV'⟩ := ZFSet.pair_inj.mp heq
      rw [hα, hV']
      exact lLevelStep_extendLHierarchy_new φ hφ β f
    · have hαβ := (hf.domainExact α).mpr ⟨V, hold⟩
      exact (lLevelStep_extendLHierarchy_old hβord hαβ).mp (hf.recursive α V hold)

/-- At a limit ordinal, the union of approximants supplied by internal
Replacement is an approximant on the whole ordinal.  `unionApprox` here is
only the union of a set of graphs, not a use of the `V`-recursion. -/
theorem isLHierarchyApprox_union {M : ZFCTransModel.{u}} {δ G : M.carrier}
    (hδord : ZFSet.IsOrdinal δ.1)
    (hδlimit : ∀ β : ZFSet.{u}, β ∈ δ.1 → insert β β ∈ δ.1)
    (hGspec : ∀ f : M.carrier, f.1 ∈ G.1 →
      ∃ α : M.carrier, α.1 ∈ δ.1 ∧ IsLHierarchyApprox M α f)
    (hGcover : ∀ α : M.carrier, α.1 ∈ δ.1 →
      ∃ f : M.carrier, f.1 ∈ G.1 ∧ IsLHierarchyApprox M α f) :
    IsLHierarchyApprox M δ (RankHierarchy.unionApprox M G) := by
  refine ⟨hδord, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨f, hfG, hzf⟩ := (RankHierarchy.mem_unionApprox M).mp hz
    let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
    obtain ⟨α, _hαδ, hf⟩ := hGspec fc hfG
    exact hf.entries z hzf
  · intro α V W hV hW
    obtain ⟨f, hfG, hVf⟩ := (RankHierarchy.mem_unionApprox M).mp hV
    let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
    obtain ⟨β, hβδ, hf⟩ := hGspec fc hfG
    obtain ⟨g, hgG, hWg⟩ := (RankHierarchy.mem_unionApprox M).mp hW
    let gc : M.carrier := ⟨g, M.transitive G.2 hgG⟩
    obtain ⟨ε, hεδ, hg⟩ := hGspec gc hgG
    have hαβ : α.1 ∈ β.1 := (hf.domainExact α).mpr ⟨V, hVf⟩
    have hαε : α.1 ∈ ε.1 := (hg.domainExact α).mpr ⟨W, hWg⟩
    exact lHierarchyApprox_value_unique (hδord.mem hβδ) (hδord.mem hεδ)
      hf hg α.1 α.2 hαβ hαε V W hVf hWg
  · intro α
    constructor
    · intro hαδ
      have hsucc : insert α.1 α.1 ∈ δ.1 := hδlimit α.1 hαδ
      let β : M.carrier := ⟨insert α.1 α.1, M.transitive δ.2 hsucc⟩
      obtain ⟨f, hfG, hf⟩ := hGcover β hsucc
      obtain ⟨V, hV⟩ := (hf.domainExact α).mp (ZFSet.mem_insert _ _)
      exact ⟨V, (RankHierarchy.mem_unionApprox M).mpr ⟨f.1, hfG, hV⟩⟩
    · rintro ⟨V, hV⟩
      obtain ⟨f, hfG, hVf⟩ := (RankHierarchy.mem_unionApprox M).mp hV
      let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
      obtain ⟨β, hβδ, hf⟩ := hGspec fc hfG
      have hαβ : α.1 ∈ β.1 := (hf.domainExact α).mpr ⟨V, hVf⟩
      exact hδord.mem_trans hαβ hβδ
  · intro α V hV
    obtain ⟨f, hfG, hVf⟩ := (RankHierarchy.mem_unionApprox M).mp hV
    let fc : M.carrier := ⟨f, M.transitive G.2 hfG⟩
    obtain ⟨β, hβδ, hf⟩ := hGspec fc hfG
    have hαβ : α.1 ∈ β.1 := (hf.domainExact α).mpr ⟨V, hVf⟩
    have hs := hf.recursive α V hVf
    refine (lLevelStep_congr (M := M) ?_).mp hs
    intro γ W hγα
    constructor
    · intro h
      exact (RankHierarchy.mem_unionApprox M).mpr ⟨f, hfG, h⟩
    · intro hU
      obtain ⟨g, hgG, hγW⟩ := (RankHierarchy.mem_unionApprox M).mp hU
      let gc : M.carrier := ⟨g, M.transitive G.2 hgG⟩
      obtain ⟨ε, hεδ, hg⟩ := hGspec gc hgG
      have hγM : γ ∈ M.carrier := M.transitive α.2 hγα
      let γc : M.carrier := ⟨γ, hγM⟩
      let Wc : M.carrier :=
        ⟨W, (mem_carrier_of_pair_mem (M := M) gc.2 hγW).2⟩
      have hβord : ZFSet.IsOrdinal β.1 := hδord.mem hβδ
      have hγβ : γ ∈ β.1 := hβord.mem_trans hγα hαβ
      obtain ⟨B, hγB⟩ := (hf.domainExact γc).mp hγβ
      have hγε : γ ∈ ε.1 := (hg.domainExact γc).mpr ⟨Wc, hγW⟩
      have heq := lHierarchyApprox_value_unique hβord (hδord.mem hεδ)
        hf hg γ hγM hγβ hγε B Wc hγB hγW
      have hval : B.1 = W := congrArg Subtype.val heq
      rwa [← hval]

/-- Internal form of the `Def` recursion equation. -/
theorem lLevelStep_iff_internal {M : ZFCTransModel.{u}} {α f V : M.carrier} :
    LLevelStep M α.1 f.1 V.1 ↔
      ∀ z : M.carrier, z.1 ∈ V.1 ↔
        ∃ β W : M.carrier, β.1 ∈ α.1 ∧
          ZFSet.pair β.1 W.1 ∈ f.1 ∧ DefinableOver W.1 z.1 := by
  constructor
  · intro h z
    rw [h z.1]
    simp only [z.2, true_and]
    constructor
    · rintro ⟨β, W, hβ, hpair, hdef⟩
      have hβM : β ∈ M.carrier := M.transitive α.2 hβ
      have hWM : W ∈ M.carrier :=
        (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
      exact ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hdef⟩
    · rintro ⟨β, W, hβ, hpair, hdef⟩
      exact ⟨β.1, W.1, hβ, hpair, hdef⟩
  · intro h z
    constructor
    · intro hz
      have hzM : z ∈ M.carrier := M.transitive V.2 hz
      obtain ⟨β, W, hβ, hpair, hdef⟩ := (h ⟨z, hzM⟩).mp hz
      exact ⟨hzM, β.1, W.1, hβ, hpair, hdef⟩
    · rintro ⟨hzM, β, W, hβ, hpair, hdef⟩
      have hβM : β ∈ M.carrier := M.transitive α.2 hβ
      have hWM : W ∈ M.carrier :=
        (mem_carrier_of_pair_mem (M := M) f.2 hpair).2
      exact (h ⟨z, hzM⟩).mpr ⟨⟨β, hβM⟩, ⟨W, hWM⟩, hβ, hpair, hdef⟩

/-- Variable map for `DefinableOver W z` in the recursive formula's context
`(δ,f,α,V,z,β,W)`. -/
def definableOverRecursiveVars : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 7
  | .inl i => Fin.elim0 i
  | .inr i => ![Sum.inr (6 : Fin 7), Sum.inr (4 : Fin 7)] i

/-- The `DefinableOver W z` conjunct in the recursive formula. -/
def definableOverRecursiveAt (φ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.BoundedFormula (Fin 0) 7 :=
  ZFCForcingTruth.compile 7 φ.toFormula definableOverRecursiveVars

theorem realize_definableOverRecursiveAt {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (params : Fin 0 → M.carrier) (xs : Fin 7 → M.carrier) :
    let _ := carrierStructure M.carrier
    (definableOverRecursiveAt φ).Realize params xs ↔
      DefinableOver (xs 6).1 (xs 4).1 := by
  let _ := carrierStructure M.carrier
  change (definableOverRecursiveAt φ).Realize params xs ↔
    DefinableOver (xs 6).1 (xs 4).1
  rw [definableOverRecursiveAt]
  have hc := ZFCForcingTruth.realize_compile φ.toFormula definableOverRecursiveVars params xs
  change (ZFCForcingTruth.compile 7 φ.toFormula definableOverRecursiveVars).Realize
    params xs ↔ _ at hc
  rw [hc]
  have hv : Sum.elim params xs ∘ definableOverRecursiveVars =
      Sum.elim (fun i : Fin 0 => Fin.elim0 i) ![xs 6, xs 4] := by
    funext a
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i => fin_cases i <;> rfl
  rw [hv]
  exact (ZFCForcingTruth.freeRealize_toFormula φ (fun i => Fin.elim0 i)
    ![xs 6, xs 4]).trans (hφ (xs 6) (xs 4))

namespace LSetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- The recursive equation at bounded variables `2 = α`, `1 = f`, and
`3 = V`, using `DefinableOver` rather than the power-set step for `V`. -/
def recursive (φ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.BoundedFormula (Fin 0) 2 :=
  ((pairMem (bvar 2) (bvar 3) (bvar 1)).imp
    (((mem (bvar 4) (bvar 3)).iff
      ((mem (bvar 5) (bvar 2)) ⊓
        (pairMem (bvar 5) (bvar 6) (bvar 1) ⊓
          definableOverRecursiveAt φ)).ex.ex)).all).all.all

/-- First-order representation of `IsLHierarchyApprox`. -/
def hierarchyApprox (φ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.BoundedFormula (Fin 0) 2 :=
  RankHierarchy.SetFormula.isOrdinalAt (bvar 0) ⊓
    (RankHierarchy.SetFormula.entries ⊓
      (RankHierarchy.SetFormula.functional ⊓
        (RankHierarchy.SetFormula.domainExact ⊓ recursive φ)))

end LSetFormula

theorem realize_lRecursive {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (δ f : M.carrier) :
    let _ := carrierStructure M.carrier
    (LSetFormula.recursive φ).Realize (fun i => Fin.elim0 i) ![δ, f] ↔
      ∀ α V : M.carrier, ZFSet.pair α.1 V.1 ∈ f.1 →
        LLevelStep M α.1 f.1 V.1 := by
  let _ := carrierStructure M.carrier
  simp only [LSetFormula.recursive,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.realize_bvar,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem,
    realize_definableOverRecursiveAt φ hφ]
  apply forall_congr'; intro α
  apply forall_congr'; intro V
  apply imp_congr_right; intro _
  exact lLevelStep_iff_internal.symm

/-- Semantics of the complete constructible-hierarchy approximant formula. -/
theorem binaryRealize_lHierarchyApprox {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2) (hφ : DefinableOverRep M φ)
    (δ f : M.carrier) :
    BinaryRealize M.carrier (LSetFormula.hierarchyApprox φ)
      (fun i => Fin.elim0 i) δ f ↔ IsLHierarchyApprox M δ f := by
  let _ := carrierStructure M.carrier
  change ((LSetFormula.hierarchyApprox φ).Realize (fun i => Fin.elim0 i) ![δ, f] ↔ _)
  simp only [LSetFormula.hierarchyApprox,
    FirstOrder.Language.BoundedFormula.realize_inf,
    RankHierarchy.realize_isOrdinalAt, RankHierarchy.realize_entries,
    RankHierarchy.realize_functional, RankHierarchy.realize_domainExact,
    realize_lRecursive φ hφ, SetFormula.realize_bvar, Matrix.cons_val_zero]
  constructor
  · rintro ⟨hord, hentries, hfunctional, hdomain, hrec⟩
    exact ⟨hord, hentries, hfunctional, hdomain, hrec⟩
  · intro h
    exact ⟨h.ordinal, h.entries, h.functional, h.domainExact, h.recursive⟩

/-- Uniform definability of `Def` yields the internal representation needed
for Replacement in the limit stage of the `L`-recursion. -/
theorem lHierarchyApproxRepresentable_of_uniform
    (hU : UniformDefinableOverFormula.{u}) :
    HamkinsLoweUnconditional.Audit.LHierarchyApproxRepresentable.{u} := by
  obtain ⟨φ, hφ⟩ := hU
  refine ⟨LSetFormula.hierarchyApprox φ, ?_⟩
  intro M δ f
  exact binaryRealize_lHierarchyApprox φ (hφ M) δ f

/-- Internal Replacement yields an `L`-hierarchy approximant on every
internal ordinal. -/
theorem lHierarchyApprox_exists_unique_raw {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (x : ZFSet.{u}) :
    ∀ (hxM : x ∈ M.carrier) (_hxord : ZFSet.IsOrdinal x),
      ∃! f : M.carrier, IsLHierarchyApprox M ⟨x, hxM⟩ f := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hxM hxord
    by_cases hx0 : x = ∅
    · subst x
      refine ⟨⟨∅, empty_mem M⟩, isLHierarchyApprox_empty M, ?_⟩
      intro g hg
      exact lHierarchyApprox_unique hxord hg (isLHierarchyApprox_empty M)
    · by_cases hsucc : ∃ β : ZFSet.{u}, x = insert β β
      · obtain ⟨β, rfl⟩ := hsucc
        have hβx : β ∈ insert β β := ZFSet.mem_insert _ _
        have hβM : β ∈ M.carrier := M.transitive hxM hβx
        have hβord : ZFSet.IsOrdinal β := hxord.mem hβx
        obtain ⟨f, hf, _hunique⟩ :=
          ih β (ZFSet.rank_lt_of_mem hβx) hβM hβord
        refine ⟨extendLHierarchy φ (hφ M) ⟨β, hβM⟩ f,
          isLHierarchyApprox_extend φ (hφ M) hβord hf, ?_⟩
        intro g hg
        exact lHierarchyApprox_unique hxord hg
          (isLHierarchyApprox_extend φ (hφ M) hβord hf)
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
            ∃! f : M.carrier, BinaryRealize M.carrier (LSetFormula.hierarchyApprox φ)
              (fun i => Fin.elim0 i) α f := by
          intro α hαx
          have hαord : ZFSet.IsOrdinal α.1 := hxord.mem hαx
          obtain ⟨f, hf, huniq⟩ :=
            ih α.1 (ZFSet.rank_lt_of_mem hαx) α.2 hαord
          refine ⟨f, (binaryRealize_lHierarchyApprox φ (hφ M) α f).mpr hf, ?_⟩
          intro g hg
          exact huniq g ((binaryRealize_lHierarchyApprox φ (hφ M) α g).mp hg)
        obtain ⟨G, hGM, hGspec⟩ := M.replacement (LSetFormula.hierarchyApprox φ)
          (fun i => Fin.elim0 i) hxM hfun
        let GC : M.carrier := ⟨G, hGM⟩
        have hGspec' : ∀ f : M.carrier, f.1 ∈ GC.1 →
            ∃ α : M.carrier, α.1 ∈ x ∧ IsLHierarchyApprox M α f := by
          intro f hfG
          obtain ⟨α, hαx, hform⟩ := (hGspec f).mp hfG
          exact ⟨α, hαx, (binaryRealize_lHierarchyApprox φ (hφ M) α f).mp hform⟩
        have hGcover : ∀ α : M.carrier, α.1 ∈ x →
            ∃ f : M.carrier, f.1 ∈ GC.1 ∧ IsLHierarchyApprox M α f := by
          intro α hαx
          have hαord : ZFSet.IsOrdinal α.1 := hxord.mem hαx
          obtain ⟨f, hf, _huniq⟩ :=
            ih α.1 (ZFSet.rank_lt_of_mem hαx) α.2 hαord
          have hfG : f.1 ∈ GC.1 := (hGspec f).mpr
            ⟨α, hαx, (binaryRealize_lHierarchyApprox φ (hφ M) α f).mpr hf⟩
          exact ⟨f, hfG, hf⟩
        refine ⟨RankHierarchy.unionApprox M GC,
          isLHierarchyApprox_union hxord hlimit hGspec' hGcover, ?_⟩
        intro g hg
        exact lHierarchyApprox_unique hxord hg
          (isLHierarchyApprox_union hxord hlimit hGspec' hGcover)

/-- Packaged existence and uniqueness on an internal ordinal. -/
theorem lHierarchyApprox_exists_unique {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) :
    ∃! f : M.carrier, IsLHierarchyApprox M δ f :=
  lHierarchyApprox_exists_unique_raw φ hφ δ.1 δ.2 hδord

/-- Existence and uniqueness from the single uniform syntactic obligation. -/
theorem lHierarchyApprox_exists_unique_of_uniform {M : ZFCTransModel.{u}}
    (hU : UniformDefinableOverFormula.{u}) (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) :
    ∃! f : M.carrier, IsLHierarchyApprox M δ f := by
  obtain ⟨φ, hφ⟩ := hU
  exact lHierarchyApprox_exists_unique φ hφ δ hδord

/-- The canonical approximant supplied by existence and uniqueness. -/
noncomputable def canonicalLApprox {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) : M.carrier :=
  Classical.choose (lHierarchyApprox_exists_unique φ hφ δ hδord).exists

theorem canonicalLApprox_spec {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (δ : M.carrier)
    (hδord : ZFSet.IsOrdinal δ.1) :
    IsLHierarchyApprox M δ (canonicalLApprox φ hφ δ hδord) :=
  Classical.choose_spec (lHierarchyApprox_exists_unique φ hφ δ hδord).exists

/-- The canonical level `L_α`, computed from the approximant on the earlier
ordinals. -/
noncomputable def canonicalLLevel {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) : ZFSet.{u} :=
  lLevelValue M φ α (canonicalLApprox φ hφ α hαord)

theorem canonicalLLevel_mem {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) : canonicalLLevel φ hφ α hαord ∈ M.carrier :=
  lLevelValue_mem φ (hφ M) α (canonicalLApprox φ hφ α hαord)

theorem lLevelStep_canonicalLLevel {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    LLevelStep M α.1 (canonicalLApprox φ hφ α hαord).1
      (canonicalLLevel φ hφ α hαord) :=
  lLevelStep_lLevelValue φ α (canonicalLApprox φ hφ α hαord)

/-- Any level satisfying the recursion on any approximant at `α` is the
canonical `L_α`. -/
theorem eq_canonicalLLevel {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) {α f : M.carrier}
    (hαord : ZFSet.IsOrdinal α.1) {V : ZFSet.{u}}
    (hf : IsLHierarchyApprox M α f) (hV : LLevelStep M α.1 f.1 V) :
    V = canonicalLLevel φ hφ α hαord := by
  have hgraph : f = canonicalLApprox φ hφ α hαord :=
    lHierarchyApprox_unique hαord hf (canonicalLApprox_spec φ hφ α hαord)
  subst f
  exact lLevelStep_unique hV (lLevelStep_canonicalLLevel φ hφ α hαord)

/-- Every entry at `α` in an approximant whose domain contains `α` is the
canonical level `L_α`. -/
theorem eq_canonicalLLevel_of_entry {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) {δ α f : M.carrier}
    (hαord : ZFSet.IsOrdinal α.1) (hf : IsLHierarchyApprox M δ f)
    (hαδ : α.1 ∈ δ.1) (V : M.carrier) (hαV : ZFSet.pair α.1 V.1 ∈ f.1) :
    V.1 = canonicalLLevel φ hφ α hαord := by
  let g : M.carrier := canonicalLApprox φ hφ α hαord
  have hg : IsLHierarchyApprox M α g := canonicalLApprox_spec φ hφ α hαord
  have hgraph : ∀ β W : ZFSet.{u}, β ∈ α.1 →
      (ZFSet.pair β W ∈ f.1 ↔ ZFSet.pair β W ∈ g.1) := by
    intro β W hβα
    have hβM : β ∈ M.carrier := M.transitive α.2 hβα
    let βc : M.carrier := ⟨β, hβM⟩
    have hβδ : β ∈ δ.1 := hf.ordinal.mem_trans hβα hαδ
    constructor
    · intro hβW
      have hWM : W ∈ M.carrier :=
        (mem_carrier_of_pair_mem (M := M) f.2 hβW).2
      obtain ⟨B, hβB⟩ := (hg.domainExact βc).mp hβα
      have heq := lHierarchyApprox_value_unique hf.ordinal hαord hf hg
        β hβM hβδ hβα ⟨W, hWM⟩ B hβW hβB
      have hval : W = B.1 := congrArg Subtype.val heq
      rwa [hval]
    · intro hβW
      have hWM : W ∈ M.carrier :=
        (mem_carrier_of_pair_mem (M := M) g.2 hβW).2
      obtain ⟨A, hβA⟩ := (hf.domainExact βc).mp hβδ
      have heq := lHierarchyApprox_value_unique hf.ordinal hαord hf hg
        β hβM hβδ hβα A ⟨W, hWM⟩ hβA hβW
      have hval : A.1 = W := congrArg Subtype.val heq
      rwa [← hval]
  have hstep : LLevelStep M α.1 f.1 (canonicalLLevel φ hφ α hαord) := by
    apply (lLevelStep_congr (M := M) hgraph).mpr
    exact lLevelStep_canonicalLLevel φ hφ α hαord
  exact lLevelStep_unique (hf.recursive α V hαV) hstep

/-- Semantic constructibility is membership in a canonical level. -/
theorem isConstructible_iff_mem_canonicalLLevel {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) {x : ZFSet.{u}} :
    IsConstructible M x ↔ ∃ α : M.carrier, ∃ hαord : ZFSet.IsOrdinal α.1,
      x ∈ canonicalLLevel φ hφ α hαord := by
  constructor
  · rintro ⟨δ, f, hf, α, V, hαV, hxV⟩
    have hαδ : α.1 ∈ δ.1 := (hf.domainExact α).mpr ⟨V, hαV⟩
    have hαord : ZFSet.IsOrdinal α.1 := hf.ordinal.mem hαδ
    refine ⟨α, hαord, ?_⟩
    rwa [← eq_canonicalLLevel_of_entry φ hφ hαord hf hαδ V hαV]
  · rintro ⟨α, hαord, hx⟩
    let f : M.carrier := canonicalLApprox φ hφ α hαord
    let δ : M.carrier := ⟨insert α.1 α.1, by
      rw [ZFSet.insert_eq]
      exact union_pair_mem M (singleton_mem M α.2) α.2⟩
    let g : M.carrier := extendLHierarchy φ (hφ M) α f
    have hg : IsLHierarchyApprox M δ g := isLHierarchyApprox_extend φ (hφ M) hαord
      (canonicalLApprox_spec φ hφ α hαord)
    refine ⟨δ, g, hg, α, ⟨canonicalLLevel φ hφ α hαord,
      canonicalLLevel_mem φ hφ α hαord⟩, ?_, hx⟩
    exact mem_extendLHierarchy.mpr (Or.inl rfl)

/-- `V = L`, semantically, says exactly that every internal set occurs in a
canonical constructible level. -/
theorem vEqualsL_iff_mem_canonicalLLevel {M : ZFCTransModel.{u}}
    (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ N : ZFCTransModel.{u}, DefinableOverRep N φ) :
    VEqualsL M ↔ ∀ x : M.carrier, ∃ α : M.carrier, ∃ hαord : ZFSet.IsOrdinal α.1,
      x.1 ∈ canonicalLLevel φ hφ α hαord := by
  apply forall_congr'
  intro x
  exact isConstructible_iff_mem_canonicalLLevel φ hφ

/-- Canonical `L`-levels are absolute between nested transitive ZFC models. -/
theorem canonicalLLevel_eq_of_subset {M N : ZFCTransModel.{u}}
    (hMN : M.carrier ⊆ N.carrier) (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ K : ZFCTransModel.{u}, DefinableOverRep K φ) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevel (M := M) φ hφ α hαord =
      canonicalLLevel (M := N) φ hφ ⟨α.1, hMN α.2⟩ hαord := by
  let αN : N.carrier := ⟨α.1, hMN α.2⟩
  let fM : M.carrier := canonicalLApprox (M := M) φ hφ α hαord
  let fN : N.carrier := canonicalLApprox (M := N) φ hφ αN hαord
  have hfM : IsLHierarchyApprox M α fM := canonicalLApprox_spec φ hφ α hαord
  have hfN : IsLHierarchyApprox N αN fN := canonicalLApprox_spec φ hφ αN hαord
  have hfMN : IsLHierarchyApprox N αN ⟨fM.1, hMN fM.2⟩ :=
    (isLHierarchyApprox_iff_of_subset hMN α fM).mp hfM
  have hgraph : (⟨fM.1, hMN fM.2⟩ : N.carrier) = fN :=
    lHierarchyApprox_unique hαord hfMN hfN
  have hstepM : LLevelStep M α.1 fM.1 (canonicalLLevel (M := M) φ hφ α hαord) :=
    lLevelStep_canonicalLLevel φ hφ α hαord
  have hstepNold : LLevelStep N α.1 fM.1 (canonicalLLevel (M := M) φ hφ α hαord) :=
    (lLevelStep_iff_of_subset hMN fM.2 (canonicalLLevel_mem φ hφ α hαord)).mp hstepM
  have hstepN : LLevelStep N αN.1 fN.1 (canonicalLLevel (M := M) φ hφ α hαord) := by
    change LLevelStep N α.1 fN.1 (canonicalLLevel (M := M) φ hφ α hαord)
    rw [← hgraph]
    exact hstepNold
  exact lLevelStep_unique hstepN (lLevelStep_canonicalLLevel φ hφ αN hαord)

/-- Specialization of level absoluteness to a forcing extension. -/
theorem canonicalLLevel_forcingExtends_eq {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) (φ : setLanguage.BoundedFormula (Fin 0) 2)
    (hφ : ∀ K : ZFCTransModel.{u}, DefinableOverRep K φ) (α : M.carrier)
    (hαord : ZFSet.IsOrdinal α.1) :
    canonicalLLevel (M := M) φ hφ α hαord =
      canonicalLLevel (M := N) φ hφ ⟨α.1, h.carrier_subset α.2⟩ hαord :=
  canonicalLLevel_eq_of_subset h.carrier_subset φ hφ α hαord

#print axioms lLevelStep_unique
#print axioms lLevelStep_congr
#print axioms mem_rankLevelBound_of_definableOver
#print axioms isLHierarchyApprox_empty
#print axioms lHierarchyApprox_value_unique
#print axioms lHierarchyApprox_unique
#print axioms lLevelValue_mem
#print axioms isLHierarchyApprox_extend
#print axioms isLHierarchyApprox_union
#print axioms binaryRealize_lHierarchyApprox
#print axioms lHierarchyApproxRepresentable_of_uniform
#print axioms lHierarchyApprox_exists_unique_of_uniform
#print axioms canonicalLLevel_mem
#print axioms lLevelStep_canonicalLLevel
#print axioms eq_canonicalLLevel
#print axioms eq_canonicalLLevel_of_entry
#print axioms isConstructible_iff_mem_canonicalLLevel
#print axioms vEqualsL_iff_mem_canonicalLLevel
#print axioms canonicalLLevel_eq_of_subset
#print axioms canonicalLLevel_forcingExtends_eq

end HamkinsLoweUnconditional.Constructibility






set_option warningAsError true

namespace ZFCConstructibility

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility


/-- Instantiate a binary formula in the `(x,δ,f,α,V)` context, putting its
arguments at `δ` and `f`. -/
def approxVars : Fin 0 ⊕ Fin 2 → Empty ⊕ Fin 5 :=
  fun a => match a with
    | .inl i => .inl (Fin.elim0 i)
    | .inr i => (![.inr 1, .inr 2] : Fin 2 → Empty ⊕ Fin 5) i

/-- The body of `V = L`: a hierarchy approximant and one of its entries whose
value contains `x`. -/
def vEqualsLBody (ψ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.BoundedFormula Empty 1 :=
  ((ZFCForcingTruth.compile 5 ψ.toFormula approxVars) ⊓
    (ZFCForcingHL.Architecture.pairMem
      (SetFormula.bvar 3) (SetFormula.bvar 4) (SetFormula.bvar 2) ⊓
      SetFormula.mem (SetFormula.bvar 0) (SetFormula.bvar 4))).ex.ex.ex.ex

/-- A genuine closed `{∈}`-sentence, parameterized only by the syntax for a
constructible-hierarchy approximant. -/
def vEqualsLSentence (ψ : setLanguage.BoundedFormula (Fin 0) 2) :
    setLanguage.Sentence :=
  (vEqualsLBody ψ).all

/-- The same sentence in the original language used by the CTM modal layer. -/
def vEqualsLOldSentence (ψ : setLanguage.BoundedFormula (Fin 0) 2) :
    ForcingModalHL.SetSentence :=
  ZFCForcingIteration.SyntaxBridge.toOldSentence (vEqualsLSentence ψ)

section Semantics

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

/-- Correctness of the instantiated approximant subformula. -/
theorem realize_vEqualsLApprox
    (ψ : setLanguage.BoundedFormula (Fin 0) 2)
    (hψ : ∀ (N : ZFCTransModel.{u}) (δ f : N.carrier),
      BinaryRealize N.carrier ψ ![] δ f ↔ IsLHierarchyApprox N δ f)
    (x δ f α V : M.carrier) :
    (ZFCForcingTruth.compile 5 ψ.toFormula approxVars).Realize
      (default : Empty → M.carrier) ![x, δ, f, α, V] ↔ IsLHierarchyApprox M δ f := by
  have hc := ZFCForcingTruth.realize_compile ψ.toFormula approxVars
    (default : Empty → M.carrier) ![x, δ, f, α, V]
  change (ZFCForcingTruth.compile 5 ψ.toFormula approxVars).Realize
    (default : Empty → M.carrier) ![x, δ, f, α, V] ↔ _ at hc
  rw [hc]
  have hv : Sum.elim (default : Empty → M.carrier) ![x, δ, f, α, V] ∘ approxVars =
      Sum.elim (fun i => Fin.elim0 i) ![δ, f] := by
    funext a
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i => fin_cases i <;> simp [approxVars]
  rw [hv]
  exact (ZFCForcingTruth.freeRealize_toFormula ψ ![] ![δ, f]).trans (hψ M δ f)

set_option maxHeartbeats 800000 in
/-- The closed sentence has exactly the intended semantic meaning. -/
theorem realize_vEqualsLSentence
    (ψ : setLanguage.BoundedFormula (Fin 0) 2)
    (hψ : ∀ (N : ZFCTransModel.{u}) (δ f : N.carrier),
      BinaryRealize N.carrier ψ ![] δ f ↔ IsLHierarchyApprox N δ f) :
    RealizeSentence M.carrier (vEqualsLSentence ψ) ↔ VEqualsL M := by
  have h1 (a : M.carrier) : Fin.snoc ![] a = ![a] := by
    funext i
    fin_cases i
    rfl
  have h5 (a b c d e : M.carrier) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![a] b) c) d) e =
        ![a, b, c, d, e] := by
    funext i
    fin_cases i <;> rfl
  simp only [vEqualsLSentence, vEqualsLBody, RealizeSentence,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    Matrix.empty_eq, h1, h5,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem,
    SetFormula.realize_mem, SetFormula.realize_bvar]
  constructor
  · intro h x
    obtain ⟨δ, f, α, V, happ, hpair, hxV⟩ := h x
    exact ⟨δ, f, (realize_vEqualsLApprox M ψ hψ x δ f α V).mp happ, α, V, hpair, hxV⟩
  · intro h x
    obtain ⟨δ, f, happ, α, V, hpair, hxV⟩ := h x
    exact ⟨δ, f, α, V, (realize_vEqualsLApprox M ψ hψ x δ f α V).mpr happ,
      hpair, hxV⟩

end Semantics

end ZFCConstructibility

namespace ZFCConstructibility

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Audit


/-- CTM realization of the translated sentence is semantic `V = L`. -/
theorem ctmRealize_vEqualsLOldSentence (M : HamkinsLoweComplete.CTM.{u})
    (ψ : setLanguage.BoundedFormula (Fin 0) 2)
    (hψ : ∀ (N : ZFCTransModel.{u}) (δ f : N.carrier),
      BinaryRealize N.carrier ψ ![] δ f ↔ IsLHierarchyApprox N δ f) :
    HamkinsLoweComplete.CTMRealizeIn M (vEqualsLOldSentence ψ) ↔ VEqualsL M.1 := by
  rw [ZFCForcingIteration.SyntaxBridge.ctmRealizeIn_iff_realizeSentence_toNew]
  rw [vEqualsLOldSentence,
    ZFCForcingIteration.SyntaxBridge.toNew_toOldSentence]
  exact realize_vEqualsLSentence M.1 ψ hψ

/-- Once hierarchy-approximant representation is supplied, this is the actual
closed `V = L` sentence in the original CTM language. -/
noncomputable def V_eq_L (hrep : LHierarchyApproxRepresentable.{u}) :
    ForcingModalHL.SetSentence :=
  vEqualsLOldSentence (Classical.choose hrep)

theorem ctmRealize_V_eq_L (hrep : LHierarchyApproxRepresentable.{u})
    (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M (V_eq_L hrep) ↔ VEqualsL M.1 := by
  apply ctmRealize_vEqualsLOldSentence
  exact Classical.choose_spec hrep

#print axioms realize_vEqualsLApprox
#print axioms realize_vEqualsLSentence
#print axioms ctmRealize_vEqualsLOldSentence
#print axioms ctmRealize_V_eq_L

end ZFCConstructibility

namespace ZFCConstructibility

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Audit


/-- The actual closed `V = L` sentence obtained from the single remaining
uniform-definability input. -/
noncomputable def V_eq_L_of_uniform (hU : UniformDefinableOverFormula.{u}) :
    ForcingModalHL.SetSentence :=
  V_eq_L (lHierarchyApproxRepresentable_of_uniform hU)

/-- Correctness of the sentence obtained from uniform definability. -/
theorem ctmRealize_V_eq_L_of_uniform (hU : UniformDefinableOverFormula.{u})
    (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M (V_eq_L_of_uniform hU) ↔ VEqualsL M.1 :=
  ctmRealize_V_eq_L (lHierarchyApproxRepresentable_of_uniform hU) M

#print axioms V_eq_L_of_uniform
#print axioms ctmRealize_V_eq_L_of_uniform

end ZFCConstructibility


/-! ## Direction A: raw codes, finite tuples, and the exact remaining gap -/

namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth


/-- Variables in a raw term code. Bounds are checked by `decodeTerm`. -/
inductive RawTerm where
  | param (i : ℕ)
  | bvar (i : ℕ)
  deriving DecidableEq, Encodable

/-- Raw syntax for `{∈}`-formulas. -/
inductive RawFormula where
  | falsum
  | equal (s t : RawTerm)
  | mem (s t : RawTerm)
  | imp (φ ψ : RawFormula)
  | all (φ : RawFormula)
  deriving DecidableEq, Encodable

/-- External natural code, internally represented by its von-Neumann numeral. -/
abbrev FormulaCode := ℕ

/-- The raw numeral universe. Well-formedness is imposed by decoding a pair
`(m, rawCode φ)`, rather than by asserting that every numeral is well formed. -/
def formulaCodesSet : ZFSet.{u} := ZFSet.omega

@[simp] theorem mem_formulaCodesSet {c : ZFSet.{u}} :
    c ∈ formulaCodesSet ↔ ∃ n : ℕ, c = natZ n := by
  exact mem_omega_iff

theorem formulaCodesSet_mem (M : ZFCTransModel.{u}) :
    formulaCodesSet.{u} ∈ M.carrier := M.omega_mem

/-- Forget the bounds of a term, retaining the two kinds of variables. -/
def termCode {m n : ℕ} : SetFormula.Term (Fin m) n → RawTerm
  | .var (.inl i) => .param i.1
  | .var (.inr i) => .bvar i.1
  | .func f _ => Empty.elim f

/-- Forget the bounds of a formula. -/
def rawCode {m : ℕ} : ∀ {n : ℕ},
    setLanguage.BoundedFormula (Fin m) n → RawFormula
  | _, .falsum => .falsum
  | _, .equal s t => .equal (termCode s) (termCode t)
  | _, .rel R ts => by
      cases R
      exact .mem (termCode (ts 0)) (termCode (ts 1))
  | _, .imp φ ψ => .imp (rawCode φ) (rawCode ψ)
  | _, .all φ => .all (rawCode φ)

/-- Decode a raw term, rejecting out-of-range variables. -/
def decodeTerm {m n : ℕ} : RawTerm → Option (SetFormula.Term (Fin m) n)
  | .param i => if h : i < m then some (SetFormula.param ⟨i, h⟩) else none
  | .bvar i => if h : i < n then some (SetFormula.bvar ⟨i, h⟩) else none

/-- Decode a raw formula at the indicated static and de-Bruijn arities. -/
def decodeFormula {m : ℕ} : ∀ {n : ℕ},
    RawFormula → Option (setLanguage.BoundedFormula (Fin m) n)
  | _, .falsum => some .falsum
  | _, .equal s t => do
      let s' ← decodeTerm s
      let t' ← decodeTerm t
      some (.equal s' t')
  | _, .mem s t => do
      let s' ← decodeTerm s
      let t' ← decodeTerm t
      some (SetFormula.mem s' t')
  | _, .imp φ ψ => do
      let φ' ← decodeFormula φ
      let ψ' ← decodeFormula ψ
      some (.imp φ' ψ')
  | _, .all φ => do
      let φ' ← decodeFormula φ
      some φ'.all

@[simp] theorem decodeTerm_termCode {m n : ℕ}
    (t : SetFormula.Term (Fin m) n) : decodeTerm (termCode t) = some t := by
  induction t with
  | var x =>
      cases x with
      | inl i => simp [termCode, decodeTerm, i.2, SetFormula.param]
      | inr i => simp [termCode, decodeTerm, i.2, SetFormula.bvar]
  | func f ts ih => exact Empty.elim f

@[simp] theorem decodeFormula_rawCode {m : ℕ} : ∀ {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) n),
    decodeFormula (rawCode φ) = some φ := by
  intro n φ
  induction φ with
  | falsum => rfl
  | equal s t => simp [rawCode, decodeFormula]
  | rel R ts =>
      cases R
      simp [rawCode, decodeFormula, SetFormula.mem,
        FirstOrder.Language.Relations.boundedFormula₂]
      congr 1
      funext i
      fin_cases i <;> rfl
  | imp φ ψ ihφ ihψ => simp [rawCode, decodeFormula, ihφ, ihψ]
  | all φ ih => simp [rawCode, decodeFormula, ih]

theorem rawCode_injective {m n : ℕ} :
    Function.Injective (@rawCode m n) := by
  intro φ ψ h
  have hd := congrArg (@decodeFormula m n) h
  simpa only [decodeFormula_rawCode, Option.some.injEq] using hd

/-- The numeral code of a formula, including its number of static parameters. -/
noncomputable def formulaCode {m : ℕ} (φ : setLanguage.BoundedFormula (Fin m) 1) : ZFSet.{u} :=
  natZ (Encodable.encode (m, rawCode φ))

theorem formulaCode_mem_formulaCodesSet {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1) :
    formulaCode.{u} φ ∈ formulaCodesSet := natZ_mem_omega _

theorem formulaCode_mem (M : ZFCTransModel.{u}) {m : ℕ}
    (φ : setLanguage.BoundedFormula (Fin m) 1) : formulaCode.{u} φ ∈ M.carrier :=
  M.transitive M.omega_mem (formulaCode_mem_formulaCodesSet φ)

/-- The finite graph coding a tuple `v : Fin m → W`. -/
noncomputable def tupleCode {W : ZFSet.{u}} {m : ℕ} (v : Fin m → W) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => ∃ j : Fin m, x = natZ j.1 ∧ y = (v j).1) (natZ m) W

@[simp] theorem pair_mem_tupleCode_iff {W x y : ZFSet.{u}} {m : ℕ}
    (v : Fin m → W) : ZFSet.pair x y ∈ tupleCode v ↔
      ∃ j : Fin m, x = natZ j.1 ∧ y = (v j).1 := by
  constructor
  · intro h
    obtain ⟨a, _ha, b, _hb, hp, j, haj, hbj⟩ := ZFSet.mem_pairSep.mp h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨j, haj, hbj⟩
  · rintro ⟨j, rfl, rfl⟩
    exact ZFSet.mem_pairSep.mpr ⟨natZ j.1, natZ_mem_natZ_iff.mpr j.2, (v j).1, (v j).2,
      rfl, j, rfl, rfl⟩

/-- A coded tuple really is a total functional graph on `natZ m`. -/
theorem isFunc_tupleCode {W : ZFSet.{u}} {m : ℕ} (v : Fin m → W) :
    ZFSet.IsFunc (natZ m) W (tupleCode v) := by
  constructor
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl, _j, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_natZ_iff.mp hx
    have hj' : j < m := hj
    let j' : Fin m := ⟨j, hj'⟩
    refine ⟨(v j').1, (pair_mem_tupleCode_iff v).mpr ⟨j', rfl, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨k, hxk, hyk⟩ := (pair_mem_tupleCode_iff v).mp hy
    have hjk : j' = k := by
      apply Fin.ext
      exact natZ_injective (by simpa [j'] using hxk)
    subst k
    exact hyk

/-- The finite tuple graph is internal whenever `W` is internal. -/
theorem tupleCode_mem (M : ZFCTransModel.{u}) {W : ZFSet.{u}}
    (hW : W ∈ M.carrier) {m : ℕ} (v : Fin m → W) : tupleCode v ∈ M.carrier := by
  apply ZFCForcingHL.CohenAdd.mem_of_finite_of_forall_mem M
  · let f : Fin m → ZFSet.{u} := fun j => ZFSet.pair (natZ j.1) (v j).1
    have heq : {z | z ∈ tupleCode v} = Set.range f := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, _hx, y, _hy, rfl, j, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact (pair_mem_tupleCode_iff v).mpr ⟨j, rfl, rfl⟩
    rw [heq]
    exact Set.finite_range f
  · intro z hz
    obtain ⟨x, _hx, y, _hy, rfl, j, rfl, rfl⟩ := ZFSet.mem_pairSep.mp hz
    exact kuratowskiPair_mem M (M.transitive M.omega_mem (natZ_mem_omega _))
      (M.transitive hW (v j).2)

theorem tupleCode_injective {W : ZFSet.{u}} {m : ℕ} :
    Function.Injective (@tupleCode W m) := by
  intro v w h
  funext j
  apply Subtype.ext
  have hp : ZFSet.pair (natZ j.1) (v j).1 ∈ tupleCode w := by
    rw [← h]
    exact (pair_mem_tupleCode_iff v).mpr ⟨j, rfl, rfl⟩
  obtain ⟨k, hjk, hv⟩ := (pair_mem_tupleCode_iff w).mp hp
  have hjk' : j = k := Fin.ext (natZ_injective hjk)
  subst k
  exact hv

end HamkinsLoweUnconditional.Constructibility


namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth


/-- A formula together with its finite parameter tuple over `W`. -/
structure CodedAssignment (W : ZFSet.{u}) where
  m : ℕ
  formula : setLanguage.BoundedFormula (Fin m) 1
  params : Fin m → W

/-- Codes and tuple graphs determine a coded assignment. -/
theorem codedAssignment_eq_of_code_eq {W : ZFSet.{u}}
    (a b : CodedAssignment W)
    (hc : formulaCode a.formula = formulaCode b.formula)
    (ht : tupleCode a.params = tupleCode b.params) : a = b := by
  obtain ⟨m, φ, v⟩ := a
  obtain ⟨m', φ', v'⟩ := b
  have hn := natZ_injective hc
  have hp := Encodable.encode_injective hn
  have hm : m = m' := congrArg Prod.fst hp
  subst m'
  have hr : rawCode φ = rawCode φ' := congrArg Prod.snd hp
  have hφ := rawCode_injective hr
  subst φ'
  have hv := tupleCode_injective ht
  change v = v' at hv
  subst v'
  rfl

/-- `c,t` code one formula and one parameter tuple over `W`. -/
def CodedTuple (W c t : ZFSet.{u}) : Prop :=
  ∃ a : CodedAssignment W, c = formulaCode a.formula ∧ t = tupleCode a.params

/-- Satisfaction at `x`, with a unique meaning independent of the chosen
representation of the same pair `(c,t)`.  The universal formulation is
convenient for the completely first-order reduction below. -/
def CodedSatisfaction (W c t x : ZFSet.{u}) : Prop :=
  CodedTuple W c t ∧
    ∀ (a : CodedAssignment W), c = formulaCode a.formula →
      t = tupleCode a.params → ∀ hx : x ∈ W,
        UnaryRealize (W : Set ZFSet.{u}) a.formula a.params ⟨x, hx⟩

/-- The precise remaining syntactic obligation.  `ψ` has four free relation
variables `W,c,t,x` and no static parameters. -/
def UniformSatisfactionFormula : Prop :=
  ∃ ψ : FreeFormula 0 4, ∀ (M : ZFCTransModel.{u})
    (W c t x : M.carrier),
      FreeRealize ψ (fun i => Fin.elim0 i) ![W, c, t, x] ↔
        CodedSatisfaction W.1 c.1 t.1 x.1

/-- Variable instantiation for the validity-conferring dummy evaluation at
`x = W`.  In the body, bounded variables are `W,z,c,t`. -/
def satisfactionDummyVars : Fin 0 ⊕ Fin 4 → Fin 0 ⊕ Fin 4
  | .inl i => Fin.elim0 i
  | .inr i => .inr (![0, 2, 3, 0] i)

/-- Variable instantiation for an actual evaluation.  In the body, bounded
variables are `W,z,c,t,x`. -/
def satisfactionVars : Fin 0 ⊕ Fin 4 → Fin 0 ⊕ Fin 5
  | .inl i => Fin.elim0 i
  | .inr i => .inr (![0, 2, 3, 4] i)

/-- Body of the candidate syntax, with bounded variables `W,z,c,t`. -/
def uniformDefinableOverBody (ψ : FreeFormula 0 4) :
    setLanguage.BoundedFormula (Fin 0) 4 :=
  (compile 4 ψ satisfactionDummyVars) ⊓
    (((SetFormula.mem (SetFormula.bvar 4) (SetFormula.bvar 1)).iff
      ((SetFormula.mem (SetFormula.bvar 4) (SetFormula.bvar 0)) ⊓
        compile 5 ψ satisfactionVars)).all)

/-- Candidate binary syntax for `DefinableOver`, from a satisfaction formula.
The dummy evaluation at `W` is important: since `W ∉ W`, it exposes the coded
assignment without evaluating its formula at any element of `W`. -/
def uniformDefinableOverSyntax (ψ : FreeFormula 0 4) :
    setLanguage.BoundedFormula (Fin 0) 2 :=
  InternalNames.SetFormula.subset (SetFormula.bvar 1) (SetFormula.bvar 0) ⊓
    (uniformDefinableOverBody ψ).ex.ex

section SatisfactionSemantics

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem realize_satisfactionDummy (ψ : FreeFormula 0 4) (xs : Fin 4 → M.carrier) :
    (compile 4 ψ satisfactionDummyVars).Realize (fun i => Fin.elim0 i) xs ↔
      FreeRealize ψ (fun i => Fin.elim0 i) ![xs 0, xs 2, xs 3, xs 0] := by
  change (compile 4 ψ satisfactionDummyVars).Realize (fun i => Fin.elim0 i) xs ↔
    ψ.Realize (Sum.elim (fun i => Fin.elim0 i) ![xs 0, xs 2, xs 3, xs 0]) ![]
  have hsem := realize_compile (C := M.carrier) ψ satisfactionDummyVars
    (fun i => Fin.elim0 i) xs
  change (compile 4 ψ satisfactionDummyVars).Realize (fun i => Fin.elim0 i) xs ↔
    ψ.Realize (Sum.elim (fun i => Fin.elim0 i) xs ∘ satisfactionDummyVars) ![] at hsem
  rw [hsem]
  have h : Sum.elim (fun i => Fin.elim0 i) xs ∘ satisfactionDummyVars =
      Sum.elim (fun i => Fin.elim0 i) ![xs 0, xs 2, xs 3, xs 0] := by
    funext i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i => fin_cases i <;> rfl
  rw [h]

theorem realize_satisfaction (ψ : FreeFormula 0 4) (xs : Fin 5 → M.carrier) :
    (compile 5 ψ satisfactionVars).Realize (fun i => Fin.elim0 i) xs ↔
      FreeRealize ψ (fun i => Fin.elim0 i) ![xs 0, xs 2, xs 3, xs 4] := by
  change (compile 5 ψ satisfactionVars).Realize (fun i => Fin.elim0 i) xs ↔
    ψ.Realize (Sum.elim (fun i => Fin.elim0 i) ![xs 0, xs 2, xs 3, xs 4]) ![]
  have hsem := realize_compile (C := M.carrier) ψ satisfactionVars
    (fun i => Fin.elim0 i) xs
  change (compile 5 ψ satisfactionVars).Realize (fun i => Fin.elim0 i) xs ↔
    ψ.Realize (Sum.elim (fun i => Fin.elim0 i) xs ∘ satisfactionVars) ![] at hsem
  rw [hsem]
  have h : Sum.elim (fun i => Fin.elim0 i) xs ∘ satisfactionVars =
      Sum.elim (fun i => Fin.elim0 i) ![xs 0, xs 2, xs 3, xs 4] := by
    funext i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i => fin_cases i <;> rfl
  rw [h]

/-- Exact semantics of the candidate `DefinableOver` syntax. -/
theorem binaryRealize_uniformDefinableOverSyntax
    (ψ : FreeFormula 0 4) (W z : M.carrier) :
    BinaryRealize M.carrier (uniformDefinableOverSyntax ψ)
        (fun i => Fin.elim0 i) W z ↔
      z.1 ⊆ W.1 ∧ ∃ c t : M.carrier,
        FreeRealize ψ (fun i => Fin.elim0 i) ![W, c, t, W] ∧
          ∀ x : M.carrier, x.1 ∈ z.1 ↔ x.1 ∈ W.1 ∧
            FreeRealize ψ (fun i => Fin.elim0 i) ![W, c, t, x] := by
  change ((uniformDefinableOverSyntax ψ).Realize
    (fun i => Fin.elim0 i) ![W, z] ↔ _)
  simp only [uniformDefinableOverSyntax, uniformDefinableOverBody,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    SetFormula.realize_mem, SetFormula.realize_bvar,
    RankHierarchy.realize_subset_carrier, realize_satisfactionDummy,
    realize_satisfaction]
  simp

end SatisfactionSemantics

end HamkinsLoweUnconditional.Constructibility


namespace HamkinsLoweUnconditional.Constructibility

open FirstOrder
open ZFCForcingHL
open ZFCForcingTruth


/-- The remaining arithmetization obligation is exactly sufficient for the
uniform formula for `DefinableOver`.  No case of the satisfaction obligation
is assumed here. -/
theorem uniformDefinableOverFormula_of_uniformSatisfactionFormula :
    UniformSatisfactionFormula.{u} → UniformDefinableOverFormula.{u} := by
  rintro ⟨ψ, hψ⟩
  refine ⟨uniformDefinableOverSyntax ψ, ?_⟩
  intro M W z
  have hempty : (![] : Fin 0 → M.carrier) = (fun i => Fin.elim0 i) := by
    funext i
    exact Fin.elim0 i
  rw [hempty, binaryRealize_uniformDefinableOverSyntax M ψ W z]
  constructor
  · rintro ⟨hsub, c, t, hdummy, hall⟩
    have hdummySat := (hψ M W c t W).mp hdummy
    obtain ⟨a, hc, ht⟩ := hdummySat.1
    refine ⟨hsub, a.m, a.formula, a.params, ?_⟩
    intro x
    let xM : M.carrier := liftElem W x
    have hxiff := hall xM
    constructor
    · intro hxz
      have hxreal : FreeRealize ψ (fun i => Fin.elim0 i) ![W, c, t, xM] :=
        (hxiff.mp hxz).2
      have hsat := (hψ M W c t xM).mp hxreal
      have hr := hsat.2 a hc ht x.2
      simpa [xM, liftElem] using hr
    · intro hr
      apply hxiff.mpr
      refine ⟨x.2, (hψ M W c t xM).mpr ?_⟩
      refine ⟨hdummySat.1, ?_⟩
      intro b hbc hbt hx
      have hba : b = a := codedAssignment_eq_of_code_eq b a
        (hbc.symm.trans hc) (hbt.symm.trans ht)
      subst b
      simpa [xM, liftElem] using hr
  · rintro ⟨hsub, m, φ, v, hv⟩
    let a : CodedAssignment W.1 := ⟨m, φ, v⟩
    let c : M.carrier := ⟨formulaCode φ, formulaCode_mem M φ⟩
    let t : M.carrier := ⟨tupleCode v, tupleCode_mem M W.2 v⟩
    have hvalid : CodedTuple W.1 c.1 t.1 := ⟨a, rfl, rfl⟩
    refine ⟨hsub, c, t, ?_, ?_⟩
    · apply (hψ M W c t W).mpr
      refine ⟨hvalid, ?_⟩
      intro b hbc hbt hbW
      exact False.elim (ZFSet.mem_irrefl W.1 hbW)
    · intro x
      rw [hψ M W c t x]
      constructor
      · intro hxz
        have hxW := hsub hxz
        refine ⟨hxW, hvalid, ?_⟩
        intro b hbc hbt hx
        have hba : b = a := codedAssignment_eq_of_code_eq b a
          (hbc.symm.trans (show c.1 = formulaCode a.formula from rfl))
          (hbt.symm.trans (show t.1 = tupleCode a.params from rfl))
        subst b
        have hr := (hv ⟨x.1, hxW⟩).mp hxz
        simpa [a] using hr
      · rintro ⟨hxW, hsat⟩
        have hr := hsat.2 a rfl rfl hxW
        apply (hv ⟨x.1, hxW⟩).mpr
        simpa [a] using hr

#print axioms decodeFormula_rawCode
#print axioms rawCode_injective
#print axioms isFunc_tupleCode
#print axioms tupleCode_mem
#print axioms tupleCode_injective
#print axioms codedAssignment_eq_of_code_eq
#print axioms binaryRealize_uniformDefinableOverSyntax
#print axioms uniformDefinableOverFormula_of_uniformSatisfactionFormula

end HamkinsLoweUnconditional.Constructibility


namespace ZFCConstructibility

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.Audit


/-- The sole remaining satisfaction input yields hierarchy representation. -/
theorem lHierarchyApproxRepresentable_of_satisfaction
    (hS : UniformSatisfactionFormula.{u}) : LHierarchyApproxRepresentable.{u} :=
  lHierarchyApproxRepresentable_of_uniform
    (uniformDefinableOverFormula_of_uniformSatisfactionFormula hS)

/-- The actual closed `V = L` sentence, conditional only on the isolated
first-order satisfaction formula. -/
noncomputable def V_eq_L_of_satisfaction (hS : UniformSatisfactionFormula.{u}) :
    ForcingModalHL.SetSentence :=
  V_eq_L_of_uniform (uniformDefinableOverFormula_of_uniformSatisfactionFormula hS)

theorem ctmRealize_V_eq_L_of_satisfaction (hS : UniformSatisfactionFormula.{u})
    (M : HamkinsLoweComplete.CTM.{u}) :
    HamkinsLoweComplete.CTMRealizeIn M (V_eq_L_of_satisfaction hS) ↔
      VEqualsL M.1 :=
  ctmRealize_V_eq_L_of_uniform
    (uniformDefinableOverFormula_of_uniformSatisfactionFormula hS) M

#print axioms lHierarchyApproxRepresentable_of_satisfaction
#print axioms V_eq_L_of_satisfaction
#print axioms ctmRealize_V_eq_L_of_satisfaction

end ZFCConstructibility


namespace ConstructibilityCardinalBridge.Internal.GenericCover

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy


/-!
This is the target-cardinal generalization of the verified countable-cover
construction.  All formulas are the existing internal formulas; only the
ambient internal target `b` is new.
-/

section UniformFamilies

variable (M : ZFCTransModel.{u}) {b : ZFSet.{u}} (hb : b ∈ M.carrier)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- A common bound for graphs into `ω` on subfamilies of `C`. -/
noncomputable def coverInjectionBound {C : ZFSet.{u}} (hC : C ∈ M.carrier) : ZFSet.{u} :=
  internalPowerset M (internalProd M hC hb)
    (internalProd_mem M hC hb)

theorem coverInjectionBound_mem {C : ZFSet.{u}} (hC : C ∈ M.carrier) :
    coverInjectionBound M hb hC ∈ M.carrier := internalPowerset_mem M _

@[simp] theorem mem_coverInjectionBound {C g : ZFSet.{u}} {hC : C ∈ M.carrier} :
    g ∈ coverInjectionBound M hb hC ↔ g ∈ M.carrier ∧ g ⊆ ZFSet.prod C b := by
  rw [coverInjectionBound, mem_internalPowerset]
  apply and_congr_right
  intro _hgM
  constructor <;> intro h z hz
  · exact (mem_internalProd M hC hb).mp (h hz)
  · exact (mem_internalProd M hC hb).mpr (h hz)

/-- Injectivity semantics for graphs into an arbitrary internal target. -/
theorem internalGraphInjective_iff (δ g : M.carrier)
    (hg : ZFSet.IsFunc δ.1 b g.1) :
    InternalGraphInjective M.carrier δ.1 g.1 ↔
      ZFCForcingHL.CHGraphs.GraphInjective g.1 δ.1 := by
  constructor
  · intro h x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hx₁M : x₁ ∈ M.carrier := M.transitive δ.2 hx₁
    have hx₂M : x₂ ∈ M.carrier := M.transitive δ.2 hx₂
    have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem g.2 h₁).2
    exact congrArg Subtype.val (h ⟨x₁, hx₁M⟩ ⟨x₂, hx₂M⟩ ⟨y, hyM⟩ h₁ h₂)
  · intro h x₁ x₂ y h₁ h₂
    apply Subtype.ext
    exact h x₁.1 (ZFSet.pair_mem_prod.mp (hg.1 h₁)).1
      x₂.1 (ZFSet.pair_mem_prod.mp (hg.1 h₂)).1 y.1 h₁ h₂

/-- Tagged pairs `(D,g)` with `g : D ↪ b`. -/
noncomputable def coverInjectionRelations {S C : ZFSet.{u}}
    (_hS : S ∈ M.carrier) (hC : C ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.pairSep (fun D g => ZFSet.IsFunc D b g ∧
    CHGraphs.GraphInjective g D) S (coverInjectionBound M hb hC)

theorem coverInjectionRelations_mem {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier) :
    coverInjectionRelations M hb hS hC ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hS (coverInjectionBound_mem M hb hC)
    (fun D g => ZFSet.IsFunc D b g ∧ CHGraphs.GraphInjective g D)
    ZFCCohenLevy.SetFormula.levyInjectionBody
    ![⟨b, hb⟩, ⟨S, hS⟩]
  intro D g
  change (ZFCCohenLevy.SetFormula.levyInjectionBody.Realize
    ![⟨b, hb⟩, ⟨S, hS⟩] ![g, D] ↔ _)
  simp only [ZFCCohenLevy.SetFormula.levyInjectionBody,
    FirstOrder.Language.BoundedFormula.realize_inf]
  rw [realize_levyEntries, realize_levyFunctional, realize_levyDomain,
    realize_levyInjective]
  constructor
  · rintro ⟨he, hf, hd, hi⟩
    have hfunc : ZFSet.IsFunc D.1 b g.1 :=
      (internalIsFunc_iff _ _ _).mp ⟨he, hf, hd⟩
    exact ⟨hfunc, (internalGraphInjective_iff M D g hfunc).mp hi⟩
  · rintro ⟨hfunc, hinj⟩
    have hi : InternalIsFunc M.carrier b D.1 g.1 :=
      (internalIsFunc_iff (M := M) ⟨b, hb⟩ D g).mpr hfunc
    exact ⟨hi.1, hi.2.1, hi.2.2,
      (internalGraphInjective_iff M D g hfunc).mpr hinj⟩

@[simp] theorem pair_mem_coverInjectionRelations {S C D g : ZFSet.{u}}
    {hS : S ∈ M.carrier} {hC : C ∈ M.carrier} :
    ZFSet.pair D g ∈ coverInjectionRelations M hb hS hC ↔
      D ∈ S ∧ g ∈ coverInjectionBound M hb hC ∧ ZFSet.IsFunc D b g ∧
        CHGraphs.GraphInjective g D := by
  rw [coverInjectionRelations, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨D', hD, g', hg, he, hf, hinj⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hD, hg, hf, hinj⟩
  · rintro ⟨hD, hg, hf, hinj⟩
    exact ⟨D, hD, g, hg, rfl, hf, hinj⟩

/-- Uniform least-fibre choice of one counting injection per member of `S`. -/
noncomputable def uniformCoverInjectionGraph {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier) (r : ZFSet.{u}) : ZFSet.{u} :=
  compGraph
    (ZFCForcingAudit.leastPreimageGraph
      (firstProjectionGraph (coverInjectionRelations M hb hS hC) S) r S
        (coverInjectionRelations M hb hS hC))
    (secondProjectionGraph (coverInjectionRelations M hb hS hC)
      (coverInjectionBound M hb hC)) S (coverInjectionBound M hb hC)

theorem uniformCoverInjectionGraph_spec {S C r : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier)
    (hr : IsInternalWellOrder M.carrier (coverInjectionRelations M hb hS hC) r)
    (hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D b g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C b) :
    uniformCoverInjectionGraph M hb hS hC r ∈ M.carrier ∧
      ZFSet.IsFunc S (coverInjectionBound M hb hC)
        (uniformCoverInjectionGraph M hb hS hC r) ∧
      ∀ {D g : ZFSet.{u}}, ZFSet.pair D g ∈ uniformCoverInjectionGraph M hb hS hC r →
        IsInternalInj M g D b := by
  let T := coverInjectionRelations M hb hS hC
  let B := coverInjectionBound M hb hC
  have hfirst : ZFSet.IsFunc T S (firstProjectionGraph T S) :=
    isFunc_firstProjectionGraph (E := T) (a := S) (fun e he => by
      obtain ⟨D, hD, g, hg, rfl, _⟩ := ZFSet.mem_pairSep.mp he
      exact ⟨D, hD, g, rfl⟩)
  have hsecond : ZFSet.IsFunc T B (secondProjectionGraph T B) :=
    isFunc_secondProjectionGraph (E := T) (b := B) (fun e he => by
      obtain ⟨D, hD, g, hg, rfl, _⟩ := ZFSet.mem_pairSep.mp he
      exact ⟨D, g, hg, rfl⟩)
  have hsurj : CHGraphs.GraphSurjective (firstProjectionGraph T S) S := by
    intro D hD
    obtain ⟨g, hgM, hfunc, hinj, hsub⟩ := hcover D hD
    have hgB : g ∈ B := (mem_coverInjectionBound M hb).mpr ⟨hgM, hsub⟩
    have hp : ZFSet.pair D g ∈ T := (pair_mem_coverInjectionRelations M hb (hS := hS) (hC := hC)).mpr
      ⟨hD, hgB, hfunc, hinj⟩
    exact ⟨ZFSet.pair D g, pair_mem_firstProjectionGraph.mpr ⟨hp, hD, g, rfl⟩⟩
  let sec := ZFCForcingAudit.leastPreimageGraph (firstProjectionGraph T S) r S T
  have hsecM : sec ∈ M.carrier :=
    ZFCForcingAudit.leastPreimageGraph_mem (asPreChoiceModel M)
      (firstProjectionGraph_mem M (coverInjectionRelations_mem M hb hS hC) hS) hr.relation_mem hS
      (coverInjectionRelations_mem M hb hS hC) hfirst
  have hsec : ZFSet.IsFunc S T sec :=
    ZFCForcingAudit.isFunc_leastPreimageGraph (asPreChoiceModel M)
      (firstProjectionGraph_mem M (coverInjectionRelations_mem M hb hS hC) hS) hr hS
      (coverInjectionRelations_mem M hb hS hC) hfirst hsurj
  have hFM : uniformCoverInjectionGraph M hb hS hC r ∈ M.carrier :=
    compGraph_mem M hsecM (secondProjectionGraph_mem M (coverInjectionRelations_mem M hb hS hC)
      (coverInjectionBound_mem M hb hC)) hS (coverInjectionBound_mem M hb hC)
  have hF : ZFSet.IsFunc S B (uniformCoverInjectionGraph M hb hS hC r) :=
    CHGraphs.isFunc_compGraph hsec hsecond
  refine ⟨hFM, hF, ?_⟩
  intro D g hDg
  obtain ⟨_hDS, _hgB, e, hDe, heg⟩ := mem_compGraph.mp hDg
  have heT : e ∈ T := (ZFCForcingAudit.mem_leastPreimageGraph.mp hDe).2.1
  have hefirst : ZFSet.pair e D ∈ firstProjectionGraph T S :=
    (ZFCForcingAudit.mem_leastPreimageGraph.mp hDe).2.2.1
  obtain ⟨_heT, _hDS, g', hg'⟩ := pair_mem_firstProjectionGraph.mp hefirst
  obtain ⟨_heT', _hgB, D', hD'⟩ := pair_mem_secondProjectionGraph.mp heg
  have heq : ZFSet.pair D g' = ZFSet.pair D' g := hg'.symm.trans hD'
  obtain ⟨hDeq, _⟩ := ZFSet.pair_inj.mp heq
  have hpT : ZFSet.pair D g ∈ T := by
    rw [hDeq, ← hD']
    exact heT
  have hd := (pair_mem_coverInjectionRelations M hb (hS := hS) (hC := hC)).mp hpT
  have hgM : g ∈ M.carrier := (mem_carrier_of_pair_mem hFM hDg).2
  exact ⟨⟨hgM, hd.2.2.1⟩, hd.2.2.2⟩

/-- Choice in the ground model supplies the tagged-injection well-order. -/
theorem exists_uniformCoverInjectionGraph {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier)
    (hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D b g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C b) :
    ∃ F : ZFSet.{u}, F ∈ M.carrier ∧
      ZFSet.IsFunc S (coverInjectionBound M hb hC) F ∧
      ∀ {D g : ZFSet.{u}}, ZFSet.pair D g ∈ F → IsInternalInj M g D b := by
  obtain ⟨r, hr⟩ := M.choice (coverInjectionRelations_mem M hb hS hC)
  exact ⟨uniformCoverInjectionGraph M hb hS hC r,
    uniformCoverInjectionGraph_spec M hb hS hC hr hcover⟩

end UniformFamilies

section FamilyCodes

variable (M : ZFCTransModel.{u}) {b : ZFSet.{u}} (hb : b ∈ M.carrier)

/-- Codes in the inverse relations of a family indexed by `a`. -/
noncomputable def familyCodeSet {a : ZFSet.{u}} (ha : a ∈ M.carrier)
    (s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (InverseCodePred s) (internalProd M ha hb)

theorem familyCodeSet_mem {a s : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hsM : s ∈ M.carrier) : familyCodeSet M hb ha s ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (internalProd_mem M ha hb) (InverseCodePred s)
    SetFormula.inverseCodePredicate ![⟨s, hsM⟩]
  intro e he
  rw [unaryRealize_inverseCodePredicate]
  constructor
  · rintro ⟨n, m, g, x, heq, hns, hxg⟩
    exact ⟨n.1, m.1, g.1, x.1, heq, hns, hxg⟩
  · rintro ⟨n, m, g, x, heq, hns, hxg⟩
    have hnm := mem_components_of_pair_eq e.2 heq
    have hgM : g ∈ M.carrier := (mem_carrier_of_pair_mem hsM hns).2
    have hxM : x ∈ M.carrier := (mem_carrier_of_pair_mem hgM hxg).1
    exact ⟨⟨n, hnm.1⟩, ⟨m, hnm.2⟩, ⟨g, hgM⟩, ⟨x, hxM⟩, heq, hns, hxg⟩

@[simp] theorem mem_familyCodeSet {a s e : ZFSet.{u}} {ha : a ∈ M.carrier} :
    e ∈ familyCodeSet M hb ha s ↔
      e ∈ ZFSet.prod a b ∧ InverseCodePred s e := by
  rw [familyCodeSet, ZFSet.mem_sep]
  exact and_congr_left (fun _ => mem_internalProd M ha hb)

/-- The cover from inverse codes to the union domain. -/
noncomputable def familyCodeCover {a : ZFSet.{u}} (ha : a ∈ M.carrier)
    (s d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (InverseCoverPred s) (familyCodeSet M hb ha s) d

theorem familyCodeCover_mem {a s d : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hsM : s ∈ M.carrier) (hdM : d ∈ M.carrier) :
    familyCodeCover M hb ha s d ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (familyCodeSet_mem M hb ha hsM) hdM (InverseCoverPred s)
    SetFormula.inverseCoverFormula ![⟨s, hsM⟩]
  intro e x
  rw [binaryRealize_inverseCoverFormula]
  constructor
  · rintro ⟨n, m, g, heq, hns, hxg⟩
    exact ⟨n.1, m.1, g.1, heq, hns, hxg⟩
  · rintro ⟨n, m, g, heq, hns, hxg⟩
    have hnm := mem_components_of_pair_eq e.2 heq
    have hgM : g ∈ M.carrier := (mem_carrier_of_pair_mem hsM hns).2
    exact ⟨⟨n, hnm.1⟩, ⟨m, hnm.2⟩, ⟨g, hgM⟩, heq, hns, hxg⟩

@[simp] theorem pair_mem_familyCodeCover {a s d e x : ZFSet.{u}} {ha : a ∈ M.carrier} :
    ZFSet.pair e x ∈ familyCodeCover M hb ha s d ↔
      e ∈ familyCodeSet M hb ha s ∧ x ∈ d ∧ InverseCoverPred s e x := by
  rw [familyCodeCover, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨e', he, x', hx, heq, hp⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨he, hx, hp⟩
  · rintro ⟨he, hx, hp⟩
    exact ⟨e, he, x, hx, rfl, hp⟩

/-- The union of the domains enumerated by an internal graph on `a`. -/
noncomputable def familyUnion {a w : ZFSet.{u}} (ha : a ∈ M.carrier)
    (d : ZFSet.{u}) (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc a w d) : ZFSet.{u} :=
  (graphRange M ha hdM hd).sUnion

theorem familyUnion_mem {a w d : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc a w d) : familyUnion M ha d hdM hd ∈ M.carrier :=
  graphRange_sUnion_mem M ha hdM hd

@[simp] theorem mem_familyUnion {a w d x : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc a w d) :
    x ∈ familyUnion M ha d hdM hd ↔ ∃ n δ : ZFSet.{u},
      n ∈ a ∧ ZFSet.pair n δ ∈ d ∧ x ∈ δ := by
  constructor
  · intro hx
    obtain ⟨δ, hδR, hxδ⟩ := ZFSet.mem_sUnion.mp hx
    have hδM : δ ∈ M.carrier := M.transitive (graphRange_mem M ha hdM hd) hδR
    obtain ⟨n, hn, hnδ⟩ := (mem_graphRange M ha hdM hd ⟨δ, hδM⟩).mp hδR
    exact ⟨n.1, δ, hn, hnδ, hxδ⟩
  · rintro ⟨n, δ, hn, hnδ, hxδ⟩
    have hnM : n ∈ M.carrier := M.transitive ha hn
    have hδM : δ ∈ M.carrier := (mem_carrier_of_pair_mem hdM hnδ).2
    apply ZFSet.mem_sUnion.mpr
    refine ⟨δ, ?_, hxδ⟩
    exact (mem_graphRange M ha hdM hd ⟨δ, hδM⟩).mpr ⟨⟨n, hnM⟩, hn, hnδ⟩

end FamilyCodes

section FamilyCoverProperties

variable {M : ZFCTransModel.{u}} {a w R dseq gseq F b : ZFSet.{u}}
  (hb : b ∈ M.carrier)

include hb

omit hb in
/-- A value linked to a code lies in the family union. -/
theorem family_value_mem_union (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ b)
    {n g x m : ZFSet.{u}} (hng : ZFSet.pair n g ∈ gseq)
    (hxm : ZFSet.pair x m ∈ g) : x ∈ familyUnion M ha dseq hdM hd := by
  obtain ⟨δ, hnδ, hδg⟩ := hlink hng
  have hi : IsInternalInj M g δ b := hF hδg
  have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
  have hn : n ∈ a := (ZFSet.pair_mem_prod.mp (hd.1 hnδ)).1
  exact (mem_familyUnion M ha hdM hd).mpr ⟨n, δ, hn, hnδ, hxδ⟩

/-- The inverse-code cover is total and functional on the family union. -/
theorem isFunc_familyCodeCover (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ b) :
    ZFSet.IsFunc (familyCodeSet M hb ha gseq) (familyUnion M ha dseq hdM hd)
      (familyCodeCover M hb ha gseq (familyUnion M ha dseq hdM hd)) := by
  constructor
  · intro z hz
    obtain ⟨e, he, x, hx, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨he, hx⟩
  · intro e he
    obtain ⟨n, m, g, x, heq, hng, hxm⟩ := (mem_familyCodeSet M hb).mp he |>.2
    have hxU : x ∈ familyUnion M ha dseq hdM hd :=
      family_value_mem_union ha hdM hd hlink hF hng hxm
    refine ⟨x, (pair_mem_familyCodeCover M hb).mpr
      ⟨he, hxU, n, m, g, heq, hng, hxm⟩, ?_⟩
    intro y hy
    obtain ⟨_he, _hyU, n', m', g', heq', hng', hym'⟩ :=
      (pair_mem_familyCodeCover M hb).mp hy
    have hpairs : ZFSet.pair n m = ZFSet.pair n' m' := heq.symm.trans heq'
    obtain ⟨hnn, hmm⟩ := ZFSet.pair_inj.mp hpairs
    subst n'
    subst m'
    have hgg : g = g' := isFunc_value_unique hs hng hng'
    subst g'
    obtain ⟨δ, hnδ, hδg⟩ := hlink hng
    obtain ⟨δ', hnδ', hδg'⟩ := hlink hng'
    have hδδ : δ = δ' := isFunc_value_unique hd hnδ hnδ'
    subst δ'
    have hi : IsInternalInj M g δ b := hF hδg
    have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
    have hyδ : y ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hym')).1
    exact (hi.2 x hxδ y hyδ m hxm hym').symm

/-- Every point of the family union has an inverse code. -/
theorem familyCodeCover_surjective (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ b) :
    CHGraphs.GraphSurjective
      (familyCodeCover M hb ha gseq (familyUnion M ha dseq hdM hd))
      (familyUnion M ha dseq hdM hd) := by
  intro x hx
  obtain ⟨n, δ, hn, hnδ, hxδ⟩ := (mem_familyUnion M ha hdM hd).mp hx
  obtain ⟨g, hng, _⟩ := hs.2 n hn
  obtain ⟨δ', hnδ', hδg⟩ := hlink hng
  have hδδ : δ = δ' := isFunc_value_unique hd hnδ hnδ'
  subst δ'
  have hi : IsInternalInj M g δ b := hF hδg
  obtain ⟨m, hxm, _⟩ := hi.isInternalMap.2.2 x hxδ
  have hmω : m ∈ b :=
    (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).2
  have heD : ZFSet.pair n m ∈ familyCodeSet M hb ha gseq := by
    apply (mem_familyCodeSet M hb).mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hmω⟩, n, m, g, x, rfl, hng, hxm⟩
  exact ⟨ZFSet.pair n m, (pair_mem_familyCodeCover M hb).mpr
    ⟨heD, hx, n, m, g, rfl, hng, hxm⟩⟩

/-- An internally indexed family of countable domains injects into `a × b`. -/
theorem internalInj_familyUnion_prod (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hsM : gseq ∈ M.carrier) (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ b) :
    InternalInj M (familyUnion M ha dseq hdM hd)
      (ZFSet.prod a b) := by
  let D := familyCodeSet M hb ha gseq
  let U := familyUnion M ha dseq hdM hd
  let cover := familyCodeCover M hb ha gseq U
  have hDM : D ∈ M.carrier := familyCodeSet_mem M hb ha hsM
  have hUM : U ∈ M.carrier := familyUnion_mem M ha hdM hd
  have hcoverM : cover ∈ M.carrier := familyCodeCover_mem M hb ha hsM hUM
  have hcover : ZFSet.IsFunc D U cover := isFunc_familyCodeCover (hb := hb) ha hdM hd hs hlink hF
  have hsurj : CHGraphs.GraphSurjective cover U :=
    familyCodeCover_surjective (hb := hb) ha hdM hd hs hlink hF
  obtain ⟨r, hr⟩ := M.choice hDM
  let sec := ZFCForcingAudit.leastPreimageGraph cover r U D
  have hsecM : sec ∈ M.carrier := by
    exact ZFCForcingAudit.leastPreimageGraph_mem (asPreChoiceModel M)
      hcoverM hr.relation_mem hUM hDM hcover
  have hsec : ZFSet.IsFunc U D sec := by
    exact ZFCForcingAudit.isFunc_leastPreimageGraph (asPreChoiceModel M)
      hcoverM hr hUM hDM hcover hsurj
  refine ⟨sec, ⟨hsecM, ?_⟩, ZFCForcingAudit.leastPreimageGraph_injective hcover⟩
  constructor
  · intro z hz
    obtain ⟨x, hxU, y, hyD, rfl⟩ := ZFSet.mem_prod.mp (hsec.1 hz)
    have hyprod : y ∈ ZFSet.prod a b := ((mem_familyCodeSet M hb).mp hyD).1
    exact ZFSet.pair_mem_prod.mpr ⟨hxU, hyprod⟩
  · intro x hx
    obtain ⟨y, hxy, huniq⟩ := hsec.2 x hx
    exact ⟨y, hxy, huniq⟩

end FamilyCoverProperties


section ProductMaps

open ZFCCohenLevy.InternalCohen

variable (M : ZFCTransModel.{u})

/-- The internal graph of `j × id`, for `j : C → E`. -/
noncomputable def leftProductMapGraph {j C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) (hj : IsInternalMap M j C E) : ZFSet.{u} :=
  CohenLevy.binaryGraph M leftProductMapFormula ![⟨j, hj.1⟩]
    (CohenAdd.prod_mem M hC hD) (CohenAdd.prod_mem M hE hD)

theorem leftProductMapGraph_mem {j C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) (hj : IsInternalMap M j C E) :
    leftProductMapGraph M hC hD hE hj ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M leftProductMapFormula _ _ _

theorem isInternalInj_leftProductMapGraph {j C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) (hj : IsInternalInj M j C E) :
    IsInternalInj M (leftProductMapGraph M hC hD hE hj.isInternalMap)
      (ZFSet.prod C D) (ZFSet.prod E D) := by
  have hmap : IsInternalMap M (leftProductMapGraph M hC hD hE hj.isInternalMap)
      (ZFSet.prod C D) (ZFSet.prod E D) := by
    apply CohenLevy.isInternalMap_binaryGraph
    · intro e o he hrel
      obtain ⟨a, b, c, d, heq, hoe, hac, hbd⟩ :=
        (binaryRealize_leftProductMapFormula M.transitive M.pair_mem _ _ _).mp hrel
      have hb : b.1 ∈ D := by
        rw [heq] at he
        exact (ZFSet.pair_mem_prod.mp he).2
      rw [hoe, ← hbd]
      exact ZFSet.pair_mem_prod.mpr ⟨hj.isInternalMap.mem_cod hac, hb⟩
    · intro e he
      obtain ⟨a, ha, b, hb, heq⟩ := ZFSet.mem_prod.mp he
      have haM : a ∈ M.carrier := M.transitive hC ha
      have hbM : b ∈ M.carrier := M.transitive hD hb
      have heq' : e = ⟨ZFSet.pair a b, kuratowskiPair_mem M haM hbM⟩ := Subtype.ext heq
      subst e
      obtain ⟨c, hac, huniq⟩ := hj.isInternalMap.2.2 a ha
      have hcM : c ∈ M.carrier := (mem_carrier_of_pair_mem hj.isInternalMap.1 hac).2
      have hoM : ZFSet.pair c b ∈ M.carrier := kuratowskiPair_mem M hcM hbM
      refine ⟨⟨ZFSet.pair c b, hoM⟩, ?_, ?_⟩
      · apply (binaryRealize_leftProductMapFormula M.transitive M.pair_mem _ _ _).mpr
        exact ⟨⟨a, haM⟩, ⟨b, hbM⟩, ⟨c, hcM⟩, ⟨b, hbM⟩, rfl, rfl, hac, rfl⟩
      · intro o hrel
        obtain ⟨a', b', c', d', heq, hoe, hac', hbd'⟩ :=
          (binaryRealize_leftProductMapFormula M.transitive M.pair_mem _ _ _).mp hrel
        obtain ⟨haa, hbb⟩ := ZFSet.pair_inj.mp heq
        have hac'' : ZFSet.pair a c'.1 ∈ j := by simpa [← haa] using hac'
        apply Subtype.ext
        have hc' : c'.1 = c := huniq c'.1 hac''
        have hb' : b'.1 = b := hbb.symm
        exact hoe.trans (congrArg₂ ZFSet.pair hc' (hbd'.symm.trans hb'))
  refine ⟨hmap, ?_⟩
  intro e₁ he₁ e₂ he₂ o h₁ h₂
  have he₁M : e₁ ∈ M.carrier := (mem_carrier_of_pair_mem
    (leftProductMapGraph_mem M hC hD hE hj.isInternalMap) h₁).1
  have he₂M : e₂ ∈ M.carrier := (mem_carrier_of_pair_mem
    (leftProductMapGraph_mem M hC hD hE hj.isInternalMap) h₂).1
  have hoM : o ∈ M.carrier := (mem_carrier_of_pair_mem
    (leftProductMapGraph_mem M hC hD hE hj.isInternalMap) h₁).2
  have hrel₁ := (CohenLevy.pair_mem_binaryGraph M leftProductMapFormula _
    (CohenAdd.prod_mem M hC hD) (CohenAdd.prod_mem M hE hD)
    ⟨e₁, he₁M⟩ ⟨o, hoM⟩).mp h₁
  have hrel₂ := (CohenLevy.pair_mem_binaryGraph M leftProductMapFormula _
    (CohenAdd.prod_mem M hC hD) (CohenAdd.prod_mem M hE hD)
    ⟨e₂, he₂M⟩ ⟨o, hoM⟩).mp h₂
  obtain ⟨a₁, b₁, c₁, d₁, he₁q, ho₁, hac₁, hbd₁⟩ :=
    (binaryRealize_leftProductMapFormula M.transitive M.pair_mem _ _ _).mp hrel₁.2.2
  obtain ⟨a₂, b₂, c₂, d₂, he₂q, ho₂, hac₂, hbd₂⟩ :=
    (binaryRealize_leftProductMapFormula M.transitive M.pair_mem _ _ _).mp hrel₂.2.2
  change e₁ = ZFSet.pair a₁.1 b₁.1 at he₁q
  change e₂ = ZFSet.pair a₂.1 b₂.1 at he₂q
  obtain ⟨hc, hd⟩ := ZFSet.pair_inj.mp (ho₁.symm.trans ho₂)
  have hac₂' : ZFSet.pair a₂.1 c₁.1 ∈ j := by rwa [← hc] at hac₂
  have ha : a₁.1 = a₂.1 := hj.2 a₁ (by rw [he₁q] at he₁; exact (ZFSet.pair_mem_prod.mp he₁).1)
    a₂ (by rw [he₂q] at he₂; exact (ZFSet.pair_mem_prod.mp he₂).1) c₁ hac₁ hac₂'
  have hb : b₁.1 = b₂.1 := hbd₁.trans (hd.trans hbd₂.symm)
  exact he₁q.trans ((congrArg₂ ZFSet.pair ha hb).trans he₂q.symm)

end ProductMaps

/-- Internal regularity: no internal graph from an ordinal predecessor has
supremum (the union of its range) equal to the whole cardinal. -/
structure IsInternallyRegular (M : ZFCTransModel.{u}) (κ : ZFSet.{u}) : Prop where
  ordinal : IsInternalOrdinal M κ
  infinite : InternalInj M ZFSet.omega κ
  bounded : ∀ {μ f : ZFSet.{u}} (hμ : μ ∈ M.carrier) (hf : f ∈ M.carrier),
    μ ∈ κ → (hfun : ZFSet.IsFunc μ κ f) →
      (ZFCCohenLevy.graphRange M hμ hf hfun).sUnion ≠ κ

/-- ZFC's successor-cardinal regularity argument, internally.  The only
cardinal-arithmetic input left explicit is the square code `κ × κ ↪ κ`. -/
theorem isInternallyRegular_successor_of_prod {M : ZFCTransModel.{u}}
    {κ ell : ZFSet.{u}}
    (hs : CHGraphs.IsInternalSuccessorCardinal M.carrier κ ell)
    (hinfinite : InternalInj M ZFSet.omega ell)
    (hcode : InternalInj M (ZFSet.prod κ κ) κ) : IsInternallyRegular M ell where
  ordinal := hs.ordinal
  infinite := hinfinite
  bounded := by
    intro μ f hμ hf hμell hfun hunion
    apply hs.not_inj
    have hκ : κ ∈ M.carrier := M.transitive hs.ordinal.1 hs.gt
    let S : ZFSet.{u} := ZFCCohenLevy.graphRange M hμ hf hfun
    have hS : S ∈ M.carrier := ZFCCohenLevy.graphRange_mem M hμ hf hfun
    have hcover : ∀ δ ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
        ZFSet.IsFunc δ κ g ∧ CHGraphs.GraphInjective g δ ∧
        g ⊆ ZFSet.prod ell κ := by
      intro δ hδS
      have hδM : δ ∈ M.carrier := M.transitive hS hδS
      obtain ⟨η, _hημ, hηδ⟩ :=
        (ZFCCohenLevy.mem_graphRange M hμ hf hfun ⟨δ, hδM⟩).mp hδS
      have hδell : δ ∈ ell := (ZFSet.pair_mem_prod.mp (hfun.1 hηδ)).2
      have hδord : IsInternalOrdinal M δ := ⟨hδM, hs.ordinal.2.mem hδell⟩
      have hδinj : InternalInj M δ κ := hs.predecessors δ hδord hδell
      obtain ⟨g, hg⟩ := hδinj
      refine ⟨g, hg.isInternalMap.1, hg.isInternalMap.2, hg.2, ?_⟩
      intro z hz
      obtain ⟨x, hxδ, y, hyκ, rfl⟩ := ZFSet.mem_prod.mp (hg.isInternalMap.2.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hs.ordinal.2.mem_trans hxδ hδell, hyκ⟩
    obtain ⟨F, hFM, hF, hFi⟩ :=
      exists_uniformCoverInjectionGraph M hκ hS hs.ordinal.1 hcover
    have hfunS : ZFSet.IsFunc μ S f := by
      constructor
      · intro z hz
        obtain ⟨η, hημ, δ, hδell, rfl⟩ := ZFSet.mem_prod.mp (hfun.1 hz)
        have hδM : δ ∈ M.carrier := M.transitive hs.ordinal.1 hδell
        have hηM : η ∈ M.carrier := M.transitive hμ hημ
        refine ZFSet.pair_mem_prod.mpr ⟨hημ, ?_⟩
        exact (ZFCCohenLevy.mem_graphRange M hμ hf hfun ⟨δ, hδM⟩).mpr
          ⟨⟨η, hηM⟩, hημ, hz⟩
      · intro η hημ
        exact hfun.2 η hημ
    let B : ZFSet.{u} := coverInjectionBound M hκ hs.ordinal.1
    let gseq : ZFSet.{u} := compGraph f F μ B
    have hgseqM : gseq ∈ M.carrier :=
      compGraph_mem M hf hFM hμ (coverInjectionBound_mem M hκ hs.ordinal.1)
    have hgseq : ZFSet.IsFunc μ B gseq := CHGraphs.isFunc_compGraph hfunS hF
    have hlink : ∀ {η g : ZFSet.{u}}, ZFSet.pair η g ∈ gseq →
        ∃ δ : ZFSet.{u}, ZFSet.pair η δ ∈ f ∧ ZFSet.pair δ g ∈ F := by
      intro η g hηg
      obtain ⟨_hημ, _hgB, δ, hηδ, hδg⟩ := mem_compGraph.mp hηg
      exact ⟨δ, hηδ, hδg⟩
    have hU : InternalInj M (familyUnion M hμ f hf hfun) (ZFSet.prod μ κ) :=
      internalInj_familyUnion_prod hκ hμ hf hfun hgseqM hgseq hlink hFi
    have hUeq : familyUnion M hμ f hf hfun = ell := hunion
    rw [hUeq] at hU
    have hμκ : InternalInj M μ κ :=
      hs.predecessors μ ⟨hμ, hs.ordinal.2.mem hμell⟩ hμell
    obtain ⟨j, hj⟩ := hμκ
    have hprod : InternalInj M (ZFSet.prod μ κ) (ZFSet.prod κ κ) :=
      ⟨leftProductMapGraph M hμ hκ hκ hj.isInternalMap,
        isInternalInj_leftProductMapGraph M hμ hκ hκ hj⟩
    have hU' : InternalInj M ell (ZFSet.prod κ κ) :=
      InternalInj.trans hs.ordinal.1 (CohenAdd.prod_mem M hκ hκ) hU hprod
    exact InternalInj.trans hs.ordinal.1 hκ hU' hcode

/-- The existing internal pairing code discharges the sole arithmetic premise
at `ω`, proving internal regularity of every faithful internal `ω₁`. -/
theorem isInternallyRegular_omega1 {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : IsInternallyRegular M w := by
  apply isInternallyRegular_successor_of_prod
    (κ := ZFSet.omega) (ell := w) _ hw.injection
    (OmegaPairing.internalInj_omegaProd M)
  exact {
    ordinal := hw.ordinal
    gt := hw.omega_mem
    not_inj := hw.uncountable
    predecessors := hw.predecessors_countable }

/-- For `ω₂`, the general argument isolates precisely the square-code input. -/
theorem isInternallyRegular_omega2_of_prod {M : ZFCTransModel.{u}}
    {w₁ w₂ : ZFSet.{u}} (h₂ : IsInternalOmega2 M w₁ w₂)
    (hcode : InternalInj M (ZFSet.prod w₁ w₁) w₁) : IsInternallyRegular M w₂ := by
  have hsub : w₁ ⊆ w₂ := by
    intro x hx
    exact h₂.ordinal.2.mem_trans hx h₂.gt
  have hincl : InternalInj M w₁ w₂ :=
    ⟨Hartogs.inclusionGraph w₁ w₂, Hartogs.isInternalInj_inclusionGraph
      M h₂.omega1.ordinal.1 h₂.ordinal.1 hsub⟩
  have hinfinite : InternalInj M ZFSet.omega w₂ :=
    InternalInj.trans M.omega_mem h₂.ordinal.1 h₂.omega1.injection hincl
  apply isInternallyRegular_successor_of_prod
    (κ := w₁) (ell := w₂) _ hinfinite hcode
  exact {
    ordinal := h₂.ordinal
    gt := h₂.gt
    not_inj := h₂.not_inj
    predecessors := h₂.predecessors }

#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_successor_of_prod
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega1
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega2_of_prod


section OmegaOneSquare

open ZFCCohenLevy.OmegaOnePairing
open ZFCCohenLevy.OmegaPairing

variable (M : ZFCTransModel.{u})

/-- Predecessors of a pair in `w × w` are internally countable. -/
theorem internalInj_predecessorSet_omega_oneProd {w c d R : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hR : R ∈ M.carrier)
    (hRdef : R = maxLexRelationOn M hw.ordinal.1 hw.ordinal.1)
    (hc : c ∈ w) (hd : d ∈ w) :
    InternalInj M (ZFCCohenLevy.OmegaOnePairing.predecessorSet M (maxLexRelationOn M hw.ordinal.1 hw.ordinal.1) (ZFSet.pair c d) hw.ordinal.1 hw.ordinal.1) ZFSet.omega := by
  subst R
  let K := c ∪ d
  have hcord : ZFSet.IsOrdinal c := hw.ordinal.2.mem hc
  have hdord : ZFSet.IsOrdinal d := hw.ordinal.2.mem hd
  have hK : K = c ∨ K = d := ordinal_union_eq hcord hdord
  have hKw : K ∈ w := by
    rcases hK with hK | hK
    · rw [hK]
      exact hc
    · rw [hK]
      exact hd
  let Ks := insert K K
  have hKsw : Ks ∈ w := ZFCCohenLevy.IsInternalOmega1.succ_mem M hw hKw
  have hcount : InternalInj M Ks ZFSet.omega :=
    hw.predecessors_countable Ks ⟨M.transitive hw.ordinal.1 hKsw, hw.ordinal.2.mem hKsw⟩ hKsw
  obtain ⟨j, hj⟩ := hcount
  let P := productMapGraph M (M.transitive hw.ordinal.1 hKsw) hj.isInternalMap
  have hP : IsInternalInj M P (ZFSet.prod Ks Ks)
      (ZFSet.prod ZFSet.omega ZFSet.omega) :=
    isInternalInj_productMapGraph M (M.transitive hw.ordinal.1 hKsw) hj
  have hsub : ZFCCohenLevy.OmegaOnePairing.predecessorSet M (maxLexRelationOn M hw.ordinal.1 hw.ordinal.1) (ZFSet.pair c d) hw.ordinal.1 hw.ordinal.1 ⊆ ZFSet.prod Ks Ks := by
    intro e he
    obtain ⟨heprod, hrel⟩ := (mem_predecessorSet M
      (maxLexRelationOn M hw.ordinal.1 hw.ordinal.1) (ZFSet.pair c d) e).mp he
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp heprod
    obtain ⟨a', b', c', d', he₁, he₂, h⟩ :=
      (pair_mem_maxLexRelationOn M).mp hrel |>.2.2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    have haord : ZFSet.IsOrdinal a := hw.ordinal.2.mem ha
    have hbord : ZFSet.IsOrdinal b := hw.ordinal.2.mem hb
    have haSub : a ⊆ K := by
      intro z hz
      rcases h with huv | ⟨huv, _⟩
      · exact (isOrdinal_union hcord hdord).subset_of_mem huv
          (ZFSet.mem_union.mpr (Or.inl hz))
      · change z ∈ c ∪ d
        rw [← huv]
        exact ZFSet.mem_union.mpr (Or.inl hz)
    have hbSub : b ⊆ K := by
      intro z hz
      rcases h with huv | ⟨huv, _⟩
      · exact (isOrdinal_union hcord hdord).subset_of_mem huv
          (ZFSet.mem_union.mpr (Or.inr hz))
      · change z ∈ c ∪ d
        rw [← huv]
        exact ZFSet.mem_union.mpr (Or.inr hz)
    have haK : a ∈ Ks := by
      change a ∈ insert K K
      rw [ZFSet.mem_insert_iff]
      exact (haord.subset_iff_eq_or_mem (isOrdinal_union hcord hdord)).mp haSub
    have hbK : b ∈ Ks := by
      change b ∈ insert K K
      rw [ZFSet.mem_insert_iff]
      exact (hbord.subset_iff_eq_or_mem (isOrdinal_union hcord hdord)).mp hbSub
    exact ZFSet.pair_mem_prod.mpr ⟨haK, hbK⟩
  have hpredM : ZFCCohenLevy.OmegaOnePairing.predecessorSet M (maxLexRelationOn M hw.ordinal.1 hw.ordinal.1) (ZFSet.pair c d) hw.ordinal.1 hw.ordinal.1 ∈ M.carrier :=
    ZFCCohenLevy.OmegaOnePairing.predecessorSet_mem M
      (maxLexRelationOn M hw.ordinal.1 hw.ordinal.1) (ZFSet.pair c d)
      hw.ordinal.1 hw.ordinal.1 (kuratowskiPair_mem M
      (M.transitive hw.ordinal.1 hc) (M.transitive hw.ordinal.1 hd)) hR
  have hrestrict := CohenLevy.isInternalMap_restrictGraph (M := M) hP.isInternalMap hpredM hsub
  refine InternalInj.trans hpredM M.omega_mem
    ⟨CohenLevy.restrictGraph M hP.isInternalMap.1 hpredM, hrestrict, ?_⟩
    (OmegaPairing.internalInj_omegaProd M)
  intro e₁ he₁ e₂ he₂ o h₁ h₂
  exact hP.2 e₁ (hsub he₁) e₂ (hsub he₂) o
    ((CohenLevy.pair_mem_restrictGraph M hP.isInternalMap.1 hpredM).mp h₁).1
    ((CohenLevy.pair_mem_restrictGraph M hP.isInternalMap.1 hpredM).mp h₂).1

/-- Used values below a node of the square are internally countable. -/
theorem internalInj_usedSet_omega_oneProd {w c d R f : ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (hR : R ∈ M.carrier) (hRdef : R = maxLexRelationOn M hw.ordinal.1 hw.ordinal.1)
    (hRsub : R ⊆ ZFSet.prod (internalProd M hw.ordinal.1 hw.ordinal.1)
      (internalProd M hw.ordinal.1 hw.ordinal.1))
    (hfM : f ∈ M.carrier)
    (hf : ZFSet.IsFunc (internalProd M hw.ordinal.1 hw.ordinal.1) w f)
    (hc : c ∈ w) (hd : d ∈ w) {x : ZFSet.{u}}
    (hx : x = ZFSet.pair c d) :
    InternalInj M (usedSet M R f x hw.ordinal.1 hw.ordinal.1) ZFSet.omega := by
  have hUsedM : usedSet M R f x hw.ordinal.1 hw.ordinal.1 ∈ M.carrier :=
    usedSet_mem M R f x hw.ordinal.1 hw.ordinal.1 hR
      (by
        rw [hx]
        exact kuratowskiPair_mem M (M.transitive hw.ordinal.1 hc)
          (M.transitive hw.ordinal.1 hd)) hfM
  have hcoverM : usedCover M R f x hw.ordinal.1 hw.ordinal.1 hw.ordinal.1 ∈ M.carrier :=
    usedCover_mem M R f x hw.ordinal.1 hw.ordinal.1 hw.ordinal.1 hR
      (by
        rw [hx]
        exact kuratowskiPair_mem M (M.transitive hw.ordinal.1 hc)
          (M.transitive hw.ordinal.1 hd)) hfM
  have hcover : ZFSet.IsFunc (predecessorSet M R (ZFSet.pair c d)
      hw.ordinal.1 hw.ordinal.1) (usedSet M R f x hw.ordinal.1 hw.ordinal.1)
      (usedCover M R f x hw.ordinal.1 hw.ordinal.1 hw.ordinal.1) := by
    rw [← hx]
    exact isFunc_usedCover M R f x hw.ordinal.1 hw.ordinal.1 hw.ordinal.1 hRsub hf
  have hsurj : CHGraphs.GraphSurjective
      (usedCover M R f x hw.ordinal.1 hw.ordinal.1 hw.ordinal.1)
      (usedSet M R f x hw.ordinal.1 hw.ordinal.1) :=
    usedCover_surjective M R f x hw.ordinal.1 hw.ordinal.1 hw.ordinal.1 hRsub
  have hback : InternalInj M (usedSet M R f x hw.ordinal.1 hw.ordinal.1)
      (predecessorSet M R (ZFSet.pair c d) hw.ordinal.1 hw.ordinal.1) :=
    ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
      ⟨hcoverM, hcover⟩ hsurj hUsedM
  have hpred : InternalInj M (predecessorSet M R (ZFSet.pair c d)
      hw.ordinal.1 hw.ordinal.1) ZFSet.omega := by
    rw [hRdef]
    exact internalInj_predecessorSet_omega_oneProd M hw hR hRdef hc hd
  exact InternalInj.trans hUsedM M.omega_mem hback hpred

variable (R : M.carrier) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)

include hw

/-- There is always an unused ordinal in `w` below a square node. -/
theorem exists_fresh_oneProd {D f x : ZFSet.{u}}
    (hD : D = internalProd M hw.ordinal.1 hw.ordinal.1)
    (hxD : x ∈ D)
    (hRdef : R.1 = maxLexRelationOn M hw.ordinal.1 hw.ordinal.1)
    (hRsub : R.1 ⊆ ZFSet.prod (internalProd M hw.ordinal.1 hw.ordinal.1)
      (internalProd M hw.ordinal.1 hw.ordinal.1))
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc D w f) :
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
  have hUsed : usedSet M R.1 f x hw.ordinal.1 hw.ordinal.1 = w := by
    apply ZFSet.ext
    intro v
    rw [mem_usedSet]
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, hall v hv⟩⟩
  have hxD' : x ∈ internalProd M hw.ordinal.1 hw.ordinal.1 := by rwa [hD] at hxD
  obtain ⟨c, hc, d, hd, hx⟩ := ZFSet.mem_prod.mp
    ((mem_internalProd M hw.ordinal.1 hw.ordinal.1).mp hxD')
  have hcount := internalInj_usedSet_omega_oneProd M hw R.2 hRdef
    hRsub hfM (by rw [hD] at hf; exact hf) hc hd hx
  exact hw.uncountable (hUsed ▸ hcount)

/-- A functional square graph takes the genuine least-fresh branch. -/
theorem leastFresh_of_freshStep_of_func_oneProd {D f x y : ZFSet.{u}}
    (hD : D = internalProd M hw.ordinal.1 hw.ordinal.1) (hxD : x ∈ D)
    (hRdef : R.1 = maxLexRelationOn M hw.ordinal.1 hw.ordinal.1)
    (hRsub : R.1 ⊆ ZFSet.prod (internalProd M hw.ordinal.1 hw.ordinal.1)
      (internalProd M hw.ordinal.1 hw.ordinal.1))
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc D w f)
    (h : FreshStepO M R w f x y) : LeastFreshO M R w f x y := by
  rcases h with h | h
  · exact h
  · exfalso
    obtain ⟨k, hkw, hfresh⟩ := exists_fresh_oneProd M R hw hD hxD hRdef hRsub hfM hf
    exact hfresh k (h.2 k hkw) rfl

/-- An internal injection `w × w → w`, by the same least-fresh
max-lexicographic recursion, now with countable square predecessors. -/
theorem internalInj_omegaOneSquare : InternalInj M (ZFSet.prod w w) w := by
  let D : M.carrier := ⟨internalProd M hw.ordinal.1 hw.ordinal.1,
    internalProd_mem M hw.ordinal.1 hw.ordinal.1⟩
  let R : M.carrier := ⟨maxLexRelationOn M hw.ordinal.1 hw.ordinal.1,
    maxLexRelationOn_mem M hw.ordinal.1 hw.ordinal.1⟩
  let B : M.carrier := ⟨w, hw.ordinal.1⟩
  have hwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) :=
    wellFounded_maxLexRelationOn M hw.ordinal.1 hw.ordinal.1
      (fun x hx => hw.ordinal.2.mem hx) (fun x hx => hw.ordinal.2.mem hx)
  have hext : InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, B] R := freshStep_extensionalO M R hw
  have hunique : InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, B] B := freshStep_uniqueO M R hw
  have htotal : InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, B] B := freshStep_totalO M R hw
  obtain ⟨F, hF, hFrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.freshStepFormula ![R, B] D B R hwf hext hunique htotal
    (maxLexRelationOn_subset M hw.ordinal.1 hw.ordinal.1)
  change ZFSet.IsFunc D.1 w F.1 at hF
  have hInj : IsInternalInj M F.1 D.1 w := by
    refine ⟨⟨F.2, hF⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hx₁M : x₁ ∈ M.carrier := M.transitive D.2 hx₁
    have hx₂M : x₂ ∈ M.carrier := M.transitive D.2 hx₂
    have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem F.2 h₂).2
    have hx₁raw : x₁ ∈ ZFSet.prod w w :=
      (mem_internalProd M hw.ordinal.1 hw.ordinal.1).mp hx₁
    have hx₂raw : x₂ ∈ ZFSet.prod w w :=
      (mem_internalProd M hw.ordinal.1 hw.ordinal.1).mp hx₂
    rcases maxLex_totalOn M hw.ordinal.1 hw.ordinal.1
      (fun x hx => hw.ordinal.2.mem hx) (fun x hx => hw.ordinal.2.mem hx)
      hx₁raw hx₂raw with heq | h12 | h21
    · exact heq
    · exfalso
      have hs := hFrec ⟨x₂, hx₂M⟩ ⟨y, hyM⟩ h₂
      have hfresh : FreshStepO M R w F.1 x₂ y :=
        (stepRealize_freshStepO M R hw ⟨x₂, hx₂M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFreshO M R w F.1 x₂ y :=
        leastFresh_of_freshStep_of_func_oneProd M R hw rfl hx₂ rfl
          (maxLexRelationOn_subset M hw.ordinal.1 hw.ordinal.1) F.2 hF hfresh
      exact hleast.2.1 y ⟨x₁, h12, h₁⟩ rfl
    · exfalso
      have hs := hFrec ⟨x₁, hx₁M⟩ ⟨y, hyM⟩ h₁
      have hfresh : FreshStepO M R w F.1 x₁ y :=
        (stepRealize_freshStepO M R hw ⟨x₁, hx₁M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFreshO M R w F.1 x₁ y :=
        leastFresh_of_freshStep_of_func_oneProd M R hw rfl hx₁ rfl
          (maxLexRelationOn_subset M hw.ordinal.1 hw.ordinal.1) F.2 hF hfresh
      exact hleast.2.1 y ⟨x₂, h21, h₂⟩ rfl
  have hprod : D.1 = ZFSet.prod w w := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M hw.ordinal.1 hw.ordinal.1
  rw [hprod] at hInj
  exact ⟨F.1, hInj⟩

omit hw in
/-- Internal regularity of `ω₂`, with no outstanding arithmetic premise. -/
theorem isInternallyRegular_omega2 {M : ZFCTransModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) : IsInternallyRegular M w₂ :=
  isInternallyRegular_omega2_of_prod h₂ (internalInj_omegaOneSquare M h₂.omega1)

#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.internalInj_omegaOneSquare
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega2

end OmegaOneSquare


end ConstructibilityCardinalBridge.Internal.GenericCover

namespace ConstructibilityCardinalBridge

open Cardinal


/-- Ordinary ZFC proves regularity of every finite-index successor aleph;
this external statement is separate from internal CTM regularity. -/
theorem isRegular_aleph_nat_add_one (n : ℕ) :
    Cardinal.IsRegular (ℵ_ ((n : Ordinal.{u}) + 1)) := by
  exact Cardinal.isRegular_aleph_add_one _

/-- Cofinality form of the same ordinary cardinal-arithmetic theorem. -/
theorem cof_omega_nat_add_one (n : ℕ) :
    (Ordinal.omega ((n : Ordinal.{u}) + 1)).cof = ℵ_ ((n : Ordinal.{u}) + 1) := by
  exact Cardinal.cof_omega_add_one _

end ConstructibilityCardinalBridge

#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.exists_uniformCoverInjectionGraph
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.internalInj_familyUnion_prod
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternalInj_leftProductMapGraph
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_successor_of_prod
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega1
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.internalInj_omegaOneSquare
#print axioms ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega2
#print axioms ConstructibilityCardinalBridge.isRegular_aleph_nat_add_one
#print axioms ConstructibilityCardinalBridge.cof_omega_nat_add_one


namespace HamkinsLoweUnconditional.Constructibility.GCH

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.SwitchBoundary


/-- CH is equivalent to an internal injection of the relativized reals into
any prescribed internal `ω₁`. -/
theorem ch_internal_iff_inj_powersetOmega {M : ZFCTransModel.{u}}
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    CH_internal M ↔ InternalInj M (powersetOmegaObj M) w := by
  constructor
  · intro hCH
    exact ((ch_internal_iff_bij hw).mp hCH).internalInj
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := ZFCCohenLevy.internalInj_omega1_to_powersetOmega M hw
    apply (ch_internal_iff_bij hw).mpr
    exact ZFCForcingHL.CantorBernstein.internal_cantor_bernstein hf hg

/-- The existential semantic `GCHAtOmega` needs exactly the injection half of
CH; the reverse injection and bijection are already available in ZFC. -/
theorem gchAtOmega_iff_exists_omega1_inj (M : ZFCTransModel.{u}) :
    GCHAtOmega M ↔ ∃ w : ZFSet.{u}, IsInternalOmega1 M w ∧
      InternalInj M (powersetOmegaObj M) w := by
  rw [gchAtOmega_iff_CH]
  constructor
  · rintro ⟨w, hw, hbij⟩
    exact ⟨w, hw, hbij.internalInj⟩
  · rintro ⟨w, hw, hinj⟩
    exact (ch_internal_iff_inj_powersetOmega hw).mpr hinj

/-- Canonical Hartogs form of the remaining CH input. In a model of `V = L`,
this is the precise output required from a condensation/coding argument. -/
theorem gchAtOmega_iff_inj_hartogsOmega (M : ZFCTransModel.{u}) :
    GCHAtOmega M ↔ InternalInj M (powersetOmegaObj M)
      (ZFCCohenLevy.Hartogs.hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩) := by
  let w : M.carrier := ⟨ZFCCohenLevy.Hartogs.hartogsOrdinal M
    ⟨ZFSet.omega, M.omega_mem⟩, ZFCCohenLevy.Hartogs.hartogsOrdinal_mem M _⟩
  have hw : IsInternalOmega1 M w.1 :=
    ZFCCohenLevy.Hartogs.isInternalOmega1_hartogsOmega M
  rw [gchAtOmega_iff_exists_omega1_inj]
  constructor
  · rintro ⟨w', hw', hinj⟩
    have heq : w' = w.1 := internalOmega1_unique hw' hw
    rwa [heq] at hinj
  · intro hinj
    exact ⟨w.1, hw, hinj⟩

/-- The Hartogs construction packages the successor-cardinal interface at an
internal infinite ordinal. -/
theorem isInternalSuccessorCardinal_hartogs (M : ZFCTransModel.{u})
    (a : M.carrier) (haord : ZFSet.IsOrdinal a.1)
    (hωa : InternalInj M ZFSet.omega a.1) (hωsub : ZFSet.omega ⊆ a.1) :
    ZFCForcingHL.CHGraphs.IsInternalSuccessorCardinal M.carrier a.1
      (ZFCCohenLevy.Hartogs.hartogsOrdinal M a) := by
  have hsucc : InternalInj M (insert a.1 a.1) a.1 :=
    ZFCCohenLevy.Hartogs.internalInj_succ_self_of_omega_subset M a.2 hωsub
  have hsub := ZFCCohenLevy.Hartogs.subset_hartogsOrdinal_of_internalInj M a
    ⟨insert a.1 a.1, (RankHierarchy.succCarrier M a).2⟩
    (ZFSet.isOrdinal_succ haord) hsucc
  refine ⟨⟨ZFCCohenLevy.Hartogs.hartogsOrdinal_mem M a,
    ZFCCohenLevy.Hartogs.isOrdinal_hartogsOrdinal M a⟩, ?_, ?_, ?_⟩
  · exact hsub (ZFSet.mem_insert _ _)
  · exact ZFCCohenLevy.Hartogs.not_internalInj_hartogsOrdinal M a hωa
  · intro y hy hyH
    exact ZFCCohenLevy.Hartogs.internalInj_of_mem_hartogsOrdinal M a hy hyH

#print axioms ch_internal_iff_inj_powersetOmega
#print axioms gchAtOmega_iff_exists_omega1_inj
#print axioms gchAtOmega_iff_inj_hartogsOmega
#print axioms isInternalSuccessorCardinal_hartogs

end HamkinsLoweUnconditional.Constructibility.GCH


set_option warningAsError true

namespace ZFCConstructibility

open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility


/-- The carrier of the constructible sets currently certified by the internal
`Def`-hierarchy.  This is a set carrier, not a semantic substitute for the
closed `V = L` sentence. -/
def LCarrier (M : ZFCTransModel.{u}) : Set ZFSet.{u} :=
  {x | IsConstructible M x}

/-- Membership in the constructible carrier is exactly the existing semantic
constructibility predicate. -/
theorem mem_LCarrier {M : ZFCTransModel.{u}} {x : ZFSet.{u}} :
    x ∈ LCarrier M ↔ IsConstructible M x := Iff.rfl

/-- Every constructible element belongs to the ambient model. -/
theorem LCarrier_subset (M : ZFCTransModel.{u}) : LCarrier M ⊆ M.carrier := by
  intro x hx
  obtain ⟨δ, f, _happrox, α, V, _hpair, hxV⟩ := hx
  exact M.transitive V.2 hxV

/-- Under semantic `V = L`, the constructible carrier is literally the whole
ambient carrier.  This is the carrier-level identification needed before
comparing `L`-cardinals and `M`-cardinals. -/
theorem LCarrier_eq_of_VEqualsL {M : ZFCTransModel.{u}}
    (hML : VEqualsL M) : LCarrier M = M.carrier := by
  apply Set.Subset.antisymm (LCarrier_subset M)
  intro x hx
  exact hML ⟨x, hx⟩

/-- The internal `ω₁` object lies in the constructible carrier when `V = L`. -/
theorem omega1_mem_LCarrier_of_VEqualsL {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hML : VEqualsL M) (hw : IsInternalOmega1 M w) : w ∈ LCarrier M := by
  rw [LCarrier_eq_of_VEqualsL hML]
  exact hw.ordinal.1

/-- The internal `ω₂` object lies in the constructible carrier when `V = L`. -/
theorem omega2_mem_LCarrier_of_VEqualsL {M : ZFCTransModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (hML : VEqualsL M) (h₂ : IsInternalOmega2 M w₁ w₂) : w₂ ∈ LCarrier M := by
  rw [LCarrier_eq_of_VEqualsL hML]
  exact h₂.ordinal.1

/-- In a model of `V = L`, the constructible carrier carries its ambient
`ZFC` structure.  Every field is transported along the proved carrier
identity; no closure property is asserted for arbitrary models. -/
def LModelOfVEqualsL (M : ZFCTransModel.{u}) (hML : VEqualsL M) :
    ZFCTransModel.{u} where
  carrier := LCarrier M
  transitive := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.transitive
  omega_mem := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.omega_mem
  pair_mem := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.pair_mem
  union_mem := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.union_mem
  sep_mem := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.sep_mem
  powerset_mem := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.powerset_mem
  replacement := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.replacement
  choice := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.choice
  foundation := by rw [LCarrier_eq_of_VEqualsL hML]; exact M.foundation

/-- As a `ZFC` model, the constructible universe in a model of `V = L` is
extensionally the ambient model itself. -/
theorem LModelOfVEqualsL_eq (M : ZFCTransModel.{u}) (hML : VEqualsL M) :
    LModelOfVEqualsL M hML = M :=
  zfcTransModel_ext (LCarrier_eq_of_VEqualsL hML)

/-- `ω₁` computed inside the constructible carrier. -/
def IsLOmega1 (M : ZFCTransModel.{u}) (hML : VEqualsL M) (w : ZFSet.{u}) : Prop :=
  IsInternalOmega1 (LModelOfVEqualsL M hML) w

/-- `ω₂` computed inside the constructible carrier, above the same `ω₁`. -/
def IsLOmega2 (M : ZFCTransModel.{u}) (hML : VEqualsL M)
    (w₁ w₂ : ZFSet.{u}) : Prop :=
  IsInternalOmega2 (LModelOfVEqualsL M hML) w₁ w₂

/-- Under `V = L`, the faithful `L`- and `M`-versions of `ω₁` coincide. -/
theorem isLOmega1_iff {M : ZFCTransModel.{u}} (hML : VEqualsL M) {w : ZFSet.{u}} :
    IsLOmega1 M hML w ↔ IsInternalOmega1 M w := by
  unfold IsLOmega1
  rw [LModelOfVEqualsL_eq]

/-- Under `V = L`, the faithful `L`- and `M`-versions of `ω₂` coincide. -/
theorem isLOmega2_iff {M : ZFCTransModel.{u}} (hML : VEqualsL M)
    {w₁ w₂ : ZFSet.{u}} : IsLOmega2 M hML w₁ w₂ ↔ IsInternalOmega2 M w₁ w₂ := by
  unfold IsLOmega2
  rw [LModelOfVEqualsL_eq]

/-- Literal equality of the `ω₁` objects computed in `L` and in `M`. -/
theorem omega1_eq_of_isLOmega1 {M : ZFCTransModel.{u}} (hML : VEqualsL M)
    {wL wM : ZFSet.{u}} (hL : IsLOmega1 M hML wL) (hM : IsInternalOmega1 M wM) :
    wL = wM :=
  internalOmega1_unique ((isLOmega1_iff hML).mp hL) hM

/-- Literal simultaneous equalities `ω₁^L = ω₁^M` and `ω₂^L = ω₂^M`,
using the faithful predicates on the constructible carrier. -/
theorem omega1_omega2_eq_of_VEqualsL {M : ZFCTransModel.{u}} (hML : VEqualsL M)
    {w₁L w₂L w₁M w₂M : ZFSet.{u}}
    (hL : IsLOmega2 M hML w₁L w₂L) (hM : IsInternalOmega2 M w₁M w₂M) :
    w₁L = w₁M ∧ w₂L = w₂M := by
  have h₁ : w₁L = w₁M := omega1_eq_of_isLOmega1 hML hL.omega1 hM.omega1
  subst w₁M
  exact ⟨rfl, internalOmega2_unique ((isLOmega2_iff hML).mp hL) hM⟩

#print axioms LCarrier_subset
#print axioms LCarrier_eq_of_VEqualsL
#print axioms omega1_mem_LCarrier_of_VEqualsL
#print axioms omega2_mem_LCarrier_of_VEqualsL
#print axioms LModelOfVEqualsL_eq
#print axioms isLOmega1_iff
#print axioms isLOmega2_iff
#print axioms omega1_eq_of_isLOmega1
#print axioms omega1_omega2_eq_of_VEqualsL

end ZFCConstructibility

namespace ZFCConstructibility

open FirstOrder
open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility
open HamkinsLoweUnconditional.CollapseButtons


/-- Every stage of the Hartogs tower contains `ω` as a subset. -/
theorem omega_subset_internalHartogsBase (M : ZFCTransModel.{u}) :
    ∀ n : ℕ, ZFSet.omega ⊆ (internalHartogsBase M n).1
  | 0 => fun _ hx => hx
  | n + 1 => by
      have hs := GCH.isInternalSuccessorCardinal_hartogs M
        (internalHartogsBase M n)
        (isInternalOrdinal_internalHartogsBase M n).2
        (internalInj_omega_internalHartogsBase M n)
        (omega_subset_internalHartogsBase M n)
      intro x hx
      exact hs.ordinal.2.mem_trans (omega_subset_internalHartogsBase M n hx) hs.gt

/-- Every successor stage of the iterated Hartogs tower is the internal
successor cardinal of the preceding stage. -/
theorem isInternalSuccessorCardinal_internalHartogsBase_succ
    (M : ZFCTransModel.{u}) (n : ℕ) :
    CHGraphs.IsInternalSuccessorCardinal M.carrier
      (internalHartogsBase M n).1 (internalHartogsBase M (n + 1)).1 :=
  GCH.isInternalSuccessorCardinal_hartogs M (internalHartogsBase M n)
    (isInternalOrdinal_internalHartogsBase M n).2
    (internalInj_omega_internalHartogsBase M n)
    (omega_subset_internalHartogsBase M n)

/-- The general regularity theorem applies at every Hartogs successor whose
base has an internal square code.  This is the exact remaining arithmetic
interface for arbitrary `n`. -/
theorem isInternallyRegular_internalHartogsBase_succ_of_prod
    {M : ZFCTransModel.{u}} (n : ℕ)
    (hcode : InternalInj M
      (ZFSet.prod (internalHartogsBase M n).1 (internalHartogsBase M n).1)
      (internalHartogsBase M n).1) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      M (internalHartogsBase M (n + 1)).1 :=
  ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_successor_of_prod
    (isInternalSuccessorCardinal_internalHartogsBase_succ M n)
    (internalInj_omega_internalHartogsBase M (n + 1)) hcode

#print axioms omega_subset_internalHartogsBase
#print axioms isInternalSuccessorCardinal_internalHartogsBase_succ
#print axioms isInternallyRegular_internalHartogsBase_succ_of_prod

end ZFCConstructibility

namespace ZFCConstructibility.Regularity

open ZFCForcingHL
open HamkinsLoweUnconditional.Constructibility


/-- Internal regularity of every faithful internal `ω₁`. -/
theorem isInternallyRegular_omega1 {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular M w :=
  ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega1 hw

/-- Internal regularity of every faithful internal `ω₂`. -/
theorem isInternallyRegular_omega2 {M : ZFCTransModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular M w₂ :=
  ConstructibilityCardinalBridge.Internal.GenericCover.isInternallyRegular_omega2 h₂

/-- Regularity of `ω₁^L` on the actual constructible carrier in a model of
`V = L`. -/
theorem isInternallyRegular_LOmega1 {M : ZFCTransModel.{u}}
    (hML : VEqualsL M) {w : ZFSet.{u}} (hL : IsLOmega1 M hML w) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      (LModelOfVEqualsL M hML) w := by
  rw [LModelOfVEqualsL_eq]
  exact isInternallyRegular_omega1 ((isLOmega1_iff hML).mp hL)

/-- Regularity of `ω₂^L` on the actual constructible carrier in a model of
`V = L`. -/
theorem isInternallyRegular_LOmega2 {M : ZFCTransModel.{u}}
    (hML : VEqualsL M) {w₁ w₂ : ZFSet.{u}} (hL : IsLOmega2 M hML w₁ w₂) :
    ConstructibilityCardinalBridge.Internal.GenericCover.IsInternallyRegular
      (LModelOfVEqualsL M hML) w₂ := by
  rw [LModelOfVEqualsL_eq]
  exact isInternallyRegular_omega2 ((isLOmega2_iff hML).mp hL)

#print axioms isInternallyRegular_omega1
#print axioms isInternallyRegular_omega2
#print axioms isInternallyRegular_LOmega1
#print axioms isInternallyRegular_LOmega2

end ZFCConstructibility.Regularity
