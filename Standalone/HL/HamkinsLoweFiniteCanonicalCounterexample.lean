import Standalone.HL.HamkinsLoweModal

/-!
# The six-formula finite-canonical counterexample

This module formalizes the obstruction stated in the Hamkins--Löwe roadmap.  It is
important that the three finite worlds below are **relative** maximal consistent sets:
they are not `MaximalConsistentIn` worlds, whose defining completeness clause is global.

Consistency is proved semantically, using explicit S4.2 models and soundness.  Relative
maximality is extension-maximality inside the six-formula closure, not a weaker
truth-assignment or decidability convention.
-/

set_option warningAsError true

namespace HamkinsLoweModal.FiniteCanonicalCounterexample

open HamkinsLoweModal

universe u

/-- A relative maximal consistent set is a consistent subset of `C` with no consistent
proper extension inside `C`. -/
def IsRelativeMCS {α : Type u} (C : Finset (ModalFormula α))
    (Γ : Set (ModalFormula α)) : Prop :=
  SyntacticallyConsistent Γ ∧ Γ ⊆ (C : Set (ModalFormula α)) ∧
    ∀ Δ : Set (ModalFormula α), Γ ⊆ Δ → Δ ⊆ (C : Set (ModalFormula α)) →
      SyntacticallyConsistent Δ → Δ ⊆ Γ

/-- One-point inconsistent extensions suffice to prove extension-maximality. -/
theorem isRelativeMCS_of_inconsistent_insert {α : Type u} {C : Finset (ModalFormula α)}
    {Γ : Set (ModalFormula α)} (hcons : SyntacticallyConsistent Γ)
    (hsub : Γ ⊆ (C : Set (ModalFormula α)))
    (hmax : ∀ φ, φ ∈ C → φ ∉ Γ → ¬ SyntacticallyConsistent (insert φ Γ)) :
    IsRelativeMCS C Γ := by
  refine ⟨hcons, hsub, ?_⟩
  intro Δ hΓΔ hΔC hΔcons φ hφΔ
  by_contra hφΓ
  have hφC : φ ∈ C := by
    simpa using hΔC hφΔ
  apply hmax φ hφC hφΓ
  intro hbot
  apply hΔcons
  exact Derives.mono (by
    intro χ hχ
    rcases hχ with rfl | hχΓ
    · exact hφΔ
    · exact hΓΔ hχΓ) hbot

/-- A pair consisting of a formula and its negation derives falsity. -/
theorem derives_bot_of_mem_and_neg {α : Type u} {Γ : Set (ModalFormula α)}
    {φ : ModalFormula α} (hφ : φ ∈ Γ) (hneg : ModalFormula.neg φ ∈ Γ) :
    Derives Γ .bot :=
  Derives.mp (Derives.hyp hneg) (Derives.hyp hφ)

/-- A model of a set of hypotheses certifies its syntactic consistency. -/
theorem consistent_of_s42_model {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) (w : W) {Γ : Set (ModalFormula α)}
    (hΓ : ∀ φ, φ ∈ Γ → Satisfies F w φ) : SyntacticallyConsistent Γ := by
  intro hbot
  have hfalse : Satisfies F w .bot := derives_sound F hF hΓ hbot
  exact hfalse

/-- The propositional atom used in the counterexample. -/
abbrev p : ModalFormula Unit := .var ()

/-- The six-formula closure from the paper and the roadmap. -/
def sixClosure : Finset (ModalFormula Unit) :=
  {p, .box p, .neg p, .neg (.box p), .bot, .top}

/-- The three raw finite-closure worlds. -/
def Gamma : Set (ModalFormula Unit) := {p, .box p, .top}
def Delta : Set (ModalFormula Unit) := {p, .neg (.box p), .top}
def Lambda : Set (ModalFormula Unit) := {.neg p, .neg (.box p), .top}

/-- The six displayed formulas are pairwise distinct. -/
theorem sixClosure_card : sixClosure.card = 6 := by decide

/-- The displayed six-element set is closed under taking subformulas. -/
theorem sixClosure_subformulaClosed :
    ∀ θ ∈ sixClosure, subformulaClosure θ ⊆ sixClosure := by
  intro θ hθ
  simp [sixClosure] at hθ
  rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro φ hφ <;>
    simp [subformulaClosure, sixClosure, ModalFormula.top, ModalFormula.neg] at hφ ⊢ <;>
    tauto

/-- A one-world total frame with a constant atomic valuation. -/
def pointFrame (b : Bool) : ModalFrame Unit Unit where
  R := fun _ _ => True
  V := fun _ _ => b = true

theorem pointFrame_isS42 (b : Bool) : IsS42Frame (pointFrame b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    trivial
  · intro w v z _ _
    trivial
  · intro w v z _ _
    exact ⟨(), trivial, trivial⟩

theorem Gamma_consistent : SyntacticallyConsistent Gamma := by
  apply consistent_of_s42_model (pointFrame true) (pointFrame_isS42 true) ()
  intro φ hφ
  simp [Gamma] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp [pointFrame, Satisfies]
  · intro v _
    simp [pointFrame, Satisfies]
  · simp [Satisfies, ModalFormula.top]

theorem Delta_consistent : SyntacticallyConsistent Delta := by
  apply consistent_of_s42_model CHSwitchFrame CHSwitchFrame_isS42 w_CH
  intro φ hφ
  simp [Delta] at hφ
  rcases hφ with rfl | rfl | rfl
  · rfl
  · intro hbox
    have hfalse : w_notCH = w_CH := hbox w_notCH trivial
    exact CHState.noConfusion hfalse
  · simp [Satisfies, ModalFormula.top]

theorem Lambda_consistent : SyntacticallyConsistent Lambda := by
  apply consistent_of_s42_model (pointFrame false) (pointFrame_isS42 false) ()
  intro φ hφ
  simp [Lambda] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp [pointFrame, Satisfies, ModalFormula.neg, p]
  · intro hbox
    have hfalse := hbox () trivial
    simp [pointFrame, Satisfies] at hfalse
  · simp [Satisfies, ModalFormula.top]

theorem Gamma_subset : Gamma ⊆ (sixClosure : Set (ModalFormula Unit)) := by
  intro φ hφ
  simp [Gamma] at hφ
  simp [sixClosure]
  tauto

theorem Delta_subset : Delta ⊆ (sixClosure : Set (ModalFormula Unit)) := by
  intro φ hφ
  simp [Delta] at hφ
  simp [sixClosure]
  tauto

theorem Lambda_subset : Lambda ⊆ (sixClosure : Set (ModalFormula Unit)) := by
  intro φ hφ
  simp [Lambda] at hφ
  simp [sixClosure]
  tauto

/-- `Gamma` is extension-maximal among consistent subsets of the six-formula closure. -/
theorem Gamma_isRelativeMCS : IsRelativeMCS sixClosure Gamma := by
  apply isRelativeMCS_of_inconsistent_insert Gamma_consistent Gamma_subset
  intro φ hφC hφnot hcons
  simp [sixClosure] at hφC
  rcases hφC with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hφnot (by simp [Gamma])
  · exact hφnot (by simp [Gamma])
  · exact hcons (derives_bot_of_mem_and_neg
      (Γ := insert (.neg p) Gamma) (φ := p) (by simp [Gamma]) (by simp))
  · exact hcons (derives_bot_of_mem_and_neg
      (Γ := insert (.neg (.box p)) Gamma) (φ := .box p) (by simp [Gamma]) (by simp))
  · exact hcons (Derives.hyp (by simp))
  · exact hφnot (by simp [Gamma])

/-- `Delta` is extension-maximal among consistent subsets of the six-formula closure. -/
theorem Delta_isRelativeMCS : IsRelativeMCS sixClosure Delta := by
  apply isRelativeMCS_of_inconsistent_insert Delta_consistent Delta_subset
  intro φ hφC hφnot hcons
  simp [sixClosure] at hφC
  rcases hφC with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hφnot (by simp [Delta])
  · exact hcons (derives_bot_of_mem_and_neg
      (Γ := insert (.box p) Delta) (φ := .box p) (by simp) (by simp [Delta]))
  · exact hcons (derives_bot_of_mem_and_neg
      (Γ := insert (.neg p) Delta) (φ := p) (by simp [Delta]) (by simp))
  · exact hφnot (by simp [Delta])
  · exact hcons (Derives.hyp (by simp))
  · exact hφnot (by simp [Delta])

/-- `Lambda` is extension-maximal among consistent subsets of the six-formula closure. -/
theorem Lambda_isRelativeMCS : IsRelativeMCS sixClosure Lambda := by
  apply isRelativeMCS_of_inconsistent_insert Lambda_consistent Lambda_subset
  intro φ hφC hφnot hcons
  simp [sixClosure] at hφC
  rcases hφC with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcons (derives_bot_of_mem_and_neg
      (Γ := insert p Lambda) (φ := p) (by simp) (by simp [Lambda]))
  · exact hcons (derives_bot_of_mem_and_neg
      (Γ := insert (.box p) Lambda) (φ := .box p) (by simp) (by simp [Lambda]))
  · exact hφnot (by simp [Lambda])
  · exact hφnot (by simp [Lambda])
  · exact hcons (Derives.hyp (by simp))
  · exact hφnot (by simp [Lambda])

/-- The first literal canonical edge holds: the unique positive boxed formula in `Gamma`
is `□p`, and `p` belongs to `Delta`. -/
theorem R_can_Gamma_Delta : R_can Gamma Delta := by
  intro ψ hψ
  have hψp : ψ = p := by
    simpa [Gamma, ModalFormula.top] using hψ
  subst ψ
  simp [Delta]

/-- The second literal canonical edge holds vacuously: `Delta` has no positive boxed
member. -/
theorem R_can_Delta_Lambda : R_can Delta Lambda := by
  intro ψ hψ
  simp [Delta, ModalFormula.top, ModalFormula.neg] at hψ

/-- The composite edge fails, since `□p ∈ Gamma` but `p ∉ Lambda`. -/
theorem not_R_can_Gamma_Lambda : ¬ R_can Gamma Lambda := by
  intro h
  have hp : p ∈ Lambda := h p (by simp [Gamma])
  simp [Lambda, ModalFormula.top, ModalFormula.neg] at hp

/-- The complete six-formula counterexample, including consistency and genuine
extension-maximality of all three worlds. -/
theorem six_formula_counterexample :
    ∃ (C : Finset (ModalFormula Unit)) (Γ Δ Λ : Set (ModalFormula Unit)),
      C.card = 6 ∧ IsRelativeMCS C Γ ∧ IsRelativeMCS C Δ ∧ IsRelativeMCS C Λ ∧
        R_can Γ Δ ∧ R_can Δ Λ ∧ ¬ R_can Γ Λ := by
  exact ⟨sixClosure, Gamma, Delta, Lambda, sixClosure_card,
    Gamma_isRelativeMCS, Delta_isRelativeMCS, Lambda_isRelativeMCS,
    R_can_Gamma_Delta, R_can_Delta_Lambda, not_R_can_Gamma_Lambda⟩

/-- Restricting the literal canonical relation to relative MCSs over this six-formula
closure does not yield a transitive relation. -/
theorem R_can_not_transitive_on_sixClosure :
    ¬ ∀ Γ Δ Λ : Set (ModalFormula Unit),
      IsRelativeMCS sixClosure Γ → IsRelativeMCS sixClosure Δ →
        IsRelativeMCS sixClosure Λ → R_can Γ Δ → R_can Δ Λ → R_can Γ Λ := by
  intro h
  exact not_R_can_Gamma_Lambda
    (h Gamma Delta Lambda Gamma_isRelativeMCS Delta_isRelativeMCS Lambda_isRelativeMCS
      R_can_Gamma_Delta R_can_Delta_Lambda)

/-- The raw finite-canonical frame on relative MCSs over the six-formula closure. -/
def rawSixClosureFrame :
    ModalFrame {Γ : Set (ModalFormula Unit) // IsRelativeMCS sixClosure Γ} Unit where
  R := fun Γ Δ => R_can Γ.1 Δ.1
  V := fun a Γ => ModalFormula.var a ∈ Γ.1

/-- Transitivity fails for the actual restricted-frame predicate, not merely for an
unbundled collection of sets. -/
theorem rawSixClosureFrame_not_transitive : ¬ IsTransitive rawSixClosureFrame := by
  intro htrans
  apply not_R_can_Gamma_Lambda
  exact htrans ⟨Gamma, Gamma_isRelativeMCS⟩ ⟨Delta, Delta_isRelativeMCS⟩
    ⟨Lambda, Lambda_isRelativeMCS⟩ R_can_Gamma_Delta R_can_Delta_Lambda

/-- Axiom 4 makes the missing intermediate formula derivable from `Gamma`. -/
theorem Gamma_derives_boxbox : Derives Gamma (.box (.box p)) := by
  exact Derives.mp (Derives.axm (S42Derivable.ax4 p)) (Derives.hyp (by simp [Gamma]))

/-- Nevertheless the missing intermediate formula is not in `Gamma`. -/
theorem boxbox_not_mem_Gamma : (.box (.box p)) ∉ Gamma := by
  simp [Gamma, ModalFormula.top]

/-- And it lies outside the six-formula closure. -/
theorem boxbox_not_mem_sixClosure : (.box (.box p)) ∉ sixClosure := by
  simp [sixClosure, ModalFormula.top, ModalFormula.neg]

/-- The existing global-MCS repair really is transitive. -/
theorem global_canonical_transitivity {α : Type u} {C : Finset (ModalFormula α)}
    {Γ Δ Ε : Set (ModalFormula α)} (hΓ : MaximalConsistentIn C Γ) :
    R_can Γ Δ → R_can Δ Ε → R_can Γ Ε :=
  canonical_R_trans hΓ

/-- The existing rooted-filtration relation is also transitive. -/
theorem rooted_filtration_transitivity {W α : Type u} {F : ModalFrame W α}
    {Φ : Finset (ModalFormula α)} {r : W} {A B C : RootedFiltration.FiltWorld F Φ r} :
    RootedFiltration.Rel F Φ r A B → RootedFiltration.Rel F Φ r B C →
      RootedFiltration.Rel F Φ r A C :=
  RootedFiltration.rel_trans

#print axioms six_formula_counterexample
#print axioms R_can_not_transitive_on_sixClosure
#print axioms rawSixClosureFrame_not_transitive
#print axioms Gamma_derives_boxbox
#print axioms rooted_filtration_transitivity

end HamkinsLoweModal.FiniteCanonicalCounterexample
