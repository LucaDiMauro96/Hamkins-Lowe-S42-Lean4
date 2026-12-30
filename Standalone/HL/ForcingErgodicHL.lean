/-
A rigorous symbolic layer for forcing trajectories: finite observations,
finite-coordinate cylinders, Bernoulli shifts, and quantitative frequencies.

The Bernoulli frequency theorem uses the strong law of large numbers.  The
separately named `_of_birkhoff` theorem is only an explicit conditional interface;
no general pointwise ergodic theorem and no CH/forcing lift is claimed here.
-/
import Mathlib

set_option warningAsError true

/-
A rigorous symbolic layer for forcing trajectories: finite observations,
finite-coordinate cylinders, and Bernoulli shifts.
-/


open MeasureTheory MeasurableSpace Filter Set Function ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace ForcingErgodicHL

universe u v

/-- The one-sided trajectory space on a symbolic alphabet. -/
abbrev Trajectory (A : Type u) := ℕ → A

/-- The one-sided left shift. -/
def shift {A : Type u} (x : Trajectory A) : Trajectory A := fun n => x (n + 1)

@[simp] theorem shift_apply {A : Type u} (x : Trajectory A) (n : ℕ) :
    shift x n = x (n + 1) := rfl

@[simp] theorem shift_iterate_apply {A : Type u} (x : Trajectory A) (n i : ℕ) :
    shift^[n] x i = x (i + n) := by
  induction n generalizing x i with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      simp [shift, Nat.add_assoc]

/-- Shift is measurable for the product measurable space. -/
theorem measurable_shift {A : Type u} [MeasurableSpace A] :
    Measurable (shift : Trajectory A → Trajectory A) := by
  rw [measurable_pi_iff]
  intro n
  exact measurable_pi_apply (n + 1)

/-- A finite observation encodes `k` Boolean observables as one finite symbol. -/
def finiteObservation {M : Type v} (k : ℕ) (obs : Fin k → M → Bool) :
    M → (Fin k → Bool) := fun m i => obs i m

theorem measurable_finiteObservation {M : Type v} [MeasurableSpace M]
    (k : ℕ) (obs : Fin k → M → Bool) (hobs : ∀ i, Measurable (obs i)) :
    Measurable (finiteObservation k obs) :=
  measurable_pi_lambda _ hobs

/-- Apply a symbolic observation to every state of a trajectory. -/
def projectTrajectory {M : Type v} {A : Type u} (π : M → A)
    (ω : ℕ → M) : Trajectory A := fun n => π (ω n)

@[simp] theorem projectTrajectory_shift {M : Type v} {A : Type u}
    (π : M → A) (ω : ℕ → M) :
    projectTrajectory π (fun n => ω (n + 1)) = shift (projectTrajectory π ω) := rfl

theorem projectTrajectory_shift_comp {M : Type v} {A : Type u} (π : M → A) :
    projectTrajectory π ∘ shift = shift ∘ projectTrajectory π := by
  funext ω
  rfl

theorem measurable_projectTrajectory {M : Type v} {A : Type u}
    [MeasurableSpace M] [MeasurableSpace A] {π : M → A} (hπ : Measurable π) :
    Measurable (projectTrajectory π : (ℕ → M) → Trajectory A) := by
  rw [measurable_pi_iff]
  intro n
  exact hπ.comp (measurable_pi_apply n)

/-- The cylinder obtained by fixing the coordinates in a finite set. -/
def cylinder {A : Type u} (s : Finset ℕ) (x : Trajectory A) : Set (Trajectory A) :=
  (s : Set ℕ).pi (fun i => {x i})

@[simp] theorem mem_cylinder {A : Type u} {s : Finset ℕ} {x y : Trajectory A} :
    y ∈ cylinder s x ↔ ∀ i ∈ s, y i = x i := Iff.rfl

theorem cylinder_nonempty {A : Type u} (s : Finset ℕ) (x : Trajectory A) :
    (cylinder s x).Nonempty := by
  refine ⟨x, ?_⟩
  intro i hi
  rfl

theorem measurableSet_cylinder {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] (s : Finset ℕ) (x : Trajectory A) :
    MeasurableSet (cylinder s x) := by
  exact MeasurableSet.pi s.countable_toSet (fun i hi => measurableSet_singleton (x i))

/-- Full support on finite symbolic cylinders. -/
def IsBasicCylinder {A : Type u} (C : Set (Trajectory A)) : Prop :=
  ∃ (s : Finset ℕ) (x : Trajectory A), C = cylinder s x

def FullSupport {A : Type u} [MeasurableSpace A]
    (μ : Measure (Trajectory A)) : Prop :=
  ∀ C : Set (Trajectory A), IsBasicCylinder C → C.Nonempty → 0 < μ C

/-- Identically distributed independent coordinates with one-dimensional law `p`. -/
noncomputable def bernoulliMeasure {A : Type u} [MeasurableSpace A]
    (p : PMF A) : Measure (Trajectory A) :=
  Measure.infinitePi (fun _ => p.toMeasure)

instance {A : Type u} [MeasurableSpace A] (p : PMF A) :
    IsProbabilityMeasure (bernoulliMeasure p) := by
  unfold bernoulliMeasure
  infer_instance

@[simp] theorem bernoulliMeasure_cylinder {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (s : Finset ℕ) (x : Trajectory A) :
    bernoulliMeasure p (cylinder s x) = ∏ i ∈ s, p (x i) := by
  rw [cylinder, bernoulliMeasure, Measure.infinitePi_pi]
  · apply Finset.prod_congr rfl
    intro i hi
    exact PMF.toMeasure_apply_singleton p (x i) (measurableSet_singleton (x i))
  · intro i hi
    exact measurableSet_singleton (x i)

theorem bernoulliMeasure_fullSupport {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (hp : ∀ a, 0 < p a) :
    FullSupport (bernoulliMeasure p) := by
  rintro C ⟨s, x, rfl⟩ hC
  rw [bernoulliMeasure_cylinder]
  rw [pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i hi => ne_of_gt (hp (x i)))

theorem bernoulliMeasure_cylinder_pos {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (hp : ∀ a, 0 < p a)
    (s : Finset ℕ) (x : Trajectory A) : 0 < bernoulliMeasure p (cylinder s x) := by
  rw [bernoulliMeasure_cylinder]
  rw [pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i hi => ne_of_gt (hp (x i)))

/-- The one-dimensional marginal on any coordinate event is exactly `p a`. -/
theorem bernoulliMeasure_coordinate_eq {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (n : ℕ) (a : A) :
    bernoulliMeasure p {x | x n = a} = p a := by
  let x : Trajectory A := fun _ => a
  have hset : {y : Trajectory A | y n = a} = cylinder {n} x := by
    ext y
    simp [cylinder, x]
  rw [hset, bernoulliMeasure_cylinder]
  simp [x]

/-- Mapping every coordinate by the same observable gives the pushed-forward PMF. -/
theorem map_projectTrajectory_bernoulliMeasure {A : Type u} {B : Type v}
    [MeasurableSpace A] [MeasurableSpace B] {π : A → B} (hπ : Measurable π)
    (p : PMF A) :
    (bernoulliMeasure p).map (projectTrajectory π) = bernoulliMeasure (PMF.map π p) := by
  unfold bernoulliMeasure projectTrajectory
  rw [Measure.infinitePi_map_pi _ (fun _ => hπ)]
  congr 1
  funext n
  exact PMF.toMeasure_map π p hπ

/-- Bernoulli measure is preserved by the one-sided shift. -/
theorem measurePreserving_shift_bernoulliMeasure {A : Type u} [MeasurableSpace A]
    (p : PMF A) : MeasurePreserving shift (bernoulliMeasure p) (bernoulliMeasure p) := by
  refine ⟨measurable_shift, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_right_cancel h)

/-- The measurable space generated by one coordinate. -/
abbrev coordSpace {A : Type u} [MeasurableSpace A] (n : ℕ) :
    MeasurableSpace (Trajectory A) :=
  MeasurableSpace.comap (fun x => x n) inferInstance

theorem coordSpace_le {A : Type u} [MeasurableSpace A] (n : ℕ) :
    coordSpace n ≤ (inferInstance : MeasurableSpace (Trajectory A)) := by
  rintro t ⟨u, hu, rfl⟩
  exact measurable_pi_apply n hu

theorem iIndep_coordSpace {A : Type u} [MeasurableSpace A] (p : PMF A) :
    iIndep coordSpace (bernoulliMeasure p) := by
  exact (iIndepFun_infinitePi
    (P := fun _ : ℕ => p.toMeasure) (X := fun _ x => x) (fun _ => measurable_id)).iIndep

/-- A strictly shift-invariant measurable set belongs to the tail sigma algebra. -/
theorem measurableSet_tail_of_invariant {A : Type u} [MeasurableSpace A]
    {t : Set (Trajectory A)} (ht : MeasurableSet t) (hinv : shift ⁻¹' t = t) :
    MeasurableSet[limsup coordSpace atTop] t := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have hshift : @Measurable (Trajectory A) (Trajectory A)
      (⨆ i ≥ n, coordSpace (A := A) i) (MeasurableSpace.pi) (shift^[n]) := by
    refine @measurable_pi_lambda (Trajectory A) ℕ (fun _ => A)
      (⨆ i ≥ n, coordSpace (A := A) i) (fun _ => inferInstance) (shift^[n] : Trajectory A → Trajectory A) (fun i => ?_)
    have hle : coordSpace (A := A) (i + n) ≤ ⨆ j ≥ n, coordSpace j :=
      le_iSup_of_le (i + n) (le_iSup_of_le (by omega) (le_refl _))
    have heval : @Measurable (Trajectory A) A (coordSpace (A := A) (i + n)) inferInstance
        (fun x => x (i + n)) := by
      intro u hu
      exact ⟨u, hu, rfl⟩
    have hlift : @Measurable (Trajectory A) A (⨆ j ≥ n, coordSpace (A := A) j) inferInstance
        (fun x => x (i + n)) := by
      intro u hu
      exact hle _ (heval hu)
    simpa only [shift_iterate_apply] using hlift
  rw [← Function.IsFixedPt.preimage_iterate hinv n]
  exact hshift ht

/-- Every strictly invariant measurable set has Bernoulli measure zero or one. -/
theorem bernoulliMeasure_invariant_eq_zero_or_one {A : Type u} [MeasurableSpace A]
    (p : PMF A) {t : Set (Trajectory A)} (ht : MeasurableSet t)
    (hinv : shift ⁻¹' t = t) :
    bernoulliMeasure p t = 0 ∨ bernoulliMeasure p t = 1 := by
  exact measure_zero_or_one_of_measurableSet_limsup_atTop
    coordSpace_le (iIndep_coordSpace p) (measurableSet_tail_of_invariant ht hinv)

/-- The Bernoulli shift is ergodic, with no nondegeneracy assumption on `p`. -/
theorem ergodic_shift_bernoulliMeasure {A : Type u} [MeasurableSpace A]
    (p : PMF A) : Ergodic shift (bernoulliMeasure p) := by
  refine ⟨measurePreserving_shift_bernoulliMeasure p, ?_⟩
  refine ⟨?_⟩
  intro t ht hinv
  rw [Filter.eventuallyConst_set]
  rcases bernoulliMeasure_invariant_eq_zero_or_one p ht hinv with hzero | hone
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hzero)
  · exact Or.inl ((mem_ae_iff_prob_eq_one ht).mpr hone)

/-- Bernoulli law on `Bool`; `true` has weight `p` and `false` weight `1-p`. -/
noncomputable def boolPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool := by
  refine PMF.ofFintype
    (fun b => if b then (p : ℝ≥0∞) else (1 - (p : ℝ≥0∞))) ?_
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  exact add_tsub_cancel_of_le (by exact_mod_cast hp)

noncomputable def boolTrajectoryMeasure (p : NNReal) (hp : p ≤ 1) :
    Measure (Trajectory Bool) :=
  bernoulliMeasure (boolPMF p hp)

@[simp] theorem boolPMF_true (p : NNReal) (hp : p ≤ 1) :
    boolPMF p hp true = (p : ℝ≥0∞) := by
  rw [boolPMF, PMF.ofFintype_apply]
  rfl

@[simp] theorem boolPMF_false (p : NNReal) (hp : p ≤ 1) :
    boolPMF p hp false = (1 - (p : ℝ≥0∞)) := by
  rw [boolPMF, PMF.ofFintype_apply]
  rfl

/-- At every time, the Boolean trajectory has collapse/True weight exactly `p`. -/
theorem boolTrajectoryMeasure_coordinate_true (p : NNReal) (hp : p ≤ 1) (n : ℕ) :
    boolTrajectoryMeasure p hp {x | x n = true} = (p : ℝ≥0∞) := by
  unfold boolTrajectoryMeasure
  rw [bernoulliMeasure_coordinate_eq, boolPMF_true]

instance (p : NNReal) (hp : p ≤ 1) : IsProbabilityMeasure (boolTrajectoryMeasure p hp) := by
  unfold boolTrajectoryMeasure
  infer_instance

theorem measurePreserving_shift_boolTrajectoryMeasure (p : NNReal) (hp : p ≤ 1) :
    MeasurePreserving shift (boolTrajectoryMeasure p hp) (boolTrajectoryMeasure p hp) := by
  exact measurePreserving_shift_bernoulliMeasure (boolPMF p hp)

theorem ergodic_shift_boolTrajectoryMeasure (p : NNReal) (hp : p ≤ 1) :
    Ergodic shift (boolTrajectoryMeasure p hp) := by
  exact ergodic_shift_bernoulliMeasure (boolPMF p hp)

theorem boolTrajectoryMeasure_fullSupport {p : NNReal} (hp : p ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) : FullSupport (boolTrajectoryMeasure p hp) := by
  apply bernoulliMeasure_fullSupport
  intro b
  rw [boolPMF, PMF.ofFintype_apply]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact_mod_cast (tsub_pos_of_lt hp1)
  · exact_mod_cast hp0

#print axioms measurable_shift
#print axioms bernoulliMeasure_coordinate_eq
#print axioms map_projectTrajectory_bernoulliMeasure
#print axioms ergodic_shift_boolTrajectoryMeasure
#print axioms boolTrajectoryMeasure_coordinate_true
#print axioms measurableSet_cylinder
#print axioms bernoulliMeasure_cylinder
#print axioms bernoulliMeasure_fullSupport
#print axioms measurePreserving_shift_bernoulliMeasure
#print axioms measurableSet_tail_of_invariant
#print axioms ergodic_shift_bernoulliMeasure
#print axioms boolTrajectoryMeasure_fullSupport

end ForcingErgodicHL

/-!
# Quantitative frequencies on symbolic trajectories

This module contains the part of the ergodic Hamkins--Löwe programme which can
be proved with the ergodic infrastructure currently available in Mathlib.  In
particular, the Bernoulli frequency theorem uses Etemadi's strong law of large
numbers, rather than presupposing a pointwise ergodic theorem.

The main results are:
* elementary bounds and uniqueness for Cesàro frequencies;
* eventual-constant (in particular, asymptotic-button) frequencies;
* the identification of a trajectory frequency with a `birkhoffAverage`;
* almost-sure frequency `p` of `true` in the iid Bernoulli product measure.
-/

namespace ForcingErgodicFrequency

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped unitInterval

universe u

/-- The real-valued truth indicator of a predicate. -/
noncomputable def truthIndicator {α : Type u} (φ : α → Prop) (a : α) : ℝ := by
  classical
  exact if φ a then 1 else 0

/-- The Cesàro frequency of a predicate on the first `n` coordinates. -/
noncomputable def prefixFreq {α : Type u} (φ : α → Prop) (ω : ℕ → α) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, truthIndicator φ (ω k)

/-- `HasFrequency φ ω ℓ` says that the finite-prefix frequencies tend to `ℓ`. -/
def HasFrequency {α : Type u} (φ : α → Prop) (ω : ℕ → α) (ℓ : ℝ) : Prop :=
  Tendsto (fun n => prefixFreq φ ω n) atTop (𝓝 ℓ)

/-- An asymptotic button is true eventually along every trajectory. -/
def IsAsymptoticButton {α : Type u} (φ : α → Prop) : Prop :=
  ∀ ω : ℕ → α, ∃ N : ℕ, ∀ n ≥ N, φ (ω n)

lemma prefixFreq_nonneg {α : Type u} (φ : α → Prop) (ω : ℕ → α) (n : ℕ) :
    0 ≤ prefixFreq φ ω n := by
  classical
  unfold prefixFreq truthIndicator
  positivity

lemma prefixFreq_le_one {α : Type u} (φ : α → Prop) (ω : ℕ → α) (n : ℕ) :
    prefixFreq φ ω n ≤ 1 := by
  classical
  by_cases hn : n = 0
  · simp [prefixFreq, hn]
  have hsum : (∑ k ∈ range n, truthIndicator φ (ω k)) ≤ n := by
    calc
      (∑ k ∈ range n, truthIndicator φ (ω k)) ≤ ∑ _k ∈ range n, (1 : ℝ) := by
        apply sum_le_sum
        intro k _hk
        unfold truthIndicator
        split_ifs <;> norm_num
      _ = n := by simp
  calc
    prefixFreq φ ω n ≤ (n : ℝ)⁻¹ * n := by
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 1 := by
      rw [inv_mul_cancel₀]
      exact_mod_cast hn

lemma prefixFreq_of_always_true {α : Type u} (φ : α → Prop) (ω : ℕ → α)
    (h : ∀ k, φ (ω k)) {n : ℕ} (hn : 0 < n) : prefixFreq φ ω n = 1 := by
  classical
  simp [prefixFreq, truthIndicator, h, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]

lemma prefixFreq_of_always_false {α : Type u} (φ : α → Prop) (ω : ℕ → α)
    (h : ∀ k, ¬φ (ω k)) (n : ℕ) : prefixFreq φ ω n = 0 := by
  classical
  simp [prefixFreq, truthIndicator, h]

/-- A Cesàro average of an eventually constant real sequence converges to that constant. -/
lemma tendsto_cesaro_of_eventuallyEq {a : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, a n = c) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, a k) atTop (𝓝 c) := by
  have heq : a =ᶠ[atTop] fun _ => c := h
  have ha : Tendsto a atTop (𝓝 c) := Tendsto.congr' heq.symm tendsto_const_nhds
  exact ha.cesaro

lemma hasFrequency_of_eventually {α : Type u} (φ : α → Prop) (ω : ℕ → α) {c : ℝ}
    (h : ∀ᶠ n in atTop, truthIndicator φ (ω n) = c) : HasFrequency φ ω c := by
  exact tendsto_cesaro_of_eventuallyEq h

lemma hasFrequency_of_eventually_true {α : Type u} (φ : α → Prop) (ω : ℕ → α)
    (h : ∀ᶠ n in atTop, φ (ω n)) : HasFrequency φ ω 1 := by
  classical
  apply hasFrequency_of_eventually
  filter_upwards [h] with n hn
  simp [truthIndicator, hn]

lemma hasFrequency_of_eventually_false {α : Type u} (φ : α → Prop) (ω : ℕ → α)
    (h : ∀ᶠ n in atTop, ¬φ (ω n)) : HasFrequency φ ω 0 := by
  classical
  apply hasFrequency_of_eventually
  filter_upwards [h] with n hn
  simp [truthIndicator, hn]

/-- Every asymptotic button has frequency one on every trajectory. -/
theorem asymptotic_button_frequency {α : Type u} {φ : α → Prop}
    (hBtn : IsAsymptoticButton φ) (ω : ℕ → α) : HasFrequency φ ω 1 := by
  obtain ⟨N, hN⟩ := hBtn ω
  apply hasFrequency_of_eventually_true
  exact eventually_atTop.mpr ⟨N, hN⟩

/-- The frequency-one conclusion is independent of the ambient probability measure. -/
theorem asymptotic_button_frequency_independent {α : Type u} {φ : α → Prop}
    (hBtn : IsAsymptoticButton φ) {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) (read₁ read₂ : Ω → ℕ → α) :
    (∀ᵐ x ∂μ₁, HasFrequency φ (read₁ x) 1) ∧
      (∀ᵐ x ∂μ₂, HasFrequency φ (read₂ x) 1) := by
  exact ⟨Filter.Eventually.of_forall (fun x => asymptotic_button_frequency hBtn (read₁ x)),
    Filter.Eventually.of_forall (fun x => asymptotic_button_frequency hBtn (read₂ x))⟩

/-- Eventual truth on the trajectories selected by `read`; this matches the
original forcing-trajectory hypothesis when `read = Subtype.val`. -/
def IsAsymptoticButtonOn {α : Type u} {Ω : Type*} (read : Ω → ℕ → α) (φ : α → Prop) : Prop :=
  ∀ x, ∃ N : ℕ, ∀ n ≥ N, φ (read x n)

lemma asymptotic_button_frequency_on {α : Type u} {Ω : Type*} (read : Ω → ℕ → α)
    {φ : α → Prop} (hBtn : IsAsymptoticButtonOn read φ) (x : Ω) :
    HasFrequency φ (read x) 1 := by
  obtain ⟨N, hN⟩ := hBtn x
  apply hasFrequency_of_eventually_true
  exact eventually_atTop.mpr ⟨N, hN⟩

/-- Exact measure-independence theorem for asymptotic buttons on an arbitrary
trajectory subtype, with no support, invariance, or ergodicity hypotheses. -/
theorem asymptotic_button_frequency_independent_on {α : Type u} {Ω : Type*}
    [MeasurableSpace Ω] (read : Ω → ℕ → α) {φ : α → Prop}
    (hBtn : IsAsymptoticButtonOn read φ) (μ₁ μ₂ : Measure Ω) :
    (∀ᵐ x ∂μ₁, HasFrequency φ (read x) 1) ∧
      (∀ᵐ x ∂μ₂, HasFrequency φ (read x) 1) := by
  exact ⟨Filter.Eventually.of_forall (asymptotic_button_frequency_on read hBtn),
    Filter.Eventually.of_forall (asymptotic_button_frequency_on read hBtn)⟩

/-- Two almost-everywhere limits of the same frequency are equal. -/
theorem ae_limit_frequency_unique {α : Type u} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : α → Prop) (read : Ω → ℕ → α)
    {ℓ₁ ℓ₂ : ℝ} (h₁ : ∀ᵐ x ∂μ, HasFrequency φ (read x) ℓ₁)
    (h₂ : ∀ᵐ x ∂μ, HasFrequency φ (read x) ℓ₂) : ℓ₁ = ℓ₂ := by
  obtain ⟨x, hx⟩ := (h₁.and h₂).exists
  exact tendsto_nhds_unique hx.1 hx.2

/-- Any almost-everywhere frequency lies between zero and one. -/
theorem ae_limit_frequency_bounds {α : Type u} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : α → Prop) (read : Ω → ℕ → α)
    {ℓ : ℝ} (h : ∀ᵐ x ∂μ, HasFrequency φ (read x) ℓ) : 0 ≤ ℓ ∧ ℓ ≤ 1 := by
  obtain ⟨x, hx⟩ := h.exists
  exact ⟨ge_of_tendsto hx (Filter.Eventually.of_forall (prefixFreq_nonneg φ (read x))),
    le_of_tendsto hx (Filter.Eventually.of_forall (prefixFreq_le_one φ (read x)))⟩

/-- The one-sided shift on symbolic trajectories. -/
def shift {α : Type u} (ω : ℕ → α) : ℕ → α := fun n => ω (n + 1)

@[simp] lemma shift_apply {α : Type u} (ω : ℕ → α) (n : ℕ) : shift ω n = ω (n + 1) := rfl

lemma shift_iterate_apply {α : Type u} (ω : ℕ → α) (n k : ℕ) :
    (shift^[n] ω) k = ω (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (shift^[n] ω) (k + 1) = ω (k + (n + 1))
      calc
        (shift^[n] ω) (k + 1) = ω ((k + 1) + n) := ih (k + 1)
        _ = ω (k + (n + 1)) := by congr 1; omega

/-- Prefix frequency is exactly the Birkhoff average of the coordinate-zero observable. -/
lemma prefixFreq_eq_birkhoffAverage {α : Type u} (φ : α → Prop) (ω : ℕ → α) (n : ℕ) :
    prefixFreq φ ω n = birkhoffAverage ℝ shift
      (fun ξ : ℕ → α => truthIndicator φ (ξ 0)) n ω := by
  unfold prefixFreq birkhoffAverage birkhoffSum
  simp only [smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro k _hk
  simp [shift_iterate_apply]

lemma hasFrequency_iff_birkhoffAverage {α : Type u} (φ : α → Prop) (ω : ℕ → α) (ℓ : ℝ) :
    HasFrequency φ ω ℓ ↔ Tendsto (fun n => birkhoffAverage ℝ shift
      (fun ξ : ℕ → α => truthIndicator φ (ξ 0)) n ω) atTop (𝓝 ℓ) := by
  simp only [HasFrequency, prefixFreq_eq_birkhoffAverage]

/-- The exact reduction of frequency existence to a pointwise Birkhoff hypothesis.
This is intentionally a conditional interface, not a claim that Mathlib currently
provides the pointwise ergodic theorem. -/
theorem ae_limit_frequency_exists_of_birkhoff {α : Type u} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : α → Prop) (read : Ω → ℕ → α)
    (hB : ∃ ℓ : ℝ, ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ shift
      (fun ξ : ℕ → α => truthIndicator φ (ξ 0)) n (read x)) atTop (𝓝 ℓ)) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ ∀ᵐ x ∂μ, HasFrequency φ (read x) ℓ := by
  obtain ⟨ℓ, hℓ⟩ := hB
  have hfreq : ∀ᵐ x ∂μ, HasFrequency φ (read x) ℓ := by
    filter_upwards [hℓ] with x hx
    exact (hasFrequency_iff_birkhoffAverage φ (read x) ℓ).mpr hx
  exact ⟨ℓ, (ae_limit_frequency_bounds μ φ read hfreq).1,
    (ae_limit_frequency_bounds μ φ read hfreq).2, hfreq⟩

section IidFrequency

variable {α : Type u} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

lemma integral_truthIndicator (ν : Measure α) (φ : α → Prop) :
    (∫ a, truthIndicator φ a ∂ν) = ν.real {a | φ a} := by
  have hset : MeasurableSet {a | φ a} := (Set.to_countable _).measurableSet
  rw [← integral_indicator_one hset]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  classical
  by_cases h : φ a <;> simp [truthIndicator, Set.indicator, h]

/-- The product measure making all coordinates independent with law `ν`. -/
noncomputable def iidTrajectories (ν : Measure α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure α) [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidTrajectories ν) := by
  unfold iidTrajectories
  infer_instance

/-- The truth indicator of `φ` evaluated at the `i`-th coordinate. -/
noncomputable def coordinateRV (φ : α → Prop) (i : ℕ) (ω : ℕ → α) : ℝ := truthIndicator φ (ω i)

lemma measurable_truthIndicator (φ : α → Prop) : Measurable (truthIndicator φ) :=
  measurable_of_countable _

lemma measurable_coordinateRV (φ : α → Prop) (i : ℕ) : Measurable (coordinateRV φ i) := by
  change Measurable (fun ω : ℕ → α => truthIndicator φ (ω i))
  exact (measurable_truthIndicator φ).comp (measurable_pi_apply i)

lemma integrable_coordinateRV (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) (i : ℕ) :
    Integrable (coordinateRV φ i) (iidTrajectories ν) := by
  apply Integrable.of_bound (measurable_coordinateRV φ i).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro ω
  change ‖truthIndicator φ (ω i)‖ ≤ 1
  classical
  by_cases h : φ (ω i) <;> simp [truthIndicator, h]

lemma pairwise_independent_coordinates (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) :
    Pairwise (fun i j : ℕ => IndepFun (coordinateRV φ i) (coordinateRV φ j)
      (iidTrajectories ν)) := by
  intro i j hij
  exact (iIndepFun_infinitePi (P := fun _ : ℕ => ν)
    (X := fun _ a => truthIndicator φ a) (fun _ => measurable_truthIndicator φ)).indepFun hij

lemma identDistrib_coordinates (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) (i : ℕ) :
    IdentDistrib (coordinateRV φ i) (coordinateRV φ 0) (iidTrajectories ν) (iidTrajectories ν) := by
  refine ⟨(measurable_coordinateRV φ i).aemeasurable,
    (measurable_coordinateRV φ 0).aemeasurable, ?_⟩
  have heval (j : ℕ) : Measure.map (fun ω : ℕ → α => ω j) (iidTrajectories ν) = ν :=
    Measure.infinitePi_map_eval _ _
  change Measure.map (fun ω : ℕ → α => truthIndicator φ (ω i)) (iidTrajectories ν) =
    Measure.map (fun ω : ℕ → α => truthIndicator φ (ω 0)) (iidTrajectories ν)
  calc
    Measure.map (fun ω : ℕ → α => truthIndicator φ (ω i)) (iidTrajectories ν) =
        Measure.map (truthIndicator φ) (Measure.map (fun ω : ℕ → α => ω i)
          (iidTrajectories ν)) := by
      rw [Measure.map_map (measurable_truthIndicator φ) (measurable_pi_apply i)]
      rfl
    _ = Measure.map (truthIndicator φ) ν := by rw [heval]
    _ = Measure.map (truthIndicator φ) (Measure.map (fun ω : ℕ → α => ω 0)
          (iidTrajectories ν)) := by rw [heval]
    _ = Measure.map (fun ω : ℕ → α => truthIndicator φ (ω 0)) (iidTrajectories ν) := by
      rw [Measure.map_map (measurable_truthIndicator φ) (measurable_pi_apply 0)]
      rfl

lemma integral_coordinateRV_zero (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) :
    (∫ ω, coordinateRV φ 0 ω ∂iidTrajectories ν) = ∫ a, truthIndicator φ a ∂ν := by
  change (∫ ω : ℕ → α, truthIndicator φ (ω 0) ∂iidTrajectories ν) =
    ∫ a, truthIndicator φ a ∂ν
  calc
    (∫ ω : ℕ → α, truthIndicator φ (ω 0) ∂iidTrajectories ν) =
        ∫ a, truthIndicator φ a ∂Measure.map (fun ω : ℕ → α => ω 0)
          (iidTrajectories ν) := by
      symm
      exact integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_truthIndicator φ).aestronglyMeasurable
    _ = ∫ a, truthIndicator φ a ∂ν := by
      have heval : Measure.map (fun ω : ℕ → α => ω 0) (iidTrajectories ν) = ν :=
        Measure.infinitePi_map_eval _ _
      rw [heval]

/-- Every observable on an iid symbolic trajectory has almost-sure frequency equal
to the integral of its truth indicator. -/
theorem iid_frequency_integral (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) :
    ∀ᵐ ω ∂iidTrajectories ν,
      HasFrequency φ ω (∫ a, truthIndicator φ a ∂ν) := by
  let X : ℕ → (ℕ → α) → ℝ := coordinateRV φ
  have hlim := strong_law_ae_real X (integrable_coordinateRV ν φ 0)
    (pairwise_independent_coordinates ν φ) (identDistrib_coordinates ν φ)
  have hint : (∫ ω, X 0 ω ∂iidTrajectories ν) = ∫ a, truthIndicator φ a ∂ν :=
    integral_coordinateRV_zero ν φ
  rw [hint] at hlim
  filter_upwards [hlim] with ω hω
  simpa [HasFrequency, prefixFreq, X, coordinateRV, div_eq_inv_mul] using hω

/-- The same frequency theorem with its limit expressed as the real measure of the event. -/
theorem iid_frequency_measureReal (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) :
    ∀ᵐ ω ∂iidTrajectories ν, HasFrequency φ ω (ν.real {a | φ a}) := by
  rw [← integral_truthIndicator]
  exact iid_frequency_integral ν φ

/-- Existence, bounds, and the explicit value of the limit frequency for every
observable on a countable discrete alphabet under an iid product measure. -/
theorem ae_limit_frequency_exists_iid (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → Prop) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ ∀ᵐ ω ∂iidTrajectories ν, HasFrequency φ ω ℓ := by
  let ℓ : ℝ := ∫ a, truthIndicator φ a ∂ν
  have hfreq : ∀ᵐ ω ∂iidTrajectories ν, HasFrequency φ ω ℓ := iid_frequency_integral ν φ
  have hb := ae_limit_frequency_bounds (iidTrajectories ν) φ id hfreq
  exact ⟨ℓ, hb.1, hb.2, hfreq⟩

end IidFrequency

/-- The real-valued indicator of a Boolean outcome. -/
def boolIndicator (b : Bool) : ℝ := bif b then 1 else 0

@[simp] lemma boolIndicator_true : boolIndicator true = 1 := rfl
@[simp] lemma boolIndicator_false : boolIndicator false = 0 := rfl

lemma measurable_boolIndicator : Measurable boolIndicator := measurable_of_countable _

/-- The real indicator of the `i`-th Boolean coordinate. -/
def coordinateBoolRV (i : ℕ) (ω : ℕ → Bool) : ℝ := boolIndicator (ω i)

lemma measurable_coordinateBoolRV (i : ℕ) : Measurable (coordinateBoolRV i) := by
  change Measurable (fun ω : ℕ → Bool => boolIndicator (ω i))
  exact measurable_boolIndicator.comp (measurable_pi_apply i)

/-- The iid Bernoulli product measure on one-sided Boolean trajectories. -/
noncomputable def bernoulliTrajectories (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => Ber(true, false, p))

instance (p : I) : IsProbabilityMeasure (bernoulliTrajectories p) := by
  unfold bernoulliTrajectories
  infer_instance

lemma integrable_boolIndicator_coordinate (p : I) (i : ℕ) :
    Integrable (coordinateBoolRV i) (bernoulliTrajectories p) := by
  apply Integrable.of_bound (measurable_coordinateBoolRV i).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro ω
  change ‖boolIndicator (ω i)‖ ≤ 1
  cases h : ω i <;> simp [boolIndicator]

lemma pairwise_independent_boolIndicator_coordinates (p : I) :
    Pairwise (fun i j : ℕ =>
      IndepFun (coordinateBoolRV i) (coordinateBoolRV j) (bernoulliTrajectories p)) := by
  intro i j hij
  exact (iIndepFun_infinitePi (P := fun _ : ℕ => Ber(true, false, p))
    (X := fun _ b => boolIndicator b) (fun _ => measurable_boolIndicator)).indepFun hij

lemma identDistrib_boolIndicator_coordinates (p : I) (i : ℕ) :
    IdentDistrib (coordinateBoolRV i) (coordinateBoolRV 0)
      (bernoulliTrajectories p) (bernoulliTrajectories p) := by
  refine ⟨(measurable_coordinateBoolRV i).aemeasurable,
    (measurable_coordinateBoolRV 0).aemeasurable, ?_⟩
  have heval (j : ℕ) : Measure.map (fun ω : ℕ → Bool => ω j) (bernoulliTrajectories p) =
      Ber(true, false, p) := Measure.infinitePi_map_eval _ _
  change Measure.map (fun ω : ℕ → Bool => boolIndicator (ω i)) (bernoulliTrajectories p) =
    Measure.map (fun ω : ℕ → Bool => boolIndicator (ω 0)) (bernoulliTrajectories p)
  calc
    Measure.map (fun ω : ℕ → Bool => boolIndicator (ω i)) (bernoulliTrajectories p) =
        Measure.map boolIndicator (Measure.map (fun ω : ℕ → Bool => ω i)
          (bernoulliTrajectories p)) := by
      rw [Measure.map_map measurable_boolIndicator (measurable_pi_apply i)]
      rfl
    _ = Measure.map boolIndicator Ber(true, false, p) := by rw [heval]
    _ = Measure.map boolIndicator (Measure.map (fun ω : ℕ → Bool => ω 0)
          (bernoulliTrajectories p)) := by rw [heval]
    _ = Measure.map (fun ω : ℕ → Bool => boolIndicator (ω 0))
          (bernoulliTrajectories p) := by
      rw [Measure.map_map measurable_boolIndicator (measurable_pi_apply 0)]
      rfl

lemma integral_boolIndicator_coordinate (p : I) (i : ℕ) :
    (∫ ω, coordinateBoolRV i ω ∂bernoulliTrajectories p) = (p : ℝ) := by
  have heval : Measure.map (fun ω : ℕ → Bool => ω i) (bernoulliTrajectories p) =
      Ber(true, false, p) := Measure.infinitePi_map_eval _ _
  change (∫ ω : ℕ → Bool, boolIndicator (ω i) ∂bernoulliTrajectories p) = (p : ℝ)
  calc
    (∫ ω : ℕ → Bool, boolIndicator (ω i) ∂bernoulliTrajectories p) =
        ∫ b, boolIndicator b ∂Measure.map (fun ω : ℕ → Bool => ω i)
          (bernoulliTrajectories p) := by
      symm
      exact integral_map (measurable_pi_apply i).aemeasurable
        measurable_boolIndicator.aestronglyMeasurable
    _ = ∫ b, boolIndicator b ∂Ber(true, false, p) := by rw [heval]
    _ = (p : ℝ) := by
      rw [integral_bernoulliMeasure]
      simp

/-- **Bernoulli quantitative invariance.**  In the iid product with success
probability `p`, the asymptotic frequency of `true` is almost surely `p`.
The proof uses the strong law of large numbers; no pointwise Birkhoff theorem is assumed. -/
theorem bernoulli_true_frequency (p : I) :
    ∀ᵐ ω ∂bernoulliTrajectories p, HasFrequency (fun b : Bool => b = true) ω (p : ℝ) := by
  let X : ℕ → (ℕ → Bool) → ℝ := coordinateBoolRV
  have hlim := strong_law_ae_real X (integrable_boolIndicator_coordinate p 0)
    (pairwise_independent_boolIndicator_coordinates p)
    (identDistrib_boolIndicator_coordinates p)
  have hint : (∫ ω, X 0 ω ∂bernoulliTrajectories p) = (p : ℝ) :=
    integral_boolIndicator_coordinate p 0
  rw [hint] at hlim
  filter_upwards [hlim] with ω hω
  have hfun : (fun n => prefixFreq (fun b : Bool => b = true) ω n) =
      (fun n : ℕ => (∑ i ∈ range n, X i ω) / n) := by
    funext n
    rw [prefixFreq]
    simp only [div_eq_inv_mul]
    congr 1
    apply sum_congr rfl
    intro k _hk
    cases h : ω k <;> simp [truthIndicator, X, coordinateBoolRV, boolIndicator, h]
  change Tendsto (fun n => prefixFreq (fun b : Bool => b = true) ω n) atTop (𝓝 (p : ℝ))
  rw [hfun]
  exact hω

/-- Real-parameter form of `bernoulli_true_frequency`, for `0 < p < 1`. -/
theorem bernoulli_true_frequency_of_real {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      ∀ᵐ ω ∂μ, HasFrequency (fun b : Bool => b = true) ω p := by
  let q : I := ⟨p, ⟨le_of_lt hp0, le_of_lt hp1⟩⟩
  refine ⟨bernoulliTrajectories q, inferInstance, ?_⟩
  simpa [q] using bernoulli_true_frequency q

#print axioms asymptotic_button_frequency
#print axioms asymptotic_button_frequency_independent
#print axioms asymptotic_button_frequency_independent_on
#print axioms ae_limit_frequency_unique
#print axioms ae_limit_frequency_bounds
#print axioms prefixFreq_eq_birkhoffAverage
#print axioms ae_limit_frequency_exists_of_birkhoff
#print axioms iid_frequency_integral
#print axioms iid_frequency_measureReal
#print axioms ae_limit_frequency_exists_iid
#print axioms bernoulli_true_frequency
#print axioms bernoulli_true_frequency_of_real

end ForcingErgodicFrequency

/-!
# Checked adapter between the symbolic Bernoulli layer and frequency estimates

`Integration.ForcingErgodicHL` is a byte-identical copy of the module supplied by
member m6; `Integration.ForcingErgodicFrequency` is the frequency module supplied
by member m3.  This file proves the interface theorem without changing either source.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ForcingErgodicFrequency.Integration

open ForcingErgodicHL ForcingErgodicFrequency

/-- The marginal probability of `true` in m6's Boolean PMF, as a real number. -/
lemma boolPMF_toMeasure_real_true (p : NNReal) (hp : p ≤ 1) :
    (boolPMF p hp).toMeasure.real {b : Bool | b = true} = (p : ℝ) := by
  have hset : {b : Bool | b = true} = {true} := by
    ext b
    cases b <;> simp
  rw [measureReal_def, hset,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), boolPMF_true]
  simp

/-- m6's Bernoulli trajectory measure is the iid product used by the frequency theorem. -/
lemma boolTrajectoryMeasure_eq_iid (p : NNReal) (hp : p ≤ 1) :
    boolTrajectoryMeasure p hp = iidTrajectories (boolPMF p hp).toMeasure := rfl

/-- Quantitative frequency theorem on m6's concrete Bernoulli trajectory measure. -/
theorem boolTrajectoryMeasure_true_frequency (p : NNReal) (hp : p ≤ 1) :
    ∀ᵐ ω ∂boolTrajectoryMeasure p hp,
      HasFrequency (fun b : Bool => b = true) ω (p : ℝ) := by
  rw [boolTrajectoryMeasure_eq_iid]
  have h := iid_frequency_measureReal (boolPMF p hp).toMeasure (fun b : Bool => b = true)
  simpa only [boolPMF_toMeasure_real_true] using h

/-- Transport of the quantitative frequency theorem along a measurable symbolic
projection.  This is the interface needed by a future forcing/CH encoding:
the pushforward of the trajectory measure must be the explicit Bernoulli law. -/
theorem ae_frequency_of_map_projectTrajectory {M : Type*} [MeasurableSpace M]
    (μ : Measure (ℕ → M)) (π : M → Bool) (hπ : Measurable π) (p : NNReal) (hp : p ≤ 1)
    (hmap : μ.map (projectTrajectory π) = boolTrajectoryMeasure p hp) :
    ∀ᵐ ω ∂μ, HasFrequency (fun m => π m = true) ω (p : ℝ) := by
  have h := boolTrajectoryMeasure_true_frequency p hp
  rw [← hmap] at h
  have h' := ae_of_ae_map (measurable_projectTrajectory hπ).aemeasurable h
  filter_upwards [h'] with ω hω
  have hfun : (fun n => prefixFreq (fun m => π m = true) ω n) =
      (fun n => prefixFreq (fun b : Bool => b = true) (projectTrajectory π ω) n) := by
    funext n
    unfold prefixFreq
    congr 1
  change Tendsto (fun n => prefixFreq (fun m => π m = true) ω n) atTop (nhds (p : ℝ))
  rw [hfun]
  exact hω

/-- Full nondegenerate symbolic-switch theorem: positive and finite weights give a
probability measure with full support on symbolic cylinders, an ergodic shift, and
almost-sure limiting frequency `p` of `true`. -/
theorem pure_switch_weight_dependence_bool {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      ForcingErgodicHL.FullSupport μ ∧
      MeasurePreserving ForcingErgodicHL.shift μ μ ∧
      Ergodic ForcingErgodicHL.shift μ ∧
      ∀ᵐ ω ∂μ, HasFrequency (fun b : Bool => b = true) ω p := by
  let q : NNReal := ⟨p, hp0.le⟩
  have hq0 : 0 < q := hp0
  have hq1 : q < 1 := by exact_mod_cast hp1
  have hq : q ≤ 1 := hq1.le
  refine ⟨boolTrajectoryMeasure q hq, inferInstance,
    boolTrajectoryMeasure_fullSupport hq hq0 hq1,
    measurePreserving_shift_boolTrajectoryMeasure q hq,
    ergodic_shift_boolTrajectoryMeasure q hq, ?_⟩
  have h := boolTrajectoryMeasure_true_frequency q hq
  have hqreal : (q : ℝ) = p := rfl
  rw [← hqreal]
  exact h

#print axioms boolPMF_toMeasure_real_true
#print axioms boolTrajectoryMeasure_true_frequency
#print axioms ae_frequency_of_map_projectTrajectory
#print axioms pure_switch_weight_dependence_bool

end ForcingErgodicFrequency.Integration
