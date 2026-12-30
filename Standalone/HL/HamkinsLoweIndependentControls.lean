/-
Copyright (c) 2026.
Released under Apache 2.0 license.
-/
module

public import Standalone.HL.HamkinsLoweModal
import all Standalone.HL.HamkinsLoweModal
public import Mathlib.Tactic

set_option warningAsError true

/-!
# Independent controls and Jankov--Fine simulation

This additive module isolates the purely modal part of Lemmas 6.4 and 7.1 of
Hamkins--Löwe, *The modal logic of forcing*.  A pressed button is represented by
`□b`, as in the pattern formulas `Θ` of the paper.  The independence clause is
semantic and quantifies over every complete finite button/switch pattern.

The simulation theorem is proved for an arbitrary finite source frame carrying
Jankov--Fine labels.  No pre-lattice assumption is hidden in this lemma.  The
construction of such labels from independent controls requires the additional
finite pre-lattice hypothesis; it is not inferred from directedness alone.
-/

public section

namespace HamkinsLoweModal.IndependentControls

open HamkinsLoweModal

universe u v

/-! ## Classical satisfaction for the defined connectives -/

public theorem satisfies_top {W α : Type u} (F : ModalFrame W α) (w : W) :
    Satisfies F w (ModalFormula.top : ModalFormula α) := by
  intro h
  exact h

public theorem satisfies_neg_iff {W α : Type u} (F : ModalFrame W α) (w : W)
    (φ : ModalFormula α) :
    Satisfies F w (ModalFormula.neg φ) ↔ ¬ Satisfies F w φ := by
  rfl

public theorem satisfies_and_iff {W α : Type u} (F : ModalFrame W α) (w : W)
    (φ ψ : ModalFormula α) :
    Satisfies F w (ModalFormula.and φ ψ) ↔
      Satisfies F w φ ∧ Satisfies F w ψ := by
  classical
  unfold ModalFormula.and ModalFormula.neg
  simp only [Satisfies]
  constructor
  · intro h
    by_contra hn
    exact h (fun hφ hψ => hn ⟨hφ, hψ⟩)
  · rintro ⟨hφ, hψ⟩ h
    exact h hφ hψ

public theorem satisfies_or_iff {W α : Type u} (F : ModalFrame W α) (w : W)
    (φ ψ : ModalFormula α) :
    Satisfies F w (ModalFormula.or φ ψ) ↔
      Satisfies F w φ ∨ Satisfies F w ψ := by
  classical
  unfold ModalFormula.or ModalFormula.neg
  simp only [Satisfies]
  constructor
  · intro h
    by_cases hφ : Satisfies F w φ
    · exact Or.inl hφ
    · exact Or.inr (h hφ)
  · rintro (hφ | hψ) hnφ
    · exact (hnφ hφ).elim
    · exact hψ

/-! ## Finite Boolean combinations -/

/-- Disjunction of a list, with `⊥` for the empty list. -/
public def listDisj {α : Type u} : List (ModalFormula α) → ModalFormula α
  | [] => .bot
  | φ :: L => ModalFormula.or φ (listDisj L)

public theorem satisfies_listConj {W α : Type u} (F : ModalFrame W α) (w : W) :
    ∀ L : List (ModalFormula α),
      Satisfies F w (listConj L) ↔ ∀ φ ∈ L, Satisfies F w φ
  | [] => by
      constructor
      · intro _ φ hφ
        simp at hφ
      · intro _
        exact satisfies_top F w
  | φ :: L => by
      rw [listConj, satisfies_and_iff, satisfies_listConj F w L]
      constructor
      · rintro ⟨hφ, hL⟩ ψ hψ
        rcases List.mem_cons.mp hψ with rfl | hψ
        · exact hφ
        · exact hL ψ hψ
      · intro h
        exact ⟨h φ (by simp), fun ψ hψ => h ψ (by simp [hψ])⟩

public theorem satisfies_listDisj {W α : Type u} (F : ModalFrame W α) (w : W) :
    ∀ L : List (ModalFormula α),
      Satisfies F w (listDisj L) ↔ ∃ φ ∈ L, Satisfies F w φ
  | [] => by
      constructor
      · intro h
        exact h.elim
      · rintro ⟨φ, hφ, -⟩
        simp at hφ
  | φ :: L => by
      rw [listDisj, satisfies_or_iff, satisfies_listDisj F w L]
      constructor
      · rintro (hφ | ⟨ψ, hψL, hψ⟩)
        · exact ⟨φ, by simp, hφ⟩
        · exact ⟨ψ, by simp [hψL], hψ⟩
      · rintro ⟨ψ, hψ, hsat⟩
        rcases List.mem_cons.mp hψ with rfl | hψL
        · exact Or.inl hsat
        · exact Or.inr ⟨ψ, hψL, hsat⟩

/-- Conjunction indexed by a finite set. -/
public noncomputable def finConjBy {ι : Type v} {α : Type u}
    (s : Finset ι) (f : ι → ModalFormula α) : ModalFormula α := by
  classical
  exact listConj (s.toList.map f)

/-- Disjunction indexed by a finite set. -/
public noncomputable def finDisjBy {ι : Type v} {α : Type u}
    (s : Finset ι) (f : ι → ModalFormula α) : ModalFormula α := by
  classical
  exact listDisj (s.toList.map f)

public theorem satisfies_finConjBy {W : Type u} {ι : Type v} {α : Type u}
    (F : ModalFrame W α) (w : W) (s : Finset ι) (f : ι → ModalFormula α) :
    Satisfies F w (finConjBy s f) ↔ ∀ i ∈ s, Satisfies F w (f i) := by
  classical
  rw [finConjBy, satisfies_listConj]
  constructor
  · intro h i hi
    exact h (f i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  · intro h φ hφ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    exact h i (Finset.mem_toList.mp hi)

public theorem satisfies_finDisjBy {W : Type u} {ι : Type v} {α : Type u}
    (F : ModalFrame W α) (w : W) (s : Finset ι) (f : ι → ModalFormula α) :
    Satisfies F w (finDisjBy s f) ↔ ∃ i ∈ s, Satisfies F w (f i) := by
  classical
  rw [finDisjBy, satisfies_listDisj]
  constructor
  · rintro ⟨φ, hφ, hsat⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    exact ⟨i, Finset.mem_toList.mp hi, hsat⟩
  · rintro ⟨i, hi, hsat⟩
    exact ⟨f i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, hsat⟩

/-! ## Complete finite control patterns -/

/-- The complete pattern of pressed (`□b`) and unpressed (`¬□b`) buttons. -/
public noncomputable def buttonPattern {ι : Type v} {α : Type u} [Fintype ι]
    (b : ι → ModalFormula α) (A : Finset ι) : ModalFormula α := by
  classical
  exact finConjBy Finset.univ (fun i =>
    if i ∈ A then ModalFormula.box (b i) else ModalFormula.neg (ModalFormula.box (b i)))

/-- The complete Boolean pattern of a finite family of switches. -/
public noncomputable def switchPattern {κ : Type v} {α : Type u} [Fintype κ]
    (s : κ → ModalFormula α) (ε : κ → Bool) : ModalFormula α :=
  finConjBy Finset.univ (fun j => if ε j = true then s j else ModalFormula.neg (s j))

/-- A complete pattern of finitely many buttons and switches. -/
public noncomputable def controlPattern {ι κ : Type v} {α : Type u}
    [Fintype ι] [Fintype κ] (b : ι → ModalFormula α) (s : κ → ModalFormula α)
    (A : Finset ι) (ε : κ → Bool) : ModalFormula α :=
  ModalFormula.and (buttonPattern b A) (switchPattern s ε)

public theorem satisfies_buttonPattern {W : Type u} {ι : Type v} {α : Type u}
    [Fintype ι] (F : ModalFrame W α) (w : W) (b : ι → ModalFormula α) (A : Finset ι) :
    Satisfies F w (buttonPattern b A) ↔
      ∀ i, (i ∈ A → Satisfies F w (ModalFormula.box (b i))) ∧
        (i ∉ A → ¬ Satisfies F w (ModalFormula.box (b i))) := by
  classical
  rw [buttonPattern, satisfies_finConjBy]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte] at hi
      exact ⟨fun _ => hi, fun h => (h hiA).elim⟩
    · simp only [hiA, ↓reduceIte, satisfies_neg_iff] at hi
      exact ⟨fun h => (hiA h).elim, fun _ => hi⟩
  · intro h i _
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte]
      exact (h i).1 hiA
    · simp only [hiA, ↓reduceIte, satisfies_neg_iff]
      exact (h i).2 hiA

public theorem satisfies_switchPattern {W : Type u} {κ : Type v} {α : Type u}
    [Fintype κ] (F : ModalFrame W α) (w : W) (s : κ → ModalFormula α) (ε : κ → Bool) :
    Satisfies F w (switchPattern s ε) ↔
      ∀ j, Satisfies F w (s j) ↔ ε j = true := by
  classical
  rw [switchPattern, satisfies_finConjBy]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    by_cases hε : ε j = true
    · simp only [hε, ↓reduceIte] at hj
      exact ⟨fun _ => hε, fun _ => hj⟩
    · simp only [hε] at hj
      constructor
      · intro hs
        exact (hj hs).elim
      · intro heq
        exact (hε heq).elim
  · intro h j _
    by_cases hε : ε j = true
    · simp only [hε, ↓reduceIte]
      exact (h j).mpr hε
    · simp only [hε]
      intro hs
      exact hε ((h j).mp hs)

public theorem satisfies_controlPattern {W : Type u} {ι κ : Type v} {α : Type u}
    [Fintype ι] [Fintype κ] (F : ModalFrame W α) (w : W)
    (b : ι → ModalFormula α) (s : κ → ModalFormula α) (A : Finset ι) (ε : κ → Bool) :
    Satisfies F w (controlPattern b s A ε) ↔
      (∀ i, (i ∈ A → Satisfies F w (ModalFormula.box (b i))) ∧
        (i ∉ A → ¬ Satisfies F w (ModalFormula.box (b i)))) ∧
      (∀ j, Satisfies F w (s j) ↔ ε j = true) := by
  rw [controlPattern, satisfies_and_iff, satisfies_buttonPattern, satisfies_switchPattern]

/-- The set of buttons which are pressed at a world. -/
public noncomputable def pressedButtons {W : Type u} {ι : Type v} {α : Type u}
    [Fintype ι] (F : ModalFrame W α) (b : ι → ModalFormula α) (w : W) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => Satisfies F w (ModalFormula.box (b i)))

public theorem mem_pressedButtons {W : Type u} {ι : Type v} {α : Type u}
    [Fintype ι] (F : ModalFrame W α) (b : ι → ModalFormula α) (w : W) (i : ι) :
    i ∈ pressedButtons F b w ↔ Satisfies F w (ModalFormula.box (b i)) := by
  classical
  simp [pressedButtons]

/-- A finite independent family of buttons and switches, based at `r`.

The field `realize` is the direct semantic form of Hamkins--Löwe's pattern
condition: from any world, every superset of its currently pressed buttons and
every switch assignment can be realized in one accessible world. -/
public structure IndependentControlFamilyModal {W : Type u} {α : Type u}
    (F : ModalFrame W α) (r : W) (ι κ : Type v) [Fintype ι] [Fintype κ] : Type (max u v) where
  button : ι → ModalFormula α
  switch : κ → ModalFormula α
  initially_unpressed : ∀ i, ¬ Satisfies F r (ModalFormula.box (button i))
  realize : ∀ (w : W) (A : Finset ι),
    (∀ i, Satisfies F w (ModalFormula.box (button i)) → i ∈ A) →
    ∀ ε : κ → Bool, ∃ v : W, F.R w v ∧
      Satisfies F v (controlPattern button switch A ε)

namespace IndependentControlFamilyModal

variable {W : Type u} {α : Type u} {F : ModalFrame W α} {r : W}
variable {ι κ : Type v} [Fintype ι] [Fintype κ]

/-- Realize any switch assignment while leaving the pressed-button set unchanged. -/
public theorem realize_current (C : IndependentControlFamilyModal F r ι κ)
    (w : W) (ε : κ → Bool) :
    ∃ v : W, F.R w v ∧
      Satisfies F v (controlPattern C.button C.switch (pressedButtons F C.button w) ε) := by
  apply C.realize
  intro i hi
  exact (mem_pressedButtons F C.button w i).mpr hi

/-- Every member of an independent family is a button. -/
public theorem isButton (C : IndependentControlFamilyModal F r ι κ) (i : ι) :
    IsButton F (C.button i) := by
  classical
  intro w
  apply (satisfies_dia_iff F w (ModalFormula.box (C.button i))).mpr
  let A : Finset ι := pressedButtons F C.button w ∪ {i}
  obtain ⟨v, hwv, hv⟩ := C.realize w A (by
    intro j hj
    exact Finset.mem_union_left {i} ((mem_pressedButtons F C.button w j).mpr hj))
    (fun _ => false)
  refine ⟨v, hwv, ?_⟩
  have hb := (satisfies_controlPattern F v C.button C.switch A (fun _ => false)).mp hv
  exact (hb.1 i).1 (by simp [A])

/-- Every member of an independent family is a switch. -/
public theorem isSwitch (C : IndependentControlFamilyModal F r ι κ) (j : κ) :
    IsSwitch F (C.switch j) := by
  classical
  intro w
  constructor
  · intro u hwu
    apply (satisfies_dia_iff F u (C.switch j)).mpr
    obtain ⟨v, huv, hv⟩ := C.realize_current u (fun _ => true)
    refine ⟨v, huv, ?_⟩
    have hs := (satisfies_controlPattern F v C.button C.switch
      (pressedButtons F C.button u) (fun _ => true)).mp hv
    exact (hs.2 j).mpr rfl
  · intro u hwu
    apply (satisfies_dia_iff F u (ModalFormula.neg (C.switch j))).mpr
    obtain ⟨v, huv, hv⟩ := C.realize_current u (fun _ => false)
    refine ⟨v, huv, ?_⟩
    have hs := (satisfies_controlPattern F v C.button C.switch
      (pressedButtons F C.button u) (fun _ => false)).mp hv
    intro htrue
    exact Bool.noConfusion ((hs.2 j).mp htrue)

end IndependentControlFamilyModal

/-! ## Substitution and Jankov--Fine labels -/

/-- Substitution of modal formulas for propositional atoms. -/
public def substitute {α : Type u} {β : Type v} (σ : α → ModalFormula β) :
    ModalFormula α → ModalFormula β
  | .var a => σ a
  | .bot => .bot
  | .imp φ ψ => .imp (substitute σ φ) (substitute σ ψ)
  | .box φ => .box (substitute σ φ)

/-- The Hamkins--Löwe substitution: atom `a` is the disjunction of the labels of
all source worlds at which `a` holds. -/
public noncomputable def atomSubstitution {W : Type u} {α : Type u} {β : Type v}
    [Fintype W] (F : ModalFrame W α) (p : W → ModalFormula β) (a : α) :
    ModalFormula β := by
  classical
  exact finDisjBy (Finset.univ.filter (fun w => Satisfies F w (ModalFormula.var a))) p

/-- Semantic content of the Jankov--Fine formula `δ(F)` at a target world `u`.
At every accessible world exactly one label holds, and from a world labelled
`w`, precisely the labels of the `F`-successors of `w` are possible. -/
public structure JankovFineAt {W : Type u} {α : Type u} {U : Type v} {β : Type v}
    (F : ModalFrame W α) (G : ModalFrame U β) (p : W → ModalFormula β) (u : U) : Prop where
  unique : ∀ v : U, G.R u v → ∃! w : W, Satisfies G v (p w)
  possibility : ∀ {w : W} {v : U}, G.R u v → Satisfies G v (p w) →
    ∀ z : W, Satisfies G v (ModalFormula.dia (p z)) ↔ F.R w z

namespace JankovFineAt

variable {W : Type u} {α : Type u} {U : Type v} {β : Type v}
variable {F : ModalFrame W α} {G : ModalFrame U β} {p : W → ModalFormula β} {u : U}

/-- At a world carrying exactly one label, the atom substitution has the same
truth value as the atom at the source world named by that label. -/
public theorem satisfies_atomSubstitution [Fintype W]
    (hJF : JankovFineAt F G p u) {v : U} (huv : G.R u v)
    {w : W} (hpw : Satisfies G v (p w)) (a : α) :
    Satisfies G v (atomSubstitution F p a) ↔ Satisfies F w (ModalFormula.var a) := by
  classical
  rw [atomSubstitution, satisfies_finDisjBy]
  constructor
  · rintro ⟨z, hz, hpz⟩
    obtain ⟨w', hw', hunique⟩ := hJF.unique v huv
    have hzw : z = w := hunique z hpz |>.trans (hunique w hpw).symm
    simpa [hzw] using (Finset.mem_filter.mp hz).2
  · intro ha
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩, hpw⟩

/-- Local simulation at every target world carrying a source label.  This is
the induction which makes negation and implication cases of the usual
Jankov--Fine argument fully explicit. -/
public theorem satisfies_substitute_at_label [Fintype W]
    (hGtrans : IsTransitive G) (hJF : JankovFineAt F G p u) :
    ∀ (φ : ModalFormula α) {w : W} {v : U} (_huv : G.R u v),
      Satisfies G v (p w) →
        (Satisfies G v (substitute (atomSubstitution F p) φ) ↔ Satisfies F w φ)
  | .var a, w, v, huv, hpw => hJF.satisfies_atomSubstitution huv hpw a
  | .bot, _, _, _, _ => by rfl
  | .imp φ ψ, w, v, huv, hpw => by
      change (Satisfies G v (substitute (atomSubstitution F p) φ) →
        Satisfies G v (substitute (atomSubstitution F p) ψ)) ↔
          (Satisfies F w φ → Satisfies F w ψ)
      rw [satisfies_substitute_at_label hGtrans hJF φ huv hpw,
        satisfies_substitute_at_label hGtrans hJF ψ huv hpw]
  | .box φ, w, v, huv, hpw => by
      constructor
      · intro hbox z hwz
        have hdia : Satisfies G v (ModalFormula.dia (p z)) :=
          (hJF.possibility huv hpw z).mpr hwz
        obtain ⟨t, hvt, hpt⟩ := (satisfies_dia_iff G v (p z)).mp hdia
        have hut : G.R u t := hGtrans u v t huv hvt
        exact (satisfies_substitute_at_label hGtrans hJF φ hut hpt).mp (hbox t hvt)
      · intro hsource t hvt
        obtain ⟨z, hpz, hunique⟩ := hJF.unique t (hGtrans u v t huv hvt)
        have hdia : Satisfies G v (ModalFormula.dia (p z)) :=
          (satisfies_dia_iff G v (p z)).mpr ⟨t, hvt, hpz⟩
        have hwz : F.R w z := (hJF.possibility huv hpw z).mp hdia
        exact (satisfies_substitute_at_label hGtrans hJF φ
          (hGtrans u v t huv hvt) hpz).mpr (hsource z hwz)

end JankovFineAt

/-- Jankov--Fine labels transport falsity from a finite source frame to the
pointed target model. -/
public theorem jankovFine_falsifiability {W : Type u} {α : Type u} {U : Type v}
    {β : Type v} [Fintype W] (F : ModalFrame W α) (G : ModalFrame U β)
    (p : W → ModalFormula β) (u : U) (r : W)
    (hGtrans : IsTransitive G) (hGrefl : IsReflexive G)
    (hJF : JankovFineAt F G p u) (hpr : Satisfies G u (p r))
    {φ : ModalFormula α} (hφ : ¬ Satisfies F r φ) :
    ¬ Satisfies G u (substitute (atomSubstitution F p) φ) := by
  intro hsat
  exact hφ ((hJF.satisfies_substitute_at_label hGtrans φ (hGrefl u) hpr).mp hsat)

/-- Finite-frame simulation by a Jankov--Fine labelling (the modal content of
Hamkins--Löwe Lemma 7.1). -/
public theorem finite_frame_simulation_by_jankov_fine
    {W : Type u} {α : Type u} {U : Type v} {β : Type v} [Fintype W]
    (F : ModalFrame W α) (G : ModalFrame U β) (p : W → ModalFormula β)
    (u : U) (r : W) (hG : IsS42Frame G) (hJF : JankovFineAt F G p u)
    (hpr : Satisfies G u (p r)) (φ : ModalFormula α) :
    Satisfies G u (substitute (atomSubstitution F p) φ) ↔ Satisfies F r φ :=
  hJF.satisfies_substitute_at_label hG.trans φ (hG.refl u) hpr

/-! ## Finite pre-lattices and labels built from controls -/

/-- Two worlds in the same cluster of a preorder. -/
public def SameCluster {W α : Type u} (F : ModalFrame W α) (w z : W) : Prop :=
  F.R w z ∧ F.R z w

public theorem sameCluster_refl {W α : Type u} {F : ModalFrame W α}
    (hF : IsReflexive F) (w : W) : SameCluster F w w :=
  ⟨hF w, hF w⟩

public theorem sameCluster_symm {W α : Type u} {F : ModalFrame W α} {w z : W} :
    SameCluster F w z → SameCluster F z w :=
  And.symm

public theorem sameCluster_trans {W α : Type u} {F : ModalFrame W α}
    (hF : IsTransitive F) {w x z : W} :
    SameCluster F w x → SameCluster F x z → SameCluster F w z := by
  rintro ⟨hwx, hxw⟩ ⟨hxz, hzx⟩
  exact ⟨hF w x z hwx hxz, hF z x w hzx hxw⟩

/-- A finite join operation on a preorder.  On a finite type this is the
pre-lattice hypothesis used in Hamkins--Löwe Lemmas 6.2--6.4. -/
public structure FiniteJoinPreOrder {W α : Type u} (F : ModalFrame W α) : Type u where
  join : Finset W → W
  le_join : ∀ (A : Finset W) {a : W}, a ∈ A → F.R a (join A)
  join_le : ∀ (A : Finset W) {z : W}, (∀ a ∈ A, F.R a z) → F.R (join A) z

namespace FiniteJoinPreOrder

variable {W α : Type u} {F : ModalFrame W α}

public theorem join_mono (J : FiniteJoinPreOrder F) {A B : Finset W} (hAB : A ⊆ B) :
    F.R (J.join A) (J.join B) := by
  apply J.join_le
  intro a ha
  exact J.le_join B (hAB ha)

public theorem join_singleton (J : FiniteJoinPreOrder F) (hF : IsReflexive F) (w : W) :
    SameCluster F w (J.join {w}) := by
  constructor
  · exact J.le_join {w} (Finset.mem_singleton_self w)
  · apply J.join_le
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact hF w

end FiniteJoinPreOrder

/-- Switch patterns enumerate every world of each cluster.  Such a datum exists
when the switch family is large enough; keeping it explicit separates this
finite coding fact from the modal control argument. -/
public structure ClusterSwitchCode {W α : Type u} (F : ModalFrame W α)
    (κ : Type u) [Fintype κ] : Type u where
  code : W → (κ → Bool) → W
  mem : ∀ c ε, SameCluster F c (code c ε)
  congr : ∀ {c d : W}, SameCluster F c d → ∀ ε, code c ε = code d ε
  surj : ∀ c, ∃ ε, code c ε = c

/-! ### A canonical switch code, with one switch per world -/

/-- The equivalence relation of being in the same cluster, as a setoid. -/
public def clusterSetoid {W α : Type u} (F : ModalFrame W α) (hF : IsS42Frame F) :
    Setoid W where
  r := SameCluster F
  iseqv := {
    refl := sameCluster_refl hF.refl
    symm := fun h => sameCluster_symm h
    trans := fun h₁ h₂ => sameCluster_trans hF.trans h₁ h₂ }

/-- A canonical representative of the cluster of `c`. -/
public noncomputable def clusterRep {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) (c : W) : W :=
  @Quotient.out W (clusterSetoid F hF) (@Quotient.mk'' W (clusterSetoid F hF) c)

public theorem clusterRep_mem {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) (c : W) : SameCluster F c (clusterRep F hF c) := by
  exact Quotient.exact (Quotient.out_eq
    (@Quotient.mk'' W (clusterSetoid F hF) c)).symm

public theorem clusterRep_congr {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {c d : W} (h : SameCluster F c d) :
    clusterRep F hF c = clusterRep F hF d := by
  exact congrArg (@Quotient.out W (clusterSetoid F hF)) (Quotient.sound h)

/-- The Boolean configuration having exactly the `w`-th coordinate on. -/
public noncomputable def singletonSwitch {W : Type u} (w j : W) : Bool := by
  classical
  exact decide (j = w)

public theorem singletonSwitch_injective {W : Type u} :
    Function.Injective (singletonSwitch : W → W → Bool) := by
  classical
  intro a b hab
  by_contra hne
  have h := congrFun hab a
  simp [singletonSwitch, hne] at h

/-- A global surjection from Boolean configurations to a nonempty world type. -/
public noncomputable def globalSwitchDecode {W : Type u} [Nonempty W]
    (ε : W → Bool) : W := Function.invFun singletonSwitch ε

public theorem globalSwitchDecode_surjective {W : Type u} [Nonempty W] :
    Function.Surjective (globalSwitchDecode : (W → Bool) → W) :=
  Function.invFun_surjective singletonSwitch_injective

/-- One switch per world suffices to enumerate every finite cluster. -/
public noncomputable def canonicalClusterSwitchCode {W α : Type u} [Fintype W] [Nonempty W]
    (F : ModalFrame W α) (hF : IsS42Frame F) : ClusterSwitchCode F W where
  code := by
    classical
    exact fun c ε =>
      if SameCluster F (clusterRep F hF c) (globalSwitchDecode ε) then
        globalSwitchDecode ε else clusterRep F hF c
  mem := by
    intro c ε
    by_cases h : SameCluster F (clusterRep F hF c) (globalSwitchDecode ε)
    · simp only [h, ↓reduceIte]
      exact sameCluster_trans hF.trans (clusterRep_mem F hF c) h
    · simp only [h, ↓reduceIte]
      exact clusterRep_mem F hF c
  congr := by
    intro c d h ε
    rw [clusterRep_congr F hF h]
  surj := by
    intro c
    obtain ⟨ε, hε⟩ := globalSwitchDecode_surjective c
    have hcl : SameCluster F (clusterRep F hF c) (globalSwitchDecode ε) := by
      rw [hε]
      exact sameCluster_symm (clusterRep_mem F hF c)
    refine ⟨ε, ?_⟩
    rw [if_pos hcl]
    exact hε

/-- The button part of the label of `w`: some complete button pattern whose
join lies in the cluster of `w`. -/
public noncomputable def clusterLabel {W α β : Type u} [Fintype W]
    (F : ModalFrame W α) (J : FiniteJoinPreOrder F) (b : W → ModalFormula β) (w : W) :
    ModalFormula β := by
  classical
  exact finDisjBy Finset.univ (fun A : Finset W =>
    if SameCluster F w (J.join A) then buttonPattern b A else .bot)

/-- The switch part of the label of `w`. -/
public noncomputable def switchLabel {W α β κ : Type u} [Fintype κ]
    (F : ModalFrame W α) (code : ClusterSwitchCode F κ)
    (s : κ → ModalFormula β) (w : W) : ModalFormula β := by
  classical
  exact finDisjBy Finset.univ (fun ε : κ → Bool =>
    if code.code w ε = w then switchPattern s ε else .bot)

/-- The complete Jankov--Fine label of a world of a finite pre-lattice. -/
public noncomputable def preLatticeLabel {W α β κ : Type u} [Fintype W] [Fintype κ]
    (F : ModalFrame W α) (J : FiniteJoinPreOrder F) (code : ClusterSwitchCode F κ)
    (b : W → ModalFormula β) (s : κ → ModalFormula β) (w : W) : ModalFormula β :=
  ModalFormula.and (clusterLabel F J b w) (switchLabel F code s w)

public theorem satisfies_clusterLabel {W α β : Type u} [Fintype W]
    (F : ModalFrame W α) (J : FiniteJoinPreOrder F) (b : W → ModalFormula β)
    {X : Type u} (G : ModalFrame X β) (x : X) (w : W) :
    Satisfies G x (clusterLabel F J b w) ↔
      ∃ A : Finset W, SameCluster F w (J.join A) ∧ Satisfies G x (buttonPattern b A) := by
  classical
  rw [clusterLabel, satisfies_finDisjBy]
  constructor
  · rintro ⟨A, -, hA⟩
    by_cases h : SameCluster F w (J.join A)
    · simp only [h, ↓reduceIte] at hA
      exact ⟨A, h, hA⟩
    · simp only [h, ↓reduceIte] at hA
      exact hA.elim
  · rintro ⟨A, hA, hpat⟩
    refine ⟨A, Finset.mem_univ A, ?_⟩
    simp only [hA, ↓reduceIte]
    exact hpat

public theorem satisfies_switchLabel {W α β κ : Type u} [Fintype κ]
    (F : ModalFrame W α) (code : ClusterSwitchCode F κ) (s : κ → ModalFormula β)
    {X : Type u} (G : ModalFrame X β) (x : X) (w : W) :
    Satisfies G x (switchLabel F code s w) ↔
      ∃ ε : κ → Bool, code.code w ε = w ∧ Satisfies G x (switchPattern s ε) := by
  classical
  rw [switchLabel, satisfies_finDisjBy]
  constructor
  · rintro ⟨ε, -, hε⟩
    by_cases h : code.code w ε = w
    · simp only [h, ↓reduceIte] at hε
      exact ⟨ε, h, hε⟩
    · simp only [h, ↓reduceIte] at hε
      exact hε.elim
  · rintro ⟨ε, hε, hpat⟩
    refine ⟨ε, Finset.mem_univ ε, ?_⟩
    simp only [hε, ↓reduceIte]
    exact hpat

/-- The Boolean assignment of the switches at a world. -/
public noncomputable def currentSwitches {X β κ : Type u} [Fintype κ]
    (G : ModalFrame X β) (s : κ → ModalFormula β) (x : X) : κ → Bool := by
  classical
  exact fun j => decide (Satisfies G x (s j))

public theorem currentSwitches_eq_true {X β κ : Type u} [Fintype κ]
    (G : ModalFrame X β) (s : κ → ModalFormula β) (x : X) (j : κ) :
    currentSwitches G s x j = true ↔ Satisfies G x (s j) := by
  classical
  simp [currentSwitches]

public theorem current_switchPattern {X β κ : Type u} [Fintype κ]
    (G : ModalFrame X β) (s : κ → ModalFormula β) (x : X) :
    Satisfies G x (switchPattern s (currentSwitches G s x)) := by
  classical
  apply (satisfies_switchPattern G x s (currentSwitches G s x)).mpr
  intro j
  exact (currentSwitches_eq_true G s x j).symm

public theorem eq_currentSwitches_of_pattern {X β κ : Type u} [Fintype κ]
    (G : ModalFrame X β) (s : κ → ModalFormula β) (x : X) {ε : κ → Bool}
    (h : Satisfies G x (switchPattern s ε)) : ε = currentSwitches G s x := by
  classical
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [currentSwitches_eq_true]
  exact ((satisfies_switchPattern G x s ε).mp h j).symm

public theorem current_buttonPattern {W X β : Type u} [Fintype W]
    (G : ModalFrame X β) (b : W → ModalFormula β) (x : X) :
    Satisfies G x (buttonPattern b (pressedButtons G b x)) := by
  classical
  apply (satisfies_buttonPattern G x b (pressedButtons G b x)).mpr
  intro i
  constructor
  · intro hi
    exact (mem_pressedButtons G b x i).mp hi
  · intro hi hbox
    exact hi ((mem_pressedButtons G b x i).mpr hbox)

public theorem eq_pressedButtons_of_pattern {W X β : Type u} [Fintype W]
    (G : ModalFrame X β) (b : W → ModalFormula β) (x : X) {A : Finset W}
    (h : Satisfies G x (buttonPattern b A)) : A = pressedButtons G b x := by
  classical
  apply Finset.ext
  intro i
  rw [mem_pressedButtons]
  constructor
  · intro hi
    exact ((satisfies_buttonPattern G x b A).mp h i).1 hi
  · intro hi
    by_contra hnot
    exact ((satisfies_buttonPattern G x b A).mp h i).2 hnot hi

public theorem pressedButtons_mono {W X β : Type u} [Fintype W]
    {G : ModalFrame X β} (hG : IsTransitive G) (b : W → ModalFormula β)
    {x y : X} (hxy : G.R x y) : pressedButtons G b x ⊆ pressedButtons G b y := by
  classical
  intro i hi
  apply (mem_pressedButtons G b y i).mpr
  exact box_persistent_of_transitive G hG hxy ((mem_pressedButtons G b x i).mp hi)

public theorem satisfies_clusterLabel_current {W α X β : Type u} [Fintype W]
    (F : ModalFrame W α) (J : FiniteJoinPreOrder F) (b : W → ModalFormula β)
    (G : ModalFrame X β) (x : X) (w : W) :
    Satisfies G x (clusterLabel F J b w) ↔
      SameCluster F w (J.join (pressedButtons G b x)) := by
  classical
  rw [satisfies_clusterLabel]
  constructor
  · rintro ⟨A, hA, hpat⟩
    have hAeq := eq_pressedButtons_of_pattern G b x hpat
    rwa [← hAeq]
  · intro hA
    exact ⟨pressedButtons G b x, hA, current_buttonPattern G b x⟩

public theorem satisfies_switchLabel_current {W α X β κ : Type u} [Fintype κ]
    (F : ModalFrame W α) (code : ClusterSwitchCode F κ) (s : κ → ModalFormula β)
    (G : ModalFrame X β) (x : X) (w : W) :
    Satisfies G x (switchLabel F code s w) ↔ code.code w (currentSwitches G s x) = w := by
  classical
  rw [satisfies_switchLabel]
  constructor
  · rintro ⟨ε, hε, hpat⟩
    have hεeq := eq_currentSwitches_of_pattern G s x hpat
    rwa [← hεeq]
  · intro hε
    exact ⟨currentSwitches G s x, hε, current_switchPattern G s x⟩

public theorem satisfies_preLatticeLabel_current {W α X β κ : Type u}
    [Fintype W] [Fintype κ] (F : ModalFrame W α) (J : FiniteJoinPreOrder F)
    (code : ClusterSwitchCode F κ) (b : W → ModalFormula β) (s : κ → ModalFormula β)
    (G : ModalFrame X β) (x : X) (w : W) :
    Satisfies G x (preLatticeLabel F J code b s w) ↔
      SameCluster F w (J.join (pressedButtons G b x)) ∧
        code.code w (currentSwitches G s x) = w := by
  rw [preLatticeLabel, satisfies_and_iff, satisfies_clusterLabel_current,
    satisfies_switchLabel_current]

/-- Independent controls on a finite pre-lattice yield its Jankov--Fine labels. -/
public theorem jankovFineAt_preLattice {W α X β κ : Type u} [Fintype W] [Fintype κ]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F) (code : ClusterSwitchCode F κ)
    (C : IndependentControlFamilyModal G r W κ) (hGtrans : IsTransitive G) :
    JankovFineAt F G (preLatticeLabel F J code C.button C.switch) r := by
  classical
  constructor
  · intro x _
    let A : Finset W := pressedButtons G C.button x
    let η : κ → Bool := currentSwitches G C.switch x
    let z : W := code.code (J.join A) η
    have hzCluster : SameCluster F z (J.join A) := sameCluster_symm (code.mem (J.join A) η)
    have hzcode : code.code z η = z := by
      change code.code z η = code.code (J.join A) η
      exact code.congr hzCluster η
    have hz : Satisfies G x (preLatticeLabel F J code C.button C.switch z) :=
      (satisfies_preLatticeLabel_current F J code C.button C.switch G x z).mpr
        ⟨hzCluster, hzcode⟩
    refine ⟨z, hz, ?_⟩
    intro y hy
    have hy' := (satisfies_preLatticeLabel_current F J code C.button C.switch G x y).mp hy
    have hcongr : code.code y η = code.code (J.join A) η := code.congr hy'.1 η
    exact hy'.2.symm.trans hcongr
  · intro w x _ hpw z
    constructor
    · intro hdia
      obtain ⟨y, hxy, hpy⟩ :=
        (satisfies_dia_iff G x (preLatticeLabel F J code C.button C.switch z)).mp hdia
      have hw := (satisfies_preLatticeLabel_current F J code C.button C.switch G x w).mp hpw
      have hz := (satisfies_preLatticeLabel_current F J code C.button C.switch G y z).mp hpy
      let A : Finset W := pressedButtons G C.button x
      let B : Finset W := pressedButtons G C.button y
      have hsub : A ⊆ B := pressedButtons_mono hGtrans C.button hxy
      have hjoin : F.R (J.join A) (J.join B) := J.join_mono hsub
      have hwA : SameCluster F w (J.join A) := hw.1
      have hzB : SameCluster F z (J.join B) := hz.1
      exact hF.trans w (J.join B) z
        (hF.trans w (J.join A) (J.join B) hwA.1 hjoin) hzB.2
    · intro hwz
      apply (satisfies_dia_iff G x (preLatticeLabel F J code C.button C.switch z)).mpr
      let A : Finset W := pressedButtons G C.button x
      let B : Finset W := insert z A
      have hwA : SameCluster F w (J.join A) :=
        ((satisfies_preLatticeLabel_current F J code C.button C.switch G x w).mp hpw).1
      have hsub : pressedButtons G C.button x ⊆ B := by
        exact Finset.subset_insert z A
      obtain ⟨ε, hε⟩ := code.surj z
      obtain ⟨y, hxy, hpat⟩ := C.realize x B (fun i hi =>
        hsub ((mem_pressedButtons G C.button x i).mpr hi)) ε
      have hpat' := (satisfies_controlPattern G y C.button C.switch B ε).mp hpat
      have hpressed : B = pressedButtons G C.button y :=
        eq_pressedButtons_of_pattern G C.button y
          ((satisfies_buttonPattern G y C.button B).mpr hpat'.1)
      have hswitches : ε = currentSwitches G C.switch y :=
        eq_currentSwitches_of_pattern G C.switch y
          ((satisfies_switchPattern G y C.switch ε).mpr hpat'.2)
      have hzjoin : SameCluster F z (J.join B) := by
        constructor
        · exact J.le_join B (Finset.mem_insert_self z A)
        · apply J.join_le
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | haA
          · exact hF.refl _
          · exact hF.trans a (J.join A) z (J.le_join A haA)
              (hF.trans (J.join A) w z hwA.2 hwz)
      refine ⟨y, hxy, ?_⟩
      apply (satisfies_preLatticeLabel_current F J code C.button C.switch G y z).mpr
      constructor
      · rwa [← hpressed]
      · rwa [← hswitches]

/-- **Finite pre-lattice simulation by independent controls.**  From the base
world, an extension realizes the chosen source world `w₀`; at that extension,
the induced substitution preserves and reflects the truth of every modal
formula.  This is the purely modal content of Hamkins--Löwe Lemma 6.4. -/
public theorem finite_s42_frame_simulation_by_controls
    {W α X β κ : Type u} [Fintype W] [Fintype κ]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X) (w₀ : W)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F) (code : ClusterSwitchCode F κ)
    (C : IndependentControlFamilyModal G r W κ) (hGtrans : IsTransitive G) :
    ∃ v : X, G.R r v ∧ ∀ φ : ModalFormula α,
      Satisfies G v (substitute (atomSubstitution F
        (preLatticeLabel F J code C.button C.switch)) φ) ↔ Satisfies F w₀ φ := by
  classical
  let p : W → ModalFormula β := preLatticeLabel F J code C.button C.switch
  have hJF : JankovFineAt F G p r := jankovFineAt_preLattice F G r hF J code C hGtrans
  let A : Finset W := pressedButtons G C.button r
  have hAempty : A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact C.initially_unpressed i ((mem_pressedButtons G C.button r i).mp hi)
  let B : Finset W := {w₀}
  have hsub : A ⊆ B := by
    rw [hAempty]
    exact Finset.empty_subset B
  obtain ⟨ε, hε⟩ := code.surj w₀
  obtain ⟨v, hrv, hpat⟩ := C.realize r B (fun i hi =>
    hsub ((mem_pressedButtons G C.button r i).mpr hi)) ε
  have hpat' := (satisfies_controlPattern G v C.button C.switch B ε).mp hpat
  have hpressed : B = pressedButtons G C.button v :=
    eq_pressedButtons_of_pattern G C.button v
      ((satisfies_buttonPattern G v C.button B).mpr hpat'.1)
  have hswitches : ε = currentSwitches G C.switch v :=
    eq_currentSwitches_of_pattern G C.switch v
      ((satisfies_switchPattern G v C.switch ε).mpr hpat'.2)
  have hwjoin : SameCluster F w₀ (J.join B) := J.join_singleton hF.refl w₀
  have hpw : Satisfies G v (p w₀) := by
    apply (satisfies_preLatticeLabel_current F J code C.button C.switch G v w₀).mpr
    constructor
    · rwa [← hpressed]
    · rwa [← hswitches]
  refine ⟨v, hrv, ?_⟩
  intro φ
  exact hJF.satisfies_substitute_at_label hGtrans φ hrv hpw

/-- The simulation theorem with the canonical choice of one button and one
switch per source world. -/
public theorem finite_s42_frame_simulation_by_canonical_controls
    {W α X β : Type u} [Fintype W] [Nonempty W]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X) (w₀ : W)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F)
    (C : IndependentControlFamilyModal G r W W) (hGtrans : IsTransitive G) :
    ∃ v : X, G.R r v ∧ ∀ φ : ModalFormula α,
      Satisfies G v (substitute (atomSubstitution F
        (preLatticeLabel F J (canonicalClusterSwitchCode F hF) C.button C.switch)) φ) ↔
          Satisfies F w₀ φ :=
  finite_s42_frame_simulation_by_controls F G r w₀ hF J
    (canonicalClusterSwitchCode F hF) C hGtrans

/-- Falsifiability form of the control simulation theorem. -/
public theorem finite_s42_falsifiability_by_controls
    {W α X β κ : Type u} [Fintype W] [Fintype κ]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X) (w₀ : W)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F) (code : ClusterSwitchCode F κ)
    (C : IndependentControlFamilyModal G r W κ) (hGtrans : IsTransitive G)
    {φ : ModalFormula α} (hφ : ¬ Satisfies F w₀ φ) :
    ∃ v : X, G.R r v ∧ ¬ Satisfies G v (substitute (atomSubstitution F
      (preLatticeLabel F J code C.button C.switch)) φ) := by
  obtain ⟨v, hrv, hsim⟩ :=
    finite_s42_frame_simulation_by_controls F G r w₀ hF J code C hGtrans
  exact ⟨v, hrv, fun hsat => hφ ((hsim φ).mp hsat)⟩

/-! ### Directedness alone does not supply the pre-lattice hypothesis -/

/-- A six-world S4.2 frame with bottom `0`, incomparable `1,2`, incomparable
`3,4`, and top `5`. -/
@[expose] public def sixFrame : ModalFrame (Fin 6) Unit where
  R := fun w z => w = 0 ∨ w = z ∨ z = 5 ∨ ((w = 1 ∨ w = 2) ∧ (z = 3 ∨ z = 4))
  V := fun _ _ => False

public theorem sixFrame_isS42 : IsS42Frame sixFrame := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact Or.inr (Or.inl rfl)
  · intro w u v _ _
    fin_cases w <;> fin_cases u <;> fin_cases v <;> simp [sixFrame] at *
  · intro w u v _ _
    exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl))⟩

/-- The two middle lower worlds have no least upper bound.  Consequently the
existing finite S4.2 completeness theorem cannot, by itself, discharge the
pre-lattice premise of the Hamkins--Löwe control simulation. -/
public theorem sixFrame_no_finiteJoinPreOrder : IsEmpty (FiniteJoinPreOrder sixFrame) := by
  constructor
  intro J
  have h₁ : sixFrame.R 1 (J.join {1, 2}) := J.le_join {1, 2} (by decide)
  have h₂ : sixFrame.R 2 (J.join {1, 2}) := J.le_join {1, 2} (by decide)
  have h₃ : sixFrame.R (J.join {1, 2}) 3 := J.join_le {1, 2} (by
    intro a _
    fin_cases a <;> simp [sixFrame] at *)
  have h₄ : sixFrame.R (J.join {1, 2}) 4 := J.join_le {1, 2} (by
    intro a _
    fin_cases a <;> simp [sixFrame] at *)
  have hnone : ∀ z : Fin 6, ¬ (sixFrame.R 1 z ∧ sixFrame.R 2 z ∧
      sixFrame.R z 3 ∧ sixFrame.R z 4) := by
    intro z
    fin_cases z <;> simp [sixFrame]
  exact hnone (J.join {1, 2}) ⟨h₁, h₂, h₃, h₄⟩

end HamkinsLoweModal.IndependentControls

end

#print axioms HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal.isButton
#print axioms HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal.isSwitch
#print axioms HamkinsLoweModal.IndependentControls.jankovFine_falsifiability
#print axioms HamkinsLoweModal.IndependentControls.finite_frame_simulation_by_jankov_fine
#print axioms HamkinsLoweModal.IndependentControls.canonicalClusterSwitchCode
#print axioms HamkinsLoweModal.IndependentControls.jankovFineAt_preLattice
#print axioms HamkinsLoweModal.IndependentControls.finite_s42_frame_simulation_by_controls
#print axioms HamkinsLoweModal.IndependentControls.finite_s42_frame_simulation_by_canonical_controls
#print axioms HamkinsLoweModal.IndependentControls.finite_s42_falsifiability_by_controls
#print axioms HamkinsLoweModal.IndependentControls.sixFrame_isS42
#print axioms HamkinsLoweModal.IndependentControls.sixFrame_no_finiteJoinPreOrder
#print axioms HamkinsLoweModal.s42_finite_completeness
