/-
External Cantor--Bernstein core for the isolated Cohen/Lévy development.

The definitions in this file are deliberately bounded ZFSet constructions.  A
later internalisation only has to express `image`, `step`, and `graph` by
first-order formulas; all the combinatorial correctness proofs are here.
-/
import Standalone.HL.ZFCForcingHL
import Standalone.HL.ZFCForcingTheorem

set_option warningAsError true

namespace ZFCForcingHL.CantorBernstein

open FirstOrder

universe u

/-- The image of `s` under a graph `f`, bounded by the specified codomain. -/
def image (f s b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ x : ZFSet.{u}, x ∈ s ∧ ZFSet.pair x y ∈ f) b

@[simp] theorem mem_image {f s b y : ZFSet.{u}} :
    y ∈ image f s b ↔ y ∈ b ∧ ∃ x : ZFSet.{u}, x ∈ s ∧ ZFSet.pair x y ∈ f := by
  rw [image, ZFSet.mem_sep]

/-- The monotone Cantor--Bernstein operator on subsets of `a`. -/
def step (f g a b s : ZFSet.{u}) : ZFSet.{u} :=
  a \ image g (b \ image f s b) a

@[simp] theorem mem_step {f g a b s x : ZFSet.{u}} :
    x ∈ step f g a b s ↔
      x ∈ a ∧ x ∉ image g (b \ image f s b) a := by
  rw [step, ZFSet.mem_sdiff]

/-- A positive form of the one-step membership predicate: the candidate `s`
occurs only in the consequent existential.  This is the form to use with the
existing generic positive-fixed-point infrastructure. -/
theorem mem_step_iff_positive {f g a b s x : ZFSet.{u}} :
    x ∈ step f g a b s ↔ x ∈ a ∧ ∀ y : ZFSet.{u}, y ∈ b →
      ZFSet.pair y x ∈ g → ∃ z : ZFSet.{u}, z ∈ s ∧ ZFSet.pair z y ∈ f := by
  rw [mem_step]
  apply and_congr_right
  intro hxa
  constructor
  · intro hx y hyb hyx
    by_contra hno
    apply hx
    apply mem_image.mpr
    refine ⟨hxa, y, ZFSet.mem_sdiff.mpr ⟨hyb, ?_⟩, hyx⟩
    intro hyf
    obtain ⟨_, z, hzs, hzy⟩ := mem_image.mp hyf
    exact hno ⟨z, hzs, hzy⟩
  · intro h hx
    obtain ⟨_, y, hy, hyx⟩ := mem_image.mp hx
    obtain ⟨hyb, hynot⟩ := ZFSet.mem_sdiff.mp hy
    obtain ⟨z, hzs, hzy⟩ := h y hyb hyx
    exact hynot (mem_image.mpr ⟨hyb, z, hzs, hzy⟩)

theorem step_subset (f g a b s : ZFSet.{u}) : step f g a b s ⊆ a := by
  intro x hx
  exact (mem_step.mp hx).1

/-- Monotonicity is exactly the hypothesis needed by the generic internal
`PositiveInternal.internalGreatestFixedPoint_eq_stepSet` theorem. -/
theorem step_mono {f g a b s t : ZFSet.{u}} (hst : s ⊆ t) :
    step f g a b s ⊆ step f g a b t := by
  intro x hx
  rw [mem_step] at hx ⊢
  refine ⟨hx.1, ?_⟩
  intro hxt
  apply hx.2
  obtain ⟨hxa, y, hy, hyx⟩ := mem_image.mp hxt
  obtain ⟨hyb, hynot⟩ := ZFSet.mem_sdiff.mp hy
  apply mem_image.mpr
  refine ⟨hxa, y, ZFSet.mem_sdiff.mpr ⟨hyb, ?_⟩, hyx⟩
  intro hyf
  apply hynot
  obtain ⟨hyb', z, hzs, hzy⟩ := mem_image.mp hyf
  exact mem_image.mpr ⟨hyb', z, hst hzs, hzy⟩

/-- The grafted graph: use `f` on `G`, and use the inverse of `g` on `a \ G`,
restricted to outputs outside `f '' G`.  The last restriction makes the two
branches disjoint and is also what makes the fixed-point equation sufficient
for surjectivity. -/
def graph (f g a b G : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y =>
    (x ∈ G ∧ ZFSet.pair x y ∈ f) ∨
      (x ∉ G ∧ y ∉ image f G b ∧ ZFSet.pair y x ∈ g)) a b

@[simp] theorem mem_graph {f g a b G x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ graph f g a b G ↔
      x ∈ a ∧ y ∈ b ∧
        ((x ∈ G ∧ ZFSet.pair x y ∈ f) ∨
          (x ∉ G ∧ y ∉ image f G b ∧ ZFSet.pair y x ∈ g)) := by
  rw [graph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, y', hy, hp, hbranch⟩
    rw [ZFSet.pair_inj] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨hx, hy, hbranch⟩
  · rintro ⟨hx, hy, hbranch⟩
    exact ⟨x, hx, y, hy, rfl, hbranch⟩

/-- Expanded graph semantics, with no auxiliary image operator.  Together
with `mem_step_iff_positive`, this is a direct specification of the two
first-order formulas needed for internalisation. -/
theorem mem_graph_expanded {f g a b G x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ graph f g a b G ↔
      x ∈ a ∧ y ∈ b ∧
        ((x ∈ G ∧ ZFSet.pair x y ∈ f) ∨
          (x ∉ G ∧ (¬ ∃ z : ZFSet.{u}, z ∈ G ∧ ZFSet.pair z y ∈ f) ∧
            ZFSet.pair y x ∈ g)) := by
  rw [mem_graph]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hyb
  constructor
  · rintro (hleft | ⟨hxG, hyimage, hyx⟩)
    · exact Or.inl hleft
    · refine Or.inr ⟨hxG, ?_, hyx⟩
      rintro ⟨z, hzG, hzy⟩
      exact hyimage (mem_image.mpr ⟨hyb, z, hzG, hzy⟩)
  · rintro (hleft | ⟨hxG, hno, hyx⟩)
    · exact Or.inl hleft
    · refine Or.inr ⟨hxG, ?_, hyx⟩
      intro hyimage
      obtain ⟨_, z, hzG, hzy⟩ := mem_image.mp hyimage
      exact hno ⟨z, hzG, hzy⟩

section FixedPoint

variable {f g a b G : ZFSet.{u}}

theorem mem_a_of_mem_fixed (hG : G = step f g a b G) {x : ZFSet.{u}}
    (hx : x ∈ G) : x ∈ a := by
  rw [hG] at hx
  exact (mem_step.mp hx).1

theorem not_mem_rightImage_of_mem_fixed (hG : G = step f g a b G)
    {x : ZFSet.{u}} (hx : x ∈ G) :
    x ∉ image g (b \ image f G b) a := by
  rw [hG] at hx
  exact (mem_step.mp hx).2

theorem mem_rightImage_of_not_mem_fixed (hG : G = step f g a b G)
    {x : ZFSet.{u}} (hxa : x ∈ a) (hx : x ∉ G) :
    x ∈ image g (b \ image f G b) a := by
  by_contra hnot
  apply hx
  rw [hG]
  exact mem_step.mpr ⟨hxa, hnot⟩

/-- The grafted graph is total and single-valued. -/
theorem isFunc_graph (hf : ZFSet.IsFunc a b f)
    (hginj : CHGraphs.GraphInjective g b) (hG : G = step f g a b G) :
    ZFSet.IsFunc a b (graph f g a b G) := by
  constructor
  · intro z hz
    rw [graph, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  · intro x hxa
    by_cases hxG : x ∈ G
    · obtain ⟨y, hxy, hunique⟩ := hf.2 x (mem_a_of_mem_fixed hG hxG)
      have hyb := CHGraphs.pair_mem_right hf hxy
      refine ⟨y, mem_graph.mpr ⟨hxa, hyb, Or.inl ⟨hxG, hxy⟩⟩, ?_⟩
      intro y' hy'
      obtain ⟨_, _, hbranch⟩ := mem_graph.mp hy'
      rcases hbranch with ⟨_, hxy'⟩ | ⟨hxnot, _, _⟩
      · exact hunique y' hxy'
      · exact False.elim (hxnot hxG)
    · obtain ⟨-, y, hy, hyx⟩ := mem_rightImage_of_not_mem_fixed hG hxa hxG |>
        mem_image.mp
      obtain ⟨hyb, hynot⟩ := ZFSet.mem_sdiff.mp hy
      refine ⟨y, mem_graph.mpr ⟨hxa, hyb, Or.inr ⟨hxG, hynot, hyx⟩⟩, ?_⟩
      intro y' hy'
      obtain ⟨_, hy'b, hbranch⟩ := mem_graph.mp hy'
      rcases hbranch with ⟨hxG', _⟩ | ⟨_, hynot', hy'x⟩
      · exact False.elim (hxG hxG')
      · exact hginj y' hy'b y hyb x hy'x hyx

/-- Injectivity of the grafted graph.  Cross-branch cases are impossible by
the explicit `G`/`a \ G` discrimination. -/
theorem graphInjective_graph (hg : ZFSet.IsFunc b a g)
    (hfinj : CHGraphs.GraphInjective f a) :
    CHGraphs.GraphInjective (graph f g a b G) a := by
  intro x₁ hx₁ x₂ hx₂ y h₁ h₂
  obtain ⟨_, hyb, hbranch₁⟩ := mem_graph.mp h₁
  obtain ⟨_, _, hbranch₂⟩ := mem_graph.mp h₂
  rcases hbranch₁ with ⟨hxG₁, hxy₁⟩ | ⟨hxG₁, hynot₁, hyx₁⟩
  · rcases hbranch₂ with ⟨hxG₂, hxy₂⟩ | ⟨_, hynot₂, _⟩
    · exact hfinj x₁ hx₁ x₂ hx₂ y hxy₁ hxy₂
    · exact False.elim (hynot₂ (mem_image.mpr ⟨hyb, x₁, hxG₁, hxy₁⟩))
  · rcases hbranch₂ with ⟨hxG₂, hxy₂⟩ | ⟨_, _, hyx₂⟩
    · exact False.elim (hynot₁ (mem_image.mpr ⟨hyb, x₂, hxG₂, hxy₂⟩))
    · obtain ⟨x, _, hunique⟩ := hg.2 y (CHGraphs.pair_mem_left hg hyx₁)
      exact (hunique x₁ hyx₁).trans (hunique x₂ hyx₂).symm

/-- Surjectivity splits according to whether the output lies in `f '' G`.
Outside that image, totality of `g` and the fixed-point equation put its
value in `a \ G`. -/
theorem graphSurjective_graph (hg : ZFSet.IsFunc b a g)
    (hG : G = step f g a b G) :
    CHGraphs.GraphSurjective (graph f g a b G) b := by
  intro y hyb
  by_cases hyf : y ∈ image f G b
  · obtain ⟨_, x, hxG, hxy⟩ := mem_image.mp hyf
    exact ⟨x, mem_graph.mpr ⟨mem_a_of_mem_fixed hG hxG, hyb, Or.inl ⟨hxG, hxy⟩⟩⟩
  · obtain ⟨x, hyx, _⟩ := hg.2 y hyb
    have hxa := CHGraphs.pair_mem_right hg hyx
    have hxG : x ∉ G := by
      intro hx
      apply not_mem_rightImage_of_mem_fixed hG hx
      exact mem_image.mpr ⟨hxa, y, ZFSet.mem_sdiff.mpr ⟨hyb, hyf⟩, hyx⟩
    exact ⟨x, mem_graph.mpr ⟨hxa, hyb, Or.inr ⟨hxG, hyf, hyx⟩⟩⟩

/-- All raw graph obligations for Cantor--Bernstein, from any fixed point of
`step`.  Internality of `graph` is intentionally separate from this external
combinatorial theorem. -/
theorem bij_graph (hf : ZFSet.IsFunc a b f) (hg : ZFSet.IsFunc b a g)
    (hfinj : CHGraphs.GraphInjective f a) (hginj : CHGraphs.GraphInjective g b)
    (hG : G = step f g a b G) :
    ZFSet.IsFunc a b (graph f g a b G) ∧
      CHGraphs.GraphInjective (graph f g a b G) a ∧
      CHGraphs.GraphSurjective (graph f g a b G) b :=
  ⟨isFunc_graph hf hginj hG, graphInjective_graph hg hfinj,
    graphSurjective_graph hg hG⟩

/-- Package the raw correctness proof in the exact internal-bijection type
used by `ZFCForcingHL`.  The membership argument is only the syntactic
separation obligation; no mathematical CB hypothesis is left over. -/
theorem isInternalBij_graph {M : ZFCTransModel.{u}} {f g a b G : ZFSet.{u}}
    (hf : IsInternalInj M f a b) (hg : IsInternalInj M g b a)
    (hG : G = step f g a b G) (hmem : graph f g a b G ∈ M.carrier) :
    IsInternalBij M (graph f g a b G) a b := by
  have hbij := bij_graph hf.isInternalMap.2 hg.isInternalMap.2 hf.2 hg.2 hG
  refine ⟨⟨⟨hmem, hbij.1⟩, hbij.2.1⟩, ?_⟩
  intro y hy
  obtain ⟨x, hxy⟩ := hbij.2.2 y hy
  exact ⟨x, (mem_graph.mp hxy).1, hxy⟩

end FixedPoint

end ZFCForcingHL.CantorBernstein

#print axioms ZFCForcingHL.CantorBernstein.mem_step_iff_positive
#print axioms ZFCForcingHL.CantorBernstein.mem_graph_expanded
#print axioms ZFCForcingHL.CantorBernstein.step_mono
#print axioms ZFCForcingHL.CantorBernstein.isFunc_graph
#print axioms ZFCForcingHL.CantorBernstein.graphInjective_graph
#print axioms ZFCForcingHL.CantorBernstein.graphSurjective_graph
#print axioms ZFCForcingHL.CantorBernstein.bij_graph
#print axioms ZFCForcingHL.CantorBernstein.isInternalBij_graph

namespace ZFCForcingHL.CantorBernstein

open FirstOrder
open ZFCForcingTheorem

universe u

/-- Replacement functionality of first-coordinate extraction on a functional
internal graph.  No hereditary-name hypothesis is needed. -/
theorem firstCoordinate_functional {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (e : M.carrier) (he : e.1 ∈ f) :
    ∃! x : M.carrier, BinaryRealize M.carrier SetFormula.firstCoordinate
      (fun i => Fin.elim0 i) e x := by
  have he' := hf.2.1 he
  rw [ZFSet.mem_prod] at he'
  obtain ⟨x, hxa, y, hyb, heq⟩ := he'
  rw [heq] at he
  have hxyM : x ∈ M.carrier ∧ y ∈ M.carrier := mem_carrier_of_pair_mem hf.1 he
  refine ⟨⟨x, hxyM.1⟩, (binaryRealize_firstCoordinate M _ _).mpr
    ⟨⟨y, hxyM.2⟩, heq⟩, ?_⟩
  intro z hz
  obtain ⟨p, hp⟩ := (binaryRealize_firstCoordinate M _ _).mp hz
  apply Subtype.ext
  exact (ZFSet.pair_inj.mp (hp.symm.trans heq)).1

/-- The internal domain of an internal functional graph. -/
noncomputable def mapDomain {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) : ZFSet.{u} :=
  Classical.choose (M.replacement SetFormula.firstCoordinate (fun i => Fin.elim0 i)
    hf.1 (firstCoordinate_functional hf))

theorem mapDomain_mem {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) : mapDomain hf ∈ M.carrier :=
  (Classical.choose_spec (M.replacement SetFormula.firstCoordinate
    (fun i => Fin.elim0 i) hf.1 (firstCoordinate_functional hf))).1

theorem mem_mapDomain {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (x : M.carrier) : x.1 ∈ mapDomain hf ↔
      ∃ p : M.carrier, ZFSet.pair x.1 p.1 ∈ f := by
  let spec := (Classical.choose_spec (M.replacement SetFormula.firstCoordinate
    (fun i => Fin.elim0 i) hf.1 (firstCoordinate_functional hf))).2 x
  change x.1 ∈ Classical.choose (M.replacement SetFormula.firstCoordinate
    (fun i => Fin.elim0 i) hf.1 (firstCoordinate_functional hf)) ↔ _
  rw [spec]
  constructor
  · rintro ⟨e, hef, hex⟩
    obtain ⟨p, hp⟩ := (binaryRealize_firstCoordinate M e x).mp hex
    exact ⟨p, hp ▸ hef⟩
  · rintro ⟨p, hpair⟩
    have hpairM : ZFSet.pair x.1 p.1 ∈ M.carrier := M.transitive hf.1 hpair
    exact ⟨⟨ZFSet.pair x.1 p.1, hpairM⟩, hpair,
      (binaryRealize_firstCoordinate M _ _).mpr ⟨p, rfl⟩⟩

/-- The constructed domain agrees with the exact domain of a total graph. -/
theorem mapDomain_eq {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) : mapDomain hf = a := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    have hxM : x ∈ M.carrier := M.transitive (mapDomain_mem hf) hx
    obtain ⟨p, hp⟩ := (mem_mapDomain hf ⟨x, hxM⟩).mp hx
    exact CHGraphs.pair_mem_left hf.2 hp
  · intro hxa
    obtain ⟨y, hy, _⟩ := hf.2.2 x hxa
    have hxyM : x ∈ M.carrier ∧ y ∈ M.carrier := mem_carrier_of_pair_mem hf.1 hy
    exact (mem_mapDomain hf ⟨x, hxyM.1⟩).mpr ⟨⟨y, hxyM.2⟩, hy⟩

/-- The stated domain and codomain of two internal injections are internal. -/
theorem internal_inj_domain_mem {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalInj M f a b) : a ∈ M.carrier := by
  rw [← mapDomain_eq hf.isInternalMap]
  exact mapDomain_mem hf.isInternalMap

#print axioms ZFCForcingHL.CantorBernstein.firstCoordinate_functional
#print axioms ZFCForcingHL.CantorBernstein.mapDomain_mem
#print axioms ZFCForcingHL.CantorBernstein.mem_mapDomain
#print axioms ZFCForcingHL.CantorBernstein.mapDomain_eq
#print axioms ZFCForcingHL.CantorBernstein.internal_inj_domain_mem

end ZFCForcingHL.CantorBernstein

namespace ZFCForcingHL.CantorBernstein

open FirstOrder
open ZFCForcingTheorem
open ZFCForcingHL.SetFormula
open ZFCForcingHL.PositiveInternal
open InternalNames.SetFormula (allMem exMem)

universe u

/-- Positive bounded form of the Knaster--Tarski step.  Ordinary parameters
are `f,g,b`; the special parameters are output `x`, candidate `R`, bound `a`. -/
def knasterStep : setLanguage.BoundedFormula (Vars (Fin 3)) 0 :=
  mem (param (Sum.inr (0 : Fin 3))) (param (Sum.inr (2 : Fin 3))) ⊓
    allMem (param (Sum.inl (2 : Fin 3)))
      ((ZFCForcingHL.Architecture.pairMem (newVar 0)
          (param (Sum.inr (0 : Fin 3))) (param (Sum.inl (1 : Fin 3)))).imp
        (exMem (param (Sum.inr (1 : Fin 3)))
          (ZFCForcingHL.Architecture.pairMem (newVar 1) (lift (newVar 0))
            (param (Sum.inl (0 : Fin 3))))))

section KnasterSemantics

variable {C : Set ZFSet.{u}}

local instance : setLanguage.Structure C := ZFCForcingHL.carrierStructure C

/-- Exact semantics of the positive bounded step. -/
theorem realize_knasterStep
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Vars (Fin 3) → C) (x R : C) :
    StepSat knasterStep params x R ↔
      x.1 ∈ (params (Sum.inr (2 : Fin 3))).1 ∧
        ∀ y : C, y.1 ∈ (params (Sum.inl (2 : Fin 3))).1 →
          ZFSet.pair y.1 x.1 ∈ (params (Sum.inl (1 : Fin 3))).1 →
            ∃ z : C, z.1 ∈ R.1 ∧
              ZFSet.pair z.1 y.1 ∈ (params (Sum.inl (0 : Fin 3))).1 := by
  change (knasterStep.Realize (stepEval params x R) ![] ↔ _)
  simp only [knasterStep, FirstOrder.Language.BoundedFormula.realize_inf,
    _root_.InternalNames.realize_allMem, _root_.InternalNames.realize_exMem,
    FirstOrder.Language.BoundedFormula.realize_imp]
  simp_rw [ZFCForcingHL.Architecture.realize_pairMem htrans hpair]
  simp only [SetFormula.realize_mem, SetFormula.realize_param,
    SetFormula.realize_newVar, SetFormula.realize_lift]
  rfl

end KnasterSemantics

/-- The six finite parameters `f,g,b` followed by the three special slots;
the last slot is the actual bound `a`. -/
def knasterParams {M : ZFCTransModel.{u}} {f g a b : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hg : g ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) : Fin (3 + 3) → M.carrier :=
  ![⟨f, hf⟩, ⟨g, hg⟩, ⟨b, hb⟩, ⟨a, ha⟩, ⟨a, ha⟩, ⟨a, ha⟩]

/-- On internal candidates the generic one-step set is exactly the external
Cantor--Bernstein operator. -/
theorem stepSet_eq_step {M : ZFCTransModel.{u}} {f g a b : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hg : g ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) (R : M.carrier) :
    stepSet M knasterStep (knasterParams hf hg ha hb) R = step f g a b R.1 := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxa, hxM, hθ⟩ := (mem_stepSet knasterStep (knasterParams hf hg ha hb) R).mp hx
    change x ∈ a at hxa
    have hs := (realize_knasterStep M.transitive M.pair_mem
      (finParams (knasterParams hf hg ha hb)) ⟨x, hxM⟩ R).mp hθ
    apply mem_step_iff_positive.mpr
    refine ⟨hxa, ?_⟩
    intro y hyb hyx
    have hyM : y ∈ M.carrier := M.transitive hb hyb
    obtain ⟨z, hzR, hzy⟩ := hs.2 ⟨y, hyM⟩ hyb hyx
    exact ⟨z.1, hzR, hzy⟩
  · intro hx
    rw [mem_step_iff_positive] at hx
    have hxM : x ∈ M.carrier := M.transitive ha hx.1
    apply (mem_stepSet knasterStep (knasterParams hf hg ha hb) R).mpr
    refine ⟨hx.1, hxM, ?_⟩
    apply (realize_knasterStep M.transitive M.pair_mem
      (finParams (knasterParams hf hg ha hb)) ⟨x, hxM⟩ R).mpr
    refine ⟨hx.1, ?_⟩
    intro y hyb hyx
    obtain ⟨z, hzR, hzy⟩ := hx.2 y.1 hyb hyx
    have hzM : z ∈ M.carrier := M.transitive R.2 hzR
    exact ⟨⟨z, hzM⟩, hzR, hzy⟩

#print axioms ZFCForcingHL.CantorBernstein.realize_knasterStep
#print axioms ZFCForcingHL.CantorBernstein.stepSet_eq_step

end ZFCForcingHL.CantorBernstein

namespace ZFCForcingHL.CantorBernstein

open FirstOrder
open ZFCForcingTheorem
open ZFCForcingHL.SetFormula
open ZFCForcingHL.PositiveInternal
open InternalNames.SetFormula (exMem)

universe u

/-- Bounded formula for the two branches of the Cantor--Bernstein grafting.
Parameters are `f,g,G`; bounded inputs are `y,x` in that order. -/
def knasterGraphFormula : setLanguage.BoundedFormula (Fin 3) 2 :=
  (mem (bvar (1 : Fin 2)) (param (2 : Fin 3)) ⊓
      ZFCForcingHL.Architecture.pairMem (bvar (1 : Fin 2)) (bvar (0 : Fin 2))
        (param (0 : Fin 3))) ⊔
    ((mem (bvar (1 : Fin 2)) (param (2 : Fin 3))).not ⊓
      ((exMem (param (2 : Fin 3))
        (ZFCForcingHL.Architecture.pairMem (newVar 2) (lift (bvar (0 : Fin 2)))
          (param (0 : Fin 3)))).not ⊓
      ZFCForcingHL.Architecture.pairMem (bvar (0 : Fin 2)) (bvar (1 : Fin 2))
        (param (1 : Fin 3))))

section GraphSemantics

variable {C : Set ZFSet.{u}}

local instance : setLanguage.Structure C := ZFCForcingHL.carrierStructure C

/-- Semantics of the grafting formula over an arbitrary transitive,
pair-closed carrier. -/
theorem binaryRealize_knasterGraphFormula
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 3 → C) (y x : C) :
    BinaryRealize C knasterGraphFormula params y x ↔
      ((x.1 ∈ (params 2).1 ∧ ZFSet.pair x.1 y.1 ∈ (params 0).1) ∨
        (x.1 ∉ (params 2).1 ∧
          (¬ ∃ z : C, z.1 ∈ (params 2).1 ∧
            ZFSet.pair z.1 y.1 ∈ (params 0).1) ∧
          ZFSet.pair y.1 x.1 ∈ (params 1).1)) := by
  change (knasterGraphFormula.Realize params ![y, x] ↔ _)
  simp only [knasterGraphFormula, FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not,
    _root_.InternalNames.realize_exMem]
  simp_rw [ZFCForcingHL.Architecture.realize_pairMem htrans hpair]
  simp only [SetFormula.realize_mem, SetFormula.realize_param, SetFormula.realize_bvar,
    SetFormula.realize_newVar, SetFormula.realize_lift]
  simp

end GraphSemantics

/-- Formula Separation makes the grafting graph internal. -/
theorem knasterGraph_mem {M : ZFCTransModel.{u}} {f g a b G : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hg : g ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) (hG : G ∈ M.carrier) :
    graph f g a b G ∈ M.carrier := by
  let params : Fin 3 → M.carrier := ![⟨f, hf⟩, ⟨g, hg⟩, ⟨G, hG⟩]
  have hsep : ZFSet.pairSep (fun x y =>
      (x ∈ G ∧ ZFSet.pair x y ∈ f) ∨
        (x ∉ G ∧ (¬ ∃ z : ZFSet.{u}, z ∈ G ∧ ZFSet.pair z y ∈ f) ∧
          ZFSet.pair y x ∈ g)) a b ∈ M.carrier := by
    apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula ha hb
      _ knasterGraphFormula params
    intro x y
    rw [binaryRealize_knasterGraphFormula M.transitive M.pair_mem params y x]
    constructor
    · rintro (hleft | ⟨hxG, hno, hyx⟩)
      · exact Or.inl hleft
      · refine Or.inr ⟨hxG, ?_, hyx⟩
        rintro ⟨z, hzG, hzy⟩
        have hzM : z ∈ M.carrier := M.transitive hG hzG
        exact hno ⟨⟨z, hzM⟩, hzG, hzy⟩
    · rintro (hleft | ⟨hxG, hno, hyx⟩)
      · exact Or.inl hleft
      · refine Or.inr ⟨hxG, ?_, hyx⟩
        rintro ⟨z, hzG, hzy⟩
        exact hno ⟨z.1, hzG, hzy⟩
  have heq : ZFSet.pairSep (fun x y =>
      (x ∈ G ∧ ZFSet.pair x y ∈ f) ∨
        (x ∉ G ∧ (¬ ∃ z : ZFSet.{u}, z ∈ G ∧ ZFSet.pair z y ∈ f) ∧
          ZFSet.pair y x ∈ g)) a b = graph f g a b G := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨x, hxa, y, hyb, rfl, hpred⟩ := ZFSet.mem_pairSep.mp hz
      exact mem_graph_expanded.mpr ⟨hxa, hyb, hpred⟩
    · intro hz
      rw [graph, ZFSet.mem_pairSep] at hz
      obtain ⟨x, hxa, y, hyb, rfl, hbranch⟩ := hz
      apply ZFSet.mem_pairSep.mpr
      refine ⟨x, hxa, y, hyb, rfl, ?_⟩
      exact (mem_graph_expanded.mp (mem_graph.mpr ⟨hxa, hyb, hbranch⟩)).2.2
  rw [← heq]
  exact hsep

/-- **Internal Cantor--Bernstein.**  Two internal injection graphs have an
internal bijection graph, obtained from the separated greatest fixed point of
the positive Knaster--Tarski operator. -/
theorem internal_cantor_bernstein {M : ZFCTransModel.{u}} {f g a b : ZFSet.{u}}
    (hf : IsInternalInj M f a b) (hg : IsInternalInj M g b a) :
    InternalBij M a b := by
  have ha : a ∈ M.carrier := internal_inj_domain_mem hf
  have hb : b ∈ M.carrier := internal_inj_domain_mem hg
  have hstep := stepSet_eq_step hf.isInternalMap.1 hg.isInternalMap.1 ha hb
  have hmono : ∀ (R S : M.carrier), R.1 ⊆ S.1 →
      stepSet M knasterStep (knasterParams hf.isInternalMap.1 hg.isInternalMap.1 ha hb) R ⊆
        stepSet M knasterStep (knasterParams hf.isInternalMap.1 hg.isInternalMap.1 ha hb) S := by
    intro R S hRS
    rw [hstep R, hstep S]
    exact step_mono hRS
  let G := internalGreatestFixedPoint M knasterStep
    (knasterParams hf.isInternalMap.1 hg.isInternalMap.1 ha hb)
  have hGmem : G ∈ M.carrier := internalGreatestFixedPoint_mem M knasterStep
    (knasterParams hf.isInternalMap.1 hg.isInternalMap.1 ha hb)
  have hGfix : G = step f g a b G := by
    have h := internalGreatestFixedPoint_eq_stepSet M knasterStep
      (knasterParams hf.isInternalMap.1 hg.isInternalMap.1 ha hb) hmono
    change G = stepSet M knasterStep
      (knasterParams hf.isInternalMap.1 hg.isInternalMap.1 ha hb) ⟨G, hGmem⟩ at h
    rw [hstep ⟨G, hGmem⟩] at h
    exact h
  refine ⟨graph f g a b G, isInternalBij_graph hf hg hGfix ?_⟩
  exact knasterGraph_mem hf.isInternalMap.1 hg.isInternalMap.1 ha hb hGmem

#print axioms ZFCForcingHL.CantorBernstein.binaryRealize_knasterGraphFormula
#print axioms ZFCForcingHL.CantorBernstein.knasterGraph_mem
#print axioms ZFCForcingHL.CantorBernstein.internal_cantor_bernstein

end ZFCForcingHL.CantorBernstein

namespace ZFCForcingHL.CantorBernstein

open ZFCForcingTheorem

universe u

/-- A `ZFCTransModel` restricted to its pre-Choice operations. -/
noncomputable def preChoiceModel (M : ZFCTransModel.{u}) : PreChoiceModel.{u} where
  carrier := M.carrier
  transitive := M.transitive
  pair_mem := M.pair_mem
  union_mem := M.union_mem
  sep_mem := M.sep_mem
  powerset_mem := M.powerset_mem
  replacement := M.replacement

/-- A surjection from an internally well-orderable set has an internal
least-preimage injection in the opposite direction. -/
theorem internalInjection_of_surjection {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (hsurj : CHGraphs.GraphSurjective f b)
    (hb : b ∈ M.carrier) : InternalInj M b a := by
  have ha : a ∈ M.carrier := by
    rw [← mapDomain_eq hf]
    exact mapDomain_mem hf
  let N := preChoiceModel M
  obtain ⟨s, hs⟩ := M.choice ha
  refine ⟨ZFCForcingAudit.leastPreimageGraph f s b a, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact ZFCForcingAudit.leastPreimageGraph_mem N hf.1 hs.relation_mem hb ha hf.2
  · exact ZFCForcingAudit.isFunc_leastPreimageGraph N hf.1 hs hb ha hf.2 hsurj
  · exact ZFCForcingAudit.leastPreimageGraph_injective hf.2

/-- Surjection from an internal `ω₁`, together with an injection in the same
direction, yields CH.  The reverse injection needed by Cantor--Bernstein is
constructed by taking least fibres. -/
theorem CH_internal_of_surjection_and_injection {M : ZFCTransModel.{u}}
    {w f : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hf : IsInternalMap M f w (internalPowerset M ZFSet.omega M.omega_mem))
    (hsurj : CHGraphs.GraphSurjective f (internalPowerset M ZFSet.omega M.omega_mem))
    (hforward : InternalInj M w (internalPowerset M ZFSet.omega M.omega_mem)) :
    CH_internal M := by
  have hback : InternalInj M (internalPowerset M ZFSet.omega M.omega_mem) w :=
    internalInjection_of_surjection hf hsurj (internalPowerset_mem M M.omega_mem)
  obtain ⟨i, hi⟩ := hforward
  obtain ⟨j, hj⟩ := hback
  exact (ch_internal_iff_bij hw).mpr (internal_cantor_bernstein hj hi)

#print axioms ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
#print axioms ZFCForcingHL.CantorBernstein.CH_internal_of_surjection_and_injection

end ZFCForcingHL.CantorBernstein


/-! ## Internal cardinality infrastructure for the Lévy bridge -/


set_option warningAsError true

namespace ZFCCohenLevy

open FirstOrder
open ZFCForcingHL

universe u

/-- Forget the Choice, `ω`, and Foundation fields of a transitive ZFC model.
The remaining operations are exactly those used by the least-fibre section
construction. -/
def toPreChoiceModel (N : ZFCTransModel.{u}) : PreChoiceModel.{u} where
  carrier := N.carrier
  transitive := N.transitive
  pair_mem := N.pair_mem
  union_mem := N.union_mem
  sep_mem := N.sep_mem
  powerset_mem := N.powerset_mem
  replacement := N.replacement

@[simp] theorem carrier_toPreChoiceModel (N : ZFCTransModel.{u}) :
    (toPreChoiceModel N).carrier = N.carrier := rfl

/-- A surjective internal graph with an internally well-ordered domain has an
internal injective section, obtained by choosing the least element of every
fibre. -/
theorem exists_internalInj_section_of_wellOrdered_surjection
    (N : ZFCTransModel.{u}) {a d f s : ZFSet.{u}}
    (ha : a ∈ N.carrier) (hd : d ∈ N.carrier)
    (hf : f ∈ N.carrier) (hfunc : ZFSet.IsFunc d a f)
    (hsurj : CHGraphs.GraphSurjective f a)
    (hs : IsInternalWellOrder N.carrier d s) :
    InternalInj N a d := by
  obtain ⟨g, hgN, hgfunc, hginj⟩ :=
    CoverFiber.exists_leastSectionInjection_of_cover (toPreChoiceModel N)
      ha hd hf hfunc (fun x hx => hsurj x hx) hs
  exact ⟨g, ⟨⟨hgN, hgfunc⟩, hginj⟩⟩

/-- The same section theorem, with the non-strict membership order on an
internal ordinal as the canonical well-order. -/
theorem exists_internalInj_section_of_ordinal_surjection
    (N : ZFCTransModel.{u}) {a δ f : ZFSet.{u}}
    (ha : a ∈ N.carrier) (hδ : IsInternalOrdinal N δ)
    (hf : f ∈ N.carrier) (hfunc : ZFSet.IsFunc δ a f)
    (hsurj : CHGraphs.GraphSurjective f a) :
    InternalInj N a δ := by
  apply exists_internalInj_section_of_wellOrdered_surjection N ha hδ.1 hf hfunc hsurj
  exact ZFCForcingAudit.isInternalWellOrder_ordinalOrderGraph
    (toPreChoiceModel N) hδ.1 hδ.2

namespace SetFormula

/-- The diagonal predicate for an internal graph `f : 𝒫(ω) → ω`.
The free variable is `n`; the formula says that every `x` mapped by `f` to
`n` omits `n`. -/
def cantorDiagonalPredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  ((ZFCForcingHL.Architecture.pairMem
      (ZFCForcingHL.SetFormula.bvar 1)
      (ZFCForcingHL.SetFormula.lift (ZFCForcingHL.SetFormula.bvar 0))
      (ZFCForcingHL.SetFormula.lift (ZFCForcingHL.SetFormula.param 0))).imp
    (ZFCForcingHL.SetFormula.mem
      (ZFCForcingHL.SetFormula.lift (ZFCForcingHL.SetFormula.bvar 0))
      (ZFCForcingHL.SetFormula.bvar 1)).not).all

end SetFormula

theorem unaryRealize_cantorDiagonalPredicate (N : ZFCTransModel.{u})
    {f : ZFSet.{u}} (hf : f ∈ N.carrier) (z : N.carrier) :
    UnaryRealize N.carrier SetFormula.cantorDiagonalPredicate ![⟨f, hf⟩] z ↔
      ∀ x : N.carrier, ZFSet.pair x.1 z.1 ∈ f → z.1 ∉ x.1 := by
  let _ := carrierStructure N.carrier
  change (SetFormula.cantorDiagonalPredicate.Realize ![⟨f, hf⟩] ![z] ↔ _)
  simp [SetFormula.cantorDiagonalPredicate,
    ZFCForcingHL.Architecture.realize_pairMem N.transitive N.pair_mem,
    ZFCForcingHL.SetFormula.lift, ZFCForcingHL.SetFormula.bvar,
    ZFCForcingHL.SetFormula.param]

/-- The internal Cantor diagonal associated with a graph from reals to `ω`. -/
noncomputable def cantorDiagonal (N : ZFCTransModel.{u}) (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun n => ∀ x : N.carrier, ZFSet.pair x.1 n ∈ f → n ∉ x.1) ZFSet.omega

@[simp] theorem mem_cantorDiagonal {N : ZFCTransModel.{u}} {f n : ZFSet.{u}} :
    n ∈ cantorDiagonal N f ↔ n ∈ ZFSet.omega ∧
      ∀ x : N.carrier, ZFSet.pair x.1 n ∈ f → n ∉ x.1 := ZFSet.mem_sep

theorem cantorDiagonal_mem (N : ZFCTransModel.{u}) {f : ZFSet.{u}}
    (hf : f ∈ N.carrier) : cantorDiagonal N f ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize N.omega_mem _
    SetFormula.cantorDiagonalPredicate ![⟨f, hf⟩]
  intro z _hz
  exact unaryRealize_cantorDiagonalPredicate N hf z

/-- Internal Cantor diagonalization: the internal power set of `ω` admits no
internal injection into `ω`.  The proof needs no external cardinality and no
surjection or totality assumption on the inverse graph. -/
theorem not_internalInj_powersetOmega_omega (N : ZFCTransModel.{u}) :
    ¬ InternalInj N (powersetOmegaObj N) ZFSet.omega := by
  rintro ⟨f, hf⟩
  let d := cantorDiagonal N f
  have hdM : d ∈ N.carrier := cantorDiagonal_mem N hf.isInternalMap.1
  have hdsub : d ⊆ ZFSet.omega := by
    intro n hn
    exact (mem_cantorDiagonal.mp hn).1
  have hdP : d ∈ powersetOmegaObj N := mem_powersetOmegaObj.mpr ⟨hdM, hdsub⟩
  obtain ⟨n, hdn, _⟩ := hf.isInternalMap.2.2 d hdP
  have hnω : n ∈ ZFSet.omega := hf.isInternalMap.mem_cod hdn
  have hnM : n ∈ N.carrier := N.transitive N.omega_mem hnω
  have hiff : n ∈ d ↔ n ∉ d := by
    constructor
    · intro hn
      exact fun hn' => ((mem_cantorDiagonal.mp hn).2 ⟨d, hdM⟩ hdn) hn'
    · intro hn
      apply mem_cantorDiagonal.mpr
      refine ⟨hnω, ?_⟩
      intro x hxn
      have hxP : x.1 ∈ powersetOmegaObj N := hf.isInternalMap.mem_dom hxn
      have hxd : x.1 = d := hf.2 x.1 hxP d hdP n hxn hdn
      intro hnx
      have hnd : n ∈ d := hxd ▸ hnx
      exact hn hnd
  by_cases hn : n ∈ d
  · exact (hiff.mp hn) hn
  · exact hn (hiff.mpr hn)

/-- No internal ordinal predecessor of `ω₁` covers the internal reals.
A hypothetical cover would yield an injection of the reals into its countable
domain, contradicting internal Cantor diagonalization. -/
theorem not_graphSurjective_predecessor_to_powersetOmega
    (N : ZFCTransModel.{u}) {w α f : ZFSet.{u}}
    (hw : IsInternalOmega1 N w) (hα : IsInternalOrdinal N α) (hαw : α ∈ w)
    (hf : f ∈ N.carrier) (hfunc : ZFSet.IsFunc α (powersetOmegaObj N) f) :
    ¬ CHGraphs.GraphSurjective f (powersetOmegaObj N) := by
  intro hsurj
  apply not_internalInj_powersetOmega_omega N
  apply InternalInj.trans (powersetOmegaObj_mem N) N.omega_mem
  · exact exists_internalInj_section_of_ordinal_surjection N
      (powersetOmegaObj_mem N) hα hf hfunc hsurj
  · exact hw.predecessors_countable α hα hαw

/-- `y` is a value in `P` not used at any `R`-predecessor of `x` in `f`. -/
def Fresh (C : Set ZFSet.{u}) (P R x f y : ZFSet.{u}) : Prop :=
  y ∈ P ∧ ∀ u : C, ZFSet.pair u.1 x ∈ R → ZFSet.pair u.1 y ∉ f

/-- `y` is the `s`-least fresh value. -/
def LeastFresh (C : Set ZFSet.{u}) (P s R x f y : ZFSet.{u}) : Prop :=
  Fresh C P R x f y ∧ ∀ z : C, Fresh C P R x f z.1 → ZFSet.pair y z.1 ∈ s

/-- No value in `P` is fresh. -/
def NoFresh (C : Set ZFSet.{u}) (P R x f : ZFSet.{u}) : Prop :=
  ∀ z : C, ¬ Fresh C P R x f z.1

/-- Emptiness checked on a transitive carrier. -/
def EmptyOn (C : Set ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∀ z : C, z.1 ∉ y

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Some predecessor of `x` already has value `y` in `f`. -/
def usedAt {α : Type} {n : ℕ} (R x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.Architecture.pairMem (newVar n) (lift x) (lift R)) ⊓
    (ZFCForcingHL.Architecture.pairMem (newVar n) (lift y) (lift f))).ex

/-- A value in `P` not previously used. -/
def freshAt {α : Type} {n : ℕ} (P R x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem y P ⊓ (usedAt R x f y).not

/-- There is no fresh value. -/
def noFreshAt {α : Type} {n : ℕ} (P R x f : Term α n) :
    setLanguage.BoundedFormula α n :=
  (freshAt (lift P) (lift R) (lift x) (lift f) (newVar n)).not.all

/-- The `s`-least fresh value. -/
def leastFreshAt {α : Type} {n : ℕ} (P s R x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  freshAt P R x f y ⊓
    ((freshAt (lift P) (lift R) (lift x) (lift f) (newVar n)).imp
      (ZFCForcingHL.Architecture.pairMem (lift y) (newVar n) (lift s))).all

/-- First-order emptiness of a term. -/
def emptyAt {α : Type} {n : ℕ} (y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (mem (newVar n) (lift y)).not.all

/-- Static parameters are `P,s,R`; distinguished variables are `x,f,y`. -/
def levyFreshStep : setLanguage.BoundedFormula (Fin 3 ⊕ Fin 3) 0 :=
  leastFreshAt (param (Sum.inl 0)) (param (Sum.inl 1)) (param (Sum.inl 2))
      (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2)) ⊔
    (noFreshAt (param (Sum.inl 0)) (param (Sum.inl 2))
      (param (Sum.inr 0)) (param (Sum.inr 1)) ⊓
      emptyAt (param (Sum.inr 2)))

/-- Unary freshness predicate with parameters `P,s,R,x,f`. -/
def freshPredicate : setLanguage.BoundedFormula (Fin 5) 1 :=
  freshAt (param 0) (param 2) (param 3) (param 4) (bvar 0)

/-- The output is a fresh value prescribed by the collapse graph `c`. -/
def preferredAt {α : Type} {n : ℕ} (P R c x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (((ZFCForcingHL.Architecture.pairMem (lift x) (newVar n) (lift c)) ⊓
      freshAt (lift P) (lift R) (lift x) (lift f) (newVar n)) ⊓
    eq (lift y) (newVar n)).ex

/-- Some value prescribed by `c` is fresh. -/
def hasPreferredAt {α : Type} {n : ℕ} (P R c x f : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.Architecture.pairMem (lift x) (newVar n) (lift c)) ⊓
    freshAt (lift P) (lift R) (lift x) (lift f) (newVar n)).ex

/-- Static parameters are `P,s,R,c`; distinguished variables are `x,f,y`. -/
def levyCollapseStep : setLanguage.BoundedFormula (Fin 4 ⊕ Fin 3) 0 :=
  preferredAt (param (Sum.inl 0)) (param (Sum.inl 2)) (param (Sum.inl 3))
      (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2)) ⊔
    ((hasPreferredAt (param (Sum.inl 0)) (param (Sum.inl 2)) (param (Sum.inl 3))
        (param (Sum.inr 0)) (param (Sum.inr 1))).not ⊓
      (leastFreshAt (param (Sum.inl 0)) (param (Sum.inl 1)) (param (Sum.inl 2))
          (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2)) ⊔
        (noFreshAt (param (Sum.inl 0)) (param (Sum.inl 2))
          (param (Sum.inr 0)) (param (Sum.inr 1)) ⊓
          emptyAt (param (Sum.inr 2)))))

end SetFormula

section FreshStepSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_usedAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.usedAt R x f y).Realize v xs ↔
      ∃ u : C, ZFSet.pair u.1 (x.realize (Sum.elim v xs)).1 ∈
          (R.realize (Sum.elim v xs)).1 ∧
        ZFSet.pair u.1 (y.realize (Sum.elim v xs)).1 ∈
          (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.usedAt, ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

theorem realize_freshAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.freshAt P R x f y).Realize v xs ↔
      Fresh C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.freshAt, Fresh, realize_usedAt htrans hpair]
  aesop

theorem realize_noFreshAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R x f : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.noFreshAt P R x f).Realize v xs ↔
      NoFresh C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.noFreshAt, NoFresh, realize_freshAt htrans hpair]

theorem realize_leastFreshAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P s R x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.leastFreshAt P s R x f y).Realize v xs ↔
      LeastFresh C (P.realize (Sum.elim v xs)).1 (s.realize (Sum.elim v xs)).1
        (R.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.leastFreshAt, LeastFresh, realize_freshAt htrans hpair,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

theorem realize_emptyAt (y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.emptyAt y).Realize v xs ↔
      EmptyOn C (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.emptyAt, EmptyOn]

end FreshStepSemantics

theorem stepRealize_levyFreshStep (N : ZFCTransModel.{u})
    (π : Fin 3 → N.carrier) (x f y : N.carrier) :
    InternalRecursion.StepRealize N.carrier SetFormula.levyFreshStep π x f y ↔
      LeastFresh N.carrier (π 0).1 (π 1).1 (π 2).1 x.1 f.1 y.1 ∨
        (NoFresh N.carrier (π 0).1 (π 2).1 x.1 f.1 ∧ EmptyOn N.carrier y.1) := by
  let _ := carrierStructure N.carrier
  simp [InternalRecursion.StepRealize, SetFormula.levyFreshStep,
    realize_leastFreshAt N.transitive N.pair_mem,
    realize_noFreshAt N.transitive N.pair_mem, realize_emptyAt]

/-- A preferred fresh output of the collapse graph. -/
def PreferredOutput (C : Set ZFSet.{u}) (P R c x f y : ZFSet.{u}) : Prop :=
  ∃ p : C, ZFSet.pair x p.1 ∈ c ∧ Fresh C P R x f p.1 ∧ y = p.1

/-- Some prescribed value is fresh. -/
def HasPreferred (C : Set ZFSet.{u}) (P R c x f : ZFSet.{u}) : Prop :=
  ∃ p : C, ZFSet.pair x p.1 ∈ c ∧ Fresh C P R x f p.1

section CollapseStepSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_preferredAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R c x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.preferredAt P R c x f y).Realize v xs ↔
      PreferredOutput C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.preferredAt, PreferredOutput,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    realize_freshAt htrans hpair]

theorem realize_hasPreferredAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R c x f : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.hasPreferredAt P R c x f).Realize v xs ↔
      HasPreferred C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.hasPreferredAt, HasPreferred,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    realize_freshAt htrans hpair]

end CollapseStepSemantics

theorem stepRealize_levyCollapseStep (N : ZFCTransModel.{u})
    (π : Fin 4 → N.carrier) (x f y : N.carrier) :
    InternalRecursion.StepRealize N.carrier SetFormula.levyCollapseStep π x f y ↔
      PreferredOutput N.carrier (π 0).1 (π 2).1 (π 3).1 x.1 f.1 y.1 ∨
        (¬ HasPreferred N.carrier (π 0).1 (π 2).1 (π 3).1 x.1 f.1 ∧
          (LeastFresh N.carrier (π 0).1 (π 1).1 (π 2).1 x.1 f.1 y.1 ∨
            (NoFresh N.carrier (π 0).1 (π 2).1 x.1 f.1 ∧ EmptyOn N.carrier y.1))) := by
  let _ := carrierStructure N.carrier
  simp [InternalRecursion.StepRealize, SetFormula.levyCollapseStep,
    realize_preferredAt N.transitive N.pair_mem,
    realize_hasPreferredAt N.transitive N.pair_mem,
    realize_leastFreshAt N.transitive N.pair_mem,
    realize_noFreshAt N.transitive N.pair_mem, realize_emptyAt]

theorem levyCollapseStep_extensional (N : ZFCTransModel.{u})
    (P S R C : N.carrier) :
    InternalRecursion.StepExtensional N SetFormula.levyCollapseStep ![P, S, R, C] R := by
  intro x f g y hagree
  rw [stepRealize_levyCollapseStep, stepRealize_levyCollapseStep]
  have hfresh (z : N.carrier) :
      Fresh N.carrier P.1 R.1 x.1 f.1 z.1 ↔ Fresh N.carrier P.1 R.1 x.1 g.1 z.1 := by
    constructor
    · rintro ⟨hzP, hz⟩
      refine ⟨hzP, ?_⟩
      intro u hux huy
      exact hz u hux ((hagree u z hux).mpr huy)
    · rintro ⟨hzP, hz⟩
      refine ⟨hzP, ?_⟩
      intro u hux huy
      exact hz u hux ((hagree u z hux).mp huy)
  have hpref (z : N.carrier) :
      PreferredOutput N.carrier P.1 R.1 C.1 x.1 f.1 z.1 ↔
        PreferredOutput N.carrier P.1 R.1 C.1 x.1 g.1 z.1 := by
    constructor
    · rintro ⟨p, hxp, hp, hz⟩
      exact ⟨p, hxp, (hfresh p).mp hp, hz⟩
    · rintro ⟨p, hxp, hp, hz⟩
      exact ⟨p, hxp, (hfresh p).mpr hp, hz⟩
  have hhas : HasPreferred N.carrier P.1 R.1 C.1 x.1 f.1 ↔
      HasPreferred N.carrier P.1 R.1 C.1 x.1 g.1 := by
    constructor
    · rintro ⟨p, hxp, hp⟩
      exact ⟨p, hxp, (hfresh p).mp hp⟩
    · rintro ⟨p, hxp, hp⟩
      exact ⟨p, hxp, (hfresh p).mpr hp⟩
  apply or_congr
  · exact hpref y
  · apply and_congr
    · exact not_congr hhas
    · apply or_congr
      · apply and_congr
        · exact hfresh y
        · apply forall_congr'
          intro z
          exact imp_congr (hfresh z) Iff.rfl
      · apply and_congr
        · apply forall_congr'
          intro z
          exact not_congr (hfresh z)
        · exact Iff.rfl

theorem levyCollapseStep_unique (N : ZFCTransModel.{u})
    (P S R C B : N.carrier) {w : ZFSet.{u}}
    (hs : IsInternalWellOrder N.carrier P.1 S.1)
    (hc : ZFSet.IsFunc w P.1 C.1) :
    InternalRecursion.StepUnique N SetFormula.levyCollapseStep ![P, S, R, C] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_levyCollapseStep] at hy hz
  rcases hy with hy | ⟨hny, hy⟩ <;> rcases hz with hz | ⟨hnz, hz⟩
  · obtain ⟨p, hxp, _hp, hy⟩ := hy
    obtain ⟨q, hxq, _hq, hz⟩ := hz
    apply Subtype.ext
    exact hy.trans ((isFunc_value_unique' hc hxp hxq).trans hz.symm)
  · obtain ⟨p, hxp, hp, _⟩ := hy
    exact False.elim (hnz ⟨p, hxp, hp⟩)
  · obtain ⟨p, hxp, hp, _⟩ := hz
    exact False.elim (hny ⟨p, hxp, hp⟩)
  · rcases hy with hy | hy <;> rcases hz with hz | hz
    · apply Subtype.ext
      exact hs.antisymm hy.1.1 hz.1.1 (hy.2 z hz.1) (hz.2 y hy.1)
    · exact False.elim (hz.1 y hy.1)
    · exact False.elim (hy.1 z hz.1)
    · apply Subtype.ext
      apply ZFSet.ext
      intro t
      constructor
      · intro ht
        exact False.elim (hy.2 ⟨t, N.transitive y.2 ht⟩ ht)
      · intro ht
        exact False.elim (hz.2 ⟨t, N.transitive z.2 ht⟩ ht)

theorem exists_leastFresh_of_exists_fresh (N : ZFCTransModel.{u})
    (P S R : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 S.1)
    (x f : N.carrier)
    (hex : ∃ y : N.carrier, Fresh N.carrier P.1 R.1 x.1 f.1 y.1) :
    ∃ y : N.carrier, y.1 ∈ P.1 ∧ LeastFresh N.carrier P.1 S.1 R.1 x.1 f.1 y.1 := by
  let b : ZFSet.{u} := ZFSet.sep
    (fun y => Fresh N.carrier P.1 R.1 x.1 f.1 y) P.1
  have hbM : b ∈ N.carrier := by
    apply ZFCForcingTheorem.sep_mem_of_unaryRealize P.2 _
      SetFormula.freshPredicate ![P, S, R, x, f]
    intro z _hz
    let _ := carrierStructure N.carrier
    simp [UnaryRealize, SetFormula.freshPredicate,
      realize_freshAt N.transitive N.pair_mem]
  have hbsub : b ⊆ P.1 := by
    intro z hz
    exact (ZFSet.mem_sep.mp hz).1
  have hbne : b ≠ ∅ := by
    obtain ⟨y, hy⟩ := hex
    intro hbe
    have hyb : y.1 ∈ b := ZFSet.mem_sep.mpr ⟨hy.1, hy⟩
    rw [hbe] at hyb
    exact ZFSet.notMem_empty y.1 hyb
  obtain ⟨m, hmb, hmin⟩ := hs.least b hbM hbsub hbne
  have hmM : m ∈ N.carrier := N.transitive hbM hmb
  have hmFresh : Fresh N.carrier P.1 R.1 x.1 f.1 m := (ZFSet.mem_sep.mp hmb).2
  let mc : N.carrier := ⟨m, hmM⟩
  refine ⟨mc, hmFresh.1, hmFresh, ?_⟩
  intro z hz
  exact hmin z.1 (ZFSet.mem_sep.mpr ⟨hz.1, hz⟩)

theorem levyCollapseStep_total (N : ZFCTransModel.{u})
    (P S R C : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 S.1)
    (hempty : (∅ : ZFSet.{u}) ∈ P.1) :
    InternalRecursion.StepTotal N SetFormula.levyCollapseStep ![P, S, R, C] P := by
  intro x f
  by_cases hp : HasPreferred N.carrier P.1 R.1 C.1 x.1 f.1
  · obtain ⟨p, hxp, hfresh⟩ := hp
    refine ⟨p, hfresh.1,
      (stepRealize_levyCollapseStep N ![P, S, R, C] x f p).mpr
        (Or.inl ⟨p, hxp, hfresh, rfl⟩)⟩
  · by_cases hex : ∃ y : N.carrier, Fresh N.carrier P.1 R.1 x.1 f.1 y.1
    · obtain ⟨y, hyP, hy⟩ := exists_leastFresh_of_exists_fresh N P S R hs x f hex
      refine ⟨y, hyP, (stepRealize_levyCollapseStep N ![P, S, R, C] x f y).mpr
        (Or.inr ⟨hp, Or.inl hy⟩)⟩
    · let y : N.carrier := ⟨∅, empty_mem N⟩
      refine ⟨y, hempty, (stepRealize_levyCollapseStep N ![P, S, R, C] x f y).mpr
        (Or.inr ⟨hp, Or.inr ⟨?_, ?_⟩⟩)⟩
      · intro z hz
        exact hex ⟨z, hz⟩
      · intro z hz
        exact ZFSet.notMem_empty z.1 hz

theorem levyFreshStep_extensional (N : ZFCTransModel.{u})
    (P s R : N.carrier) :
    InternalRecursion.StepExtensional N SetFormula.levyFreshStep ![P, s, R] R := by
  intro x f g y hagree
  rw [stepRealize_levyFreshStep, stepRealize_levyFreshStep]
  have hfresh (z : N.carrier) :
      Fresh N.carrier P.1 R.1 x.1 f.1 z.1 ↔ Fresh N.carrier P.1 R.1 x.1 g.1 z.1 := by
    constructor
    · rintro ⟨hzP, hz⟩
      refine ⟨hzP, ?_⟩
      intro u hux huy
      exact hz u hux ((hagree u z hux).mpr huy)
    · rintro ⟨hzP, hz⟩
      refine ⟨hzP, ?_⟩
      intro u hux huy
      exact hz u hux ((hagree u z hux).mp huy)
  apply or_congr
  · apply and_congr
    · exact hfresh y
    · apply forall_congr'
      intro z
      exact imp_congr (hfresh z) Iff.rfl
  · apply and_congr
    · apply forall_congr'
      intro z
      exact not_congr (hfresh z)
    · exact Iff.rfl

theorem levyFreshStep_unique (N : ZFCTransModel.{u})
    (P s R B : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 s.1) :
    InternalRecursion.StepUnique N SetFormula.levyFreshStep ![P, s, R] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_levyFreshStep] at hy hz
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · apply Subtype.ext
    exact hs.antisymm hy.1.1 hz.1.1 (hy.2 z hz.1) (hz.2 y hy.1)
  · exact False.elim (hz.1 y hy.1)
  · exact False.elim (hy.1 z hz.1)
  · apply Subtype.ext
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      exact False.elim (hy.2 ⟨t, N.transitive y.2 ht⟩ ht)
    · intro ht
      exact False.elim (hz.2 ⟨t, N.transitive z.2 ht⟩ ht)

theorem levyFreshStep_total (N : ZFCTransModel.{u})
    (P s R : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 s.1)
    (hempty : (∅ : ZFSet.{u}) ∈ P.1) :
    InternalRecursion.StepTotal N SetFormula.levyFreshStep ![P, s, R] P := by
  intro x f
  by_cases hex : ∃ y : N.carrier, Fresh N.carrier P.1 R.1 x.1 f.1 y.1
  · let b : ZFSet.{u} := ZFSet.sep
      (fun y => Fresh N.carrier P.1 R.1 x.1 f.1 y) P.1
    have hbM : b ∈ N.carrier := by
      apply ZFCForcingTheorem.sep_mem_of_unaryRealize P.2 _
        SetFormula.freshPredicate ![P, s, R, x, f]
      intro z _hz
      let _ := carrierStructure N.carrier
      simp [UnaryRealize, SetFormula.freshPredicate,
        realize_freshAt N.transitive N.pair_mem]
    have hbsub : b ⊆ P.1 := by
      intro z hz
      exact (ZFSet.mem_sep.mp hz).1
    have hbne : b ≠ ∅ := by
      obtain ⟨y, hy⟩ := hex
      intro hbe
      have hyb : y.1 ∈ b := ZFSet.mem_sep.mpr ⟨hy.1, hy⟩
      rw [hbe] at hyb
      exact ZFSet.notMem_empty y.1 hyb
    obtain ⟨m, hmb, hmin⟩ := hs.least b hbM hbsub hbne
    have hmM : m ∈ N.carrier := N.transitive hbM hmb
    have hmFresh : Fresh N.carrier P.1 R.1 x.1 f.1 m := (ZFSet.mem_sep.mp hmb).2
    let mc : N.carrier := ⟨m, hmM⟩
    refine ⟨mc, hmFresh.1, (stepRealize_levyFreshStep N ![P, s, R] x f mc).mpr
      (Or.inl ⟨hmFresh, ?_⟩)⟩
    intro z hz
    exact hmin z.1 (ZFSet.mem_sep.mpr ⟨hz.1, hz⟩)
  · let y : N.carrier := ⟨∅, empty_mem N⟩
    refine ⟨y, hempty, (stepRealize_levyFreshStep N ![P, s, R] x f y).mpr
      (Or.inr ⟨?_, ?_⟩)⟩
    · intro z hz
      exact hex ⟨z, hz⟩
    · intro z hz
      exact ZFSet.notMem_empty z.1 hz

/-- Restrict a graph to domain `x`, with codomain bound `P`. -/
noncomputable def restrictGraph (f x P : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun u y => u ∈ x ∧ ZFSet.pair u y ∈ f) x P

@[simp] theorem pair_mem_restrictGraph {f x P u y : ZFSet.{u}} :
    ZFSet.pair u y ∈ restrictGraph f x P ↔
      u ∈ x ∧ y ∈ P ∧ ZFSet.pair u y ∈ f := by
  rw [restrictGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨u', hu, y', hy, hp, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hu, hy, h.2⟩
  · rintro ⟨hu, hy, h⟩
    exact ⟨u, hu, y, hy, rfl, hu, h⟩

theorem restrictGraph_mem (N : ZFCTransModel.{u}) {f x P : ZFSet.{u}}
    (hf : f ∈ N.carrier) (hx : x ∈ N.carrier) (hP : P ∈ N.carrier) :
    restrictGraph f x P ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hx hP (fun u y => u ∈ x ∧ ZFSet.pair u y ∈ f)
    ((ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar (n := 2) 1)
        (ZFCForcingHL.SetFormula.param 0)) ⊓
      (ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 1)
        (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.param 1)))
    ![⟨x, hx⟩, ⟨f, hf⟩]
  intro u y
  let _ := carrierStructure N.carrier
  simp [BinaryRealize, ZFCForcingHL.Architecture.realize_pairMem N.transitive N.pair_mem]

theorem isFunc_restrictGraph {w x P F : ZFSet.{u}}
    (hord : ZFSet.IsOrdinal w) (hxw : x ∈ w) (hF : ZFSet.IsFunc w P F) :
    ZFSet.IsFunc x P (restrictGraph F x P) := by
  constructor
  · intro z hz
    rw [restrictGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨u, hu, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hu, hy⟩
  · intro u hux
    have huw : u ∈ w := hord.subset_of_mem hxw hux
    obtain ⟨y, hy, huniq⟩ := hF.2 u huw
    have hyP : y ∈ P := CHGraphs.pair_mem_right hF hy
    refine ⟨y, pair_mem_restrictGraph.mpr ⟨hux, hyP, hy⟩, ?_⟩
    intro z hz
    exact huniq z (pair_mem_restrictGraph.mp hz).2.2

/-- If no value is fresh at `x`, restricting a graph to `x` covers `P`. -/
theorem graphSurjective_restrictGraph_of_noFresh (N : ZFCTransModel.{u})
    {w x P F : ZFSet.{u}} (hP : P ∈ N.carrier)
    (hno : NoFresh N.carrier P (ChoiceCheck.CheckRecursion.membershipRelation w) x F) :
    CHGraphs.GraphSurjective (restrictGraph F x P) P := by
  intro y hyP
  have hyM : y ∈ N.carrier := N.transitive hP hyP
  have hnot := hno ⟨y, hyM⟩
  have hex : ∃ u : N.carrier,
      ZFSet.pair u.1 x ∈ ChoiceCheck.CheckRecursion.membershipRelation w ∧
        ZFSet.pair u.1 y ∈ F := by
    by_contra h
    apply hnot
    refine ⟨hyP, ?_⟩
    intro u hux huy
    exact h ⟨u, hux, huy⟩
  obtain ⟨u, hux, huy⟩ := hex
  have hu := ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hux
  exact ⟨u.1, pair_mem_restrictGraph.mpr ⟨hu.2.2, hyP, huy⟩⟩

/-- Every faithful internal `ω₁` injects into the internal reals.
The graph is defined by internal well-founded recursion: at an ordinal `x`,
choose the least real not used at any predecessor.  If no such real existed,
restriction to `x` would cover the reals, contradicting countability of `x`
and internal Cantor diagonalization. -/
theorem internalInj_omega1_to_powersetOmega (N : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : IsInternalOmega1 N w) :
    InternalInj N w (powersetOmegaObj N) := by
  let A : N.carrier := ⟨w, hw.ordinal.1⟩
  let P : N.carrier := ⟨powersetOmegaObj N, powersetOmegaObj_mem N⟩
  obtain ⟨s, hs⟩ := N.choice P.2
  let S : N.carrier := ⟨s, hs.relation_mem⟩
  let R : N.carrier := ⟨ChoiceCheck.CheckRecursion.membershipRelation w,
    ChoiceCheck.CheckRecursion.membershipRelation_mem N A⟩
  have hRwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) := by
    apply ZFSet.mem_wf.mono
    intro x y hxy
    exact (ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hxy).2.2
  have hRsub : R.1 ⊆ ZFSet.prod A.1 A.1 := by
    intro z hz
    change z ∈ ChoiceCheck.CheckRecursion.membershipRelation w at hz
    rw [ChoiceCheck.CheckRecursion.membershipRelation, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  have hempty : (∅ : ZFSet.{u}) ∈ P.1 := by
    apply mem_powersetOmegaObj.mpr
    refine ⟨empty_mem N, ?_⟩
    intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  obtain ⟨F, hFfunc, hFrec⟩ :=
    InternalRecursion.internal_recursion_exists N SetFormula.levyFreshStep
      ![P, S, R] A P R hRwf (levyFreshStep_extensional N P S R)
      (levyFreshStep_unique N P S R P hs) (levyFreshStep_total N P S R hs hempty)
      hRsub
  have hFresh : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      Fresh N.carrier P.1 R.1 x.1 F.1 y.1 := by
    intro x y hxy
    have hstep := (stepRealize_levyFreshStep N ![P, S, R] x F y).mp (hFrec x y hxy)
    rcases hstep with hleast | hdefault
    · exact hleast.1
    · exfalso
      have hxw : x.1 ∈ w := (ZFSet.pair_mem_prod.mp (hFfunc.1 hxy)).1
      have hxord : IsInternalOrdinal N x.1 := ⟨x.2, hw.ordinal.2.mem hxw⟩
      have hgM : restrictGraph F.1 x.1 P.1 ∈ N.carrier :=
        restrictGraph_mem N F.2 x.2 P.2
      have hgfunc : ZFSet.IsFunc x.1 P.1 (restrictGraph F.1 x.1 P.1) :=
        isFunc_restrictGraph hw.ordinal.2 hxw hFfunc
      have hsurj : CHGraphs.GraphSurjective (restrictGraph F.1 x.1 P.1) P.1 :=
        graphSurjective_restrictGraph_of_noFresh N P.2 hdefault.1
      exact not_graphSurjective_predecessor_to_powersetOmega N hw hxord hxw
        hgM hgfunc hsurj
  refine ⟨F.1, ⟨⟨F.2, hFfunc⟩, ?_⟩⟩
  intro x₁ hx₁ x₂ hx₂ y h₁ h₂
  let X₁ : N.carrier := ⟨x₁, N.transitive hw.ordinal.1 hx₁⟩
  let X₂ : N.carrier := ⟨x₂, N.transitive hw.ordinal.1 hx₂⟩
  have hyP : y ∈ P.1 := CHGraphs.pair_mem_right hFfunc h₁
  let Y : N.carrier := ⟨y, N.transitive P.2 hyP⟩
  have hf₁ := hFresh X₁ Y h₁
  have hf₂ := hFresh X₂ Y h₂
  obtain hmem | heq | hmem := ZFSet.IsOrdinal.mem_trichotomous
    (hw.ordinal.2.mem hx₁) (hw.ordinal.2.mem hx₂)
  · exact False.elim (hf₂.2 X₁
      (ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr ⟨hx₁, hx₂, hmem⟩) h₁)
  · exact heq
  · exact False.elim (hf₁.2 X₂
      (ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr ⟨hx₂, hx₁, hmem⟩) h₂)

/-- A surjection from an internal `ω₁` onto the internal reals has a
definable internal bijection.  The recursion prefers the value of the given
surjection and otherwise pads with the least fresh real. -/
theorem internalBij_omega1_powersetOmega_of_surjection
    (N : ZFCTransModel.{u}) {w c : ZFSet.{u}}
    (hw : IsInternalOmega1 N w) (hcM : c ∈ N.carrier)
    (hc : ZFSet.IsFunc w (powersetOmegaObj N) c)
    (hsurj : CHGraphs.GraphSurjective c (powersetOmegaObj N)) :
    InternalBij N w (powersetOmegaObj N) := by
  let A : N.carrier := ⟨w, hw.ordinal.1⟩
  let P : N.carrier := ⟨powersetOmegaObj N, powersetOmegaObj_mem N⟩
  let C : N.carrier := ⟨c, hcM⟩
  obtain ⟨s, hs⟩ := N.choice P.2
  let S : N.carrier := ⟨s, hs.relation_mem⟩
  let R : N.carrier := ⟨ChoiceCheck.CheckRecursion.membershipRelation w,
    ChoiceCheck.CheckRecursion.membershipRelation_mem N A⟩
  have hRwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) := by
    apply ZFSet.mem_wf.mono
    intro x y hxy
    exact (ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hxy).2.2
  have hRsub : R.1 ⊆ ZFSet.prod A.1 A.1 := by
    intro z hz
    change z ∈ ChoiceCheck.CheckRecursion.membershipRelation w at hz
    rw [ChoiceCheck.CheckRecursion.membershipRelation, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  have hempty : (∅ : ZFSet.{u}) ∈ P.1 := by
    apply mem_powersetOmegaObj.mpr
    refine ⟨empty_mem N, ?_⟩
    intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  obtain ⟨F, hFfunc, hFrec⟩ :=
    InternalRecursion.internal_recursion_exists N SetFormula.levyCollapseStep
      ![P, S, R, C] A P R hRwf (levyCollapseStep_extensional N P S R C)
      (levyCollapseStep_unique N P S R C P hs hc)
      (levyCollapseStep_total N P S R C hs hempty) hRsub
  have hFresh : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      Fresh N.carrier P.1 R.1 x.1 F.1 y.1 := by
    intro x y hxy
    have hstep := (stepRealize_levyCollapseStep N ![P, S, R, C] x F y).mp
      (hFrec x y hxy)
    rcases hstep with ⟨p, _hxp, hp, hy⟩ | ⟨_hnp, hrest⟩
    · rw [hy]
      exact hp
    · rcases hrest with hleast | hdefault
      · exact hleast.1
      · exfalso
        have hxw : x.1 ∈ w := (ZFSet.pair_mem_prod.mp (hFfunc.1 hxy)).1
        have hxord : IsInternalOrdinal N x.1 := ⟨x.2, hw.ordinal.2.mem hxw⟩
        have hgM : restrictGraph F.1 x.1 P.1 ∈ N.carrier :=
          restrictGraph_mem N F.2 x.2 P.2
        have hgfunc : ZFSet.IsFunc x.1 P.1 (restrictGraph F.1 x.1 P.1) :=
          isFunc_restrictGraph hw.ordinal.2 hxw hFfunc
        have hcover : CHGraphs.GraphSurjective (restrictGraph F.1 x.1 P.1) P.1 :=
          graphSurjective_restrictGraph_of_noFresh N P.2 hdefault.1
        exact not_graphSurjective_predecessor_to_powersetOmega N hw hxord hxw
          hgM hgfunc hcover
  have hinj : IsInternalInj N F.1 w P.1 := by
    refine ⟨⟨F.2, hFfunc⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    let X₁ : N.carrier := ⟨x₁, N.transitive hw.ordinal.1 hx₁⟩
    let X₂ : N.carrier := ⟨x₂, N.transitive hw.ordinal.1 hx₂⟩
    have hyP : y ∈ P.1 := CHGraphs.pair_mem_right hFfunc h₁
    let Y : N.carrier := ⟨y, N.transitive P.2 hyP⟩
    have hf₁ := hFresh X₁ Y h₁
    have hf₂ := hFresh X₂ Y h₂
    obtain hmem | heq | hmem := ZFSet.IsOrdinal.mem_trichotomous
      (hw.ordinal.2.mem hx₁) (hw.ordinal.2.mem hx₂)
    · exact False.elim (hf₂.2 X₁
        (ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr ⟨hx₁, hx₂, hmem⟩) h₁)
    · exact heq
    · exact False.elim (hf₁.2 X₂
        (ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr ⟨hx₂, hx₁, hmem⟩) h₂)
  refine ⟨F.1, ⟨hinj, ?_⟩⟩
  intro y hyP
  have hyM : y ∈ N.carrier := N.transitive P.2 hyP
  let Y : N.carrier := ⟨y, hyM⟩
  obtain ⟨x, hxyC⟩ := hsurj y hyP
  have hxw : x ∈ w := CHGraphs.pair_mem_left hc hxyC
  let X : N.carrier := ⟨x, N.transitive hw.ordinal.1 hxw⟩
  by_cases hfresh : Fresh N.carrier P.1 R.1 x F.1 y
  · obtain ⟨z, hxz, _⟩ := hFfunc.2 x hxw
    have hzP : z ∈ P.1 := CHGraphs.pair_mem_right hFfunc hxz
    let Z : N.carrier := ⟨z, N.transitive P.2 hzP⟩
    have hstepZ := hFrec X Z hxz
    have hstepY : InternalRecursion.StepRealize N.carrier SetFormula.levyCollapseStep
        ![P, S, R, C] X F Y :=
      (stepRealize_levyCollapseStep N ![P, S, R, C] X F Y).mpr
        (Or.inl ⟨Y, hxyC, hfresh, rfl⟩)
    have hzy : Z = Y := levyCollapseStep_unique N P S R C P hs hc
      X F Z Y hzP hyP hstepZ hstepY
    have heq : z = y := congrArg Subtype.val hzy
    exact ⟨x, hxw, by simpa [heq] using hxz⟩
  · have hex : ∃ u : N.carrier, ZFSet.pair u.1 x ∈ R.1 ∧ ZFSet.pair u.1 y ∈ F.1 := by
      by_contra h
      apply hfresh
      refine ⟨hyP, ?_⟩
      intro u hux huy
      exact h ⟨u, hux, huy⟩
    obtain ⟨u, hux, huy⟩ := hex
    have hu := ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hux
    exact ⟨u.1, hu.1, huy⟩

/-- Lévy CH from an actual internal collapse surjection.  No bijection,
reverse injection, or additional graph-closure premise is assumed. -/
theorem CH_internal_of_levy_surjection {M N : ZFCTransModel.{u}}
    {w c : ZFSet.{u}} (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N)
    (hw : IsInternalOmega1 N w) (hcM : c ∈ N.carrier)
    (hc : ZFSet.IsFunc w (powersetOmegaObj M) c)
    (hsurj : CHGraphs.GraphSurjective c (powersetOmegaObj M)) : CH_internal N := by
  have hP : powersetOmegaObj N = powersetOmegaObj M :=
    powersetOmegaObj_eq_of_noAddsReal hsub hno
  have hcN : ZFSet.IsFunc w (powersetOmegaObj N) c := by rwa [hP]
  have hsurjN : CHGraphs.GraphSurjective c (powersetOmegaObj N) := by rwa [hP]
  have hbij := internalBij_omega1_powersetOmega_of_surjection N hw hcM hcN hsurjN
  apply CH_internal_of_levy_certificate hsub hno hw
  rwa [hP] at hbij

/-- The same Lévy bridge with the canonical forcing-extension premise. -/
theorem CH_internal_of_levy_surjection_ext {M N : ZFCTransModel.{u}}
    {w c : ZFSet.{u}} (hext : ForcingExtends M N) (hno : ¬ AddsReal M N)
    (hw : IsInternalOmega1 N w) (hcM : c ∈ N.carrier)
    (hc : ZFSet.IsFunc w (powersetOmegaObj M) c)
    (hsurj : CHGraphs.GraphSurjective c (powersetOmegaObj M)) : CH_internal N :=
  CH_internal_of_levy_surjection hext.carrier_subset hno hw hcM hc hsurj


/-- The constant graph from `ω` to the singleton `{∅}`. -/
def constantOmegaGraph : ZFSet.{u} :=
  ZFSet.prod ZFSet.omega ({∅} : ZFSet.{u})

theorem isFunc_constantOmegaGraph :
    ZFSet.IsFunc ZFSet.omega ({∅} : ZFSet.{u}) constantOmegaGraph := by
  constructor
  · intro z hz
    exact hz
  · intro x hx
    refine ⟨∅, ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.mem_singleton.mpr rfl⟩, ?_⟩
    intro y hy
    have hy' := (ZFSet.pair_mem_prod.mp hy).2
    exact ZFSet.mem_singleton.mp hy'

theorem graphSurjective_constantOmegaGraph :
    CHGraphs.GraphSurjective constantOmegaGraph ({∅} : ZFSet.{u}) := by
  intro y hy
  have rfl : y = ∅ := ZFSet.mem_singleton.mp hy
  exact ⟨∅, ZFSet.pair_mem_prod.mpr ⟨ZFSet.omega_zero, ZFSet.mem_singleton.mpr rfl⟩⟩

/-- Surjectivity from a well-ordered domain alone does not give a bijection.
This is the elementary obstruction to omitting the reverse injection in the
Lévy/Cantor--Bernstein bridge. -/
theorem wellOrdered_surjection_not_necessarily_bij :
    ∃ f s : ZFSet.{u},
      ZFSet.IsFunc ZFSet.omega ({∅} : ZFSet.{u}) f ∧
      CHGraphs.GraphSurjective f ({∅} : ZFSet.{u}) ∧
      IsInternalWellOrder fullZFCTransModel.carrier ZFSet.omega s ∧
      ¬ InternalBij fullZFCTransModel ZFSet.omega ({∅} : ZFSet.{u}) := by
  obtain ⟨s, hs⟩ := fullZFCTransModel.choice (mem_fullZFCTransModel ZFSet.omega)
  refine ⟨constantOmegaGraph, s, isFunc_constantOmegaGraph,
    graphSurjective_constantOmegaGraph, hs, ?_⟩
  rintro ⟨g, hg⟩
  have hmap := hg.isInternalMap
  have hzero : ZFSet.pair (∅ : ZFSet.{u}) ∅ ∈ g := by
    obtain ⟨y, hy, huniq⟩ := hmap.2.2 ∅ ZFSet.omega_zero
    have hy' : y = ∅ := ZFSet.mem_singleton.mp (hmap.mem_cod hy)
    simpa [hy'] using hy
  have hone : ZFSet.pair (insert (∅ : ZFSet.{u}) ∅) ∅ ∈ g := by
    obtain ⟨y, hy, huniq⟩ := hmap.2.2 (insert (∅ : ZFSet.{u}) ∅)
      (ZFSet.omega_succ ZFSet.omega_zero)
    have hy' : y = ∅ := ZFSet.mem_singleton.mp (hmap.mem_cod hy)
    simpa [hy'] using hy
  have heq := hg.isInternalInj.2 ∅ ZFSet.omega_zero (insert ∅ ∅)
    (ZFSet.omega_succ ZFSet.omega_zero) ∅ hzero hone
  have hmem : (∅ : ZFSet.{u}) ∈ insert ∅ ∅ := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  rw [← heq] at hmem
  exact ZFSet.notMem_empty ∅ hmem

end ZFCCohenLevy

#print axioms ZFCCohenLevy.exists_internalInj_section_of_wellOrdered_surjection
#print axioms ZFCCohenLevy.exists_internalInj_section_of_ordinal_surjection
#print axioms ZFCCohenLevy.not_internalInj_powersetOmega_omega
#print axioms ZFCCohenLevy.not_graphSurjective_predecessor_to_powersetOmega
#print axioms ZFCCohenLevy.internalInj_omega1_to_powersetOmega
#print axioms ZFCCohenLevy.internalBij_omega1_powersetOmega_of_surjection
#print axioms ZFCCohenLevy.CH_internal_of_levy_surjection
#print axioms ZFCCohenLevy.CH_internal_of_levy_surjection_ext
#print axioms ZFCCohenLevy.wellOrdered_surjection_not_necessarily_bij#print axioms ZFCCohenLevy.wellOrdered_surjection_not_necessarily_bij

namespace ZFCCohenLevy

open ZFCForcingHL

universe u

/-- The Lévy CH bridge with the bijection obtained specifically by internal
Cantor--Bernstein: fresh-real recursion gives the forward injection and least
fibres of the collapse give the reverse injection. -/
theorem CH_internal_of_levy_surjection_cantorBernstein {M N : ZFCTransModel.{u}}
    {w c : ZFSet.{u}} (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N)
    (hw : IsInternalOmega1 N w) (hcM : c ∈ N.carrier)
    (hc : ZFSet.IsFunc w (powersetOmegaObj M) c)
    (hsurj : CHGraphs.GraphSurjective c (powersetOmegaObj M)) : CH_internal N := by
  have hP : powersetOmegaObj N = powersetOmegaObj M :=
    powersetOmegaObj_eq_of_noAddsReal hsub hno
  have hcN : ZFSet.IsFunc w (powersetOmegaObj N) c := by rwa [hP]
  have hsurjN : CHGraphs.GraphSurjective c (powersetOmegaObj N) := by rwa [hP]
  obtain ⟨i, hi⟩ := internalInj_omega1_to_powersetOmega N hw
  obtain ⟨j, hj⟩ := ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
    (show IsInternalMap N c w (powersetOmegaObj N) from ⟨hcM, hcN⟩) hsurjN
    (powersetOmegaObj_mem N)
  have hbij : InternalBij N w (powersetOmegaObj N) :=
    ZFCForcingHL.CantorBernstein.internal_cantor_bernstein hi hj
  apply CH_internal_of_levy_certificate hsub hno hw
  rwa [hP] at hbij

/-- Forcing-extension form of the Cantor--Bernstein Lévy bridge. -/
theorem CH_internal_of_levy_surjection_cantorBernstein_ext {M N : ZFCTransModel.{u}}
    {w c : ZFSet.{u}} (hext : ForcingExtends M N) (hno : ¬ AddsReal M N)
    (hw : IsInternalOmega1 N w) (hcM : c ∈ N.carrier)
    (hc : ZFSet.IsFunc w (powersetOmegaObj M) c)
    (hsurj : CHGraphs.GraphSurjective c (powersetOmegaObj M)) : CH_internal N :=
  CH_internal_of_levy_surjection_cantorBernstein hext.carrier_subset hno hw hcM hc hsurj

#print axioms ZFCCohenLevy.CH_internal_of_levy_surjection_cantorBernstein
#print axioms ZFCCohenLevy.CH_internal_of_levy_surjection_cantorBernstein_ext

end ZFCCohenLevy


/-! ## Definable graph and condition infrastructure -/

/-
Definable graph and function infrastructure for the Cohen--Lévy development.

This file is intentionally isolated from the canonical modules.  All set
constructions whose internality is asserted use the formula-separation field of
`ZFCTransModel`; no external-separation premise is introduced.
-/

set_option warningAsError true

namespace ZFCForcingHL.CohenLevy

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

universe u

namespace SetFormula

/-- The distinguished set is an ordered pair `⟨x,y⟩` satisfying `φ(x,y)`.
The two bounded variables of `φ` are shifted past the distinguished variable
and its two existential witnesses. -/
def pairPredicate {n : ℕ} (φ : setLanguage.BoundedFormula (Fin n) 2) :
    setLanguage.BoundedFormula (Fin n) 1 :=
  (isKPair (bvar 0) (bvar 1) (bvar 2) ⊓ φ.liftAt 1 0).ex.ex

/-- Two successive bounded-variable lifts. -/
def lift2 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 2) := lift (lift t)

/-- Three successive bounded-variable lifts. -/
def lift3 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 3) := lift (lift2 t)

/-- Every member of `f` is an ordered pair with first coordinate in `a` and
second coordinate in `b`. -/
def graphEntries {α : Type} {n : ℕ} (a b f : Term α n) :
    setLanguage.BoundedFormula α n :=
  InternalNames.SetFormula.allMem f
    (InternalNames.SetFormula.exMem (lift a)
      (InternalNames.SetFormula.exMem (lift2 b)
        (isKPair (lift2 (newVar n)) (lift (newVar (n + 1))) (newVar (n + 2)))))

/-- Single-valuedness of a set of ordered pairs. -/
def functional {α : Type} {n : ℕ} (f : Term α n) : setLanguage.BoundedFormula α n :=
  (((pairMem (lift2 (newVar n)) (lift (newVar (n + 1))) (lift3 f) ⊓
      pairMem (lift2 (newVar n)) (newVar (n + 2)) (lift3 f)).imp
    (eq (lift (newVar (n + 1))) (newVar (n + 2)))).all.all.all)

/-- Every element of `a` has at least one value in the graph `f`. -/
def total {α : Type} {n : ℕ} (a f : Term α n) : setLanguage.BoundedFormula α n :=
  InternalNames.SetFormula.allMem a
    ((pairMem (lift (newVar n)) (newVar (n + 1)) (lift2 f)).ex)

/-- Injectivity of a graph on the stated domain. -/
def injective {α : Type} {n : ℕ} (a f : Term α n) : setLanguage.BoundedFormula α n :=
  InternalNames.SetFormula.allMem a
    (InternalNames.SetFormula.allMem (lift a)
      (((pairMem (lift2 (newVar n)) (newVar (n + 2)) (lift3 f) ⊓
          pairMem (lift (newVar (n + 1))) (newVar (n + 2)) (lift3 f)).imp
        (eq (lift2 (newVar n)) (lift (newVar (n + 1))))).all))

/-- The graph attains every element of the stated codomain. -/
def surjective {α : Type} {n : ℕ} (b f : Term α n) : setLanguage.BoundedFormula α n :=
  InternalNames.SetFormula.allMem b
    ((pairMem (newVar (n + 1)) (lift (newVar n)) (lift2 f)).ex)

/-- A total single-valued graph with exactly the stated domain and codomain. -/
def isFunc {α : Type} {n : ℕ} (a b f : Term α n) : setLanguage.BoundedFormula α n :=
  graphEntries a b f ⊓ (functional f ⊓ total a f)

/-- A total injective graph. -/
def graphInj {α : Type} {n : ℕ} (a b f : Term α n) : setLanguage.BoundedFormula α n :=
  isFunc a b f ⊓ injective a f

/-- A total surjective graph, without an injectivity clause. -/
def graphSurj {α : Type} {n : ℕ} (a b f : Term α n) : setLanguage.BoundedFormula α n :=
  isFunc a b f ⊓ surjective b f

/-- A total injective and surjective graph. -/
def graphBij {α : Type} {n : ℕ} (a b f : Term α n) : setLanguage.BoundedFormula α n :=
  graphInj a b f ⊓ surjective b f

/-- A possibly partial single-valued graph contained in `a×b`. -/
def partialFunc {α : Type} {n : ℕ} (a b f : Term α n) : setLanguage.BoundedFormula α n :=
  graphEntries a b f ⊓ functional f

/-- `f` is internally in bijection with an element of `o`.  With `o=ω`, this
is ordinary internal finiteness. -/
def finiteGraph {α : Type} {n : ℕ} (o f : Term α n) : setLanguage.BoundedFormula α n :=
  InternalNames.SetFormula.exMem o
    ((graphBij (lift (newVar n)) (lift2 f) (newVar (n + 1))).ex)

/-- `f` is covered by an element of `o`, with no injectivity requirement on
the covering map. -/
def finiteCoverGraph {α : Type} {n : ℕ} (o f : Term α n) :
    setLanguage.BoundedFormula α n :=
  InternalNames.SetFormula.exMem o
    ((graphSurj (lift (newVar n)) (lift2 f) (newVar (n + 1))).ex)

/-- `f` has an internal injection into `o`; with `o=ω`, this is internal
countability. -/
def countableGraph {α : Type} {n : ℕ} (o f : Term α n) : setLanguage.BoundedFormula α n :=
  (graphInj (lift f) (lift o) (newVar n)).ex

/-- Finite partial functions, for the concrete Cohen poset. -/
def finitePartialFunc {α : Type} {n : ℕ} (o a b f : Term α n) :
    setLanguage.BoundedFormula α n :=
  partialFunc a b f ⊓ finiteGraph o f

/-- Finite partial functions in the cover formulation. -/
def finiteCoverPartialFunc {α : Type} {n : ℕ} (o a b f : Term α n) :
    setLanguage.BoundedFormula α n :=
  partialFunc a b f ⊓ finiteCoverGraph o f

/-- Countable partial functions, for the countable-condition Lévy poset. -/
def countablePartialFunc {α : Type} {n : ℕ} (o a b f : Term α n) :
    setLanguage.BoundedFormula α n :=
  partialFunc a b f ⊓ countableGraph o f

end SetFormula

section BinaryGraph

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem unaryRealize_pairPredicate {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2) (params : Fin n → M.carrier)
    (z : M.carrier) :
    UnaryRealize M.carrier (SetFormula.pairPredicate φ) params z ↔
      ∃ x y : M.carrier, z.1 = ZFSet.pair x.1 y.1 ∧
        BinaryRealize M.carrier φ params x y := by
  change ((SetFormula.pairPredicate φ).Realize params ![z] ↔
    ∃ x y : M.carrier, z.1 = ZFSet.pair x.1 y.1 ∧ φ.Realize params ![x, y])
  simp only [SetFormula.pairPredicate,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier _ _ _
      M.transitive M.pair_mem]
  apply exists_congr; intro x
  apply exists_congr; intro y
  apply and_congr_right; intro _hp
  rw [FirstOrder.Language.BoundedFormula.realize_liftAt (Nat.zero_le 2)]
  have hvec : (Fin.snoc (Fin.snoc ![z] x) y ∘
      (fun i : Fin 2 => if (i : ℕ) < 0 then Fin.castAdd 1 i else i.addNat 1)) =
      ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]

/-- The graph of a binary formula, separated from the internal product.
The proof arguments `ha` and `hb` only supply the bound; the graph relation is
entirely given by `φ` and its internal parameters. -/
noncomputable def binaryGraph {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2) (params : Fin n → M.carrier)
    {a b : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem (SetFormula.pairPredicate φ) params
    (ZFCForcingHL.internalProd_mem M ha hb))

theorem binaryGraph_mem {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2) (params : Fin n → M.carrier)
    {a b : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    binaryGraph M φ params ha hb ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem (SetFormula.pairPredicate φ) params
    (ZFCForcingHL.internalProd_mem M ha hb))).1

theorem mem_binaryGraph {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2) (params : Fin n → M.carrier)
    {a b z : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    z ∈ binaryGraph M φ params ha hb ↔
      ∃ x y : M.carrier, x.1 ∈ a ∧ y.1 ∈ b ∧
        z = ZFSet.pair x.1 y.1 ∧ BinaryRealize M.carrier φ params x y := by
  let spec := (Classical.choose_spec (M.sep_mem (SetFormula.pairPredicate φ) params
    (ZFCForcingHL.internalProd_mem M ha hb))).2
  rw [mem_of_separation_ambient M (binaryGraph_mem M φ params ha hb) spec]
  constructor
  · rintro ⟨hzM, hzprod, hform⟩
    obtain ⟨x, y, hz, hrel⟩ := (unaryRealize_pairPredicate M φ params ⟨z, hzM⟩).mp hform
    rw [ZFCForcingHL.mem_internalProd M ha hb] at hzprod
    obtain ⟨x', hxa, y', hyb, hz'⟩ := ZFSet.mem_prod.mp hzprod
    have hp : ZFSet.pair x.1 y.1 = ZFSet.pair x' y' := hz.symm.trans hz'
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hp
    subst x'
    subst y'
    exact ⟨x, y, hxa, hyb, hz, hrel⟩
  · rintro ⟨x, y, hxa, hyb, rfl, hrel⟩
    have hpM : ZFSet.pair x.1 y.1 ∈ M.carrier :=
      ZFCForcingHL.kuratowskiPair_mem M x.2 y.2
    refine ⟨hpM, ?_, ?_⟩
    · rw [ZFCForcingHL.mem_internalProd M ha hb]
      exact ZFSet.pair_mem_prod.mpr ⟨hxa, hyb⟩
    · exact (unaryRealize_pairPredicate M φ params _).mpr ⟨x, y, rfl, hrel⟩

@[simp] theorem pair_mem_binaryGraph {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2) (params : Fin n → M.carrier)
    {a b : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (x y : M.carrier) :
    ZFSet.pair x.1 y.1 ∈ binaryGraph M φ params ha hb ↔
      x.1 ∈ a ∧ y.1 ∈ b ∧ BinaryRealize M.carrier φ params x y := by
  rw [mem_binaryGraph M φ params ha hb]
  constructor
  · rintro ⟨x', y', hxa, hyb, hp, hrel⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hp
    have hxsub : x' = x := Subtype.ext hx.symm
    have hysub : y' = y := Subtype.ext hy.symm
    subst x'
    subst y'
    exact ⟨hxa, hyb, hrel⟩
  · rintro ⟨hxa, hyb, hrel⟩
    exact ⟨x, y, hxa, hyb, rfl, hrel⟩

/-- A total functional binary formula yields an internal functional graph.
The codomain clause is necessary: functionality alone does not imply that the
chosen outputs lie in the prescribed set `b`. -/
theorem isInternalMap_binaryGraph {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2) (params : Fin n → M.carrier)
    {a b : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hcod : ∀ x y : M.carrier, x.1 ∈ a →
      BinaryRealize M.carrier φ params x y → y.1 ∈ b)
    (htotal : ∀ x : M.carrier, x.1 ∈ a →
      ∃! y : M.carrier, BinaryRealize M.carrier φ params x y) :
    IsInternalMap M (binaryGraph M φ params ha hb) a b := by
  refine ⟨binaryGraph_mem M φ params ha hb, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, y, hxa, hyb, rfl, _hrel⟩ := (mem_binaryGraph M φ params ha hb).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hxa, hyb⟩
  · intro x hxa
    have hxM : x ∈ M.carrier := M.transitive ha hxa
    obtain ⟨y, hrel, huniq⟩ := htotal ⟨x, hxM⟩ hxa
    have hyb : y.1 ∈ b := hcod ⟨x, hxM⟩ y hxa hrel
    refine ⟨y.1, (pair_mem_binaryGraph M φ params ha hb ⟨x, hxM⟩ y).mpr
      ⟨hxa, hyb, hrel⟩, ?_⟩
    intro w hw
    obtain ⟨x', y', _hx'a, _hy'b, hp, hrel'⟩ :=
      (mem_binaryGraph M φ params ha hb).mp hw
    have hp' : ZFSet.pair x w = ZFSet.pair x'.1 y'.1 := hp
    obtain ⟨hxx, hwy⟩ := ZFSet.pair_inj.mp hp'
    have hx' : x'.1 = x := hxx.symm
    have hxsub : x' = (⟨x, hxM⟩ : M.carrier) := Subtype.ext hx'
    subst x'
    have hrel'' : BinaryRealize M.carrier φ params ⟨x, hxM⟩ y' := hrel'
    have heq : y' = y := huniq y' hrel''
    exact hwy.trans (congrArg Subtype.val heq)

end BinaryGraph

section DomainRangeRestriction

namespace SetFormula

/-- The distinguished set has a value in the graph passed as parameter `f`. -/
def domainPredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  (Architecture.pairMem (bvar 0) (bvar 1) (param 0)).ex

/-- The distinguished set is attained by the graph passed as parameter `f`. -/
def rangePredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  (Architecture.pairMem (bvar 1) (bvar 0) (param 0)).ex

/-- The distinguished set is an ordered pair whose first coordinate lies in
the parameter `s`. -/
def restrictPredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  (isKPair (bvar 0) (bvar 1) (bvar 2) ⊓ mem (bvar 1) (param 0)).ex.ex

end SetFormula

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem unaryRealize_domainPredicate {f : ZFSet.{u}} (hf : f ∈ M.carrier)
    (x : M.carrier) :
    UnaryRealize M.carrier SetFormula.domainPredicate ![⟨f, hf⟩] x ↔
      ∃ y : M.carrier, ZFSet.pair x.1 y.1 ∈ f := by
  change (SetFormula.domainPredicate.Realize ![⟨f, hf⟩] ![x] ↔ _)
  simp [SetFormula.domainPredicate, Architecture.realize_pairMem M.transitive M.pair_mem]

theorem unaryRealize_rangePredicate {f : ZFSet.{u}} (hf : f ∈ M.carrier)
    (y : M.carrier) :
    UnaryRealize M.carrier SetFormula.rangePredicate ![⟨f, hf⟩] y ↔
      ∃ x : M.carrier, ZFSet.pair x.1 y.1 ∈ f := by
  change (SetFormula.rangePredicate.Realize ![⟨f, hf⟩] ![y] ↔ _)
  simp [SetFormula.rangePredicate, Architecture.realize_pairMem M.transitive M.pair_mem]

theorem unaryRealize_restrictPredicate {s : ZFSet.{u}} (hs : s ∈ M.carrier)
    (z : M.carrier) :
    UnaryRealize M.carrier SetFormula.restrictPredicate ![⟨s, hs⟩] z ↔
      ∃ x y : M.carrier, z.1 = ZFSet.pair x.1 y.1 ∧ x.1 ∈ s := by
  change (SetFormula.restrictPredicate.Realize ![⟨s, hs⟩] ![z] ↔ _)
  simp [SetFormula.restrictPredicate,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]

/-- Domain of an internal graph, bounded on the left by `a`. -/
noncomputable def graphDomain {f a : ZFSet.{u}} (hf : f ∈ M.carrier)
    (ha : a ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.domainPredicate ![⟨f, hf⟩] ha)

theorem graphDomain_mem {f a : ZFSet.{u}} (hf : f ∈ M.carrier)
    (ha : a ∈ M.carrier) : graphDomain M hf ha ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem SetFormula.domainPredicate ![⟨f, hf⟩] ha)).1

@[simp] theorem mem_graphDomain {f a x : ZFSet.{u}} (hf : f ∈ M.carrier)
    (ha : a ∈ M.carrier) :
    x ∈ graphDomain M hf ha ↔ x ∈ a ∧ ∃ y : ZFSet.{u}, ZFSet.pair x y ∈ f := by
  let spec := (Classical.choose_spec
    (M.sep_mem SetFormula.domainPredicate ![⟨f, hf⟩] ha)).2
  rw [mem_of_separation_ambient M (graphDomain_mem M hf ha) spec]
  constructor
  · rintro ⟨_hxM, hxa, hform⟩
    obtain ⟨y, hxy⟩ := (unaryRealize_domainPredicate M hf _).mp hform
    exact ⟨hxa, y.1, hxy⟩
  · rintro ⟨hxa, y, hxy⟩
    have hxM := M.transitive ha hxa
    have hyM := (mem_carrier_of_pair_mem hf hxy).2
    exact ⟨hxM, hxa, (unaryRealize_domainPredicate M hf _).mpr ⟨⟨y, hyM⟩, hxy⟩⟩

/-- A total graph with domain `a` has exactly the internally separated domain
`a`, with no residual domain hypothesis. -/
theorem graphDomain_eq_of_isInternalMap {f a b : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (ha : a ∈ M.carrier) :
    graphDomain M hf.1 ha = a := by
  apply ZFSet.ext
  intro x
  rw [mem_graphDomain M hf.1 ha]
  constructor
  · exact fun h => h.1
  · intro hxa
    obtain ⟨y, hxy, _huniq⟩ := hf.2.2 x hxa
    exact ⟨hxa, y, hxy⟩

/-- Range of an internal graph, bounded on the right by `b`. -/
noncomputable def graphRange {f b : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hb : b ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.rangePredicate ![⟨f, hf⟩] hb)

theorem graphRange_mem {f b : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hb : b ∈ M.carrier) : graphRange M hf hb ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem SetFormula.rangePredicate ![⟨f, hf⟩] hb)).1

@[simp] theorem mem_graphRange {f b y : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hb : b ∈ M.carrier) :
    y ∈ graphRange M hf hb ↔ y ∈ b ∧ ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ f := by
  let spec := (Classical.choose_spec
    (M.sep_mem SetFormula.rangePredicate ![⟨f, hf⟩] hb)).2
  rw [mem_of_separation_ambient M (graphRange_mem M hf hb) spec]
  constructor
  · rintro ⟨_hyM, hyb, hform⟩
    obtain ⟨x, hxy⟩ := (unaryRealize_rangePredicate M hf _).mp hform
    exact ⟨hyb, x.1, hxy⟩
  · rintro ⟨hyb, x, hxy⟩
    have hyM := M.transitive hb hyb
    have hxM := (mem_carrier_of_pair_mem hf hxy).1
    exact ⟨hyM, hyb, (unaryRealize_rangePredicate M hf _).mpr ⟨⟨x, hxM⟩, hxy⟩⟩

/-- The separated range is exactly `b` precisely when the graph is
surjective onto `b`. -/
theorem graphRange_eq_iff_graphSurjective {f b : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hb : b ∈ M.carrier) :
    graphRange M hf hb = b ↔ CHGraphs.GraphSurjective f b := by
  constructor
  · intro heq y hyb
    have hy : y ∈ graphRange M hf hb := by rw [heq]; exact hyb
    exact ((mem_graphRange M hf hb).mp hy).2
  · intro hsurj
    apply ZFSet.ext
    intro y
    rw [mem_graphRange M hf hb]
    constructor
    · exact fun h => h.1
    · intro hyb
      exact ⟨hyb, hsurj y hyb⟩

/-- Restriction of an internal graph to first coordinates in `s`. -/
noncomputable def restrictGraph {f s : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hs : s ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem SetFormula.restrictPredicate ![⟨s, hs⟩] hf)

theorem restrictGraph_mem {f s : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hs : s ∈ M.carrier) : restrictGraph M hf hs ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem SetFormula.restrictPredicate ![⟨s, hs⟩] hf)).1

@[simp] theorem mem_restrictGraph {f s z : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hs : s ∈ M.carrier) :
    z ∈ restrictGraph M hf hs ↔
      z ∈ f ∧ ∃ x y : ZFSet.{u}, z = ZFSet.pair x y ∧ x ∈ s := by
  let spec := (Classical.choose_spec
    (M.sep_mem SetFormula.restrictPredicate ![⟨s, hs⟩] hf)).2
  rw [mem_of_separation_ambient M (restrictGraph_mem M hf hs) spec]
  constructor
  · rintro ⟨_hzM, hzf, hform⟩
    obtain ⟨x, y, hz, hxs⟩ := (unaryRealize_restrictPredicate M hs _).mp hform
    exact ⟨hzf, x.1, y.1, hz, hxs⟩
  · rintro ⟨hzf, x, y, rfl, hxs⟩
    have hzM := M.transitive hf hzf
    have hxyM := mem_carrier_of_pair_mem hf hzf
    exact ⟨hzM, hzf, (unaryRealize_restrictPredicate M hs _).mpr
      ⟨⟨x, hxyM.1⟩, ⟨y, hxyM.2⟩, rfl, hxs⟩⟩

@[simp] theorem pair_mem_restrictGraph {f s x y : ZFSet.{u}} (hf : f ∈ M.carrier)
    (hs : s ∈ M.carrier) :
    ZFSet.pair x y ∈ restrictGraph M hf hs ↔ ZFSet.pair x y ∈ f ∧ x ∈ s := by
  rw [mem_restrictGraph M hf hs]
  constructor
  · rintro ⟨hp, x', y', heq, hxs⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hp, hxs⟩
  · rintro ⟨hp, hxs⟩
    exact ⟨hp, x, y, rfl, hxs⟩

/-- Restriction of a total internal map to an internal subset of its domain. -/
theorem isInternalMap_restrictGraph {f a b s : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (hs : s ∈ M.carrier) (hsa : s ⊆ a) :
    IsInternalMap M (restrictGraph M hf.1 hs) s b := by
  refine ⟨restrictGraph_mem M hf.1 hs, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzf, x, y, rfl, hxs⟩ := (mem_restrictGraph M hf.1 hs).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hxs, hf.mem_cod hzf⟩
  · intro x hxs
    obtain ⟨y, hxy, huniq⟩ := hf.2.2 x (hsa hxs)
    refine ⟨y, (pair_mem_restrictGraph M hf.1 hs).mpr ⟨hxy, hxs⟩, ?_⟩
    intro y' hy'
    exact huniq y' ((pair_mem_restrictGraph M hf.1 hs).mp hy').1

end DomainRangeRestriction

section GraphFormulaSemantics

variable (M : ZFCTransModel.{u})
variable {α : Type} {n : ℕ} {v : α → M.carrier} {xs : Fin n → M.carrier}

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem realize_graphEntries (a b f : Term α n) :
    (SetFormula.graphEntries a b f).Realize v xs ↔
      (f.realize (Sum.elim v xs)).1 ⊆ ZFSet.prod
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.graphEntries, SetFormula.lift2,
    InternalNames.realize_allMem, InternalNames.realize_exMem,
    ZFCForcingHL.SetFormula.realize_lift,
    ZFCForcingHL.SetFormula.realize_newVar,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier _ _ _
      M.transitive M.pair_mem]
  constructor
  · intro h z hz
    have hzM : z ∈ M.carrier := M.transitive (f.realize (Sum.elim v xs)).2 hz
    obtain ⟨x, hxa, y, hyb, hzpair⟩ := h ⟨z, hzM⟩ hz
    exact ZFSet.mem_prod.mpr ⟨x.1, hxa, y.1, hyb, hzpair⟩
  · intro h z hz
    obtain ⟨x, hxa, y, hyb, hzpair⟩ := ZFSet.mem_prod.mp (h hz)
    have hxM : x ∈ M.carrier := M.transitive (a.realize (Sum.elim v xs)).2 hxa
    have hyM : y ∈ M.carrier := M.transitive (b.realize (Sum.elim v xs)).2 hyb
    exact ⟨⟨x, hxM⟩, hxa, ⟨y, hyM⟩, hyb, hzpair⟩

theorem realize_functional (f : Term α n) :
    (SetFormula.functional f).Realize v xs ↔
      ∀ x y₁ y₂ : M.carrier,
        ZFSet.pair x.1 y₁.1 ∈ (f.realize (Sum.elim v xs)).1 →
        ZFSet.pair x.1 y₂.1 ∈ (f.realize (Sum.elim v xs)).1 → y₁ = y₂ := by
  simp [SetFormula.functional, SetFormula.lift2, SetFormula.lift3,
    Architecture.realize_pairMem M.transitive M.pair_mem]

theorem realize_total (a f : Term α n) :
    (SetFormula.total a f).Realize v xs ↔
      ∀ x : M.carrier, x.1 ∈ (a.realize (Sum.elim v xs)).1 →
        ∃ y : M.carrier, ZFSet.pair x.1 y.1 ∈ (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.total, SetFormula.lift2,
    Architecture.realize_pairMem M.transitive M.pair_mem]

theorem realize_injective (a f : Term α n) :
    (SetFormula.injective a f).Realize v xs ↔
      ∀ x₁ : M.carrier, x₁.1 ∈ (a.realize (Sum.elim v xs)).1 →
        ∀ x₂ : M.carrier, x₂.1 ∈ (a.realize (Sum.elim v xs)).1 →
          ∀ y : M.carrier, ZFSet.pair x₁.1 y.1 ∈ (f.realize (Sum.elim v xs)).1 →
            ZFSet.pair x₂.1 y.1 ∈ (f.realize (Sum.elim v xs)).1 → x₁ = x₂ := by
  simp [SetFormula.injective, SetFormula.lift2, SetFormula.lift3,
    Architecture.realize_pairMem M.transitive M.pair_mem]

theorem realize_surjective (b f : Term α n) :
    (SetFormula.surjective b f).Realize v xs ↔
      ∀ y : M.carrier, y.1 ∈ (b.realize (Sum.elim v xs)).1 →
        ∃ x : M.carrier, ZFSet.pair x.1 y.1 ∈ (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.surjective, SetFormula.lift2,
    Architecture.realize_pairMem M.transitive M.pair_mem]

theorem realize_partialFunc (a b f : Term α n) :
    (SetFormula.partialFunc a b f).Realize v xs ↔
      (f.realize (Sum.elim v xs)).1 ⊆ ZFSet.prod
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 ∧
      ∀ x y₁ y₂ : ZFSet.{u},
        ZFSet.pair x y₁ ∈ (f.realize (Sum.elim v xs)).1 →
        ZFSet.pair x y₂ ∈ (f.realize (Sum.elim v xs)).1 → y₁ = y₂ := by
  rw [SetFormula.partialFunc, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_graphEntries M, realize_functional M]
  constructor
  · rintro ⟨hentries, hfunctional⟩
    refine ⟨hentries, ?_⟩
    intro x y₁ y₂ h₁ h₂
    have hy₁ : y₁ ∈ (b.realize (Sum.elim v xs)).1 :=
      (ZFSet.pair_mem_prod.mp (hentries h₁)).2
    have hy₂ : y₂ ∈ (b.realize (Sum.elim v xs)).1 :=
      (ZFSet.pair_mem_prod.mp (hentries h₂)).2
    have hxa : x ∈ (a.realize (Sum.elim v xs)).1 :=
      (ZFSet.pair_mem_prod.mp (hentries h₁)).1
    have hxM := M.transitive (a.realize (Sum.elim v xs)).2 hxa
    have hy₁M := M.transitive (b.realize (Sum.elim v xs)).2 hy₁
    have hy₂M := M.transitive (b.realize (Sum.elim v xs)).2 hy₂
    exact congrArg Subtype.val
      (hfunctional ⟨x, hxM⟩ ⟨y₁, hy₁M⟩ ⟨y₂, hy₂M⟩ h₁ h₂)
  · rintro ⟨hentries, hfunctional⟩
    refine ⟨hentries, ?_⟩
    intro x y₁ y₂ h₁ h₂
    apply Subtype.ext
    exact hfunctional x.1 y₁.1 y₂.1 h₁ h₂

theorem realize_isFunc (a b f : Term α n) :
    (SetFormula.isFunc a b f).Realize v xs ↔
      ZFSet.IsFunc (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.isFunc, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_inf,
    realize_graphEntries M, realize_functional M, realize_total M]
  constructor
  · rintro ⟨hentries, hfunctional, htotal⟩
    refine ⟨hentries, ?_⟩
    intro x hxa
    have hxM := M.transitive (a.realize (Sum.elim v xs)).2 hxa
    obtain ⟨y, hxy⟩ := htotal ⟨x, hxM⟩ hxa
    refine ⟨y.1, hxy, ?_⟩
    intro w hw
    have hwB : w ∈ (b.realize (Sum.elim v xs)).1 :=
      (ZFSet.pair_mem_prod.mp (hentries hw)).2
    have hwM := M.transitive (b.realize (Sum.elim v xs)).2 hwB
    exact congrArg Subtype.val (hfunctional ⟨x, hxM⟩ ⟨w, hwM⟩ y hw hxy)
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro x y₁ y₂ h₁ h₂
      have hxa : x.1 ∈ (a.realize (Sum.elim v xs)).1 :=
        (ZFSet.pair_mem_prod.mp (h.1 h₁)).1
      obtain ⟨y, _hy, huniq⟩ := h.2 x.1 hxa
      apply Subtype.ext
      exact (huniq y₁.1 h₁).trans (huniq y₂.1 h₂).symm
    · intro x hxa
      obtain ⟨y, hxy, _huniq⟩ := h.2 x.1 hxa
      have hyb : y ∈ (b.realize (Sum.elim v xs)).1 :=
        (ZFSet.pair_mem_prod.mp (h.1 hxy)).2
      exact ⟨⟨y, M.transitive (b.realize (Sum.elim v xs)).2 hyb⟩, hxy⟩

theorem realize_graphInj_internal (a b f : Term α n) :
    (SetFormula.graphInj a b f).Realize v xs ↔
      IsInternalInj M (f.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.graphInj, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_isFunc M, realize_injective M]
  constructor
  · rintro ⟨hfunc, hinj⟩
    refine ⟨⟨(f.realize (Sum.elim v xs)).2, hfunc⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hyb : y ∈ (b.realize (Sum.elim v xs)).1 :=
      (ZFSet.pair_mem_prod.mp (hfunc.1 h₁)).2
    have hx₁M := M.transitive (a.realize (Sum.elim v xs)).2 hx₁
    have hx₂M := M.transitive (a.realize (Sum.elim v xs)).2 hx₂
    have hyM := M.transitive (b.realize (Sum.elim v xs)).2 hyb
    exact congrArg Subtype.val
      (hinj ⟨x₁, hx₁M⟩ hx₁ ⟨x₂, hx₂M⟩ hx₂ ⟨y, hyM⟩ h₁ h₂)
  · rintro ⟨⟨_hfM, hfunc⟩, hinj⟩
    refine ⟨hfunc, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    apply Subtype.ext
    exact hinj x₁.1 hx₁ x₂.1 hx₂ y.1 h₁ h₂

theorem realize_graphSurj_internal (a b f : Term α n) :
    (SetFormula.graphSurj a b f).Realize v xs ↔
      IsInternalMap M (f.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 ∧
      CHGraphs.GraphSurjective (f.realize (Sum.elim v xs)).1
        (b.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.graphSurj, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_isFunc M, realize_surjective M]
  constructor
  · rintro ⟨hfunc, hsurj⟩
    refine ⟨⟨(f.realize (Sum.elim v xs)).2, hfunc⟩, ?_⟩
    intro y hyb
    have hyM := M.transitive (b.realize (Sum.elim v xs)).2 hyb
    obtain ⟨x, hxy⟩ := hsurj ⟨y, hyM⟩ hyb
    exact ⟨x.1, hxy⟩
  · rintro ⟨⟨_hfM, hfunc⟩, hsurj⟩
    refine ⟨hfunc, ?_⟩
    intro y hyb
    obtain ⟨x, hxy⟩ := hsurj y.1 hyb
    have hxa : x ∈ (a.realize (Sum.elim v xs)).1 :=
      (ZFSet.pair_mem_prod.mp (hfunc.1 hxy)).1
    exact ⟨⟨x, M.transitive (a.realize (Sum.elim v xs)).2 hxa⟩, hxy⟩

theorem realize_graphBij_internal (a b f : Term α n) :
    (SetFormula.graphBij a b f).Realize v xs ↔
      IsInternalBij M (f.realize (Sum.elim v xs)).1
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.graphBij, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_graphInj_internal M, realize_surjective M]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hinj, ?_⟩
    intro y hyb
    have hyM := M.transitive (b.realize (Sum.elim v xs)).2 hyb
    obtain ⟨x, hxy⟩ := hsurj ⟨y, hyM⟩ hyb
    exact ⟨x.1, hinj.isInternalMap.mem_dom hxy, hxy⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hinj, ?_⟩
    intro y hyb
    obtain ⟨x, hxa, hxy⟩ := hsurj y.1 hyb
    have hxM := M.transitive (a.realize (Sum.elim v xs)).2 hxa
    exact ⟨⟨x, hxM⟩, hxy⟩

theorem realize_finiteGraph (o f : Term α n) :
    (SetFormula.finiteGraph o f).Realize v xs ↔
      ∃ d : M.carrier, d.1 ∈ (o.realize (Sum.elim v xs)).1 ∧
        InternalBij M d.1 (f.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.finiteGraph, SetFormula.lift2,
    InternalNames.realize_exMem, FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingHL.SetFormula.realize_lift, ZFCForcingHL.SetFormula.realize_newVar,
    realize_graphBij_internal M]
  constructor
  · rintro ⟨d, hdo, h, hh⟩
    exact ⟨d, hdo, h.1, hh⟩
  · rintro ⟨d, hdo, h, hh⟩
    exact ⟨d, hdo, ⟨h, hh.isInternalMap.1⟩, hh⟩

theorem realize_finiteCoverGraph (o f : Term α n) :
    (SetFormula.finiteCoverGraph o f).Realize v xs ↔
      ∃ d : M.carrier, d.1 ∈ (o.realize (Sum.elim v xs)).1 ∧
        ∃ h : ZFSet.{u}, IsInternalMap M h d.1 (f.realize (Sum.elim v xs)).1 ∧
          CHGraphs.GraphSurjective h (f.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.finiteCoverGraph, SetFormula.lift2,
    InternalNames.realize_exMem, FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingHL.SetFormula.realize_lift, ZFCForcingHL.SetFormula.realize_newVar,
    realize_graphSurj_internal M]
  constructor
  · rintro ⟨d, hdo, h, hh⟩
    exact ⟨d, hdo, h.1, hh⟩
  · rintro ⟨d, hdo, h, hh⟩
    exact ⟨d, hdo, ⟨h, hh.1.1⟩, hh⟩

theorem realize_countableGraph (o f : Term α n) :
    (SetFormula.countableGraph o f).Realize v xs ↔
      InternalInj M (f.realize (Sum.elim v xs)).1 (o.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.countableGraph,
    FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingHL.SetFormula.realize_lift, ZFCForcingHL.SetFormula.realize_newVar,
    realize_graphInj_internal M]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h.1, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨⟨h, hh.isInternalMap.1⟩, hh⟩

theorem realize_finitePartialFunc (o a b f : Term α n) :
    (SetFormula.finitePartialFunc o a b f).Realize v xs ↔
      ((f.realize (Sum.elim v xs)).1 ⊆ ZFSet.prod
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 ∧
      ∀ x y₁ y₂ : ZFSet.{u},
        ZFSet.pair x y₁ ∈ (f.realize (Sum.elim v xs)).1 →
        ZFSet.pair x y₂ ∈ (f.realize (Sum.elim v xs)).1 → y₁ = y₂) ∧
      ∃ d : M.carrier, d.1 ∈ (o.realize (Sum.elim v xs)).1 ∧
        InternalBij M d.1 (f.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.finitePartialFunc, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_partialFunc M, realize_finiteGraph M]

theorem realize_finiteCoverPartialFunc (o a b f : Term α n) :
    (SetFormula.finiteCoverPartialFunc o a b f).Realize v xs ↔
      ((f.realize (Sum.elim v xs)).1 ⊆ ZFSet.prod
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 ∧
      ∀ x y₁ y₂ : ZFSet.{u},
        ZFSet.pair x y₁ ∈ (f.realize (Sum.elim v xs)).1 →
        ZFSet.pair x y₂ ∈ (f.realize (Sum.elim v xs)).1 → y₁ = y₂) ∧
      ∃ d : M.carrier, d.1 ∈ (o.realize (Sum.elim v xs)).1 ∧
        ∃ h : ZFSet.{u}, IsInternalMap M h d.1 (f.realize (Sum.elim v xs)).1 ∧
          CHGraphs.GraphSurjective h (f.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.finiteCoverPartialFunc, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_partialFunc M, realize_finiteCoverGraph M]

theorem realize_countablePartialFunc (o a b f : Term α n) :
    (SetFormula.countablePartialFunc o a b f).Realize v xs ↔
      ((f.realize (Sum.elim v xs)).1 ⊆ ZFSet.prod
        (a.realize (Sum.elim v xs)).1 (b.realize (Sum.elim v xs)).1 ∧
      ∀ x y₁ y₂ : ZFSet.{u},
        ZFSet.pair x y₁ ∈ (f.realize (Sum.elim v xs)).1 →
        ZFSet.pair x y₂ ∈ (f.realize (Sum.elim v xs)).1 → y₁ = y₂) ∧
      InternalInj M (f.realize (Sum.elim v xs)).1 (o.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.countablePartialFunc, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_partialFunc M, realize_countableGraph M]

end GraphFormulaSemantics

section ConditionSets

/-- Raw single-valuedness for a graph contained in a cartesian product. -/
def IsPartialGraph (a b f : ZFSet.{u}) : Prop :=
  f ⊆ ZFSet.prod a b ∧ ∀ x y₁ y₂ : ZFSet.{u},
    ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂

/-- Internal finiteness calibrated by `o`; for `o=ω`, `d ∈ o` is a finite
von Neumann ordinal. -/
def InternallyFinite (M : ZFCTransModel.{u}) (o f : ZFSet.{u}) : Prop :=
  ∃ d : M.carrier, d.1 ∈ o ∧ InternalBij M d.1 f

/-- The equivalent cover formulation of internal finiteness: the covering
graph need not be injective. -/
def InternallyFiniteByCover (M : ZFCTransModel.{u}) (o f : ZFSet.{u}) : Prop :=
  ∃ d : M.carrier, d.1 ∈ o ∧ ∃ h : ZFSet.{u},
    IsInternalMap M h d.1 f ∧ CHGraphs.GraphSurjective h f

theorem internallyFiniteByCover_of_internallyFinite {M : ZFCTransModel.{u}} {o f : ZFSet.{u}}
    (h : InternallyFinite M o f) : InternallyFiniteByCover M o f := by
  obtain ⟨d, hdo, h, hh⟩ := h
  refine ⟨d, hdo, h, hh.isInternalMap, ?_⟩
  intro y hy
  obtain ⟨x, _hx, hxy⟩ := hh.2 y hy
  exact ⟨x, hxy⟩

/-- Internal countability calibrated by `o`; for `o=ω`, this is the same
injection orientation used by `IsInternalOmega1`. -/
def InternallyCountable (M : ZFCTransModel.{u}) (o f : ZFSet.{u}) : Prop :=
  InternalInj M f o

/-- Every canonical natural number is internal, by transitivity from `ω`. -/
theorem natZ_mem_carrier (M : ZFCTransModel.{u}) (n : ℕ) : natZ n ∈ M.carrier :=
  M.transitive M.omega_mem (natZ_mem_omega n)

/-- The Boolean codomain and its two values are internal in every model. -/
theorem cohenTwo_mem_carrier (M : ZFCTransModel.{u}) : cohenTwo.{u} ∈ M.carrier :=
  natZ_mem_carrier M 2

theorem boolZ_mem_carrier (M : ZFCTransModel.{u}) (b : Bool) : boolZ.{u} b ∈ M.carrier :=
  M.transitive (cohenTwo_mem_carrier M) (boolZ_mem_cohenTwo b)

/-- The internal power set of the cartesian product. -/
noncomputable def graphPowerBound (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  internalPowerset M (ZFCForcingHL.internalProd M ha hb)
    (ZFCForcingHL.internalProd_mem M ha hb)

theorem graphPowerBound_mem (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    graphPowerBound M ha hb ∈ M.carrier :=
  internalPowerset_mem M (ZFCForcingHL.internalProd_mem M ha hb)

@[simp] theorem mem_graphPowerBound (M : ZFCTransModel.{u}) {a b z : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    z ∈ graphPowerBound M ha hb ↔ z ∈ M.carrier ∧ z ⊆ ZFSet.prod a b := by
  have hprod : ZFCForcingHL.internalProd M ha hb = ZFSet.prod a b := by
    apply ZFSet.ext
    intro w
    exact ZFCForcingHL.mem_internalProd M ha hb
  rw [graphPowerBound, mem_internalPowerset, hprod]

/-- The internally defined set of finite partial functions `a ⇀ b`. -/
noncomputable def finitePartialFunctions (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem
    (SetFormula.finitePartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))

/-- The internally defined set of finite partial functions, using covering
maps instead of bijections. -/
noncomputable def finiteCoverPartialFunctions (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem
    (SetFormula.finiteCoverPartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))

/-- The internally defined set of countable partial functions `a ⇀ b`. -/
noncomputable def countablePartialFunctions (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.sep_mem
    (SetFormula.countablePartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))

theorem finitePartialFunctions_mem (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    finitePartialFunctions M ho ha hb ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem
    (SetFormula.finitePartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))).1

theorem finiteCoverPartialFunctions_mem (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    finiteCoverPartialFunctions M ho ha hb ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem
    (SetFormula.finiteCoverPartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))).1

theorem countablePartialFunctions_mem (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    countablePartialFunctions M ho ha hb ∈ M.carrier :=
  (Classical.choose_spec (M.sep_mem
    (SetFormula.countablePartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))).1

@[simp] theorem mem_finitePartialFunctions (M : ZFCTransModel.{u}) {o a b f : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    f ∈ finitePartialFunctions M ho ha hb ↔
      f ∈ M.carrier ∧ IsPartialGraph a b f ∧ InternallyFinite M o f := by
  let spec := (Classical.choose_spec (M.sep_mem
    (SetFormula.finitePartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))).2
  rw [mem_of_separation_ambient M (finitePartialFunctions_mem M ho ha hb) spec]
  constructor
  · rintro ⟨hfM, _hfbound, hform⟩
    have hsem := (realize_finitePartialFunc M
      (v := ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩]) (xs := ![⟨f, hfM⟩])
      (param 0) (param 1) (param 2) (bvar 0)).mp hform
    simp only [ZFCForcingHL.SetFormula.realize_param,
      ZFCForcingHL.SetFormula.realize_bvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hsem
    exact ⟨hfM, hsem.1, hsem.2⟩
  · rintro ⟨hfM, hpartial, hfinite⟩
    let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
    have hsem : ((SetFormula.finitePartialFunc (param 0) (param 1) (param 2)
        (bvar 0)).Realize (![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] : Fin 3 → M.carrier)
        (![⟨f, hfM⟩] : Fin 1 → M.carrier)) := by
      apply (realize_finitePartialFunc M _ _ _ _).mpr
      simpa [IsPartialGraph, InternallyFinite] using And.intro hpartial hfinite
    refine ⟨hfM, (mem_graphPowerBound M ha hb).mpr ⟨hfM, hpartial.1⟩, hsem⟩

@[simp] theorem mem_finiteCoverPartialFunctions (M : ZFCTransModel.{u})
    {o a b f : ZFSet.{u}} (ho : o ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) :
    f ∈ finiteCoverPartialFunctions M ho ha hb ↔
      f ∈ M.carrier ∧ IsPartialGraph a b f ∧ InternallyFiniteByCover M o f := by
  let spec := (Classical.choose_spec (M.sep_mem
    (SetFormula.finiteCoverPartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))).2
  rw [mem_of_separation_ambient M (finiteCoverPartialFunctions_mem M ho ha hb) spec]
  constructor
  · rintro ⟨hfM, _hfbound, hform⟩
    have hsem := (realize_finiteCoverPartialFunc M
      (v := ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩]) (xs := ![⟨f, hfM⟩])
      (param 0) (param 1) (param 2) (bvar 0)).mp hform
    simp only [ZFCForcingHL.SetFormula.realize_param,
      ZFCForcingHL.SetFormula.realize_bvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hsem
    exact ⟨hfM, hsem.1, hsem.2⟩
  · rintro ⟨hfM, hpartial, hfinite⟩
    let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
    have hsem : ((SetFormula.finiteCoverPartialFunc (param 0) (param 1) (param 2)
        (bvar 0)).Realize (![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] : Fin 3 → M.carrier)
        (![⟨f, hfM⟩] : Fin 1 → M.carrier)) := by
      apply (realize_finiteCoverPartialFunc M _ _ _ _).mpr
      simpa [IsPartialGraph, InternallyFiniteByCover] using And.intro hpartial hfinite
    refine ⟨hfM, (mem_graphPowerBound M ha hb).mpr ⟨hfM, hpartial.1⟩, hsem⟩

@[simp] theorem mem_countablePartialFunctions (M : ZFCTransModel.{u})
    {o a b f : ZFSet.{u}} (ho : o ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) :
    f ∈ countablePartialFunctions M ho ha hb ↔
      f ∈ M.carrier ∧ IsPartialGraph a b f ∧ InternallyCountable M o f := by
  let spec := (Classical.choose_spec (M.sep_mem
    (SetFormula.countablePartialFunc (param 0) (param 1) (param 2) (bvar 0))
    ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] (graphPowerBound_mem M ha hb))).2
  rw [mem_of_separation_ambient M (countablePartialFunctions_mem M ho ha hb) spec]
  constructor
  · rintro ⟨hfM, _hfbound, hform⟩
    have hsem := (realize_countablePartialFunc M
      (v := ![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩]) (xs := ![⟨f, hfM⟩])
      (param 0) (param 1) (param 2) (bvar 0)).mp hform
    simp only [ZFCForcingHL.SetFormula.realize_param,
      ZFCForcingHL.SetFormula.realize_bvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hsem
    exact ⟨hfM, hsem.1, hsem.2⟩
  · rintro ⟨hfM, hpartial, hcountable⟩
    let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
    have hsem : ((SetFormula.countablePartialFunc (param 0) (param 1) (param 2)
        (bvar 0)).Realize (![⟨o, ho⟩, ⟨a, ha⟩, ⟨b, hb⟩] : Fin 3 → M.carrier)
        (![⟨f, hfM⟩] : Fin 1 → M.carrier)) := by
      apply (realize_countablePartialFunc M _ _ _ _).mpr
      simpa [IsPartialGraph, InternallyCountable] using And.intro hpartial hcountable
    refine ⟨hfM, (mem_graphPowerBound M ha hb).mpr ⟨hfM, hpartial.1⟩, hsem⟩

theorem isPartialGraph_empty (a b : ZFSet.{u}) : IsPartialGraph a b ∅ := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  · intro _x _y₁ _y₂ h₁
    exact False.elim (ZFSet.notMem_empty _ h₁)

/-- The empty graph is an internal bijection from the empty set to itself. -/
theorem isInternalBij_empty (M : ZFCTransModel.{u}) : IsInternalBij M ∅ ∅ ∅ := by
  refine ⟨⟨⟨empty_mem M, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  · intro x hx
    exact False.elim (ZFSet.notMem_empty x hx)
  · intro x₁ hx₁
    exact False.elim (ZFSet.notMem_empty x₁ hx₁)
  · intro y hy
    exact False.elim (ZFSet.notMem_empty y hy)

theorem internallyFinite_empty (M : ZFCTransModel.{u}) {o : ZFSet.{u}}
    (ho : (∅ : ZFSet.{u}) ∈ o) : InternallyFinite M o ∅ :=
  ⟨⟨∅, empty_mem M⟩, ho, ∅, isInternalBij_empty M⟩

theorem internallyCountable_empty (M : ZFCTransModel.{u}) (o : ZFSet.{u}) :
    InternallyCountable M o ∅ := by
  refine ⟨∅, ⟨⟨empty_mem M, ?_, ?_⟩, ?_⟩⟩
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  · intro x hx
    exact False.elim (ZFSet.notMem_empty x hx)
  · intro x₁ hx₁
    exact False.elim (ZFSet.notMem_empty x₁ hx₁)

theorem empty_mem_finitePartialFunctions (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (hzero : (∅ : ZFSet.{u}) ∈ o)
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    (∅ : ZFSet.{u}) ∈ finitePartialFunctions M ho ha hb :=
  (mem_finitePartialFunctions M ho ha hb).mpr
    ⟨empty_mem M, isPartialGraph_empty a b, internallyFinite_empty M hzero⟩

theorem empty_mem_finiteCoverPartialFunctions (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (hzero : (∅ : ZFSet.{u}) ∈ o)
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    (∅ : ZFSet.{u}) ∈ finiteCoverPartialFunctions M ho ha hb :=
  (mem_finiteCoverPartialFunctions M ho ha hb).mpr
    ⟨empty_mem M, isPartialGraph_empty a b,
      internallyFiniteByCover_of_internallyFinite (internallyFinite_empty M hzero)⟩

theorem empty_mem_countablePartialFunctions (M : ZFCTransModel.{u}) {o a b : ZFSet.{u}}
    (ho : o ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    (∅ : ZFSet.{u}) ∈ countablePartialFunctions M ho ha hb :=
  (mem_countablePartialFunctions M ho ha hb).mpr
    ⟨empty_mem M, isPartialGraph_empty a b, internallyCountable_empty M o⟩

end ConditionSets

section ExtensionOrder

namespace SetFormula

/-- Reverse inclusion between the two bounded variables: the second graph is
contained in the first.  This is the extension order for partial functions. -/
def extensionFormula : setLanguage.BoundedFormula (Fin 0) 2 :=
  InternalNames.SetFormula.subset (bvar 1) (bvar 0)

end SetFormula

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem binaryRealize_extensionFormula (p q : M.carrier) :
    BinaryRealize M.carrier SetFormula.extensionFormula (fun i => Fin.elim0 i) p q ↔
      q.1 ⊆ p.1 := by
  change (InternalNames.SetFormula.subset (bvar 1) (bvar 0)).Realize
    (fun i => Fin.elim0 i) ![p, q] ↔ q.1 ⊆ p.1
  simpa using InternalNames.realize_subset_of_mem M.transitive
    (v := fun i => Fin.elim0 i) (xs := ![p, q]) (bvar 1) (bvar 0) q.2

/-- The internal reverse-inclusion graph on any internal set of graphs. -/
noncomputable def extensionGraph {P : ZFSet.{u}} (hP : P ∈ M.carrier) : ZFSet.{u} :=
  binaryGraph M SetFormula.extensionFormula (fun i => Fin.elim0 i) hP hP

theorem extensionGraph_mem {P : ZFSet.{u}} (hP : P ∈ M.carrier) :
    extensionGraph M hP ∈ M.carrier :=
  binaryGraph_mem M SetFormula.extensionFormula (fun i => Fin.elim0 i) hP hP

@[simp] theorem pair_mem_extensionGraph {P p q : ZFSet.{u}} (hP : P ∈ M.carrier)
    (hp : p ∈ P) (hq : q ∈ P) :
    ZFSet.pair p q ∈ extensionGraph M hP ↔ q ⊆ p := by
  have hpM : p ∈ M.carrier := M.transitive hP hp
  have hqM : q ∈ M.carrier := M.transitive hP hq
  rw [extensionGraph, pair_mem_binaryGraph M SetFormula.extensionFormula
    (fun i => Fin.elim0 i) hP hP ⟨p, hpM⟩ ⟨q, hqM⟩]
  simp only [hp, hq, true_and]
  exact binaryRealize_extensionFormula M ⟨p, hpM⟩ ⟨q, hqM⟩

theorem extensionGraph_refl {P p : ZFSet.{u}} (hP : P ∈ M.carrier) (hp : p ∈ P) :
    ZFSet.pair p p ∈ extensionGraph M hP :=
  (pair_mem_extensionGraph M hP hp hp).mpr (fun _ hx => hx)

theorem extensionGraph_trans {P p q r : ZFSet.{u}} (hP : P ∈ M.carrier)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (hpq : ZFSet.pair p q ∈ extensionGraph M hP)
    (hqr : ZFSet.pair q r ∈ extensionGraph M hP) :
    ZFSet.pair p r ∈ extensionGraph M hP := by
  apply (pair_mem_extensionGraph M hP hp hr).mpr
  exact fun _ hx => (pair_mem_extensionGraph M hP hp hq).mp hpq
    ((pair_mem_extensionGraph M hP hq hr).mp hqr hx)

theorem empty_mem_extensionGraph {P p : ZFSet.{u}} (hP : P ∈ M.carrier)
    (hp : p ∈ P) (hempty : (∅ : ZFSet.{u}) ∈ P) :
    ZFSet.pair p ∅ ∈ extensionGraph M hP := by
  apply (pair_mem_extensionGraph M hP hp hempty).mpr
  intro z hz
  exact False.elim (ZFSet.notMem_empty z hz)

end ExtensionOrder

#print axioms ZFCForcingHL.CohenLevy.binaryGraph_mem
#print axioms ZFCForcingHL.CohenLevy.mem_binaryGraph
#print axioms ZFCForcingHL.CohenLevy.isInternalMap_binaryGraph
#print axioms ZFCForcingHL.CohenLevy.graphDomain_eq_of_isInternalMap
#print axioms ZFCForcingHL.CohenLevy.graphRange_eq_iff_graphSurjective
#print axioms ZFCForcingHL.CohenLevy.isInternalMap_restrictGraph
#print axioms ZFCForcingHL.CohenLevy.realize_finitePartialFunc
#print axioms ZFCForcingHL.CohenLevy.realize_finiteCoverPartialFunc
#print axioms ZFCForcingHL.CohenLevy.realize_countablePartialFunc
#print axioms ZFCForcingHL.CohenLevy.mem_finitePartialFunctions
#print axioms ZFCForcingHL.CohenLevy.cohenTwo_mem_carrier
#print axioms ZFCForcingHL.CohenLevy.mem_finiteCoverPartialFunctions
#print axioms ZFCForcingHL.CohenLevy.mem_countablePartialFunctions
#print axioms ZFCForcingHL.CohenLevy.empty_mem_finitePartialFunctions
#print axioms ZFCForcingHL.CohenLevy.empty_mem_finiteCoverPartialFunctions
#print axioms ZFCForcingHL.CohenLevy.empty_mem_countablePartialFunctions
#print axioms ZFCForcingHL.CohenLevy.extensionGraph_mem
#print axioms ZFCForcingHL.CohenLevy.extensionGraph_trans

end ZFCForcingHL.CohenLevy


/-! ## Concrete Cohen conditions and the ambient Δ-system theorem -/

namespace ZFCForcingHL.CohenAdd

open Function Set

universe u v

/-- A finite partial Boolean function. Values outside `support` are irrelevant;
this total-value representation avoids dependent subtypes in the Δ-system proof. -/
structure FinPart (α : Type u) where
  support : Finset α
  value : α → Bool

/-- Two finite partial functions agree on the intersection of their domains. -/
def Compatible {α : Type u} (p q : FinPart α) : Prop :=
  ∀ x ∈ p.support, x ∈ q.support → p.value x = q.value x

/-- Extension of finite partial functions, ignoring values outside the domain. -/
def Extends {α : Type u} (r p : FinPart α) : Prop :=
  p.support ⊆ r.support ∧ ∀ x ∈ p.support, r.value x = p.value x

/-- The union of two compatible finite partial functions. -/
noncomputable def union {α : Type u} (p q : FinPart α) : FinPart α :=
  letI := Classical.decEq α
  { support := p.support ∪ q.support
    value := fun x => if x ∈ p.support then p.value x else q.value x }

lemma compatible_refl {α : Type u} (p : FinPart α) : Compatible p p :=
  fun _ _ _ => rfl

lemma compatible_comm {α : Type u} {p q : FinPart α} :
    Compatible p q → Compatible q p := by
  intro h x hxq hxp
  exact (h x hxp hxq).symm

lemma compatible_of_disjoint {α : Type u} {p q : FinPart α}
    (h : Disjoint p.support q.support) : Compatible p q := by
  intro x hxp hxq
  exact False.elim (Finset.disjoint_left.mp h hxp hxq)

lemma extends_union_left {α : Type u} (p q : FinPart α) :
    Extends (union p q) p := by
  classical
  constructor
  · exact Finset.subset_union_left
  · intro x hx
    simp [union, hx]

lemma extends_union_right {α : Type u} {p q : FinPart α}
    (h : Compatible p q) : Extends (union p q) q := by
  classical
  constructor
  · exact Finset.subset_union_right
  · intro x hx
    by_cases hxp : x ∈ p.support
    · simp [union, hxp, h x hxp hx]
    · simp [union, hxp]

/-- Compatibility is exactly the existence of a common extension for the
explicit union operation. -/
lemma compatible_iff_exists_extension {α : Type u} (p q : FinPart α) :
    Compatible p q ↔ ∃ r, Extends r p ∧ Extends r q := by
  constructor
  · intro h
    exact ⟨union p q, extends_union_left p q, extends_union_right h⟩
  · rintro ⟨r, hrp, hrq⟩ x hxp hxq
    rw [← hrp.2 x hxp, ← hrq.2 x hxq]

/-- A maximal family of indices whose supports are pairwise disjoint. -/
lemma exists_maximal_pairwise_disjoint_supports {α : Type u} {ι : Type v}
    (p : ι → FinPart α) :
    ∃ D : Set ι,
      D.Pairwise (fun i j => Disjoint (p i).support (p j).support) ∧
      ∀ E : Set ι,
        E.Pairwise (fun i j => Disjoint (p i).support (p j).support) →
        D ⊆ E → E ⊆ D := by
  let Good : Set (Set ι) :=
    {D | D.Pairwise (fun i j => Disjoint (p i).support (p j).support)}
  obtain ⟨D, hD, hmax⟩ := zorn_subset Good (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    intro i hi j hj hij
    rw [mem_sUnion] at hi hj
    obtain ⟨A, hAc, hiA⟩ := hi
    obtain ⟨B, hBc, hjB⟩ := hj
    rcases hchain.total hAc hBc with hAB | hBA
    · exact hc hBc (hAB hiA) hjB hij
    · exact hc hAc hiA (hBA hjB) hij)
  exact ⟨D, hD, hmax⟩

/-- Every nonempty support meets the union of a maximal pairwise-disjoint
family.  This is the counting step behind the Δ-system induction. -/
lemma exists_mem_of_maximal_pairwise_disjoint_supports {α : Type u} {ι : Type v}
    {p : ι → FinPart α} {D : Set ι}
    (hD : D.Pairwise (fun i j => Disjoint (p i).support (p j).support))
    (hmax : ∀ E : Set ι,
      E.Pairwise (fun i j => Disjoint (p i).support (p j).support) →
      D ⊆ E → E ⊆ D)
    {i : ι} (hi : (p i).support.Nonempty) :
    ∃ d ∈ D, ∃ x ∈ (p i).support, x ∈ (p d).support := by
  have hex : ∃ d ∈ D, ¬ Disjoint (p i).support (p d).support := by
    by_contra! h
    have hins : (insert i D).Pairwise
        (fun a b => Disjoint (p a).support (p b).support) :=
      hD.insert (fun b hb _ => ⟨h b hb, (h b hb).symm⟩)
    have hiD : i ∈ D := hmax (insert i D) hins (subset_insert i D) (mem_insert i D)
    have hempty : (p i).support = ∅ :=
      (Finset.disjoint_self_iff_empty (p i).support).mp (h i hiD)
    exact hi.ne_empty hempty
  obtain ⟨d, hd, hdisj⟩ := hex
  obtain ⟨x, hxi, hxd⟩ := Finset.not_disjoint_iff.mp hdisj
  exact ⟨d, hd, x, hxi, hxd⟩

/-- **Δ-system lemma, pair form.**  Among uncountably many finite partial
Boolean functions with domains of a fixed finite cardinality, two distinct
indices have compatible functions. -/
lemma exists_compatible_of_uncountable_of_card {α : Type u} (n : ℕ)
    {ι : Type u} [Uncountable ι] (p : ι → FinPart α)
    (hcard : ∀ i, (p i).support.card = n) :
    ∃ i j, i ≠ j ∧ Compatible (p i) (p j) := by
  induction n generalizing ι p with
  | zero =>
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      refine ⟨i, j, hij, ?_⟩
      intro x hxi _
      have hempty : (p i).support = ∅ := Finset.card_eq_zero.mp (hcard i)
      rw [hempty] at hxi
      exact False.elim (Finset.notMem_empty x hxi)
  | succ n ih =>
      classical
      obtain ⟨D, hD, hmax⟩ := exists_maximal_pairwise_disjoint_supports p
      by_cases hDc : D.Countable
      · let _ : Countable D := Set.countable_coe_iff.mpr hDc
        let U : Set α := ⋃ d : D, (p d.1).support
        have hU : U.Countable := by
          dsimp [U]
          exact Set.countable_iUnion (fun d => (p d.1).support.finite_toSet.countable)
        let _ : Countable U := Set.countable_coe_iff.mpr hU
        have hcov : ∀ i, ∃ x : U, x.1 ∈ (p i).support := by
          intro i
          have hne : (p i).support.Nonempty := Finset.card_pos.mp (by
            rw [hcard i]
            exact Nat.succ_pos n)
          obtain ⟨d, hd, x, hxi, hxd⟩ :=
            exists_mem_of_maximal_pairwise_disjoint_supports hD hmax hne
          have hxU : x ∈ U := by
            change x ∈ ⋃ d : D, (p d.1).support
            rw [mem_iUnion]
            exact ⟨⟨d, hd⟩, hxd⟩
          exact ⟨⟨x, hxU⟩, hxi⟩
        let f : ι → U := fun i => Classical.choose (hcov i)
        have hfmem : ∀ i, (f i).1 ∈ (p i).support := by
          intro i
          exact Classical.choose_spec (hcov i)
        have hUI : Cardinal.mk U < Cardinal.mk ι := lt_of_le_of_lt Cardinal.mk_le_aleph0
          Cardinal.aleph0_lt_mk
        obtain ⟨x, hx⟩ := Cardinal.exists_uncountable_fiber f hUI
        let _ : Uncountable (f ⁻¹' {x}) := hx
        let g : (f ⁻¹' {x}) → ULift.{u} Bool :=
          fun i => ULift.up ((p i.1).value x.1)
        have hglt : Cardinal.mk (ULift.{u} Bool) < Cardinal.mk (f ⁻¹' {x}) :=
          lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_mk
        obtain ⟨b, hb⟩ := Cardinal.exists_uncountable_fiber g hglt
        let _ : Uncountable (g ⁻¹' {b}) := hb
        let red : (g ⁻¹' {b}) → FinPart α := fun j =>
          { support := (p j.1.1).support.erase x.1
            value := (p j.1.1).value }
        have hxmem (j : g ⁻¹' {b}) : x.1 ∈ (p j.1.1).support := by
          have hfj : f j.1.1 = x := j.1.2
          have h := hfmem j.1.1
          rwa [hfj] at h
        have hgval (j : g ⁻¹' {b}) : (p j.1.1).value x.1 = b.down := by
          have h : ULift.up ((p j.1.1).value x.1) = b := j.2
          exact congrArg ULift.down h
        have hredcard : ∀ j, (red j).support.card = n := by
          intro j
          change ((p j.1.1).support.erase x.1).card = n
          rw [Finset.card_erase_of_mem (hxmem j), hcard j.1.1]
          simp
        obtain ⟨j, k, hjk, hcomp⟩ := ih red hredcard
        refine ⟨j.1.1, k.1.1, ?_, ?_⟩
        · intro heq
          apply hjk
          apply Subtype.ext
          apply Subtype.ext
          exact heq
        · intro y hyj hyk
          by_cases hyx : y = x.1
          · subst y
            rw [hgval j, hgval k]
          · have hyj' : y ∈ (red j).support := by
              simp [red, hyj, hyx]
            have hyk' : y ∈ (red k).support := by
              simp [red, hyk, hyx]
            exact hcomp y hyj' hyk'
      · let _ : Uncountable D := not_countable_iff.mp hDc
        obtain ⟨i, j, hij⟩ := exists_pair_ne D
        refine ⟨i.1, j.1, ?_, ?_⟩
        · intro heq
          exact hij (Subtype.ext heq)
        · apply compatible_of_disjoint
          apply hD i.2 j.2
          intro heq
          exact hij (Subtype.ext heq)

/-- Any uncountable family of finite partial Boolean functions contains two
distinct compatible members.  No injectivity of the family is required. -/
lemma exists_compatible_of_uncountable {α : Type u} {ι : Type u}
    [Uncountable ι] (p : ι → FinPart α) :
    ∃ i j, i ≠ j ∧ Compatible (p i) (p j) := by
  have hlt : Cardinal.mk (ULift.{u} ℕ) < Cardinal.mk ι :=
    lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_mk
  obtain ⟨n, hn⟩ := Cardinal.exists_uncountable_fiber
    (fun i => ULift.up.{u} (p i).support.card) hlt
  let _ : Uncountable
    ((fun i => ULift.up.{u} (p i).support.card) ⁻¹' {n}) := hn
  obtain ⟨i, j, hij, hcomp⟩ := exists_compatible_of_uncountable_of_card n.down
    (fun k : (fun i => ULift.up.{u} (p i).support.card) ⁻¹' {n} => p k.1) (by
      intro k
      have hk : ULift.up.{u} (p k.1).support.card = n := k.2
      exact congrArg ULift.down hk)
  refine ⟨i.1, j.1, ?_, hcomp⟩
  intro heq
  exact hij (Subtype.ext heq)

/-- An antichain for finite partial functions: distinct elements have no common
extension. -/
def IsAntichain {α : Type u} (A : Set (FinPart α)) : Prop :=
  A.Pairwise (fun p q => ¬ Compatible p q)

/-- **Countable chain condition** for finite partial Boolean functions. -/
theorem IsAntichain.countable {α : Type u} {A : Set (FinPart α)}
    (hA : IsAntichain A) : A.Countable := by
  classical
  by_contra hAc
  let _ : Uncountable A := not_countable_iff.mp hAc
  obtain ⟨i, j, hij, hcomp⟩ := exists_compatible_of_uncountable (fun i : A => i.1)
  exact hA i.2 j.2 (fun heq => hij (Subtype.ext heq)) hcomp

/-- The domain of a `ZFSet` graph, as an ambient set. -/
def GraphDomain (f : ZFSet.{u}) : Set ZFSet.{u} :=
  {x | ∃ y, ZFSet.pair x y ∈ f}

/-- A finite graph has finite domain: choose one pair over each point and
inject the domain into the graph. -/
lemma graphDomain_finite {f : ZFSet.{u}} (hf : {z | z ∈ f}.Finite) :
    (GraphDomain f).Finite := by
  classical
  let F : Set ZFSet.{u} := {z | z ∈ f}
  let lift : GraphDomain f → F := fun x =>
    ⟨ZFSet.pair x.1 (Classical.choose x.2), Classical.choose_spec x.2⟩
  have hlift : Injective lift := by
    intro x y hxy
    apply Subtype.ext
    have hp : ZFSet.pair x.1 (Classical.choose x.2) =
        ZFSet.pair y.1 (Classical.choose y.2) := congrArg Subtype.val hxy
    exact (ZFSet.pair_inj.mp hp).1
  let _ : Finite F := Set.finite_coe_iff.mp hf
  exact Set.finite_coe_iff.mp (Finite.of_injective lift hlift)

/-- A finite functional graph contained in `a × 2`. -/
structure IsFinitePartialGraph (a f : ZFSet.{u}) : Prop where
  subset_prod : f ⊆ ZFSet.prod a cohenTwo
  finite : {z | z ∈ f}.Finite
  functional : ∀ x y₁ y₂ : ZFSet.{u},
    ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂

/-- The Boolean value assigned by a graph, with arbitrary default `false`. -/
noncomputable def graphValue (f x : ZFSet.{u}) : Bool :=
  letI := Classical.propDecidable (∃ b : Bool, ZFSet.pair x (boolZ b) ∈ f)
  if h : ∃ b : Bool, ZFSet.pair x (boolZ b) ∈ f then Classical.choose h else false

/-- Encode a finite partial `ZFSet` graph as a finite partial Boolean function. -/
noncomputable def toFinPart {a f : ZFSet.{u}} (hf : IsFinitePartialGraph a f) :
    FinPart ZFSet.{u} where
  support := (graphDomain_finite hf.finite).toFinset
  value := graphValue f

@[simp] lemma mem_toFinPart_support {a f : ZFSet.{u}}
    (hf : IsFinitePartialGraph a f) {x : ZFSet.{u}} :
    x ∈ (toFinPart hf).support ↔ ∃ y, ZFSet.pair x y ∈ f := by
  simp [toFinPart, GraphDomain]

lemma graphValue_eq {a f : ZFSet.{u}} (hf : IsFinitePartialGraph a f)
    {x : ZFSet.{u}} {b : Bool} (h : ZFSet.pair x (boolZ b) ∈ f) :
    graphValue f x = b := by
  classical
  have hex : ∃ c : Bool, ZFSet.pair x (boolZ c) ∈ f := ⟨b, h⟩
  simp only [graphValue, dif_pos hex]
  apply boolZ_injective
  exact hf.functional x _ _ (Classical.choose_spec hex) h

@[simp] lemma toFinPart_value_eq {a f : ZFSet.{u}}
    (hf : IsFinitePartialGraph a f) {x : ZFSet.{u}} {b : Bool}
    (h : ZFSet.pair x (boolZ b) ∈ f) : (toFinPart hf).value x = b :=
  graphValue_eq hf h

lemma exists_bool_of_pair_mem {a f x y : ZFSet.{u}}
    (hf : IsFinitePartialGraph a f) (h : ZFSet.pair x y ∈ f) :
    ∃ b : Bool, y = boolZ b := by
  have hprod := hf.subset_prod h
  rw [ZFSet.mem_prod] at hprod
  obtain ⟨x', _hx', y', hy', heq⟩ := hprod
  have hy : y = y' := (ZFSet.pair_inj.mp heq).2
  rw [hy]
  exact mem_cohenTwo_iff.mp hy'

/-- Compatibility of finite partial graphs, stated by a genuine common
extension rather than by an encoding. -/
def GraphCompatible (a p q : ZFSet.{u}) : Prop :=
  ∃ r : ZFSet.{u}, IsFinitePartialGraph a r ∧ p ⊆ r ∧ q ⊆ r

lemma isFinitePartialGraph_union_of_compatible {a p q : ZFSet.{u}}
    (hp : IsFinitePartialGraph a p) (hq : IsFinitePartialGraph a q)
    (h : Compatible (toFinPart hp) (toFinPart hq)) :
    IsFinitePartialGraph a (p ∪ q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases ZFSet.mem_union.mp hz with hz | hz
    · exact hp.subset_prod hz
    · exact hq.subset_prod hz
  · have heq : {z | z ∈ p ∪ q} = {z | z ∈ p} ∪ {z | z ∈ q} := by
      ext z
      simp
    rw [heq]
    exact hp.finite.union hq.finite
  · intro x y₁ y₂ h₁ h₂
    rcases ZFSet.mem_union.mp h₁ with h₁p | h₁q
    · obtain ⟨b₁, rfl⟩ := exists_bool_of_pair_mem hp h₁p
      rcases ZFSet.mem_union.mp h₂ with h₂p | h₂q
      · obtain ⟨b₂, rfl⟩ := exists_bool_of_pair_mem hp h₂p
        exact hp.functional _ _ _ h₁p h₂p
      · obtain ⟨b₂, rfl⟩ := exists_bool_of_pair_mem hq h₂q
        have hc := h x ((mem_toFinPart_support hp).mpr ⟨boolZ b₁, h₁p⟩)
          ((mem_toFinPart_support hq).mpr ⟨boolZ b₂, h₂q⟩)
        rw [toFinPart_value_eq hp h₁p, toFinPart_value_eq hq h₂q] at hc
        exact congrArg boolZ hc
    · obtain ⟨b₁, rfl⟩ := exists_bool_of_pair_mem hq h₁q
      rcases ZFSet.mem_union.mp h₂ with h₂p | h₂q
      · obtain ⟨b₂, rfl⟩ := exists_bool_of_pair_mem hp h₂p
        have hc := h x ((mem_toFinPart_support hp).mpr ⟨boolZ b₂, h₂p⟩)
          ((mem_toFinPart_support hq).mpr ⟨boolZ b₁, h₁q⟩)
        rw [toFinPart_value_eq hp h₂p, toFinPart_value_eq hq h₁q] at hc
        exact congrArg boolZ hc.symm
      · obtain ⟨b₂, rfl⟩ := exists_bool_of_pair_mem hq h₂q
        exact hq.functional _ _ _ h₁q h₂q

#print axioms exists_compatible_of_uncountable_of_card
#print axioms exists_compatible_of_uncountable
#print axioms IsAntichain.countable
#print axioms graphDomain_finite

lemma graphCompatible_iff_compatible {a p q : ZFSet.{u}}
    (hp : IsFinitePartialGraph a p) (hq : IsFinitePartialGraph a q) :
    GraphCompatible a p q ↔ Compatible (toFinPart hp) (toFinPart hq) := by
  constructor
  · rintro ⟨r, hr, hpr, hqr⟩ x hxp hxq
    obtain ⟨yp, hp'⟩ := (mem_toFinPart_support hp).mp hxp
    obtain ⟨yq, hq'⟩ := (mem_toFinPart_support hq).mp hxq
    obtain ⟨bp, rfl⟩ := exists_bool_of_pair_mem hp hp'
    obtain ⟨bq, rfl⟩ := exists_bool_of_pair_mem hq hq'
    rw [toFinPart_value_eq hp hp', toFinPart_value_eq hq hq']
    apply boolZ_injective
    exact hr.functional x _ _ (hpr hp') (hqr hq')
  · intro h
    refine ⟨p ∪ q, isFinitePartialGraph_union_of_compatible hp hq h, ?_, ?_⟩
    · intro z hz
      exact ZFSet.mem_union.mpr (Or.inl hz)
    · intro z hz
      exact ZFSet.mem_union.mpr (Or.inr hz)

/-- An antichain of finite partial graphs, using genuine common extensions. -/
def IsGraphAntichain (a : ZFSet.{u}) (A : Set ZFSet.{u}) : Prop :=
  A.Pairwise (fun p q => ¬ GraphCompatible a p q)

/-- **CCC for concrete finite partial `ZFSet` graphs**.  Every antichain in
`Add(a,1)` is countable; taking `a = ω × ω₂` gives the Cohen poset case. -/
theorem IsGraphAntichain.countable {a : ZFSet.{u}} {A : Set ZFSet.{u}}
    (hcond : ∀ p ∈ A, IsFinitePartialGraph a p)
    (hA : IsGraphAntichain a A) : A.Countable := by
  classical
  by_contra hAc
  let _ : Uncountable A := not_countable_iff.mp hAc
  obtain ⟨i, j, hij, hcomp⟩ := exists_compatible_of_uncountable
    (fun i : A => toFinPart (hcond i.1 i.2))
  apply hA i.2 j.2 (fun heq => hij (Subtype.ext heq))
  exact (graphCompatible_iff_compatible (hcond i.1 i.2) (hcond j.1 j.2)).mpr hcomp

/-- Finite sets of internal elements are represented by an internal `ZFSet`.
Only pairing and union are needed. -/
lemma exists_zfset_mem_of_finite (M : ZFCTransModel.{u}) {s : Set ZFSet.{u}}
    (hs : s.Finite) (h : ∀ z ∈ s, z ∈ M.carrier) :
    ∃ f : ZFSet.{u}, f ∈ M.carrier ∧ ∀ z, z ∈ f ↔ z ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact ⟨∅, empty_mem M, by simp⟩
  | @insert z s hz hs ih =>
      have hzM : z ∈ M.carrier := h z (mem_insert z s)
      have hsM : ∀ w ∈ s, w ∈ M.carrier := by
        intro w hw
        exact h w (mem_insert_of_mem z hw)
      obtain ⟨f, hfM, hf⟩ := ih hsM
      refine ⟨insert z f, ?_, ?_⟩
      · have heq : insert z f = ({z} : ZFSet.{u}) ∪ f := by
          ext w
          simp [ZFSet.mem_insert_iff, ZFSet.mem_union]
        rw [heq]
        exact union_mem' M (singleton_mem M hzM) hfM
      · intro w
        simp only [ZFSet.mem_insert_iff, hf, Set.mem_insert_iff]

lemma mem_of_finite_of_forall_mem (M : ZFCTransModel.{u}) {f : ZFSet.{u}}
    (hf : {z | z ∈ f}.Finite) (h : ∀ z ∈ f, z ∈ M.carrier) : f ∈ M.carrier := by
  obtain ⟨g, hgM, hg⟩ := exists_zfset_mem_of_finite M hf h
  have heq : f = g := ZFSet.ext (fun z => (hg z).symm)
  rw [heq]
  exact hgM

lemma mem_of_isFinitePartialGraph (M : ZFCTransModel.{u}) {a f : ZFSet.{u}}
    (ha : a ∈ M.carrier) (htwo : cohenTwo.{u} ∈ M.carrier)
    (hf : IsFinitePartialGraph a f) : f ∈ M.carrier := by
  apply mem_of_finite_of_forall_mem M hf.finite
  intro z hz
  have hzprod := hf.subset_prod hz
  obtain ⟨x, hxa, y, hytwo, rfl⟩ := ZFSet.mem_prod.mp hzprod
  exact pair_mem_pair M (M.transitive ha hxa) (M.transitive htwo hytwo)

#print axioms graphCompatible_iff_compatible
#print axioms IsGraphAntichain.countable
#print axioms mem_of_isFinitePartialGraph

/-- Conditions of `Add(a,1)`: all finite partial Boolean graphs on `a`.
For `a = ω × ω₂` this is `Add(ω,ω₂)`. -/
noncomputable def cohenAddCondSet (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (IsFinitePartialGraph a) (ZFSet.powerset (ZFSet.prod a cohenTwo))

@[simp] theorem mem_cohenAddCondSet {a f : ZFSet.{u}} :
    f ∈ cohenAddCondSet a ↔ IsFinitePartialGraph a f := by
  rw [cohenAddCondSet, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.subset_prod, h⟩⟩

/-- Reverse-inclusion order on finite partial graphs. -/
noncomputable def cohenAddLeGraph (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun p q => q ⊆ p) (cohenAddCondSet a) (cohenAddCondSet a)

lemma isFinitePartialGraph_empty (a : ZFSet.{u}) :
    IsFinitePartialGraph a (∅ : ZFSet.{u}) := by
  refine ⟨ZFSet.empty_subset _, ?_, ?_⟩
  · simp
  · intro x y₁ y₂ h₁ _
    exact False.elim (ZFSet.notMem_empty _ h₁)

/-- Auxiliary constructor; the two arguments are precisely the internal-closure
obligations, not semantic or ccc hypotheses. -/
noncomputable def cohenAddForcingPosetOfMem (M : ZFCTransModel.{u}) (a : ZFSet.{u})
    (hP : cohenAddCondSet a ∈ M.carrier) (hGraph : cohenAddLeGraph a ∈ M.carrier) :
    ForcingPoset M where
  P := cohenAddCondSet a
  P_mem := hP
  leGraph := cohenAddLeGraph a
  leGraph_mem := hGraph
  leGraph_spec := by
    intro p q h
    rw [cohenAddLeGraph, ZFSet.mem_pairSep] at h
    obtain ⟨p, hp, q, hq, he, _⟩ := h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hp, hq⟩
  one := ∅
  one_mem := mem_cohenAddCondSet.mpr (isFinitePartialGraph_empty a)
  le_refl := by
    intro p hp
    rw [cohenAddLeGraph, ZFSet.mem_pairSep]
    exact ⟨p, hp, p, hp, rfl, fun _ h => h⟩
  le_trans := by
    intro p q r hp hq hr hpq hqr
    rw [cohenAddLeGraph, ZFSet.mem_pairSep] at hpq hqr ⊢
    obtain ⟨p', hp', q', hq', he, hpq'⟩ := hpq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨q'', hq'', r', hr', he, hqr'⟩ := hqr
    obtain ⟨heq, rfl⟩ := ZFSet.pair_inj.mp he
    subst q''
    exact ⟨p, hp, r, hr, rfl, fun _ h => hpq' (hqr' h)⟩
  one_le := by
    intro p hp
    rw [cohenAddLeGraph, ZFSet.mem_pairSep]
    exact ⟨p, hp, ∅, mem_cohenAddCondSet.mpr (isFinitePartialGraph_empty a), rfl,
      ZFSet.empty_subset p⟩

lemma subset_of_cohenAddLe {M : ZFCTransModel.{u}} {a : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {p q : ZFSet.{u}} (h : (cohenAddForcingPosetOfMem M a hP hGraph).le p q) :
    q ⊆ p := by
  change ZFSet.pair p q ∈ cohenAddLeGraph a at h
  rw [cohenAddLeGraph, ZFSet.mem_pairSep] at h
  obtain ⟨p', _, q', _, he, hsub⟩ := h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
  exact hsub

lemma cohenAddLe_of_subset {M : ZFCTransModel.{u}} {a : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {p q : ZFSet.{u}} (hp : p ∈ cohenAddCondSet a) (hq : q ∈ cohenAddCondSet a)
    (h : q ⊆ p) : (cohenAddForcingPosetOfMem M a hP hGraph).le p q := by
  change ZFSet.pair p q ∈ cohenAddLeGraph a
  rw [cohenAddLeGraph, ZFSet.mem_pairSep]
  exact ⟨p, hp, q, hq, rfl, h⟩

/-- Compatibility inside a forcing poset. -/
def PosetCompatible {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p q : ZFSet.{u}) : Prop :=
  ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r p ∧ ℙ.le r q

/-- Antichains and CCC for the concrete forcing interface. -/
def PosetAntichain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : Set ZFSet.{u}) : Prop :=
  A.Pairwise (fun p q => ¬ PosetCompatible ℙ p q)

def ExternalCCC {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ A : Set ZFSet.{u}, A ⊆ ℙ.P → PosetAntichain ℙ A → A.Countable

lemma IsFinitePartialGraph.of_subset {a p r : ZFSet.{u}}
    (hr : IsFinitePartialGraph a r) (hpr : p ⊆ r) : IsFinitePartialGraph a p where
  subset_prod := fun _ hz => hr.subset_prod (hpr hz)
  finite := hr.finite.subset (fun _ hz => hpr hz)
  functional := fun x y₁ y₂ h₁ h₂ => hr.functional x y₁ y₂ (hpr h₁) (hpr h₂)

lemma graphCompatible_iff_posetCompatible {M : ZFCTransModel.{u}} {a : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {p q : ZFSet.{u}} :
    GraphCompatible a p q ↔
      PosetCompatible (cohenAddForcingPosetOfMem M a hP hGraph) p q := by
  constructor
  · rintro ⟨r, hr, hpr, hqr⟩
    have hrP := mem_cohenAddCondSet.mpr hr
    have hpP : p ∈ cohenAddCondSet a := mem_cohenAddCondSet.mpr (hr.of_subset hpr)
    have hqP : q ∈ cohenAddCondSet a := mem_cohenAddCondSet.mpr (hr.of_subset hqr)
    exact ⟨r, hrP, cohenAddLe_of_subset hrP hpP hpr,
      cohenAddLe_of_subset hrP hqP hqr⟩
  · rintro ⟨r, hrP, hrp, hrq⟩
    exact ⟨r, mem_cohenAddCondSet.mp hrP, subset_of_cohenAddLe hrp,
      subset_of_cohenAddLe hrq⟩

/-- CCC for the concrete Cohen poset, stated solely through `ForcingPoset`. -/
theorem cohenAddExternalCCC {M : ZFCTransModel.{u}} {a : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier} :
    ExternalCCC (cohenAddForcingPosetOfMem M a hP hGraph) := by
  intro A hsub hA
  apply IsGraphAntichain.countable (a := a) (fun p hp => mem_cohenAddCondSet.mp (hsub hp))
  intro p hp q hq hpq hcomp
  exact hA hp hq hpq (graphCompatible_iff_posetCompatible.mp hcomp)

#print axioms cohenAddExternalCCC

lemma finite_mem_natZ (n : ℕ) : {x : ZFSet.{u} | x ∈ natZ n}.Finite := by
  let e : Fin n → ZFSet.{u} := fun k => natZ k.1
  have hrange : {x : ZFSet.{u} | x ∈ natZ n} = Set.range e := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_natZ_iff.mp hx
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact natZ_mem_natZ_iff.mpr k.2
  rw [hrange]
  exact Set.finite_range e

/-- An internal finite enumeration over `ω` really has finite ambient range. -/
lemma finite_of_internallyFinite_omega (M : ZFCTransModel.{u}) {f : ZFSet.{u}}
    (h : CohenLevy.InternallyFinite M ZFSet.omega f) : {z | z ∈ f}.Finite := by
  classical
  obtain ⟨d, hd, g, hg⟩ := h
  have hdFin : {x | x ∈ d.1}.Finite := by
    obtain ⟨n, hn⟩ := mem_omega_iff.mp hd
    rw [hn]
    exact finite_mem_natZ n
  let _ : Finite ↥d.1 := hdFin.to_subtype
  let F : ↥d.1 → ZFSet.{u} := fun x =>
    Classical.choose (hg.isInternalMap.2.2 x.1 x.2)
  have hFmem (x : ↥d.1) : F x ∈ f :=
    hg.isInternalMap.mem_cod (Classical.choose_spec
      (hg.isInternalMap.2.2 x.1 x.2)).1
  have hrange : {z | z ∈ f} = Set.range F := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hxd, hxy⟩ := hg.2 y hy
      refine ⟨⟨x, hxd⟩, ?_⟩
      exact hg.isInternalMap.value_unique
        (Classical.choose_spec (hg.isInternalMap.2.2 x hxd)).1 hxy
    · rintro ⟨x, rfl⟩
      exact hFmem x
  rw [hrange]
  exact Set.finite_range F

/-- Conversely, an ambient finite internal set has an internal bijection from
`natZ n`, where `n` is its ambient finite cardinality. -/
lemma internallyFinite_omega_of_finite (M : ZFCTransModel.{u}) {f : ZFSet.{u}}
    (hfM : f ∈ M.carrier) (hf : {z | z ∈ f}.Finite) :
    CohenLevy.InternallyFinite M ZFSet.omega f := by
  classical
  let _ : Fintype {z // z ∈ f} := hf.fintype
  let n := Fintype.card {z // z ∈ f}
  let E : Fin n → ZFSet.{u} := fun k =>
    ((Fintype.equivFin {z // z ∈ f}).symm k).1
  have hE (k : Fin n) : E k ∈ f :=
    ((Fintype.equivFin {z // z ∈ f}).symm k).2
  let gSet : Set ZFSet.{u} := Set.range
    (fun k : Fin n => ZFSet.pair (natZ k.1) (E k))
  have hgfin : gSet.Finite := Set.finite_range _
  have hgmem : ∀ z ∈ gSet, z ∈ M.carrier := by
    rintro z ⟨k, rfl⟩
    exact pair_mem_pair M (M.transitive M.omega_mem (natZ_mem_omega k.1))
      (M.transitive hfM (hE k))
  obtain ⟨g, hgM, hg⟩ := exists_zfset_mem_of_finite M hgfin hgmem
  refine ⟨⟨natZ n, M.transitive M.omega_mem (natZ_mem_omega n)⟩,
    natZ_mem_omega n, g, ?_⟩
  refine ⟨⟨⟨hgM, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨k, rfl⟩ := (hg z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_natZ_iff.mpr k.2, hE k⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_natZ_iff.mp hx
    let k' : Fin n := ⟨k, hk⟩
    refine ⟨E k', (hg _).mpr ⟨k', rfl⟩, ?_⟩
    intro w hw
    obtain ⟨l, hl⟩ := (hg _).mp hw
    obtain ⟨hkl, hw'⟩ := ZFSet.pair_inj.mp hl
    have hlk : l = k' := Fin.ext (natZ_injective hkl)
    subst l
    exact hw'.symm
  · intro x₁ _hx₁ x₂ _hx₂ y h₁ h₂
    obtain ⟨k, hk⟩ := (hg _).mp h₁
    obtain ⟨l, hl⟩ := (hg _).mp h₂
    obtain ⟨hx₁, hy₁⟩ := ZFSet.pair_inj.mp hk
    obtain ⟨hx₂, hy₂⟩ := ZFSet.pair_inj.mp hl
    have he : (Fintype.equivFin {z // z ∈ f}).symm k =
        (Fintype.equivFin {z // z ∈ f}).symm l := by
      apply Subtype.ext
      exact hy₁.trans hy₂.symm
    have hkl : k = l := (Fintype.equivFin {z // z ∈ f}).symm.injective he
    calc
      x₁ = natZ k.1 := hx₁.symm
      _ = natZ l.1 := congrArg (fun t : Fin n => natZ t.1) hkl
      _ = x₂ := hx₂
  · intro y hy
    let k : Fin n := Fintype.equivFin {z // z ∈ f} ⟨y, hy⟩
    have he : E k = y := by
      dsimp [E, k]
      rw [Equiv.symm_apply_apply]
    refine ⟨natZ k.1, natZ_mem_natZ_iff.mpr k.2, ?_⟩
    rw [← he]
    exact (hg _).mpr ⟨k, rfl⟩

lemma internallyFinite_omega_iff (M : ZFCTransModel.{u}) {f : ZFSet.{u}}
    (hfM : f ∈ M.carrier) :
    CohenLevy.InternallyFinite M ZFSet.omega f ↔ {z | z ∈ f}.Finite :=
  ⟨finite_of_internallyFinite_omega M, internallyFinite_omega_of_finite M hfM⟩

#print axioms internallyFinite_omega_iff

lemma cohenTwo_mem (M : ZFCTransModel.{u}) : cohenTwo.{u} ∈ M.carrier :=
  M.transitive M.omega_mem (natZ_mem_omega 2)

/-- The external and first-order definitions of the Cohen condition set agree. -/
lemma cohenAddCondSet_eq_finitePartialFunctions (M : ZFCTransModel.{u})
    {a : ZFSet.{u}} (ha : a ∈ M.carrier) (htwo : cohenTwo.{u} ∈ M.carrier) :
    cohenAddCondSet a = CohenLevy.finitePartialFunctions M M.omega_mem ha htwo := by
  ext f
  constructor
  · intro hf
    have hfin := mem_cohenAddCondSet.mp hf
    have hfM := mem_of_isFinitePartialGraph M ha htwo hfin
    apply (CohenLevy.mem_finitePartialFunctions M M.omega_mem ha htwo).mpr
    exact ⟨hfM, ⟨hfin.subset_prod, hfin.functional⟩,
      (internallyFinite_omega_iff M hfM).mpr hfin.finite⟩
  · intro hf
    obtain ⟨hfM, hpart, hfinite⟩ :=
      (CohenLevy.mem_finitePartialFunctions M M.omega_mem ha htwo).mp hf
    exact mem_cohenAddCondSet.mpr
      ⟨hpart.1, (internallyFinite_omega_iff M hfM).mp hfinite, hpart.2⟩

/-- Internal membership of the full ambient condition set; no closure premise. -/
theorem cohenAddCondSet_mem (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : cohenAddCondSet a ∈ M.carrier := by
  rw [cohenAddCondSet_eq_finitePartialFunctions M ha (cohenTwo_mem M)]
  exact CohenLevy.finitePartialFunctions_mem M M.omega_mem ha (cohenTwo_mem M)

lemma cohenAddLeGraph_eq_extensionGraph (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (hP : cohenAddCondSet a ∈ M.carrier) :
    cohenAddLeGraph a = CohenLevy.extensionGraph M hP := by
  ext z
  constructor
  · intro hz
    rw [cohenAddLeGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨p, hp, q, hq, rfl, hsub⟩ := hz
    exact (CohenLevy.pair_mem_extensionGraph M hP hp hq).mpr hsub
  · intro hz
    rw [CohenLevy.extensionGraph, CohenLevy.mem_binaryGraph M
      CohenLevy.SetFormula.extensionFormula (fun i => Fin.elim0 i) hP hP] at hz
    obtain ⟨p, q, hp, hq, rfl, hrel⟩ := hz
    rw [cohenAddLeGraph, ZFSet.mem_pairSep]
    exact ⟨p.1, hp, q.1, hq, rfl,
      (CohenLevy.binaryRealize_extensionFormula M p q).mp hrel⟩

/-- Internal membership of the order graph, discharged by the formula infrastructure. -/
theorem cohenAddLeGraph_mem (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : cohenAddLeGraph a ∈ M.carrier := by
  rw [cohenAddLeGraph_eq_extensionGraph M (cohenAddCondSet_mem M ha)]
  exact CohenLevy.extensionGraph_mem M (cohenAddCondSet_mem M ha)

/-- The concrete internal forcing poset `Add(a,1)`, with no residual premises. -/
noncomputable def cohenAddForcingPoset (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : ForcingPoset M :=
  cohenAddForcingPosetOfMem M a (cohenAddCondSet_mem M ha) (cohenAddLeGraph_mem M ha)

/-- External CCC for the fully internal concrete poset.  This does not assert the internally-countable-antichain form. -/
theorem cohenAddExternalCCC_of_mem (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : ExternalCCC (cohenAddForcingPoset M ha) := by
  unfold cohenAddForcingPoset
  exact cohenAddExternalCCC

lemma prod_mem (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.prod a b ∈ M.carrier := by
  have heq : ZFCForcingHL.internalProd M ha hb = ZFSet.prod a b :=
    ZFSet.ext (fun _ => ZFCForcingHL.mem_internalProd M ha hb)
  rw [← heq]
  exact ZFCForcingHL.internalProd_mem M ha hb

/-- Cohen forcing `Add(ω,ω₂^M)`: finite partial functions `ω × ω₂ ⇀ 2`. -/
noncomputable def cohenOmegaTwoForcingPoset (M : ZFCTransModel.{u}) {w₂ : ZFSet.{u}}
    (hw₂ : w₂ ∈ M.carrier) : ForcingPoset M :=
  cohenAddForcingPoset M (prod_mem M M.omega_mem hw₂)

/-- The external Δ-system CCC theorem for `Add(ω,ω₂^M)`.  Internal cardinal preservation requires the separate internal form. -/
theorem cohenOmegaTwoExternalCCC (M : ZFCTransModel.{u}) {w₂ : ZFSet.{u}}
    (hw₂ : w₂ ∈ M.carrier) : ExternalCCC (cohenOmegaTwoForcingPoset M hw₂) :=
  cohenAddExternalCCC_of_mem M (prod_mem M M.omega_mem hw₂)

#print axioms cohenAddCondSet_mem
#print axioms cohenAddLeGraph_mem
#print axioms cohenAddExternalCCC_of_mem
#print axioms cohenOmegaTwoExternalCCC

end ZFCForcingHL.CohenAdd


/-! ## Adversarial certificate: ProductFilterCounterexample -/


set_option warningAsError true

/-!
# A concrete obstruction to product-filter amalgamation

For a splitting poset, the diagonal product filter `G × G` never meets the
set of incompatible pairs.  That set is dense in the product order.  Thus the
product-filter argument cannot be applied to two copies of one generic filter.
This is a filter-level counterexample, not a formalization of Woodin's deeper
non-amalgamation theorem for generic extensions.
-/

namespace ZFCCohenLevyAudit

open ZFCForcingHL

universe u

variable {M : ZFCTransModel.{u}}

/-- Componentwise strengthening on pairs of conditions. -/
def ProductLe (ℙ : ForcingPoset M) (z w : ZFSet.{u}) : Prop :=
  ∃ p q r s : ZFSet.{u}, z = ZFSet.pair p q ∧ w = ZFSet.pair r s ∧
    ℙ.le p r ∧ ℙ.le q s

/-- The product order graph. -/
noncomputable def productLeGraph (ℙ : ForcingPoset M) : ZFSet.{u} :=
  ZFSet.pairSep (ProductLe ℙ) (ZFSet.prod ℙ.P ℙ.P) (ZFSet.prod ℙ.P ℙ.P)

@[simp] theorem pair_mem_productLeGraph {ℙ : ForcingPoset M} {z w : ZFSet.{u}} :
    ZFSet.pair z w ∈ productLeGraph ℙ ↔
      z ∈ ZFSet.prod ℙ.P ℙ.P ∧ w ∈ ZFSet.prod ℙ.P ℙ.P ∧ ProductLe ℙ z w := by
  rw [productLeGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, h, hle⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
    exact ⟨hx, hy, hle⟩
  · rintro ⟨hz, hw, hle⟩
    exact ⟨z, hz, w, hw, rfl, hle⟩

/-- The product of a forcing poset with itself, with its two internal closure
facts made explicit. -/
noncomputable def productPoset (ℙ : ForcingPoset M)
    (hP : ZFSet.prod ℙ.P ℙ.P ∈ M.carrier)
    (hGraph : productLeGraph ℙ ∈ M.carrier) : ForcingPoset M where
  P := ZFSet.prod ℙ.P ℙ.P
  P_mem := hP
  leGraph := productLeGraph ℙ
  leGraph_mem := hGraph
  leGraph_spec := by
    intro z w h
    have h' := pair_mem_productLeGraph.mp h
    exact ⟨h'.1, h'.2.1⟩
  one := ZFSet.pair ℙ.one ℙ.one
  one_mem := ZFSet.pair_mem_prod.mpr ⟨ℙ.one_mem, ℙ.one_mem⟩
  le_refl := by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp hz
    apply pair_mem_productLeGraph.mpr
    refine ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩,
      ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩, p, q, p, q, rfl, rfl,
      ℙ.le_refl hp, ℙ.le_refl hq⟩
  le_trans := by
    intro z w v hz hw hv hzw hwv
    rw [pair_mem_productLeGraph] at hzw hwv ⊢
    obtain ⟨hzP, -, p, q, r, s, hzeq, hweq, hpr, hqs⟩ := hzw
    obtain ⟨-, hvP, r', s', t, u, hweq', hveq, hrt, hsu⟩ := hwv
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hweq.symm.trans hweq')
    refine ⟨hzP, hvP, p, q, t, u, hzeq, hveq, ?_, ?_⟩
    · exact ℙ.le_trans (ℙ.le_left hpr) (ℙ.le_right hpr) (ℙ.le_right hrt) hpr hrt
    · exact ℙ.le_trans (ℙ.le_left hqs) (ℙ.le_right hqs) (ℙ.le_right hsu) hqs hsu
  one_le := by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp hz
    apply pair_mem_productLeGraph.mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩,
      ZFSet.pair_mem_prod.mpr ⟨ℙ.one_mem, ℙ.one_mem⟩,
      p, q, ℙ.one, ℙ.one, rfl, rfl, ℙ.one_le hp, ℙ.one_le hq⟩

/-- Two conditions have no common strengthening. -/
def Incompatible (ℙ : ForcingPoset M) (p q : ZFSet.{u}) : Prop :=
  ∀ r : ZFSet.{u}, r ∈ ℙ.P → ¬ (ℙ.le r p ∧ ℙ.le r q)

/-- The product conditions whose two coordinates are incompatible. -/
noncomputable def incompatiblePairs (ℙ : ForcingPoset M) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ p q : ZFSet.{u}, z = ZFSet.pair p q ∧
    p ∈ ℙ.P ∧ q ∈ ℙ.P ∧ Incompatible ℙ p q) (ZFSet.prod ℙ.P ℙ.P)

@[simp] theorem mem_incompatiblePairs {ℙ : ForcingPoset M} {z : ZFSet.{u}} :
    z ∈ incompatiblePairs ℙ ↔ ∃ p q : ZFSet.{u}, z = ZFSet.pair p q ∧
      p ∈ ℙ.P ∧ q ∈ ℙ.P ∧ Incompatible ℙ p q := by
  rw [incompatiblePairs, ZFSet.mem_sep]
  constructor
  · exact And.right
  · intro h
    obtain ⟨p, q, rfl, hp, hq, hi⟩ := h
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩, p, q, rfl, hp, hq, hi⟩

/-- Raw density in the self-product. -/
def IsProductDense (ℙ : ForcingPoset M) (D : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ ZFSet.prod ℙ.P ℙ.P →
    ∃ w : ZFSet.{u}, w ∈ ZFSet.prod ℙ.P ℙ.P ∧ w ∈ D ∧ ProductLe ℙ w z

/-- Incompatible pairs are dense whenever every condition splits. -/
theorem incompatiblePairs_dense {ℙ : ForcingPoset M}
    (hsplit : HasLocalSplitting ℙ) : IsProductDense ℙ (incompatiblePairs ℙ) := by
  intro z hz
  obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp hz
  classical
  by_cases hi : Incompatible ℙ p q
  · exact ⟨ZFSet.pair p q, ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩,
      mem_incompatiblePairs.mpr ⟨p, q, rfl, hp, hq, hi⟩,
      p, q, p, q, rfl, rfl, ℙ.le_refl hp, ℙ.le_refl hq⟩
  · have hc : ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r p ∧ ℙ.le r q := by
      by_contra hn
      apply hi
      intro r hr hle
      exact hn ⟨r, hr, hle⟩
    obtain ⟨r, hrP, hrp, hrq⟩ := hc
    obtain ⟨s, t, hs, ht, hsr, htr, hst⟩ := hsplit r hrP
    have hsp : ℙ.le s p := ℙ.le_trans hs hrP hp hsr hrp
    have htq : ℙ.le t q := ℙ.le_trans ht hrP hq htr hrq
    exact ⟨ZFSet.pair s t, ZFSet.pair_mem_prod.mpr ⟨hs, ht⟩,
      mem_incompatiblePairs.mpr ⟨s, t, rfl, hs, ht, hst⟩,
      s, t, p, q, rfl, rfl, hsp, htq⟩

/-- The literal diagonal product `G × G`, as a set of Kuratowski pairs. -/
def diagonalProductFilter (_ℙ : ForcingPoset M) (G : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | ∃ p q : ZFSet.{u}, p ∈ G ∧ q ∈ G ∧ z = ZFSet.pair p q}

@[simp] theorem mem_diagonalProductFilter {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    {z : ZFSet.{u}} : z ∈ diagonalProductFilter ℙ G ↔
      ∃ p q : ZFSet.{u}, p ∈ G ∧ q ∈ G ∧ z = ZFSet.pair p q := Iff.rfl

/-- No pair in `G × G` is incompatible: filter compatibility supplies a common
strengthening. -/
theorem diagonalProductFilter_disjoint_incompatiblePairs {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsFilter ℙ G) :
    diagonalProductFilter ℙ G ∩ incompatiblePairs ℙ = (∅ : ZFSet.{u}) := by
  ext z
  constructor
  · intro hz
    have hzG : z ∈ diagonalProductFilter ℙ G := hz.1
    have hzI : z ∈ incompatiblePairs ℙ := hz.2
    obtain ⟨p, q, hpG, hqG, rfl⟩ := mem_diagonalProductFilter.mp hzG
    obtain ⟨p', q', heq, hp, hq, hi⟩ := mem_incompatiblePairs.mp hzI
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    exfalso
    exact hi r (hG.subset hrG) ⟨hrp, hrq⟩
  · intro hz
    exact False.elim (ZFSet.notMem_empty z hz)

/-- Consequently, whenever the product and incompatible-pair set are internal,
the diagonal product of a genuine generic filter is not generic. -/
theorem not_generic_diagonalProductFilter {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter ℙ G) (hsplit : HasLocalSplitting ℙ)
    (hP : ZFSet.prod ℙ.P ℙ.P ∈ M.carrier)
    (hGraph : productLeGraph ℙ ∈ M.carrier)
    (hD : incompatiblePairs ℙ ∈ M.carrier) :
    ¬ IsMGenericFilter (productPoset ℙ hP hGraph) (diagonalProductFilter ℙ G) := by
  intro H
  obtain ⟨z, hzD, hzG⟩ := H.dense (incompatiblePairs ℙ) hD (by
    intro z hz
    obtain ⟨w, hwP, hwD, hwle⟩ := incompatiblePairs_dense hsplit z hz
    exact ⟨w, hwP, hwD, pair_mem_productLeGraph.mpr ⟨hwP, hz, hwle⟩⟩)
  have hz : z ∈ diagonalProductFilter ℙ G ∩ incompatiblePairs ℙ := ⟨hzG, hzD⟩
  rw [diagonalProductFilter_disjoint_incompatiblePairs hG.isFilter] at hz
  exact ZFSet.notMem_empty z hz

/-! ## Internal closure of the product construction -/

open FirstOrder
open ZFCForcingHL.SetFormula

/-- Cartesian products are internal, via the already constructed internal
product and extensionality. -/
theorem prod_mem_internal (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.prod a b ∈ M.carrier := by
  have heq : internalProd M ha hb = ZFSet.prod a b := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M ha hb
  rw [← heq]
  exact internalProd_mem M ha hb

namespace SetFormula

/-- A Kuratowski pair of two terms belongs to the graph parameter `G`. -/
def pairInGraph {α : Type} {n : ℕ} (G : α) (x y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (isKPair (newVar n) (lift x) (lift y) ⊓ mem (newVar n) (lift (param G))).ex

section PairInGraphSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_pairInGraph
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (G : α) (x y : Term α n) :
    (pairInGraph G x y).Realize v xs ↔ ∃ z : C,
      z.1 = ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 ∧
        z.1 ∈ (v G).1 := by
  simp [pairInGraph, FirstOrder.Language.BoundedFormula.realize_ex,
    realize_isKPair_carrier _ _ _ htrans hpair, realize_mem]

end PairInGraphSemantics

/-- Body of componentwise strengthening.  The original variables are `w,z`;
the four existential witnesses are `p,q,r,s`. -/
def productLeBody : setLanguage.BoundedFormula (Fin 1) 6 :=
  isKPair (bvar 1) (bvar 2) (bvar 3) ⊓
    (isKPair (bvar 0) (bvar 4) (bvar 5) ⊓
      (pairInGraph 0 (bvar 2) (bvar 4) ⊓ pairInGraph 0 (bvar 3) (bvar 5)))

/-- Componentwise strengthening as a binary predicate. -/
def productLePredicate : setLanguage.BoundedFormula (Fin 1) 2 :=
  productLeBody.ex.ex.ex.ex

end SetFormula

/-- The first coordinate of an internal Kuratowski pair is internal. -/
theorem fst_mem_of_pair_eq_mem (M : ZFCTransModel.{u}) {z x y : ZFSet.{u}}
    (hz : z ∈ M.carrier) (heq : z = ZFSet.pair x y) : x ∈ M.carrier := by
  subst z
  have hs : ({x} : ZFSet.{u}) ∈ M.carrier :=
    M.transitive hz (by simp [ZFSet.pair])
  exact M.transitive hs (by simp)

/-- The second coordinate of an internal Kuratowski pair is internal. -/
theorem snd_mem_of_pair_eq_mem (M : ZFCTransModel.{u}) {z x y : ZFSet.{u}}
    (hz : z ∈ M.carrier) (heq : z = ZFSet.pair x y) : y ∈ M.carrier := by
  subst z
  have hp : ({x, y} : ZFSet.{u}) ∈ M.carrier :=
    M.transitive hz (by simp [ZFSet.pair])
  exact M.transitive hp (by simp)

theorem binaryRealize_productLePredicate {ℙ : ForcingPoset M} (z w : M.carrier) :
    BinaryRealize M.carrier SetFormula.productLePredicate ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩] w z ↔
      ProductLe ℙ z.1 w.1 := by
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, SetFormula.productLePredicate, SetFormula.productLeBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    SetFormula.realize_pairInGraph M.transitive M.pair_mem, ProductLe,
    pair_mem_pair M]
  constructor
  · rintro ⟨p, _hpM, q, hzeq, _hqM, r, _hrM, s, hweq, hpr, _hsM, hqs⟩
    exact ⟨p, q, hzeq, r, s, hweq, hpr, hqs⟩
  · rintro ⟨p, q, hzeq, r, s, hweq, hpr, hqs⟩
    have hpM := fst_mem_of_pair_eq_mem M z.2 hzeq
    have hqM := snd_mem_of_pair_eq_mem M z.2 hzeq
    have hrM := fst_mem_of_pair_eq_mem M w.2 hweq
    have hsM := snd_mem_of_pair_eq_mem M w.2 hweq
    exact ⟨p, hpM, q, hzeq, hqM, r, hrM, s, hweq, hpr, hsM, hqs⟩

/-- The product order graph is internal by bounded separation. -/
theorem productLeGraph_mem (ℙ : ForcingPoset M) : productLeGraph ℙ ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (prod_mem_internal M ℙ.P_mem ℙ.P_mem) (prod_mem_internal M ℙ.P_mem ℙ.P_mem)
    (ProductLe ℙ) SetFormula.productLePredicate ![⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
  intro z w
  exact binaryRealize_productLePredicate z w

namespace SetFormula

/-- No condition strengthens both `p` and `q`. -/
def incompatibleAt {n : ℕ} (p q : Term (Fin 2) n) :
    setLanguage.BoundedFormula (Fin 2) n :=
  ((mem (newVar n) (lift (param 0))).imp
    (((pairInGraph 1 (newVar n) (lift p)) ⊓
      (pairInGraph 1 (newVar n) (lift q))).imp ⊥)).all

/-- Body for an incompatible pair of conditions. -/
def incompatibleBody : setLanguage.BoundedFormula (Fin 2) 3 :=
  isKPair (bvar 0) (bvar 1) (bvar 2) ⊓
    (mem (bvar 1) (param 0) ⊓
      (mem (bvar 2) (param 0) ⊓ incompatibleAt (bvar 1) (bvar 2)))

/-- Unary predicate selecting incompatible pairs. -/
def incompatiblePredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  incompatibleBody.ex.ex

end SetFormula

theorem unaryRealize_incompatiblePredicate {ℙ : ForcingPoset M} (z : M.carrier) :
    UnaryRealize M.carrier SetFormula.incompatiblePredicate
      ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩] z ↔
      ∃ p q : ZFSet.{u}, z.1 = ZFSet.pair p q ∧
        p ∈ ℙ.P ∧ q ∈ ℙ.P ∧ Incompatible ℙ p q := by
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.incompatiblePredicate, SetFormula.incompatibleBody,
    SetFormula.incompatibleAt, FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    SetFormula.realize_pairInGraph M.transitive M.pair_mem,
    SetFormula.realize_mem, SetFormula.lift, SetFormula.newVar,
    SetFormula.bvar, SetFormula.param, pair_mem_pair M, Incompatible]
  constructor
  · rintro ⟨p, _hpM, q, hzeq, hp, hq, _hqM, hi⟩
    refine ⟨p, q, hzeq, hp, hq, ?_⟩
    intro r hr hpr
    exact hi r (M.transitive ℙ.P_mem hr) hr hpr
  · rintro ⟨p, q, hzeq, hp, hq, hi⟩
    refine ⟨p, M.transitive ℙ.P_mem hp, q, hzeq, hp, hq,
      M.transitive ℙ.P_mem hq, ?_⟩
    intro r _hrM hr hpr
    exact hi r hr hpr

/-- The dense set of incompatible product conditions is internal by bounded
separation. -/
theorem incompatiblePairs_mem (ℙ : ForcingPoset M) : incompatiblePairs ℙ ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (prod_mem_internal M ℙ.P_mem ℙ.P_mem) _
    SetFormula.incompatiblePredicate
    ![⟨ℙ.P, ℙ.P_mem⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩]
  intro z _hz
  exact unaryRealize_incompatiblePredicate z

/-- Fully internal form of the product-filter counterexample. -/
theorem not_generic_diagonalProductFilter_internal {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hsplit : HasLocalSplitting ℙ) :
    ¬ IsMGenericFilter
      (productPoset ℙ (prod_mem_internal M ℙ.P_mem ℙ.P_mem) (productLeGraph_mem ℙ))
      (diagonalProductFilter ℙ G) :=
  not_generic_diagonalProductFilter hG hsplit (prod_mem_internal M ℙ.P_mem ℙ.P_mem)
    (productLeGraph_mem ℙ) (incompatiblePairs_mem ℙ)

/-- Concrete Cohen splitting at the first fresh coordinate. -/
theorem cohen_hasLocalSplitting
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier} :
    HasLocalSplitting (cohenForcingPoset M hP hGraph) := by
  intro p hp
  have hp' : p ∈ CohenCondSet := hp
  obtain ⟨m, hm⟩ := mem_CohenCondSet_iff.mp hp'
  obtain ⟨q₀, hq₀, hpq₀, hq₀bit⟩ := isFunc_extend_fresh
    (k := m + 1) (j := m) hm (Nat.le_refl m) (Nat.lt_succ_self m) (bv := false)
  obtain ⟨q₁, hq₁, hpq₁, hq₁bit⟩ := isFunc_extend_fresh
    (k := m + 1) (j := m) hm (Nat.le_refl m) (Nat.lt_succ_self m) (bv := true)
  have hq₀P : q₀ ∈ CohenCondSet := mem_CohenCondSet_iff.mpr ⟨m + 1, hq₀⟩
  have hq₁P : q₁ ∈ CohenCondSet := mem_CohenCondSet_iff.mpr ⟨m + 1, hq₁⟩
  refine ⟨q₀, q₁, hq₀P, hq₁P,
    cohenLe_of_subset hq₀P hp hpq₀, cohenLe_of_subset hq₁P hp hpq₁, ?_⟩
  intro s hs
  rintro ⟨h₀, h₁⟩
  have h₀bit := (subset_of_cohenLe h₀) hq₀bit
  have h₁bit := (subset_of_cohenLe h₁) hq₁bit
  have hs' : s ∈ CohenCondSet := hs
  obtain ⟨k, hk⟩ := mem_CohenCondSet_iff.mp hs'
  have heq := isFunc_value_unique hk h₀bit h₁bit
  have : false = true := boolZ_injective heq
  exact Bool.noConfusion this

/-- The concrete Cohen product-filter counterexample. -/
theorem not_generic_diagonalProductFilter_cohen
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (cohenForcingPoset M hP hGraph) G) :
    ¬ IsMGenericFilter
      (productPoset (cohenForcingPoset M hP hGraph)
        (prod_mem_internal M (cohenForcingPoset M hP hGraph).P_mem
          (cohenForcingPoset M hP hGraph).P_mem)
        (productLeGraph_mem (cohenForcingPoset M hP hGraph)))
      (diagonalProductFilter (cohenForcingPoset M hP hGraph) G) :=
  not_generic_diagonalProductFilter_internal hG cohen_hasLocalSplitting

#print axioms cohen_hasLocalSplitting
#print axioms not_generic_diagonalProductFilter_cohen
#print axioms productLeGraph_mem
#print axioms incompatiblePairs_mem
#print axioms not_generic_diagonalProductFilter_internal
#print axioms not_generic_diagonalProductFilter

end ZFCCohenLevyAudit


/-! ## Adversarial certificate: InternalCCCAudit -/


set_option warningAsError true

/-!
# External countability is not internal countability

This audit isolates the precise extra obligation in a ccc/cardinal-preservation
proof.  A countable transitive ground model is itself externally countable, so
external countability of an internal antichain cannot imply an internal
counting injection.
-/

namespace ZFCCohenLevyAudit

open ZFCForcingHL

universe u

/-- The form of internal countability needed by preservation arguments. -/
def InternallyCountableSet (M : ZFCTransModel.{u}) (A : ZFSet.{u}) : Prop :=
  InternalInj M A ZFSet.omega

/-- On a countable ground carrier, every internal set is externally countable,
including an internally uncountable `ω₁`. -/
theorem externally_countable_but_not_internally_countable
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    {x : ZFSet.{u} | x ∈ w}.Countable ∧ ¬ InternallyCountableSet M w := by
  have hsub : {x : ZFSet.{u} | x ∈ w} ⊆ M.carrier := by
    intro x hx
    exact M.transitive hw.ordinal.1 hx
  have hc : {x : ZFSet.{u} | x ∈ w}.Countable := Set.Countable.mono hsub hM
  exact ⟨hc, hw.uncountable⟩

/-- In particular, a ccc formulation ending in `Set.Countable` does not, by
itself, provide the internal conclusion required for `ω₁` preservation. -/
theorem not_internalCountability_of_externalCountability
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ∃ A : ZFSet.{u}, A ∈ M.carrier ∧ {x : ZFSet.{u} | x ∈ A}.Countable ∧
      ¬ InternallyCountableSet M A := by
  exact ⟨w, hw.ordinal.1, externally_countable_but_not_internally_countable hM hw⟩

#print axioms externally_countable_but_not_internally_countable
#print axioms not_internalCountability_of_externalCountability

end ZFCCohenLevyAudit


/-! ## Adversarial certificate: FrameDirectednessAudit -/


set_option warningAsError true

namespace ZFCCohenLevyAudit

open ZFCForcingHL

universe u

/-- The directedness law required for an S4.2 frame on genuine generic
extensions.  This is deliberately stated without importing a modal-logic
module: it is the exact frame condition, not a syntactic forcing assertion. -/
def GenericExtensionDirected : Prop :=
  ∀ {M N K : ZFCTransModel.{u}}, ForcingExtends M N → ForcingExtends M K →
    ∃ L : ZFCTransModel.{u}, ForcingExtends N L ∧ ForcingExtends K L

/-- Two generic extensions are amalgamated by a common overmodel of their
carriers. -/
def CarrierAmalgamation (N K : ZFCTransModel.{u}) : Prop :=
  ∃ L : ZFCTransModel.{u}, N.carrier ⊆ L.carrier ∧ K.carrier ⊆ L.carrier

/-- A common further forcing extension of two models.  Restricting to forcing
extensions is essential: the full ambient model would trivialize mere carrier
amalgamation. -/
def ForcingAmalgamation (N K : ZFCTransModel.{u}) : Prop :=
  ∃ L : ZFCTransModel.{u}, ForcingExtends N L ∧ ForcingExtends K L

/-- A pair of sibling forcing extensions with no common further forcing
extension. -/
def NonAmalgamatingPair (M N K : ZFCTransModel.{u}) : Prop :=
  ForcingExtends M N ∧ ForcingExtends M K ∧ ¬ ForcingAmalgamation N K

/-- Frame directedness always gives carrier amalgamation, because each further
forcing extension contains the model being extended. -/
theorem carrierAmalgamation_of_directed
    (hdir : GenericExtensionDirected.{u}) {M N K : ZFCTransModel.{u}}
    (hMN : ForcingExtends M N) (hMK : ForcingExtends M K) :
    CarrierAmalgamation N K := by
  obtain ⟨L, hNL, hKL⟩ := hdir hMN hMK
  exact ⟨L, hNL.carrier_subset, hKL.carrier_subset⟩

/-- Hence any genuinely non-amalgamating pair refutes the frame law. -/
theorem not_genericExtensionDirected_of_nonAmalgamatingPair
    {M N K : ZFCTransModel.{u}} (h : NonAmalgamatingPair M N K) :
    ¬ GenericExtensionDirected.{u} := by
  intro hdir
  exact h.2.2 (hdir h.1 h.2.1)

/-- Mere carrier amalgamation is not evidence for directedness: the full
ambient model is always such an overmodel. -/
theorem carrierAmalgamation_to_full (N K : ZFCTransModel.{u}) :
    CarrierAmalgamation N K := by
  exact ⟨fullZFCTransModel,
    fun _ _ => mem_fullZFCTransModel _, fun _ _ => mem_fullZFCTransModel _⟩

#print axioms carrierAmalgamation_of_directed
#print axioms not_genericExtensionDirected_of_nonAmalgamatingPair
#print axioms carrierAmalgamation_to_full

end ZFCCohenLevyAudit


/-! ## Successor closure of internal omega-one -/

namespace ZFCCohenLevy

open FirstOrder
open ZFCForcingHL

universe u

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- `y = insert x x`, the von Neumann successor of `x`. -/
def isVNSucc {α : Type} {n : ℕ} (y x : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift y)).iff
    ((eq (newVar n) (lift x)) ⊔ (mem (newVar n) (lift x)))).all

end SetFormula

section VNSuccSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_isVNSucc
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (y x : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.isVNSucc y x).Realize v xs ↔
      (y.realize (Sum.elim v xs)).1 =
        insert (x.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.isVNSucc, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_sup,
    ZFCForcingHL.SetFormula.realize_mem, ZFCForcingHL.SetFormula.realize_eq,
    ZFCForcingHL.SetFormula.realize_lift, ZFCForcingHL.SetFormula.realize_newVar]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzC : z ∈ C := htrans (y.realize (Sum.elim v xs)).2 hz
      have hz' := (h ⟨z, hzC⟩).mp hz
      rw [ZFSet.mem_insert_iff]
      rcases hz' with he | hm
      · exact Or.inl (congrArg Subtype.val he)
      · exact Or.inr hm
    · intro hz
      have hz' : z = (x.realize (Sum.elim v xs)).1 ∨
          z ∈ (x.realize (Sum.elim v xs)).1 := by
        simpa [ZFSet.mem_insert_iff] using hz
      have hzC : z ∈ C := by
        rcases hz' with he | hm
        · rw [he]
          exact (x.realize (Sum.elim v xs)).2
        · exact htrans (x.realize (Sum.elim v xs)).2 hm
      apply (h ⟨z, hzC⟩).mpr
      rcases hz' with he | hm
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr hm
  · intro he z
    rw [he, ZFSet.mem_insert_iff]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl (congrArg Subtype.val hz)
      · exact Or.inr hz

end VNSuccSemantics

/-- The internal successor graph on `ω`. -/
noncomputable def vnSuccGraph : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => y = insert x x) ZFSet.omega ZFSet.omega

@[simp] theorem pair_mem_vnSuccGraph {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ vnSuccGraph ↔
      x ∈ ZFSet.omega ∧ y ∈ ZFSet.omega ∧ y = insert x x := by
  rw [vnSuccGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, y', hy, hp, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨x, hx, y, hy, rfl, h⟩

theorem vnSuccGraph_mem (N : ZFCTransModel.{u}) : vnSuccGraph.{u} ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    N.omega_mem N.omega_mem (fun x y => y = insert x x)
    (SetFormula.isVNSucc (ZFCForcingHL.SetFormula.bvar (n := 2) 0)
      (ZFCForcingHL.SetFormula.bvar 1)) (fun i => Fin.elim0 i)
  intro x y
  exact realize_isVNSucc N.transitive _ _

theorem isFunc_vnSuccGraph : ZFSet.IsFunc ZFSet.omega ZFSet.omega vnSuccGraph := by
  constructor
  · intro z hz
    rw [vnSuccGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  · intro x hx
    refine ⟨insert x x, pair_mem_vnSuccGraph.mpr
      ⟨hx, ZFSet.omega_succ hx, rfl⟩, ?_⟩
    intro y hy
    exact (pair_mem_vnSuccGraph.mp hy).2.2

theorem graphInjective_vnSuccGraph : CHGraphs.GraphInjective vnSuccGraph ZFSet.omega := by
  intro x₁ hx₁ x₂ hx₂ y h₁ h₂
  have he₁ := (pair_mem_vnSuccGraph.mp h₁).2.2
  have he₂ := (pair_mem_vnSuccGraph.mp h₂).2.2
  have hs : insert x₁ x₁ = insert x₂ x₂ := he₁.symm.trans he₂
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hx₁
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp hx₂
  have hs' : natZ (n + 1) = natZ (m + 1) := by
    simpa only [natZ_succ] using hs
  have hnm : n + 1 = m + 1 := natZ_injective hs'
  exact congrArg natZ (Nat.succ.inj hnm)

theorem vnSuccGraph_internalInj (N : ZFCTransModel.{u}) :
    IsInternalInj N vnSuccGraph ZFSet.omega ZFSet.omega :=
  ⟨⟨vnSuccGraph_mem N, isFunc_vnSuccGraph⟩, graphInjective_vnSuccGraph⟩

/-- Shift a countable graph by the successor on `ω`. -/
noncomputable def shiftedGraph (g δ : ZFSet.{u}) : ZFSet.{u} :=
  compGraph g vnSuccGraph δ ZFSet.omega

theorem value_ne_empty_of_mem_shiftedGraph {g δ x y : ZFSet.{u}}
    (h : ZFSet.pair x y ∈ shiftedGraph g δ) : y ≠ ∅ := by
  obtain ⟨_hx, _hy, z, _hxg, hzy⟩ := mem_compGraph.mp h
  have he := (pair_mem_vnSuccGraph.mp hzy).2.2
  intro hy
  have hz : z ∈ y := by
    rw [he]
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  rw [hy] at hz
  exact ZFSet.notMem_empty z hz

/-- Add a new point mapped to zero after shifting all old values. -/
noncomputable def extendCountableGraph (g δ : ZFSet.{u}) : ZFSet.{u} :=
  insert (ZFSet.pair δ ∅) (shiftedGraph g δ)

theorem isInternalInj_extendCountableGraph (N : ZFCTransModel.{u})
    {δ g : ZFSet.{u}} (hδM : δ ∈ N.carrier)
    (hg : IsInternalInj N g δ ZFSet.omega) :
    IsInternalInj N (extendCountableGraph g δ) (insert δ δ) ZFSet.omega := by
  have hshift : IsInternalInj N (shiftedGraph g δ) δ ZFSet.omega :=
    hg.comp (vnSuccGraph_internalInj N) hδM N.omega_mem
  have hnewM : ZFSet.pair δ (∅ : ZFSet.{u}) ∈ N.carrier :=
    kuratowskiPair_mem N hδM (empty_mem N)
  have hsingM : ({ZFSet.pair δ (∅ : ZFSet.{u})} : ZFSet.{u}) ∈ N.carrier :=
    singleton_mem N hnewM
  have hmem : extendCountableGraph g δ ∈ N.carrier := by
    rw [extendCountableGraph, ZFSet.insert_eq]
    exact union_pair_mem N hsingM hshift.isInternalMap.1
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · constructor
    · intro z hz
      rw [extendCountableGraph, ZFSet.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (Or.inl rfl),
          ZFSet.omega_zero⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hshift.isInternalMap.2.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_of_mem _ hx, hy⟩
    · intro x hx
      rw [ZFSet.mem_insert_iff] at hx
      rcases hx with hxδ | hx
      · subst x
        refine ⟨∅, ZFSet.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
        intro y hy
        rw [extendCountableGraph, ZFSet.mem_insert_iff] at hy
        rcases hy with he | hy
        · exact (ZFSet.pair_inj.mp he).2
        · have hdom : δ ∈ δ := CHGraphs.pair_mem_left hshift.isInternalMap.2 hy
          exact False.elim (ZFSet.mem_irrefl δ hdom)
      · obtain ⟨y, hy, huniq⟩ := hshift.isInternalMap.2.2 x hx
        refine ⟨y, ZFSet.mem_insert_of_mem _ hy, ?_⟩
        intro z hz
        rw [extendCountableGraph, ZFSet.mem_insert_iff] at hz
        rcases hz with he | hz
        · have hxδ : x = δ := (ZFSet.pair_inj.mp he).1
          subst x
          exact False.elim (ZFSet.mem_irrefl δ hx)
        · exact huniq z hz
  · intro x₁ _hx₁ x₂ _hx₂ y h₁ h₂
    rw [extendCountableGraph, ZFSet.mem_insert_iff] at h₁ h₂
    rcases h₁ with he₁ | h₁ <;> rcases h₂ with he₂ | h₂
    · exact ((ZFSet.pair_inj.mp he₁).1.trans (ZFSet.pair_inj.mp he₂).1.symm)
    · have hy : y = ∅ := (ZFSet.pair_inj.mp he₁).2
      exact False.elim (value_ne_empty_of_mem_shiftedGraph h₂ hy)
    · have hy : y = ∅ := (ZFSet.pair_inj.mp he₂).2
      exact False.elim (value_ne_empty_of_mem_shiftedGraph h₁ hy)
    · exact hshift.2 x₁ (CHGraphs.pair_mem_left hshift.isInternalMap.2 h₁)
        x₂ (CHGraphs.pair_mem_left hshift.isInternalMap.2 h₂) y h₁ h₂

/-- Internal `ω₁` is closed under ordinal successors. -/
theorem IsInternalOmega1.succ_mem (N : ZFCTransModel.{u}) {w δ : ZFSet.{u}}
    (hw : IsInternalOmega1 N w) (hδw : δ ∈ w) : insert δ δ ∈ w := by
  have hδM : δ ∈ N.carrier := N.transitive hw.ordinal.1 hδw
  have hδord : IsInternalOrdinal N δ := ⟨hδM, hw.ordinal.2.mem hδw⟩
  have hsuccord : ZFSet.IsOrdinal (insert δ δ) := ZFSet.isOrdinal_succ hδord.2
  have hsub : insert δ δ ⊆ w := by
    intro x hx
    rw [ZFSet.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact hδw
    · exact hw.ordinal.2.mem_trans hx hδw
  by_contra hnot
  obtain heq | hmem := (ZFSet.IsOrdinal.subset_iff_eq_or_mem
    hsuccord hw.ordinal.2).mp hsub
  · obtain ⟨g, hg⟩ := hw.predecessors_countable δ hδord hδw
    have hext := isInternalInj_extendCountableGraph N hδM hg
    apply hw.uncountable
    have hi : InternalInj N (insert δ δ) ZFSet.omega := ⟨extendCountableGraph g δ, hext⟩
    rwa [heq] at hi
  · exact hnot hmem

end ZFCCohenLevy

/-! ## Concrete Lévy poset, dense families and generic collapse -/

/-
Concrete Lévy collapse posets on the ZFC carriers of `ZFCForcingHL`.

This file is deliberately isolated from the canonical modules.  Conditions are
internal total graphs `f : δ → 𝒫(ω)^M`, where `δ ∈ w` and `w` is an internal
`ω₁`.  This is the usual ordinal-domain presentation of `Col(ω₁, 𝒫(ω))`.
Both the set of conditions and its order graph are constructed by genuine
first-order separation; neither is an additional closure premise.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace ZFCCohenLevy

open FirstOrder
open ZFCForcingHL

universe u

/-- The carrier-relativized clauses for a total functional graph. -/
def InternalGraphEntries (C : Set ZFSet.{u}) (A δ f : ZFSet.{u}) : Prop :=
  ∀ z : C, z.1 ∈ f → ∃ x y : C,
    x.1 ∈ δ ∧ y.1 ∈ A ∧ z.1 = ZFSet.pair x.1 y.1

/-- Functionality, quantified only over the carrier. -/
def InternalGraphFunctional (C : Set ZFSet.{u}) (f : ZFSet.{u}) : Prop :=
  ∀ x y z : C, ZFSet.pair x.1 y.1 ∈ f →
    ZFSet.pair x.1 z.1 ∈ f → y = z

/-- The domain of a graph is exactly `δ`, relativized to the carrier. -/
def InternalGraphDomain (C : Set ZFSet.{u}) (δ f : ZFSet.{u}) : Prop :=
  ∀ x : C, x.1 ∈ δ ↔ ∃ y : C, ZFSet.pair x.1 y.1 ∈ f

/-- All three carrier-relativized clauses for `ZFSet.IsFunc δ A f`. -/
def InternalIsFunc (C : Set ZFSet.{u}) (A δ f : ZFSet.{u}) : Prop :=
  InternalGraphEntries C A δ f ∧ InternalGraphFunctional C f ∧
    InternalGraphDomain C δ f

section InternalIsFunc

variable {M : ZFCTransModel.{u}}

/-- On a transitive pair-closed carrier, the three internal clauses are
exactly the ambient functional-graph predicate. -/
theorem internalIsFunc_iff (A δ f : M.carrier) :
    InternalIsFunc M.carrier A.1 δ.1 f.1 ↔ ZFSet.IsFunc δ.1 A.1 f.1 := by
  constructor
  · rintro ⟨hentries, hfunctional, hdomain⟩
    constructor
    · intro z hz
      have hzM : z ∈ M.carrier := M.transitive f.2 hz
      obtain ⟨x, y, hxδ, hyA, rfl⟩ := hentries ⟨z, hzM⟩ hz
      exact ZFSet.pair_mem_prod.mpr ⟨hxδ, hyA⟩
    · intro x hxδ
      have hxM : x ∈ M.carrier := M.transitive δ.2 hxδ
      obtain ⟨y, hxy⟩ := (hdomain ⟨x, hxM⟩).mp hxδ
      refine ⟨y.1, hxy, ?_⟩
      intro z hxz
      have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hxz).2
      exact congrArg Subtype.val (hfunctional ⟨x, hxM⟩ ⟨z, hzM⟩ y hxz hxy)
  · intro hf
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hxδ, y, hyA, hz⟩ := ZFSet.mem_prod.mp (hf.1 hz)
      have hxM : x ∈ M.carrier := M.transitive δ.2 hxδ
      have hyM : y ∈ M.carrier := M.transitive A.2 hyA
      exact ⟨⟨x, hxM⟩, ⟨y, hyM⟩, hxδ, hyA, hz⟩
    · intro x y z hxy hxz
      apply Subtype.ext
      obtain ⟨w, _hw, hunique⟩ := hf.2 x.1 (by
        have hxM : x.1 ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hxy).1
        obtain ⟨a, ha, _b, _hb, hp⟩ := ZFSet.mem_prod.mp (hf.1 hxy)
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
        exact ha)
      exact (hunique y.1 hxy).trans (hunique z.1 hxz).symm
    · intro x
      constructor
      · intro hxδ
        obtain ⟨y, hxy, _⟩ := hf.2 x.1 hxδ
        have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hxy).2
        exact ⟨⟨y, hyM⟩, hxy⟩
      · rintro ⟨y, hxy⟩
        have hp := ZFSet.pair_mem_prod.mp (hf.1 hxy)
        exact hp.1

end InternalIsFunc

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Entries of `f` are ordered pairs with first coordinate in `δ` and second
coordinate in the parameter `A`.  Here `f = bvar 0`, `δ = bvar 1`. -/
def levyEntries : setLanguage.BoundedFormula (Fin 2) 2 :=
  ((mem (bvar 2) (bvar 0)).imp
    ((((mem (bvar 3) (bvar 1)) ⊓ (mem (bvar 4) (param 0))) ⊓
      isKPair (bvar 2) (bvar 3) (bvar 4))).ex.ex).all

/-- Functionality of the graph in `bvar 0`. -/
def levyFunctional : setLanguage.BoundedFormula (Fin 2) 2 :=
  (((pairMem (bvar 2) (bvar 3) (bvar 0)) ⊓
      (pairMem (bvar 2) (bvar 4) (bvar 0))).imp
    (eq (bvar 3) (bvar 4))).all.all.all

/-- The graph in `bvar 0` has exact domain `bvar 1`. -/
def levyDomain : setLanguage.BoundedFormula (Fin 2) 2 :=
  ((mem (bvar 2) (bvar 1)).iff
    ((pairMem (bvar 2) (bvar 3) (bvar 0)).ex)).all

/-- A condition with an ordinal domain below the parameter `w = param 1`.
The first parameter is `A = 𝒫(ω)^M`. -/
def levyBody : setLanguage.BoundedFormula (Fin 2) 2 :=
  (mem (bvar 1) (param 1)) ⊓
    (levyEntries ⊓ (levyFunctional ⊓ levyDomain))

/-- Existential over the ordinal domain of a Lévy condition. -/
def levyPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  levyBody.ex

end SetFormula

section FormulaSemantics

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

theorem realize_levyEntries (A w f δ : M.carrier) :
    (SetFormula.levyEntries.Realize ![A, w] ![f, δ]) ↔
      InternalGraphEntries M.carrier A.1 δ.1 f.1 := by
  simp [SetFormula.levyEntries, InternalGraphEntries,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
  constructor
  · intro h z hzM hzf
    obtain ⟨x, hxM, y, ⟨hxδ, hyA⟩, hyM, hz⟩ := h z hzM hzf
    exact ⟨x, hxδ, hxM, y, hyA, hyM, hz⟩
  · intro h z hzM hzf
    obtain ⟨x, hxδ, hxM, y, hyA, hyM, hz⟩ := h z hzM hzf
    exact ⟨x, hxM, y, ⟨hxδ, hyA⟩, hyM, hz⟩

theorem realize_levyFunctional (A w f δ : M.carrier) :
    (SetFormula.levyFunctional.Realize ![A, w] ![f, δ]) ↔
      InternalGraphFunctional M.carrier f.1 := by
  simp [SetFormula.levyFunctional, InternalGraphFunctional,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

theorem realize_levyDomain (A w f δ : M.carrier) :
    (SetFormula.levyDomain.Realize ![A, w] ![f, δ]) ↔
      InternalGraphDomain M.carrier δ.1 f.1 := by
  simp [SetFormula.levyDomain, InternalGraphDomain,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Exact semantics of the defining formula for a countable Lévy condition. -/
theorem unaryRealize_levyPredicate (A w f : M.carrier) :
    UnaryRealize M.carrier SetFormula.levyPredicate ![A, w] f ↔
      ∃ δ : M.carrier, δ.1 ∈ w.1 ∧
        InternalIsFunc M.carrier A.1 δ.1 f.1 := by
  change (SetFormula.levyBody.ex.Realize ![A, w] ![f] ↔ _)
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.levyBody, FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingTruth.snoc_single, SetFormula.realize_mem,
    SetFormula.realize_bvar, SetFormula.realize_param,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨δ, hδw, he, hf, hd⟩
    exact ⟨δ, hδw, (realize_levyEntries M A w f δ).mp he,
      (realize_levyFunctional M A w f δ).mp hf,
      (realize_levyDomain M A w f δ).mp hd⟩
  · rintro ⟨δ, hδw, he, hf, hd⟩
    exact ⟨δ, hδw, (realize_levyEntries M A w f δ).mpr he,
      (realize_levyFunctional M A w f δ).mpr hf,
      (realize_levyDomain M A w f δ).mpr hd⟩

end FormulaSemantics

/-- An internal bound for all graphs from subsets of `w` to `A`. -/
noncomputable def levyGraphBound (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : ZFSet.{u} :=
  internalPowerset M (internalProd M hw.1 (powersetOmegaObj_mem M))
    (internalProd_mem M hw.1 (powersetOmegaObj_mem M))

theorem levyGraphBound_mem (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : levyGraphBound M hw ∈ M.carrier :=
  internalPowerset_mem M _

@[simp] theorem mem_levyGraphBound (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) {f : ZFSet.{u}} :
    f ∈ levyGraphBound M hw ↔
      f ∈ M.carrier ∧ f ⊆ ZFSet.prod w (powersetOmegaObj M) := by
  rw [levyGraphBound, mem_internalPowerset]
  apply and_congr_right
  intro _hfM
  constructor <;> intro h z hz
  · exact (mem_internalProd M hw.1 (powersetOmegaObj_mem M)).mp (h hz)
  · exact (mem_internalProd M hw.1 (powersetOmegaObj_mem M)).mpr (h hz)

/-- The concrete internal set of ordinal-domain Lévy conditions. -/
noncomputable def levyCondSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : ZFSet.{u} :=
  ZFSet.sep (fun f => ∃ δ : ZFSet.{u}, δ ∈ w ∧
    ZFSet.IsFunc δ (powersetOmegaObj M) f) (levyGraphBound M hw)

/-- Exact raw characterization of the Lévy conditions. -/
theorem mem_levyCondSet_iff (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) {f : ZFSet.{u}} :
    f ∈ levyCondSet M hw ↔ f ∈ M.carrier ∧ ∃ δ : ZFSet.{u}, δ ∈ w ∧
      ZFSet.IsFunc δ (powersetOmegaObj M) f := by
  constructor
  · intro hf
    obtain ⟨hfB, δ, hδw, hf⟩ := ZFSet.mem_sep.mp hf
    exact ⟨M.transitive (levyGraphBound_mem M hw) hfB, δ, hδw, hf⟩
  · rintro ⟨hfM, δ, hδw, hf⟩
    apply ZFSet.mem_sep.mpr
    refine ⟨(mem_levyGraphBound M hw).mpr ⟨hfM, ?_⟩, δ, hδw, hf⟩
    intro z hz
    obtain ⟨x, hxδ, y, hyA, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hw.2.subset_of_mem hδw hxδ, hyA⟩

/-- Definitional internality of the set of Lévy conditions. -/
theorem levyCondSet_mem (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : levyCondSet M hw ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (levyGraphBound_mem M hw)
    (fun f => ∃ δ : ZFSet.{u}, δ ∈ w ∧
      ZFSet.IsFunc δ (powersetOmegaObj M) f)
    SetFormula.levyPredicate
    ![⟨powersetOmegaObj M, powersetOmegaObj_mem M⟩, ⟨w, hw.1⟩]
  intro f _hf
  rw [unaryRealize_levyPredicate]
  constructor
  · rintro ⟨δ, hδw, hfunc⟩
    exact ⟨δ.1, hδw, (internalIsFunc_iff _ _ _).mp hfunc⟩
  · rintro ⟨δ, hδw, hfunc⟩
    have hδM : δ ∈ M.carrier := M.transitive hw.1 hδw
    exact ⟨⟨δ, hδM⟩, hδw, (internalIsFunc_iff _ _ _).mpr hfunc⟩

/-- Reverse graph inclusion is the Lévy strengthening order. -/
noncomputable def levyLeGraph (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : ZFSet.{u} :=
  ZFSet.pairSep (fun p q => q ⊆ p) (levyCondSet M hw) (levyCondSet M hw)

/-- Internality of the order graph by binary first-order separation. -/
theorem levyLeGraph_mem (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : levyLeGraph M hw ∈ M.carrier := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (levyCondSet_mem M hw) (levyCondSet_mem M hw) (fun p q => q ⊆ p)
    (InternalNames.SetFormula.subset
      (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.bvar 1))
    (fun i => Fin.elim0 i)
  intro q p
  change (InternalNames.SetFormula.subset
    (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.bvar 1)).Realize
      (fun i => Fin.elim0 i) ![p, q] ↔ p.1 ⊆ q.1
  exact InternalNames.realize_subset_of_mem M.transitive _ _ p.2

@[simp] theorem pair_mem_levyLeGraph {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} {p q : ZFSet.{u}} :
    ZFSet.pair p q ∈ levyLeGraph M hw ↔
      p ∈ levyCondSet M hw ∧ q ∈ levyCondSet M hw ∧ q ⊆ p := by
  rw [levyLeGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨p', hp, q', hq, he, hsub⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hp, hq, hsub⟩
  · rintro ⟨hp, hq, hsub⟩
    exact ⟨p, hp, q, hq, rfl, hsub⟩

/-- The empty graph is the top Lévy condition. -/
theorem empty_mem_levyCondSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    (∅ : ZFSet.{u}) ∈ levyCondSet M hw.ordinal := by
  apply (mem_levyCondSet_iff M hw.ordinal).mpr
  refine ⟨empty_mem M, ∅, hw.omega_subset ZFSet.omega_zero, ?_⟩
  constructor
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)

/-- Concrete `Col(w,𝒫(ω)^M)` as an internal forcing poset, with no residual
carrier-membership premises for its underlying set or order graph. -/
noncomputable def levyForcingPoset (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : ForcingPoset M where
  P := levyCondSet M hw.ordinal
  P_mem := levyCondSet_mem M hw.ordinal
  leGraph := levyLeGraph M hw.ordinal
  leGraph_mem := levyLeGraph_mem M hw.ordinal
  leGraph_spec := by
    intro p q hpq
    exact ⟨(pair_mem_levyLeGraph.mp hpq).1, (pair_mem_levyLeGraph.mp hpq).2.1⟩
  one := ∅
  one_mem := empty_mem_levyCondSet M hw
  le_refl := by
    intro p hp
    exact pair_mem_levyLeGraph.mpr ⟨hp, hp, fun _ h => h⟩
  le_trans := by
    intro p q r hp hq hr hpq hqr
    exact pair_mem_levyLeGraph.mpr ⟨hp, hr,
      fun _ h => (pair_mem_levyLeGraph.mp hpq).2.2
        ((pair_mem_levyLeGraph.mp hqr).2.2 h)⟩
  one_le := by
    intro p hp
    exact pair_mem_levyLeGraph.mpr ⟨hp, empty_mem_levyCondSet M hw,
      ZFSet.empty_subset p⟩

@[simp] theorem levyForcingPoset_P (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    (levyForcingPoset M hw).P = levyCondSet M hw.ordinal := rfl

theorem subset_of_levyLe {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {hw : IsInternalOmega1 M w} {p q : ZFSet.{u}}
    (h : (levyForcingPoset M hw).le p q) : q ⊆ p :=
  (pair_mem_levyLeGraph.mp h).2.2

theorem levyLe_of_subset {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {hw : IsInternalOmega1 M w} {p q : ZFSet.{u}}
    (hp : p ∈ levyCondSet M hw.ordinal)
    (hq : q ∈ levyCondSet M hw.ordinal) (h : q ⊆ p) :
    (levyForcingPoset M hw).le p q :=
  pair_mem_levyLeGraph.mpr ⟨hp, hq, h⟩

/-- The domain of a total functional graph is unique. -/
theorem domain_eq_of_isFunc {δ ε A f : ZFSet.{u}}
    (hδ : ZFSet.IsFunc δ A f) (hε : ZFSet.IsFunc ε A f) : δ = ε := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hxy, _⟩ := hδ.2 x hx
    exact (ZFSet.pair_mem_prod.mp (hε.1 hxy)).1
  · intro hx
    obtain ⟨y, hxy, _⟩ := hε.2 x hx
    exact (ZFSet.pair_mem_prod.mp (hδ.1 hxy)).1

/-- Every ordinal domain below an internal `ω₁` is internally countable. -/
theorem levy_domain_countable (M : ZFCTransModel.{u}) {w δ : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hδw : δ ∈ w) :
    InternalInj M δ ZFSet.omega := by
  apply hw.predecessors_countable δ _ hδw
  exact ⟨M.transitive hw.ordinal.1 hδw, hw.ordinal.2.mem hδw⟩

/-- A monotone union of total functional graphs is total and functional on
exactly the union of the domains. -/
theorem isFunc_iUnion_of_monotone {A : ZFSet.{u}} {δ f : ℕ → ZFSet.{u}}
    (hfunc : ∀ n, ZFSet.IsFunc (δ n) A (f n))
    (hmono : ∀ {m n : ℕ}, m ≤ n → f m ⊆ f n) :
    ZFSet.IsFunc (ZFSet.iUnion δ) A (ZFSet.iUnion f) := by
  constructor
  · intro z hz
    obtain ⟨n, hz⟩ := ZFSet.mem_iUnion.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp ((hfunc n).1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_iUnion.mpr ⟨n, hx⟩, hy⟩
  · intro x hx
    obtain ⟨n, hxn⟩ := ZFSet.mem_iUnion.mp hx
    obtain ⟨y, hxy, _⟩ := (hfunc n).2 x hxn
    refine ⟨y, ZFSet.mem_iUnion.mpr ⟨n, hxy⟩, ?_⟩
    intro z hxz
    obtain ⟨m, hxm⟩ := ZFSet.mem_iUnion.mp hxz
    rcases le_total n m with hnm | hmn
    · exact isFunc_value_unique (hfunc m) hxm (hmono hnm hxy)
    · exact isFunc_value_unique (hfunc n) (hmono hmn hxm) hxy

section GraphRange

variable {M : ZFCTransModel.{u}} {a d f : ZFSet.{u}}

/-- Functionality obligation for Replacement applied to a graph. -/
theorem graphRange_functional (_ha : a ∈ M.carrier) (hfM : f ∈ M.carrier)
    (hf : ZFSet.IsFunc a d f) :
    ∀ x : M.carrier, x.1 ∈ a → ∃! y : M.carrier,
      BinaryRealize M.carrier graphValueFormula ![⟨f, hfM⟩] x y := by
  intro x hx
  obtain ⟨y, hxy, hunique⟩ := hf.2 x.1 hx
  have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem hfM hxy).2
  refine ⟨⟨y, hyM⟩, ?_, ?_⟩
  · exact (binaryRealize_graphValueFormula M.transitive M.pair_mem
      ![⟨f, hfM⟩] x ⟨y, hyM⟩).mpr hxy
  · intro z hz
    apply Subtype.ext
    exact hunique z.1 ((binaryRealize_graphValueFormula M.transitive M.pair_mem
      ![⟨f, hfM⟩] x z).mp hz)

/-- The range of an internal functional graph, obtained by Replacement. -/
noncomputable def graphRange (M : ZFCTransModel.{u}) {a d f : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc a d f) :
    ZFSet.{u} :=
  Classical.choose (M.replacement graphValueFormula ![⟨f, hfM⟩] ha
    (graphRange_functional ha hfM hf))

theorem graphRange_mem (M : ZFCTransModel.{u}) {a d f : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc a d f) :
    graphRange M ha hfM hf ∈ M.carrier :=
  (Classical.choose_spec (M.replacement graphValueFormula ![⟨f, hfM⟩] ha
    (graphRange_functional ha hfM hf))).1

/-- Exact range membership, with all witnesses relativized to the carrier. -/
theorem mem_graphRange (M : ZFCTransModel.{u}) {a d f : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc a d f)
    (y : M.carrier) :
    y.1 ∈ graphRange M ha hfM hf ↔ ∃ x : M.carrier,
      x.1 ∈ a ∧ ZFSet.pair x.1 y.1 ∈ f := by
  let spec := (Classical.choose_spec (M.replacement graphValueFormula
    ![⟨f, hfM⟩] ha (graphRange_functional ha hfM hf))).2 y
  change y.1 ∈ Classical.choose (M.replacement graphValueFormula
    ![⟨f, hfM⟩] ha (graphRange_functional ha hfM hf)) ↔ _
  rw [spec]
  constructor
  · rintro ⟨x, hxa, hxy⟩
    exact ⟨x, hxa, (binaryRealize_graphValueFormula M.transitive M.pair_mem
      ![⟨f, hfM⟩] x y).mp hxy⟩
  · rintro ⟨x, hxa, hxy⟩
    exact ⟨x, hxa, (binaryRealize_graphValueFormula M.transitive M.pair_mem
      ![⟨f, hfM⟩] x y).mpr hxy⟩

/-- The union of the range of an internal graph is internal. -/
theorem graphRange_sUnion_mem (M : ZFCTransModel.{u}) {a d f : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc a d f) :
    (graphRange M ha hfM hf).sUnion ∈ M.carrier :=
  M.union_mem (graphRange_mem M ha hfM hf)

end GraphRange

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- `bvar 1` is a pair whose first coordinate is `bvar 0`. -/
def firstCoordinateSwap : setLanguage.BoundedFormula (Fin 0) 2 :=
  (isKPair (lift (bvar (1 : Fin 2))) (lift (bvar (0 : Fin 2)))
    (newVar 2)).ex

/-- `bvar 1` is a pair whose second coordinate is `bvar 0`. -/
def secondCoordinateSwap : setLanguage.BoundedFormula (Fin 0) 2 :=
  (isKPair (lift (bvar (1 : Fin 2))) (newVar 2)
    (lift (bvar (0 : Fin 2)))).ex

end SetFormula

section Projections

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

theorem binaryRealize_firstCoordinateSwap (x e : M.carrier) :
    BinaryRealize M.carrier SetFormula.firstCoordinateSwap
      (fun i => Fin.elim0 i) x e ↔
      ∃ y : M.carrier, e.1 = ZFSet.pair x.1 y.1 := by
  change (SetFormula.firstCoordinateSwap.Realize
    (fun i => Fin.elim0 i) ![x, e] ↔ _)
  rw [SetFormula.firstCoordinateSwap, FirstOrder.Language.BoundedFormula.realize_ex]
  constructor
  · rintro ⟨y, hy⟩
    rw [SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem] at hy
    exact ⟨y, by simpa only [SetFormula.realize_lift, SetFormula.realize_bvar,
      SetFormula.realize_newVar, Matrix.cons_val_zero, Matrix.cons_val_one] using hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
    simpa only [SetFormula.realize_lift, SetFormula.realize_bvar,
      SetFormula.realize_newVar, Matrix.cons_val_zero, Matrix.cons_val_one] using hy

theorem binaryRealize_secondCoordinateSwap (x e : M.carrier) :
    BinaryRealize M.carrier SetFormula.secondCoordinateSwap
      (fun i => Fin.elim0 i) x e ↔
      ∃ y : M.carrier, e.1 = ZFSet.pair y.1 x.1 := by
  change (SetFormula.secondCoordinateSwap.Realize
    (fun i => Fin.elim0 i) ![x, e] ↔ _)
  rw [SetFormula.secondCoordinateSwap, FirstOrder.Language.BoundedFormula.realize_ex]
  constructor
  · rintro ⟨y, hy⟩
    rw [SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem] at hy
    exact ⟨y, by simpa only [SetFormula.realize_lift, SetFormula.realize_bvar,
      SetFormula.realize_newVar, Matrix.cons_val_zero, Matrix.cons_val_one] using hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]
    simpa only [SetFormula.realize_lift, SetFormula.realize_bvar,
      SetFormula.realize_newVar, Matrix.cons_val_zero, Matrix.cons_val_one] using hy

/-- The graph sending each ordered pair in `E` to its first coordinate. -/
noncomputable def firstProjectionGraph (E a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun e x => ∃ y : ZFSet.{u}, e = ZFSet.pair x y) E a

/-- The graph sending each ordered pair in `E` to its second coordinate. -/
noncomputable def secondProjectionGraph (E b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun e y => ∃ x : ZFSet.{u}, e = ZFSet.pair x y) E b

@[simp] theorem pair_mem_firstProjectionGraph {E a e x : ZFSet.{u}} :
    ZFSet.pair e x ∈ firstProjectionGraph E a ↔
      e ∈ E ∧ x ∈ a ∧ ∃ y : ZFSet.{u}, e = ZFSet.pair x y := by
  rw [firstProjectionGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨e', he, x', hx, heq, y, hy⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨he, hx, y, hy⟩
  · rintro ⟨he, hx, y, hy⟩
    exact ⟨e, he, x, hx, rfl, y, hy⟩

@[simp] theorem pair_mem_secondProjectionGraph {E b e y : ZFSet.{u}} :
    ZFSet.pair e y ∈ secondProjectionGraph E b ↔
      e ∈ E ∧ y ∈ b ∧ ∃ x : ZFSet.{u}, e = ZFSet.pair x y := by
  rw [secondProjectionGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨e', he, y', hy, heq, x, hx⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨he, hy, x, hx⟩
  · rintro ⟨he, hy, x, hx⟩
    exact ⟨e, he, y, hy, rfl, x, hx⟩

/-- Internality of the first projection. -/
theorem firstProjectionGraph_mem {E a : ZFSet.{u}}
    (hE : E ∈ M.carrier) (ha : a ∈ M.carrier) :
    firstProjectionGraph E a ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hE ha (fun e x => ∃ y : ZFSet.{u}, e = ZFSet.pair x y)
    SetFormula.firstCoordinateSwap (fun i => Fin.elim0 i)
  intro e x
  rw [binaryRealize_firstCoordinateSwap]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.1, hy⟩
  · rintro ⟨y, hy⟩
    have hp : ZFSet.pair x.1 y ∈ ({e.1} : ZFSet.{u}) := by simp [hy]
    have hyM : y ∈ M.carrier :=
      (mem_carrier_of_pair_mem (singleton_mem M e.2) hp).2
    exact ⟨⟨y, hyM⟩, hy⟩

/-- Internality of the second projection. -/
theorem secondProjectionGraph_mem {E b : ZFSet.{u}}
    (hE : E ∈ M.carrier) (hb : b ∈ M.carrier) :
    secondProjectionGraph E b ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hE hb (fun e y => ∃ x : ZFSet.{u}, e = ZFSet.pair x y)
    SetFormula.secondCoordinateSwap (fun i => Fin.elim0 i)
  intro e y
  rw [binaryRealize_secondCoordinateSwap]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, hx⟩
  · rintro ⟨x, hx⟩
    have hp : ZFSet.pair x y.1 ∈ ({e.1} : ZFSet.{u}) := by simp [hx]
    have hxM : x ∈ M.carrier :=
      (mem_carrier_of_pair_mem (singleton_mem M e.2) hp).1
    exact ⟨⟨x, hxM⟩, hx⟩

/-- The first projection is functional when `E` consists of pairs with first
coordinate in `a`. -/
theorem isFunc_firstProjectionGraph {E a : ZFSet.{u}}
    (hE : ∀ e ∈ E, ∃ x ∈ a, ∃ y : ZFSet.{u}, e = ZFSet.pair x y) :
    ZFSet.IsFunc E a (firstProjectionGraph E a) := by
  constructor
  · intro z hz
    obtain ⟨e, he, x, hx, rfl, y, hy⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨he, hx⟩
  · intro e he
    obtain ⟨x, hxa, y, rfl⟩ := hE e he
    refine ⟨x, pair_mem_firstProjectionGraph.mpr ⟨he, hxa, y, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨_he, _hza, y', hp⟩ := pair_mem_firstProjectionGraph.mp hz
    exact (ZFSet.pair_inj.mp hp).1.symm

/-- The second projection is functional when `E` consists of pairs with second
coordinate in `b`. -/
theorem isFunc_secondProjectionGraph {E b : ZFSet.{u}}
    (hE : ∀ e ∈ E, ∃ x : ZFSet.{u}, ∃ y ∈ b, e = ZFSet.pair x y) :
    ZFSet.IsFunc E b (secondProjectionGraph E b) := by
  constructor
  · intro z hz
    obtain ⟨e, he, y, hy, rfl, x, hx⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨he, hy⟩
  · intro e he
    obtain ⟨x, y, hyb, rfl⟩ := hE e he
    refine ⟨y, pair_mem_secondProjectionGraph.mpr ⟨he, hyb, x, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨_he, _hzb, x', hp⟩ := pair_mem_secondProjectionGraph.mp hz
    exact (ZFSet.pair_inj.mp hp).2.symm

end Projections

/-- Exact domain of a graph, without carrier quantifiers. -/
def ExactDomain (δ f : ZFSet.{u}) : Prop :=
  ∀ x : ZFSet.{u}, x ∈ δ ↔ ∃ y : ZFSet.{u}, ZFSet.pair x y ∈ f

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- The graph in `bvar 1` has exact domain `bvar 0`. -/
def exactDomainSwap : setLanguage.BoundedFormula (Fin 0) 2 :=
  ((mem (bvar 2) (bvar 0)).iff
    ((pairMem (bvar 2) (bvar 3) (bvar 1)).ex)).all

end SetFormula

section DomainGraph

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

theorem binaryRealize_exactDomainSwap (δ f : M.carrier) :
    BinaryRealize M.carrier SetFormula.exactDomainSwap
      (fun i => Fin.elim0 i) δ f ↔ InternalGraphDomain M.carrier δ.1 f.1 := by
  change (SetFormula.exactDomainSwap.Realize (fun i => Fin.elim0 i) ![δ, f] ↔ _)
  simp [SetFormula.exactDomainSwap, InternalGraphDomain,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

theorem internalGraphDomain_iff (δ f : M.carrier) :
    InternalGraphDomain M.carrier δ.1 f.1 ↔ ExactDomain δ.1 f.1 := by
  constructor
  · intro h x
    constructor
    · intro hx
      have hxM : x ∈ M.carrier := M.transitive δ.2 hx
      obtain ⟨y, hxy⟩ := (h ⟨x, hxM⟩).mp hx
      exact ⟨y.1, hxy⟩
    · rintro ⟨y, hxy⟩
      have hxM : x ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hxy).1
      have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hxy).2
      exact (h ⟨x, hxM⟩).mpr ⟨⟨y, hyM⟩, hxy⟩
  · intro h x
    constructor
    · intro hx
      obtain ⟨y, hxy⟩ := (h x.1).mp hx
      have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hxy).2
      exact ⟨⟨y, hyM⟩, hxy⟩
    · rintro ⟨y, hxy⟩
      exact (h x.1).mpr ⟨y.1, hxy⟩

/-- The internal graph assigning to each Lévy condition its exact domain. -/
noncomputable def levyDomainGraph {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    ZFSet.{u} :=
  ZFSet.pairSep (fun p δ => ExactDomain δ p) (levyCondSet M hw) w

theorem levyDomainGraph_mem {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    levyDomainGraph M hw ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (levyCondSet_mem M hw) hw.1 (fun p δ => ExactDomain δ p)
    SetFormula.exactDomainSwap (fun i => Fin.elim0 i)
  intro p δ
  exact (binaryRealize_exactDomainSwap M δ p).trans (internalGraphDomain_iff M δ p)

@[simp] theorem pair_mem_levyDomainGraph {w : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} {p δ : ZFSet.{u}} :
    ZFSet.pair p δ ∈ levyDomainGraph M hw ↔
      p ∈ levyCondSet M hw ∧ δ ∈ w ∧ ExactDomain δ p := by
  rw [levyDomainGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨p', hp, δ', hδ, he, hd⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hp, hδ, hd⟩
  · rintro ⟨hp, hδ, hd⟩
    exact ⟨p, hp, δ, hδ, rfl, hd⟩

/-- Domain extraction is a total internal function from conditions to `w`. -/
theorem isFunc_levyDomainGraph {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    ZFSet.IsFunc (levyCondSet M hw) w (levyDomainGraph M hw) := by
  constructor
  · intro z hz
    obtain ⟨p, hp, δ, hδ, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hp, hδ⟩
  · intro p hp
    obtain ⟨_hpM, δ, hδw, hfunc⟩ := (mem_levyCondSet_iff M hw).mp hp
    have hd : ExactDomain δ p := by
      intro x
      constructor
      · intro hx
        obtain ⟨y, hxy, _⟩ := hfunc.2 x hx
        exact ⟨y, hxy⟩
      · rintro ⟨y, hxy⟩
        exact (ZFSet.pair_mem_prod.mp (hfunc.1 hxy)).1
    refine ⟨δ, (pair_mem_levyDomainGraph M).mpr ⟨hp, hδw, hd⟩, ?_⟩
    intro ε hε
    obtain ⟨_hp, _hεw, hεdom⟩ := (pair_mem_levyDomainGraph M).mp hε
    apply ZFSet.ext
    intro x
    exact (hεdom x).trans (hd x).symm

/-- A value of the domain graph really is a domain of the condition. -/
theorem isFunc_of_pair_mem_levyDomainGraph {w p δ : ZFSet.{u}}
    {hw : IsInternalOrdinal M w}
    (h : ZFSet.pair p δ ∈ levyDomainGraph M hw) :
    ZFSet.IsFunc δ (powersetOmegaObj M) p := by
  obtain ⟨hp, _hδw, hδdom⟩ := (pair_mem_levyDomainGraph M).mp h
  obtain ⟨_hpM, ε, _hεw, hfunc⟩ := (mem_levyCondSet_iff M hw).mp hp
  have hεdom : ExactDomain ε p := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hxy, _⟩ := hfunc.2 x hx
      exact ⟨y, hxy⟩
    · rintro ⟨y, hxy⟩
      exact (ZFSet.pair_mem_prod.mp (hfunc.1 hxy)).1
  have hδε : δ = ε := by
    apply ZFSet.ext
    intro x
    exact (hδdom x).trans (hεdom x).symm
  rwa [hδε]

/-- Stronger conditions have larger exact domains. -/
theorem domain_subset_of_graph_extension {w p q δ ε : ZFSet.{u}}
    {hw : IsInternalOrdinal M w}
    (hp : ZFSet.pair p δ ∈ levyDomainGraph M hw)
    (hq : ZFSet.pair q ε ∈ levyDomainGraph M hw)
    (hpq : p ⊆ q) : δ ⊆ ε := by
  intro x hx
  obtain ⟨y, hxy⟩ := (((pair_mem_levyDomainGraph M).mp hp).2.2 x).mp hx
  exact (((pair_mem_levyDomainGraph M).mp hq).2.2 x).mpr ⟨y, hpq hxy⟩

/-- Compose an internal sequence of conditions with internal domain extraction. -/
theorem isFunc_comp_levyDomainGraph {w s : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw) s) :
    ZFSet.IsFunc ZFSet.omega w (compGraph s (levyDomainGraph M hw) ZFSet.omega w) :=
  ZFCForcingHL.CHGraphs.isFunc_compGraph hs (isFunc_levyDomainGraph M hw)

theorem comp_levyDomainGraph_mem {w s : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} (hsM : s ∈ M.carrier) :
    compGraph s (levyDomainGraph M hw) ZFSet.omega w ∈ M.carrier :=
  compGraph_mem M hsM (levyDomainGraph_mem M hw) M.omega_mem hw.1

end DomainGraph

/-- Injectivity relativized to a carrier. -/
def InternalGraphInjective (C : Set ZFSet.{u}) (_δ f : ZFSet.{u}) : Prop :=
  ∀ x₁ x₂ y : C, ZFSet.pair x₁.1 y.1 ∈ f →
    ZFSet.pair x₂.1 y.1 ∈ f → x₁ = x₂

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Injectivity of the graph in `bvar 0`. -/
def levyInjective : setLanguage.BoundedFormula (Fin 2) 2 :=
  (((pairMem (bvar 2) (bvar 4) (bvar 0)) ⊓
      (pairMem (bvar 3) (bvar 4) (bvar 0))).imp
    (eq (bvar 2) (bvar 3))).all.all.all

/-- Total functionality and injectivity of a graph with domain below `w`. -/
def levyInjectionBody : setLanguage.BoundedFormula (Fin 2) 2 :=
  levyEntries ⊓ (levyFunctional ⊓ (levyDomain ⊓ levyInjective))

end SetFormula

section UniformInjections

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

theorem realize_levyInjective (A w g δ : M.carrier) :
    (SetFormula.levyInjective.Realize ![A, w] ![g, δ]) ↔
      InternalGraphInjective M.carrier δ.1 g.1 := by
  simp [SetFormula.levyInjective, InternalGraphInjective,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

theorem internalGraphInjective_iff (δ g : M.carrier)
    (hg : ZFSet.IsFunc δ.1 ZFSet.omega g.1) :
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

/-- An internal bound for every graph from a subset of `w` to `ω`. -/
noncomputable def injectionBound {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    ZFSet.{u} :=
  internalPowerset M (internalProd M hw.1 M.omega_mem)
    (internalProd_mem M hw.1 M.omega_mem)

theorem injectionBound_mem {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    injectionBound M hw ∈ M.carrier :=
  internalPowerset_mem M _

@[simp] theorem mem_injectionBound {w : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} {g : ZFSet.{u}} :
    g ∈ injectionBound M hw ↔
      g ∈ M.carrier ∧ g ⊆ ZFSet.prod w ZFSet.omega := by
  rw [injectionBound, mem_internalPowerset]
  apply and_congr_right
  intro _hgM
  constructor <;> intro h z hz
  · exact (mem_internalProd M hw.1 M.omega_mem).mp (h hz)
  · exact (mem_internalProd M hw.1 M.omega_mem).mpr (h hz)

/-- Every internal injection with domain below `w` lies in the common bound. -/
theorem mem_injectionBound_of_isFunc {w δ g : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} (hδw : δ ∈ w) (hgM : g ∈ M.carrier)
    (hg : ZFSet.IsFunc δ ZFSet.omega g) : g ∈ injectionBound M hw := by
  apply (mem_injectionBound M).mpr
  refine ⟨hgM, ?_⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hg.1 hz)
  exact ZFSet.pair_mem_prod.mpr ⟨hw.2.subset_of_mem hδw hx, hy⟩

/-- Tagged pairs `(δ,g)` where `g` is an injection `δ → ω`. -/
noncomputable def levyInjectionRelations {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : ZFSet.{u} :=
  ZFSet.pairSep (fun δ g => ZFSet.IsFunc δ ZFSet.omega g ∧
    ZFCForcingHL.CHGraphs.GraphInjective g δ) w (injectionBound M hw)

theorem levyInjectionRelations_mem {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : levyInjectionRelations M hw ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hw.1 (injectionBound_mem M hw)
    (fun δ g => ZFSet.IsFunc δ ZFSet.omega g ∧
      ZFCForcingHL.CHGraphs.GraphInjective g δ)
    SetFormula.levyInjectionBody
    ![⟨ZFSet.omega, M.omega_mem⟩, ⟨w, hw.1⟩]
  intro δ g
  change (SetFormula.levyInjectionBody.Realize
    ![⟨ZFSet.omega, M.omega_mem⟩, ⟨w, hw.1⟩] ![g, δ] ↔ _)
  simp only [SetFormula.levyInjectionBody,
    FirstOrder.Language.BoundedFormula.realize_inf]
  rw [realize_levyEntries, realize_levyFunctional, realize_levyDomain,
    realize_levyInjective]
  constructor
  · rintro ⟨he, hf, hd, hi⟩
    have hfunc : ZFSet.IsFunc δ.1 ZFSet.omega g.1 :=
      (internalIsFunc_iff _ _ _).mp ⟨he, hf, hd⟩
    exact ⟨hfunc, (internalGraphInjective_iff M δ g hfunc).mp hi⟩
  · rintro ⟨hfunc, hinj⟩
    have hi : InternalIsFunc M.carrier ZFSet.omega δ.1 g.1 :=
      (internalIsFunc_iff (M := M) ⟨ZFSet.omega, M.omega_mem⟩ δ g).mpr hfunc
    exact ⟨hi.1, hi.2.1, hi.2.2,
      (internalGraphInjective_iff M δ g hfunc).mpr hinj⟩

@[simp] theorem pair_mem_levyInjectionRelations {w δ g : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} :
    ZFSet.pair δ g ∈ levyInjectionRelations M hw ↔
      δ ∈ w ∧ g ∈ injectionBound M hw ∧ ZFSet.IsFunc δ ZFSet.omega g ∧
        ZFCForcingHL.CHGraphs.GraphInjective g δ := by
  rw [levyInjectionRelations, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨δ', hδ, g', hg, he, hf, hinj⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hδ, hg, hf, hinj⟩
  · rintro ⟨hδ, hg, hf, hinj⟩
    exact ⟨δ, hδ, g, hg, rfl, hf, hinj⟩

/-- The projection from tagged injections to their domains. -/
noncomputable def levyInjectionFirst {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : ZFSet.{u} :=
  firstProjectionGraph (levyInjectionRelations M hw) w

/-- The projection from tagged injections to the injection graphs. -/
noncomputable def levyInjectionSecond {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) : ZFSet.{u} :=
  secondProjectionGraph (levyInjectionRelations M hw) (injectionBound M hw)

theorem levyInjectionFirst_mem {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    levyInjectionFirst M hw ∈ M.carrier :=
  firstProjectionGraph_mem M (levyInjectionRelations_mem M hw) hw.1

theorem levyInjectionSecond_mem {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    levyInjectionSecond M hw ∈ M.carrier :=
  secondProjectionGraph_mem M (levyInjectionRelations_mem M hw)
    (injectionBound_mem M hw)

theorem isFunc_levyInjectionFirst {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    ZFSet.IsFunc (levyInjectionRelations M hw) w (levyInjectionFirst M hw) := by
  apply isFunc_firstProjectionGraph
  intro e he
  obtain ⟨δ, hδ, g, hg, rfl, _⟩ := ZFSet.mem_pairSep.mp he
  exact ⟨δ, hδ, g, rfl⟩

theorem isFunc_levyInjectionSecond {w : ZFSet.{u}} (hw : IsInternalOrdinal M w) :
    ZFSet.IsFunc (levyInjectionRelations M hw) (injectionBound M hw)
      (levyInjectionSecond M hw) := by
  apply isFunc_secondProjectionGraph
  intro e he
  obtain ⟨δ, hδ, g, hg, rfl, _⟩ := ZFSet.mem_pairSep.mp he
  exact ⟨δ, g, hg, rfl⟩

/-- The tagged injections cover every predecessor of an internal `ω₁`. -/
theorem levyInjectionFirst_surjective {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    ZFCForcingHL.CHGraphs.GraphSurjective (levyInjectionFirst M hw.ordinal) w := by
  intro δ hδw
  obtain ⟨g, hg⟩ := levy_domain_countable M hw hδw
  have hgM : g ∈ M.carrier := hg.isInternalMap.1
  have hgB : g ∈ injectionBound M hw.ordinal :=
    mem_injectionBound_of_isFunc M hδw hgM hg.isInternalMap.2
  have hp : ZFSet.pair δ g ∈ levyInjectionRelations M hw.ordinal := by
    apply (pair_mem_levyInjectionRelations M).mpr
    exact ⟨hδw, hgB, hg.isInternalMap.2, hg.2⟩
  refine ⟨ZFSet.pair δ g, ?_⟩
  exact pair_mem_firstProjectionGraph.mpr ⟨hp, hδw, g, rfl⟩

/-- The pre-Choice fragment of a ZFC transitive model, with the same carrier. -/
def asPreChoiceModel (M : ZFCTransModel.{u}) : PreChoiceModel.{u} where
  carrier := M.carrier
  transitive := M.transitive
  pair_mem := M.pair_mem
  union_mem := M.union_mem
  sep_mem := M.sep_mem
  powerset_mem := M.powerset_mem
  replacement := M.replacement

/-- Uniform internal choice of an injection `δ → ω` for every `δ < w`.
The parameter `r` is a well-order of the tagged injection set. -/
noncomputable def uniformLevyInjectionGraph {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (r : ZFSet.{u}) : ZFSet.{u} :=
  compGraph
    (ZFCForcingAudit.leastPreimageGraph (levyInjectionFirst M hw.ordinal) r w
      (levyInjectionRelations M hw.ordinal))
    (levyInjectionSecond M hw.ordinal) w (injectionBound M hw.ordinal)

/-- Internality, functionality, and the defining property of the uniform
choice graph. -/
theorem uniformLevyInjectionGraph_spec {w r : ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (hr : IsInternalWellOrder M.carrier (levyInjectionRelations M hw.ordinal) r) :
    uniformLevyInjectionGraph M hw r ∈ M.carrier ∧
      ZFSet.IsFunc w (injectionBound M hw.ordinal)
        (uniformLevyInjectionGraph M hw r) ∧
      ∀ {δ g : ZFSet.{u}},
        ZFSet.pair δ g ∈ uniformLevyInjectionGraph M hw r →
          IsInternalInj M g δ ZFSet.omega := by
  let sec := ZFCForcingAudit.leastPreimageGraph (levyInjectionFirst M hw.ordinal) r w
    (levyInjectionRelations M hw.ordinal)
  have hsecM : sec ∈ M.carrier := by
    exact ZFCForcingAudit.leastPreimageGraph_mem (asPreChoiceModel M)
      (levyInjectionFirst_mem M hw.ordinal) hr.relation_mem hw.ordinal.1
      (levyInjectionRelations_mem M hw.ordinal) (isFunc_levyInjectionFirst M hw.ordinal)
  have hsec : ZFSet.IsFunc w (levyInjectionRelations M hw.ordinal) sec := by
    exact ZFCForcingAudit.isFunc_leastPreimageGraph (asPreChoiceModel M)
      (levyInjectionFirst_mem M hw.ordinal) hr hw.ordinal.1
      (levyInjectionRelations_mem M hw.ordinal) (isFunc_levyInjectionFirst M hw.ordinal)
      (levyInjectionFirst_surjective M hw)
  have hFM : uniformLevyInjectionGraph M hw r ∈ M.carrier :=
    compGraph_mem M hsecM (levyInjectionSecond_mem M hw.ordinal)
      hw.ordinal.1 (injectionBound_mem M hw.ordinal)
  have hF : ZFSet.IsFunc w (injectionBound M hw.ordinal)
      (uniformLevyInjectionGraph M hw r) :=
    ZFCForcingHL.CHGraphs.isFunc_compGraph hsec (isFunc_levyInjectionSecond M hw.ordinal)
  refine ⟨hFM, hF, ?_⟩
  intro δ g hδg
  obtain ⟨_hδw, _hgB, e, hδe, heg⟩ := mem_compGraph.mp hδg
  have heE : e ∈ levyInjectionRelations M hw.ordinal :=
    (ZFCForcingAudit.mem_leastPreimageGraph.mp hδe).2.1
  have hefirst : ZFSet.pair e δ ∈ levyInjectionFirst M hw.ordinal :=
    (ZFCForcingAudit.mem_leastPreimageGraph.mp hδe).2.2.1
  obtain ⟨_heE, _hδw, g', hg'⟩ := pair_mem_firstProjectionGraph.mp hefirst
  obtain ⟨_heE', _hgB, δ', hδ'⟩ := pair_mem_secondProjectionGraph.mp heg
  have heq : ZFSet.pair δ g' = ZFSet.pair δ' g := hg'.symm.trans hδ'
  obtain ⟨hδeq, _⟩ := ZFSet.pair_inj.mp heq
  have hpE : ZFSet.pair δ g ∈ levyInjectionRelations M hw.ordinal := by
    rw [hδeq, ← hδ']
    exact heE
  have hd := (pair_mem_levyInjectionRelations M).mp hpE
  have hgM : g ∈ M.carrier := (mem_carrier_of_pair_mem hFM hδg).2
  exact ⟨⟨hgM, hd.2.2.1⟩, hd.2.2.2⟩

/-- Choice in `M` supplies the well-order used by the uniform injection graph. -/
theorem exists_uniformLevyInjectionGraph {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    ∃ F : ZFSet.{u}, F ∈ M.carrier ∧
      ZFSet.IsFunc w (injectionBound M hw.ordinal) F ∧
      ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega := by
  obtain ⟨r, hr⟩ := M.choice (levyInjectionRelations_mem M hw.ordinal)
  exact ⟨uniformLevyInjectionGraph M hw r, uniformLevyInjectionGraph_spec M hw hr⟩

end UniformInjections

/-- Membership of both components of a Kuratowski pair follows from
internality of the pair. -/
theorem mem_components_of_pair_eq {M : ZFCTransModel.{u}} {e x y : ZFSet.{u}}
    (he : e ∈ M.carrier) (h : e = ZFSet.pair x y) : x ∈ M.carrier ∧ y ∈ M.carrier := by
  have hp : ZFSet.pair x y ∈ ({e} : ZFSet.{u}) := by simp [h]
  exact mem_carrier_of_pair_mem (singleton_mem M he) hp

/-- Raw description of a code `(n,m)` in the inverse of a sequence of graphs. -/
def InverseCodePred (s e : ZFSet.{u}) : Prop :=
  ∃ n m g x : ZFSet.{u}, e = ZFSet.pair n m ∧
    ZFSet.pair n g ∈ s ∧ ZFSet.pair x m ∈ g

/-- Raw cover relation from an inverse code to its unique possible value. -/
def InverseCoverPred (s e x : ZFSet.{u}) : Prop :=
  ∃ n m g : ZFSet.{u}, e = ZFSet.pair n m ∧
    ZFSet.pair n g ∈ s ∧ ZFSet.pair x m ∈ g

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Unary inverse-code predicate.  The parameter is the sequence graph. -/
def inverseCodePredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  ((isKPair (bvar 0) (bvar 1) (bvar 2)) ⊓
    ((pairMem (bvar 1) (bvar 3) (param 0)) ⊓
      (pairMem (bvar 4) (bvar 2) (bvar 3)))).ex.ex.ex.ex

/-- Binary inverse-cover predicate, with value first and code second, as
required by `pairSep_mem_of_binaryFormula`. -/
def inverseCoverFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  ((isKPair (bvar 1) (bvar 2) (bvar 3)) ⊓
    ((pairMem (bvar 2) (bvar 4) (param 0)) ⊓
      (pairMem (bvar 0) (bvar 3) (bvar 4)))).ex.ex.ex

end SetFormula

section InverseCover

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

theorem unaryRealize_inverseCodePredicate (s e : M.carrier) :
    UnaryRealize M.carrier SetFormula.inverseCodePredicate ![s] e ↔
      ∃ n m g x : M.carrier, e.1 = ZFSet.pair n.1 m.1 ∧
        ZFSet.pair n.1 g.1 ∈ s.1 ∧ ZFSet.pair x.1 m.1 ∈ g.1 := by
  change (SetFormula.inverseCodePredicate.Realize ![s] ![e] ↔ _)
  simp [SetFormula.inverseCodePredicate,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

theorem binaryRealize_inverseCoverFormula (s x e : M.carrier) :
    BinaryRealize M.carrier SetFormula.inverseCoverFormula ![s] x e ↔
      ∃ n m g : M.carrier, e.1 = ZFSet.pair n.1 m.1 ∧
        ZFSet.pair n.1 g.1 ∈ s.1 ∧ ZFSet.pair x.1 m.1 ∈ g.1 := by
  change (SetFormula.inverseCoverFormula.Realize ![s] ![x, e] ↔ _)
  simp [SetFormula.inverseCoverFormula,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- The internal subset of `ω × ω` consisting of codes in the inverse
relations of the values of `s`. -/
noncomputable def inverseCodeSet (s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (InverseCodePred s)
    (internalProd M M.omega_mem M.omega_mem)

theorem inverseCodeSet_mem {s : ZFSet.{u}} (hsM : s ∈ M.carrier) :
    inverseCodeSet M s ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (internalProd_mem M M.omega_mem M.omega_mem) (InverseCodePred s)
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

@[simp] theorem mem_inverseCodeSet {s e : ZFSet.{u}} :
    e ∈ inverseCodeSet M s ↔
      e ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧ InverseCodePred s e := by
  rw [inverseCodeSet, ZFSet.mem_sep]
  exact and_congr_left (fun _ => mem_internalProd M M.omega_mem M.omega_mem)

/-- The internal cover graph from inverse codes to the union domain. -/
noncomputable def inverseCodeCover (s d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (InverseCoverPred s) (inverseCodeSet M s) d

theorem inverseCodeCover_mem {s d : ZFSet.{u}}
    (hsM : s ∈ M.carrier) (hdM : d ∈ M.carrier) :
    inverseCodeCover M s d ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (inverseCodeSet_mem M hsM) hdM (InverseCoverPred s)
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

@[simp] theorem pair_mem_inverseCodeCover {s d e x : ZFSet.{u}} :
    ZFSet.pair e x ∈ inverseCodeCover M s d ↔
      e ∈ inverseCodeSet M s ∧ x ∈ d ∧ InverseCoverPred s e x := by
  rw [inverseCodeCover, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨e', he, x', hx, heq, hp⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨he, hx, hp⟩
  · rintro ⟨he, hx, hp⟩
    exact ⟨e, he, x, hx, rfl, hp⟩

end InverseCover

#print axioms ZFCCohenLevy.levyCondSet_mem
#print axioms ZFCCohenLevy.inverseCodeCover_mem
#print axioms ZFCCohenLevy.exists_uniformLevyInjectionGraph
#print axioms ZFCCohenLevy.levyLeGraph_mem
#print axioms ZFCCohenLevy.levyForcingPoset
#print axioms ZFCCohenLevy.isFunc_iUnion_of_monotone
#print axioms ZFCCohenLevy.graphRange_sUnion_mem

end ZFCCohenLevy


set_option warningAsError true
set_option maxHeartbeats 800000

namespace ZFCCohenLevy

open FirstOrder
open ZFCForcingHL

universe u

/-- Internal set difference by formula separation. -/
theorem internalSdiff_mem (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : (a \ b : ZFSet.{u}) ∈ M.carrier := by
  rw [← ZFSet.sep_notMem]
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ha _
    (ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar 0)
      (ZFCForcingHL.SetFormula.param 0)).not ![⟨b, hb⟩]
  intro z _hz
  let _ := carrierStructure M.carrier
  simp [UnaryRealize]

/-- Pad a condition with the empty real on `ε \ δ`. -/
noncomputable def levyPadGraph (p δ ε : ZFSet.{u}) : ZFSet.{u} :=
  p ∪ ZFSet.prod (ε \ δ) ({∅} : ZFSet.{u})

theorem levyPadGraph_mem (M : ZFCTransModel.{u}) {p δ ε : ZFSet.{u}}
    (hp : p ∈ M.carrier) (hδ : δ ∈ M.carrier) (hε : ε ∈ M.carrier) :
    levyPadGraph p δ ε ∈ M.carrier := by
  apply union_pair_mem M hp
  have heq : internalProd M (internalSdiff_mem M hε hδ) (singleton_mem M (empty_mem M)) =
      ZFSet.prod (ε \ δ) ({∅} : ZFSet.{u}) := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M _ _
  rw [← heq]
  exact internalProd_mem M (internalSdiff_mem M hε hδ) (singleton_mem M (empty_mem M))

theorem isFunc_levyPadGraph {p δ ε A : ZFSet.{u}}
    (hδε : δ ⊆ ε) (hp : ZFSet.IsFunc δ A p) (hA0 : (∅ : ZFSet.{u}) ∈ A) :
    ZFSet.IsFunc ε A (levyPadGraph p δ ε) := by
  constructor
  · intro z hz
    rw [levyPadGraph, ZFSet.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hp.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hδε hx, hy⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
      have hy0 : y = ∅ := ZFSet.mem_singleton.mp hy
      subst y
      exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_sdiff.mp hx).1, hA0⟩
  · intro x hxε
    by_cases hxδ : x ∈ δ
    · obtain ⟨y, hy, huniq⟩ := hp.2 x hxδ
      refine ⟨y, ZFSet.mem_union.mpr (Or.inl hy), ?_⟩
      intro z hz
      rw [levyPadGraph, ZFSet.mem_union] at hz
      rcases hz with hz | hz
      · exact huniq z hz
      · have hxnot := (ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp hz).1).2
        exact False.elim (hxnot hxδ)
    · refine ⟨∅, ZFSet.mem_union.mpr (Or.inr (ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_sdiff.mpr ⟨hxε, hxδ⟩, ZFSet.mem_singleton.mpr rfl⟩)), ?_⟩
      intro z hz
      rw [levyPadGraph, ZFSet.mem_union] at hz
      rcases hz with hz | hz
      · have hxdom := CHGraphs.pair_mem_left hp hz
        exact False.elim (hxδ hxdom)
      · have hzA := (ZFSet.pair_mem_prod.mp hz).2
        exact ZFSet.mem_singleton.mp hzA

/-- Add the value `y` at the new maximum coordinate `δ`. -/
noncomputable def levyExtendAtPoint (p δ y : ZFSet.{u}) : ZFSet.{u} :=
  insert (ZFSet.pair δ y) p

theorem isFunc_levyExtendAtPoint {p δ y A : ZFSet.{u}}
    (hp : ZFSet.IsFunc δ A p) (hy : y ∈ A) :
    ZFSet.IsFunc (insert δ δ) A (levyExtendAtPoint p δ y) := by
  constructor
  · intro z hz
    rw [levyExtendAtPoint, ZFSet.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (Or.inl rfl), hy⟩
    · obtain ⟨x, hx, z, hzA, rfl⟩ := ZFSet.mem_prod.mp (hp.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_of_mem _ hx, hzA⟩
  · intro x hx
    rw [ZFSet.mem_insert_iff] at hx
    rcases hx with hxδ | hx
    · subst x
      refine ⟨y, ZFSet.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
      intro z hz
      rw [levyExtendAtPoint, ZFSet.mem_insert_iff] at hz
      rcases hz with he | hz
      · exact (ZFSet.pair_inj.mp he).2
      · have hdom : δ ∈ δ := CHGraphs.pair_mem_left hp hz
        exact False.elim (ZFSet.mem_irrefl δ hdom)
    · obtain ⟨z, hz, huniq⟩ := hp.2 x hx
      refine ⟨z, ZFSet.mem_insert_of_mem _ hz, ?_⟩
      intro w hw
      rw [levyExtendAtPoint, ZFSet.mem_insert_iff] at hw
      rcases hw with he | hw
      · have hxδ : x = δ := (ZFSet.pair_inj.mp he).1
        subst x
        exact False.elim (ZFSet.mem_irrefl δ hx)
      · exact huniq w hw

theorem levyExtendAtPoint_mem_condSet (M : ZFCTransModel.{u}) {w δ p y : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hδw : δ ∈ w)
    (hpM : p ∈ M.carrier) (hp : ZFSet.IsFunc δ (powersetOmegaObj M) p)
    (hy : y ∈ powersetOmegaObj M) :
    levyExtendAtPoint p δ y ∈ levyCondSet M hw.ordinal := by
  have hδM : δ ∈ M.carrier := M.transitive hw.ordinal.1 hδw
  have hyM : y ∈ M.carrier := M.transitive (powersetOmegaObj_mem M) hy
  have hnewM : ZFSet.pair δ y ∈ M.carrier := kuratowskiPair_mem M hδM hyM
  have hqM : levyExtendAtPoint p δ y ∈ M.carrier := by
    rw [levyExtendAtPoint, ZFSet.insert_eq]
    exact union_pair_mem M (singleton_mem M hnewM) hpM
  apply (mem_levyCondSet_iff M hw.ordinal).mpr
  exact ⟨hqM, insert δ δ, IsInternalOmega1.succ_mem M hw hδw,
    isFunc_levyExtendAtPoint hp hy⟩

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Functional graph with a domain containing the parameter `α`. -/
def levyDomainDenseBody : setLanguage.BoundedFormula (Fin 2) 2 :=
  (levyEntries ⊓ (levyFunctional ⊓ levyDomain)) ⊓ mem (param 1) (bvar 1)

def levyDomainDensePredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  levyDomainDenseBody.ex

/-- The parameter `y` occurs as a second coordinate of the condition. -/
def levyRangeDensePredicate : setLanguage.BoundedFormula (Fin 1) 1 :=
  (ZFCForcingHL.Architecture.pairMem (bvar 1) (param 0) (bvar 0)).ex

end SetFormula

theorem unaryRealize_levyDomainDensePredicate (M : ZFCTransModel.{u})
    (A α p : M.carrier) :
    UnaryRealize M.carrier SetFormula.levyDomainDensePredicate ![A, α] p ↔
      ∃ δ : M.carrier, α.1 ∈ δ.1 ∧ InternalIsFunc M.carrier A.1 δ.1 p.1 := by
  let _ := carrierStructure M.carrier
  change (SetFormula.levyDomainDenseBody.ex.Realize ![A, α] ![p] ↔ _)
  simp only [FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.levyDomainDenseBody, FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingTruth.snoc_single, ZFCForcingHL.SetFormula.realize_mem,
    ZFCForcingHL.SetFormula.realize_bvar, ZFCForcingHL.SetFormula.realize_param,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨δ, ⟨he, hf, hd⟩, hαδ⟩
    exact ⟨δ, hαδ, (realize_levyEntries M A α p δ).mp he,
      (realize_levyFunctional M A α p δ).mp hf,
      (realize_levyDomain M A α p δ).mp hd⟩
  · rintro ⟨δ, hαδ, he, hf, hd⟩
    exact ⟨δ, ⟨(realize_levyEntries M A α p δ).mpr he,
      (realize_levyFunctional M A α p δ).mpr hf,
      (realize_levyDomain M A α p δ).mpr hd⟩, hαδ⟩

theorem unaryRealize_levyRangeDensePredicate (M : ZFCTransModel.{u})
    (y p : M.carrier) :
    UnaryRealize M.carrier SetFormula.levyRangeDensePredicate ![y] p ↔
      ∃ x : M.carrier, ZFSet.pair x.1 y.1 ∈ p.1 := by
  let _ := carrierStructure M.carrier
  change (SetFormula.levyRangeDensePredicate.Realize ![y] ![p] ↔ _)
  simp [SetFormula.levyRangeDensePredicate,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Conditions whose domain contains `α`. -/
noncomputable def levyDomainDenseSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) (α : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ δ : ZFSet.{u}, α ∈ δ ∧ ZFSet.IsFunc δ (powersetOmegaObj M) p)
    (levyCondSet M hw)

@[simp] theorem mem_levyDomainDenseSet {M : ZFCTransModel.{u}} {w α p : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} :
    p ∈ levyDomainDenseSet M hw α ↔ p ∈ levyCondSet M hw ∧
      ∃ δ : ZFSet.{u}, α ∈ δ ∧ ZFSet.IsFunc δ (powersetOmegaObj M) p := ZFSet.mem_sep

theorem levyDomainDenseSet_mem (M : ZFCTransModel.{u}) {w α : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hαw : α ∈ w) :
    levyDomainDenseSet M hw.ordinal α ∈ M.carrier := by
  have hαM : α ∈ M.carrier := M.transitive hw.ordinal.1 hαw
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (levyCondSet_mem M hw.ordinal) _
    SetFormula.levyDomainDensePredicate
    ![⟨powersetOmegaObj M, powersetOmegaObj_mem M⟩, ⟨α, hαM⟩]
  intro p hp
  rw [unaryRealize_levyDomainDensePredicate]
  constructor
  · rintro ⟨δ, hαδ, hfunc⟩
    exact ⟨δ.1, hαδ, (internalIsFunc_iff _ _ _).mp hfunc⟩
  · rintro ⟨δ, hαδ, hfunc⟩
    obtain ⟨hpM, ε, hεw, hεfunc⟩ := (mem_levyCondSet_iff M hw.ordinal).mp hp
    have hδε : δ = ε := domain_eq_of_isFunc hfunc hεfunc
    have hδw : δ ∈ w := by rwa [hδε]
    have hδM : δ ∈ M.carrier := M.transitive hw.ordinal.1 hδw
    exact ⟨⟨δ, hδM⟩, hαδ, (internalIsFunc_iff _ _ _).mpr hfunc⟩

/-- Conditions having `y` in their range. -/
noncomputable def levyRangeDenseSet (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) (y : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ p) (levyCondSet M hw)

@[simp] theorem mem_levyRangeDenseSet {M : ZFCTransModel.{u}} {w y p : ZFSet.{u}}
    {hw : IsInternalOrdinal M w} :
    p ∈ levyRangeDenseSet M hw y ↔ p ∈ levyCondSet M hw ∧
      ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ p := ZFSet.mem_sep

theorem levyRangeDenseSet_mem (M : ZFCTransModel.{u}) {w y : ZFSet.{u}}
    (hw : IsInternalOrdinal M w) (hy : y ∈ powersetOmegaObj M) :
    levyRangeDenseSet M hw y ∈ M.carrier := by
  have hyM : y ∈ M.carrier := M.transitive (powersetOmegaObj_mem M) hy
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize (levyCondSet_mem M hw) _
    SetFormula.levyRangeDensePredicate ![⟨y, hyM⟩]
  intro p hp
  rw [unaryRealize_levyRangeDensePredicate]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, hx⟩
  · rintro ⟨x, hx⟩
    have hpM : p.1 ∈ M.carrier := M.transitive (levyCondSet_mem M hw) hp
    have hxM : x ∈ M.carrier := (mem_carrier_of_pair_mem hpM hx).1
    exact ⟨⟨x, hxM⟩, hx⟩

/-- Domain-coverage sets are dense in the concrete Lévy poset. -/
theorem levyDomainDenseSet_dense (M : ZFCTransModel.{u}) {w α : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hαw : α ∈ w) :
    IsDenseIn (levyForcingPoset M hw) (levyDomainDenseSet M hw.ordinal α) := by
  intro p hp
  obtain ⟨hpM, δ, hδw, hpfunc⟩ := (mem_levyCondSet_iff M hw.ordinal).mp hp
  have hδM : δ ∈ M.carrier := M.transitive hw.ordinal.1 hδw
  have hαord := hw.ordinal.2.mem hαw
  have hδord := hw.ordinal.2.mem hδw
  obtain ⟨ε, hεw, hαε, hδε⟩ : ∃ ε : ZFSet.{u}, ε ∈ w ∧ α ∈ ε ∧ δ ⊆ ε := by
    obtain hαδ | heq | hδα := ZFSet.IsOrdinal.mem_trichotomous hαord hδord
    · exact ⟨δ, hδw, hαδ, fun _ h => h⟩
    · refine ⟨insert δ δ, IsInternalOmega1.succ_mem M hw hδw, ?_,
        fun x hx => ZFSet.mem_insert_of_mem _ hx⟩
      rw [heq]
      exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
    · refine ⟨insert α α, IsInternalOmega1.succ_mem M hw hαw,
        ZFSet.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
      intro x hx
      exact ZFSet.mem_insert_of_mem _ (hαord.mem_trans hx hδα)
  have hεM : ε ∈ M.carrier := M.transitive hw.ordinal.1 hεw
  have hqM : levyPadGraph p δ ε ∈ M.carrier := levyPadGraph_mem M hpM hδM hεM
  have hA0 : (∅ : ZFSet.{u}) ∈ powersetOmegaObj M := by
    apply mem_powersetOmegaObj.mpr
    refine ⟨empty_mem M, ?_⟩
    intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  have hqfunc : ZFSet.IsFunc ε (powersetOmegaObj M) (levyPadGraph p δ ε) :=
    isFunc_levyPadGraph hδε hpfunc hA0
  have hqcond : levyPadGraph p δ ε ∈ levyCondSet M hw.ordinal :=
    (mem_levyCondSet_iff M hw.ordinal).mpr ⟨hqM, ε, hεw, hqfunc⟩
  refine ⟨levyPadGraph p δ ε, hqcond, ?_, ?_⟩
  · exact mem_levyDomainDenseSet.mpr ⟨hqcond, ε, hαε, hqfunc⟩
  · apply levyLe_of_subset hqcond hp
    intro z hz
    exact ZFSet.mem_union.mpr (Or.inl hz)

/-- Range-coverage sets are dense in the concrete Lévy poset. -/
theorem levyRangeDenseSet_dense (M : ZFCTransModel.{u}) {w y : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hy : y ∈ powersetOmegaObj M) :
    IsDenseIn (levyForcingPoset M hw) (levyRangeDenseSet M hw.ordinal y) := by
  intro p hp
  obtain ⟨hpM, δ, hδw, hpfunc⟩ := (mem_levyCondSet_iff M hw.ordinal).mp hp
  have hqcond : levyExtendAtPoint p δ y ∈ levyCondSet M hw.ordinal :=
    levyExtendAtPoint_mem_condSet M hw hδw hpM hpfunc hy
  refine ⟨levyExtendAtPoint p δ y, hqcond, ?_, ?_⟩
  · apply mem_levyRangeDenseSet.mpr
    refine ⟨hqcond, δ, ?_⟩
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  · apply levyLe_of_subset hqcond hp
    intro z hz
    exact ZFSet.mem_insert_of_mem _ hz

/-- The union of the generic filter, evaluated through its canonical name. -/
noncomputable def levyGenericGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : ZFSet.{u} :=
  (valG G (GName ℙ)).sUnion

@[simp] theorem mem_levyGenericGraph {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (levyForcingPoset M hw) G) {z : ZFSet.{u}} :
    z ∈ levyGenericGraph (levyForcingPoset M hw) G ↔ ∃ p : ZFSet.{u}, p ∈ G ∧ z ∈ p := by
  rw [levyGenericGraph, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [valG_GName _ hG.one_mem, ZFSet.mem_sep] at hp
    exact ⟨p, hp.2, hz⟩
  · rintro ⟨p, hpG, hz⟩
    refine ⟨p, ?_, hz⟩
    rw [valG_GName _ hG.one_mem, ZFSet.mem_sep]
    exact ⟨hG.subset hpG, hpG⟩

/-- The generic union is total and functional from `w` to the ground reals. -/
theorem isFunc_levyGenericGraph {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (levyForcingPoset M hw) G) :
    ZFSet.IsFunc w (powersetOmegaObj M) (levyGenericGraph (levyForcingPoset M hw) G) := by
  constructor
  · intro z hz
    obtain ⟨p, hpG, hzp⟩ := (mem_levyGenericGraph hw hG).mp hz
    obtain ⟨hpM, δ, hδw, hpfunc⟩ :=
      (mem_levyCondSet_iff M hw.ordinal).mp (hG.subset hpG)
    obtain ⟨x, hxδ, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hpfunc.1 hzp)
    exact ZFSet.pair_mem_prod.mpr ⟨hw.ordinal.2.subset_of_mem hδw hxδ, hy⟩
  · intro x hxw
    obtain ⟨p, hpD, hpG⟩ := hG.dense (levyDomainDenseSet M hw.ordinal x)
      (levyDomainDenseSet_mem M hw hxw) (levyDomainDenseSet_dense M hw hxw)
    obtain ⟨hpcond, δ, hxδ, hpfunc⟩ := mem_levyDomainDenseSet.mp hpD
    obtain ⟨y, hy, _⟩ := hpfunc.2 x hxδ
    refine ⟨y, (mem_levyGenericGraph hw hG).mpr ⟨p, hpG, hy⟩, ?_⟩
    intro z hz
    obtain ⟨q, hqG, hxz⟩ := (mem_levyGenericGraph hw hG).mp hz
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    obtain ⟨hrM, ε, hεw, hrfunc⟩ :=
      (mem_levyCondSet_iff M hw.ordinal).mp (hG.subset hrG)
    have hyr : ZFSet.pair x y ∈ r := (subset_of_levyLe hrp) hy
    have hzr : ZFSet.pair x z ∈ r := (subset_of_levyLe hrq) hxz
    exact isFunc_value_unique' hrfunc hzr hyr

/-- The generic union covers every ground real. -/
theorem graphSurjective_levyGenericGraph {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (levyForcingPoset M hw) G) :
    CHGraphs.GraphSurjective (levyGenericGraph (levyForcingPoset M hw) G)
      (powersetOmegaObj M) := by
  intro y hy
  obtain ⟨p, hpD, hpG⟩ := hG.dense (levyRangeDenseSet M hw.ordinal y)
    (levyRangeDenseSet_mem M hw.ordinal hy) (levyRangeDenseSet_dense M hw hy)
  obtain ⟨hpcond, x, hxy⟩ := mem_levyRangeDenseSet.mp hpD
  exact ⟨x, (mem_levyGenericGraph hw hG).mpr ⟨p, hpG, hxy⟩⟩

/-- The generic union is an object of the packaged generic extension. -/
theorem levyGenericGraph_mem_model {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    levyGenericGraph (levyForcingPoset M hw) G ∈ E.toZFCTransModel.carrier := by
  exact E.toZFCTransModel.union_mem (PNameGenericExtension.gName_mem_model E)

/-- Complete collapse data extracted from an actual Lévy generic extension. -/
theorem exists_levyGenericCollapseData {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    ∃ c : ZFSet.{u}, c ∈ E.toZFCTransModel.carrier ∧
      ZFSet.IsFunc w (powersetOmegaObj M) c ∧
      CHGraphs.GraphSurjective c (powersetOmegaObj M) := by
  exact ⟨levyGenericGraph (levyForcingPoset M hw) G, levyGenericGraph_mem_model hw E,
    isFunc_levyGenericGraph hw E.generic, graphSurjective_levyGenericGraph hw E.generic⟩

/-- CH in a Lévy generic extension, from its actual generic collapse graph,
no-new-reals, and preservation of the ground `ω₁`. -/
theorem CH_internal_of_levyGenericExtension {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    {G : Set ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G)
    (hno : ¬ AddsReal M E.toZFCTransModel)
    (hwN : IsInternalOmega1 E.toZFCTransModel w) : CH_internal E.toZFCTransModel := by
  have hext : ForcingExtends M E.toZFCTransModel := ⟨levyForcingPoset M hw, G, E, rfl⟩
  exact CH_internal_of_levy_surjection_ext hext hno hwN
    (levyGenericGraph_mem_model hw E) (isFunc_levyGenericGraph hw E.generic)
    (graphSurjective_levyGenericGraph hw E.generic)

/-- Existential forcing-extension packaging of the concrete Lévy CH result. -/
theorem exists_forcingExtends_CH_of_levyGenericExtension
    {M : ZFCTransModel.{u}} {w : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G)
    (hno : ¬ AddsReal M E.toZFCTransModel)
    (hwN : IsInternalOmega1 E.toZFCTransModel w) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧ CH_internal N := by
  refine ⟨E.toZFCTransModel, ⟨levyForcingPoset M hw, G, E, rfl⟩, ?_⟩
  exact CH_internal_of_levyGenericExtension hw E hno hwN

end ZFCCohenLevy

#print axioms ZFCCohenLevy.levyDomainDenseSet_dense
#print axioms ZFCCohenLevy.levyRangeDenseSet_dense
#print axioms ZFCCohenLevy.isFunc_levyGenericGraph
#print axioms ZFCCohenLevy.graphSurjective_levyGenericGraph
#print axioms ZFCCohenLevy.levyGenericGraph_mem_model
#print axioms ZFCCohenLevy.CH_internal_of_levyGenericExtension
#print axioms ZFCCohenLevy.exists_forcingExtends_CH_of_levyGenericExtension


/-! ## Cohen preservation, coordinate reals and conditional packaging -/

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- Internal injections are unchanged when the ambient internal carrier is
 enlarged.  The graph itself remains the same ground-model set. -/
theorem internalInj_mono {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {a b : ZFSet.{u}}
    (h : InternalInj M a b) : InternalInj N a b := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, ⟨hsub hf.1.1, hf.1.2⟩, hf.2⟩

/-- Internal bijections likewise transport along carrier inclusion. -/
theorem internalBij_mono {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {a b : ZFSet.{u}}
    (h : InternalBij M a b) : InternalBij N a b := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, ⟨⟨hsub hf.1.1.1, hf.1.1.2⟩, hf.1.2⟩, hf.2⟩

/-- The only genuinely new obligation for preserving the designated internal
 `ω₁` is the absence of a new injection into `ω`.  Every predecessor of `w`
 is a ground set by transitivity, so its old counting injection still works. -/
theorem isInternalOmega1_mono {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (hpres : ¬ InternalInj N w ZFSet.omega) : IsInternalOmega1 N w where
  ordinal := ⟨hsub hw.ordinal.1, hw.ordinal.2⟩
  uncountable := hpres
  injection := internalInj_mono hsub hw.injection
  omega_subset := hw.omega_subset
  predecessors_countable := by
    intro y hy hyw
    have hyM : y ∈ M.carrier := M.transitive hw.ordinal.1 hyw
    exact internalInj_mono hsub
      (hw.predecessors_countable y ⟨hyM, hy.2⟩ hyw)

/-- Preservation of a ground internal `ω₂`, with the same designated `ω₁`.
 Again, minimality on predecessors is automatic; the sole new input is the
 absence of an injection of `w₂` into `w₁` in the extension. -/
theorem isInternalOmega2_mono {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂)
    (hpres₁ : ¬ InternalInj N w₁ ZFSet.omega)
    (hpres₂ : ¬ InternalInj N w₂ w₁) : IsInternalOmega2 N w₁ w₂ where
  omega1 := isInternalOmega1_mono hsub h₂.omega1 hpres₁
  ordinal := ⟨hsub h₂.ordinal.1, h₂.ordinal.2⟩
  gt := h₂.gt
  not_inj := hpres₂
  predecessors := by
    intro y hy hyw₂
    have hyM : y ∈ M.carrier := M.transitive h₂.ordinal.1 hyw₂
    exact internalInj_mono hsub
      (h₂.predecessors y ⟨hyM, hy.2⟩ hyw₂)

/-- Final CH packaging, abstracted only over the two cardinal-preservation
 conclusions and the coordinate-real injection.  This theorem adds no closure
 hypotheses to the existing canonical certificate bridge. -/
theorem not_CH_of_cohen_preservation {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂)
    (hpres₁ : ¬ InternalInj N w₁ ZFSet.omega)
    (hpres₂ : ¬ InternalInj N w₂ w₁)
    (hlarge : InternalInj N w₂ (powersetOmegaObj N)) : ¬ CH_internal N :=
  not_CH_internal_of_cohen_certificate
    (isInternalOmega2_mono hsub h₂ hpres₁ hpres₂) hlarge

/-- The canonical generic extension is available without any further ZFC
 closure premise.  The statement isolates exactly the combinatorial inputs
 that the concrete Cohen construction must provide. -/
theorem canonical_cohen_forcingExtends_not_CH
    {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G)
    {w₁ w₂ : ZFSet.{u}} (h₂ : IsInternalOmega2 M w₁ w₂)
    (hpres₁ : ¬ InternalInj
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
        w₁ ZFSet.omega)
    (hpres₂ : ¬ InternalInj
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₂ w₁)
    (hlarge : InternalInj
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
        w₂ (powersetOmegaObj
          (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel)) :
    ForcingExtends M
        (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel ∧
      IsInternalOmega2
        (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₁ w₂ ∧
      ¬ CH_internal
        (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel := by
  let E := ChoiceAssembly.pNameGenericExtension hN hG
  have hext : ForcingExtends M E.toZFCTransModel :=
    ChoiceAssembly.forcingExtends hN hG
  have hsub : M.carrier ⊆ E.toZFCTransModel.carrier := hext.carrier_subset
  have hpreserved : IsInternalOmega2 E.toZFCTransModel w₁ w₂ :=
    isInternalOmega2_mono hsub h₂ hpres₁ hpres₂
  exact ⟨hext, hpreserved,
    not_CH_internal_of_cohen_certificate hpreserved hlarge⟩

/-- Existence of an internal total surjective graph. -/
def InternalSurj (M : ZFCTransModel.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, f ∈ M.carrier ∧ ZFSet.IsFunc a b f ∧ GraphSurjective f b

/-- Extend the inverse of an injection to a total graph, using `a₀` outside
 the range.  The first disjunct selects the unique preimage; the second is
 used exactly when no preimage exists. -/
def inverseOrDefaultGraph (f a b a₀ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun y x =>
    (∃ z : ZFSet.{u}, ZFSet.pair z y ∈ f ∧ x = z) ∨
      (x = a₀ ∧ ∀ z : ZFSet.{u}, ZFSet.pair z y ∉ f)) b a

@[simp] theorem mem_inverseOrDefaultGraph {f a b a₀ y x : ZFSet.{u}} :
    ZFSet.pair y x ∈ inverseOrDefaultGraph f a b a₀ ↔ y ∈ b ∧ x ∈ a ∧
      ((∃ z : ZFSet.{u}, ZFSet.pair z y ∈ f ∧ x = z) ∨
        (x = a₀ ∧ ∀ z : ZFSet.{u}, ZFSet.pair z y ∉ f)) := by
  rw [inverseOrDefaultGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨y', hy, x', hx, he, hp⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hy, hx, hp⟩
  · rintro ⟨hy, hx, hp⟩
    exact ⟨y, hy, x, hx, rfl, hp⟩

/-- Formula for the inverse-or-default predicate.  Parameters are `f,a₀`;
 bounded variables are the output `x` and the input `y`. -/
def inverseOrDefaultFormula : setLanguage.BoundedFormula (Fin 2) 2 :=
  ((Architecture.pairMem (SetFormula.bvar 2) (SetFormula.bvar 1)
      (SetFormula.param 0) ⊓
    SetFormula.eq (SetFormula.bvar 0) (SetFormula.bvar 2)).ex) ⊔
    (SetFormula.eq (SetFormula.bvar 0) (SetFormula.param 1) ⊓
      (Architecture.pairMem (SetFormula.bvar 2) (SetFormula.bvar 1)
        (SetFormula.param 0)).not.all)

theorem binaryRealize_inverseOrDefaultFormula (M : ZFCTransModel.{u})
    {f a₀ : ZFSet.{u}} (hf : f ∈ M.carrier) (ha₀ : a₀ ∈ M.carrier)
    (x y : M.carrier) :
    BinaryRealize M.carrier inverseOrDefaultFormula
      ![⟨f, hf⟩, ⟨a₀, ha₀⟩] x y ↔
      (∃ z : M.carrier, ZFSet.pair z.1 y.1 ∈ f ∧ x.1 = z.1) ∨
        (x.1 = a₀ ∧ ∀ z : M.carrier, ZFSet.pair z.1 y.1 ∉ f) := by
  let _ := carrierStructure M.carrier
  change (inverseOrDefaultFormula.Realize ![⟨f, hf⟩, ⟨a₀, ha₀⟩] ![x, y] ↔ _)
  simp [inverseOrDefaultFormula,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    Architecture.realize_pairMem M.transitive M.pair_mem, Subtype.ext_iff]

theorem inverseOrDefaultGraph_mem {M : ZFCTransModel.{u}}
    {f a b a₀ : ZFSet.{u}} (hf : f ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) (ha₀ : a₀ ∈ M.carrier) :
    inverseOrDefaultGraph f a b a₀ ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hb ha _ inverseOrDefaultFormula ![⟨f, hf⟩, ⟨a₀, ha₀⟩]
  intro y x
  rw [binaryRealize_inverseOrDefaultFormula M hf ha₀]
  constructor
  · rintro (⟨z, hz, hxz⟩ | ⟨hx, h⟩)
    · exact Or.inl ⟨z.1, hz, hxz⟩
    · exact Or.inr ⟨hx, fun z hz => h ⟨z, (mem_carrier_of_pair_mem hf hz).1⟩ hz⟩
  · rintro (⟨z, hz, hxz⟩ | ⟨hx, h⟩)
    · exact Or.inl ⟨⟨z, (mem_carrier_of_pair_mem hf hz).1⟩, hz, hxz⟩
    · exact Or.inr ⟨hx, fun z hz => h z.1 hz⟩

/-- The inverse-or-default graph of an internal injection is a total internal
 surjection onto the original domain. -/
theorem internalSurj_of_internalInj {M : ZFCTransModel.{u}}
    {a b a₀ : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (ha₀ : a₀ ∈ a) (h : InternalInj M a b) : InternalSurj M b a := by
  obtain ⟨f, hf⟩ := h
  have ha₀M : a₀ ∈ M.carrier := M.transitive ha ha₀
  refine ⟨inverseOrDefaultGraph f a b a₀,
    inverseOrDefaultGraph_mem hf.isInternalMap.1 ha hb ha₀M, ?_, ?_⟩
  · constructor
    · intro z hz
      rw [inverseOrDefaultGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨y, hy, x, hx, rfl, _⟩ := hz
      exact ZFSet.pair_mem_prod.mpr ⟨hy, hx⟩
    · intro y hy
      by_cases hrange : ∃ z : ZFSet.{u}, ZFSet.pair z y ∈ f
      · obtain ⟨z, hz⟩ := hrange
        have hza : z ∈ a := CHGraphs.pair_mem_left hf.isInternalMap.2 hz
        refine ⟨z, mem_inverseOrDefaultGraph.mpr ⟨hy, hza, Or.inl ⟨z, hz, rfl⟩⟩, ?_⟩
        intro x hx
        obtain ⟨_, _, hxcase⟩ := mem_inverseOrDefaultGraph.mp hx
        rcases hxcase with ⟨z', hz', hxz'⟩ | ⟨-, hnone⟩
        · have hz'a : z' ∈ a := CHGraphs.pair_mem_left hf.isInternalMap.2 hz'
          exact hxz'.trans (hf.2 z' hz'a z hza y hz' hz)
        · exact False.elim (hnone z hz)
      · refine ⟨a₀, mem_inverseOrDefaultGraph.mpr
          ⟨hy, ha₀, Or.inr ⟨rfl, fun z hz => hrange ⟨z, hz⟩⟩⟩, ?_⟩
        intro x hx
        obtain ⟨_, _, hxcase⟩ := mem_inverseOrDefaultGraph.mp hx
        rcases hxcase with ⟨z, hz, -⟩ | ⟨rfl, _⟩
        · exact False.elim (hrange ⟨z, hz⟩)
        · rfl
  · intro x hxa
    obtain ⟨y, hxy, _⟩ := hf.isInternalMap.2.2 x hxa
    have hyb : y ∈ b := CHGraphs.pair_mem_right hf.isInternalMap.2 hxy
    exact ⟨y, mem_inverseOrDefaultGraph.mpr ⟨hyb, hxa, Or.inl ⟨x, hxy, rfl⟩⟩⟩

#print axioms ZFCCohenLevy.internalInj_mono
#print axioms ZFCCohenLevy.isInternalOmega1_mono
#print axioms ZFCCohenLevy.isInternalOmega2_mono
#print axioms ZFCCohenLevy.not_CH_of_cohen_preservation
#print axioms ZFCCohenLevy.canonical_cohen_forcingExtends_not_CH
#print axioms ZFCCohenLevy.internalSurj_of_internalInj

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL

universe u

/-- The Rasiowa--Sikorski descending chain, with an arbitrary initial
 condition rather than the top condition. -/
noncomputable def seededChain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) :
    ℕ → {q : ZFSet.{u} // q ∈ ℙ.P}
  | 0 => ⟨p, hp⟩
  | n + 1 =>
      let prev := seededChain ℙ D hD hDsub p hp n
      let q := Classical.choose (hD n prev.1 prev.2)
      have hq := Classical.choose_spec (hD n prev.1 prev.2)
      ⟨q, hq.1⟩

@[simp] theorem seededChain_zero {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) :
    (seededChain ℙ D hD hDsub p hp 0).1 = p := rfl

theorem seededChain_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) (n : ℕ) :
    (seededChain ℙ D hD hDsub p hp n).1 ∈ ℙ.P :=
  (seededChain ℙ D hD hDsub p hp n).2

theorem seededChain_step {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) (n : ℕ) :
    (seededChain ℙ D hD hDsub p hp (n + 1)).1 ∈ D n ∧
      ℙ.le (seededChain ℙ D hD hDsub p hp (n + 1)).1
        (seededChain ℙ D hD hDsub p hp n).1 := by
  exact (Classical.choose_spec (hD n (seededChain ℙ D hD hDsub p hp n).1
    (seededChain ℙ D hD hDsub p hp n).2)).2

theorem seededChain_le_of_le {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P)
    {a b : ℕ} (hab : a ≤ b) :
    ℙ.le (seededChain ℙ D hD hDsub p hp b).1
      (seededChain ℙ D hD hDsub p hp a).1 := by
  induction b with
  | zero =>
      have ha : a = 0 := Nat.le_zero.mp hab
      subst a
      exact ℙ.le_refl' (seededChain_mem ℙ D hD hDsub p hp 0)
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with hlt | rfl
      · exact ℙ.le_trans'
          (seededChain_mem ℙ D hD hDsub p hp (b + 1))
          (seededChain_mem ℙ D hD hDsub p hp b)
          (seededChain_mem ℙ D hD hDsub p hp a)
          (seededChain_step ℙ D hD hDsub p hp b).2
          (ih (Nat.le_of_lt_succ hlt))
      · exact ℙ.le_refl' (seededChain_mem ℙ D hD hDsub p hp (b + 1))

/-- Upward closure of a seeded descending chain. -/
noncomputable def seededFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) : Set ZFSet.{u} :=
  fun q => q ∈ ℙ.P ∧ ∃ n : ℕ, ℙ.le (seededChain ℙ D hD hDsub p hp n).1 q

theorem seededFilter_isFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) :
    IsFilter ℙ (seededFilter ℙ D hD hDsub p hp) where
  one_mem := by
    refine ⟨ℙ.one_mem, 0, ?_⟩
    rw [seededChain_zero]
    exact ℙ.one_le' hp
  subset := fun _ hq => hq.1
  upward := by
    intro q r hq hrP hqr
    obtain ⟨hqP, n, hn⟩ := hq
    exact ⟨hrP, n, ℙ.le_trans'
      (seededChain_mem ℙ D hD hDsub p hp n) hqP hrP hn hqr⟩
  compatible := by
    intro q r hq hr
    obtain ⟨hqP, n, hn⟩ := hq
    obtain ⟨hrP, m, hm⟩ := hr
    let k := max n m
    refine ⟨(seededChain ℙ D hD hDsub p hp k).1, ?_, ?_, ?_⟩
    · exact ⟨seededChain_mem ℙ D hD hDsub p hp k, k,
        ℙ.le_refl' (seededChain_mem ℙ D hD hDsub p hp k)⟩
    · exact ℙ.le_trans'
        (seededChain_mem ℙ D hD hDsub p hp k)
        (seededChain_mem ℙ D hD hDsub p hp n) hqP
        (seededChain_le_of_le ℙ D hD hDsub p hp (Nat.le_max_left n m)) hn
    · exact ℙ.le_trans'
        (seededChain_mem ℙ D hD hDsub p hp k)
        (seededChain_mem ℙ D hD hDsub p hp m) hrP
        (seededChain_le_of_le ℙ D hD hDsub p hp (Nat.le_max_right n m)) hm

theorem seededFilter_meets {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) (n : ℕ) :
    ∃ q : ZFSet.{u}, q ∈ seededFilter ℙ D hD hDsub p hp ∧ q ∈ D n := by
  refine ⟨(seededChain ℙ D hD hDsub p hp (n + 1)).1, ?_,
    (seededChain_step ℙ D hD hDsub p hp n).1⟩
  exact ⟨seededChain_mem ℙ D hD hDsub p hp (n + 1), n + 1,
    ℙ.le_refl' (seededChain_mem ℙ D hD hDsub p hp (n + 1))⟩

theorem seed_mem_seededFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (p : ZFSet.{u}) (hp : p ∈ ℙ.P) :
    p ∈ seededFilter ℙ D hD hDsub p hp := by
  refine ⟨hp, 0, ?_⟩
  rw [seededChain_zero]
  exact ℙ.le_refl' hp

/-- Seeded Rasiowa--Sikorski over a countable transitive ground model. -/
theorem exists_mGenericFilter_of_countable_carrier_containing
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable) (ℙ : ForcingPoset M)
    {p : ZFSet.{u}} (hp : p ∈ ℙ.P) :
    ∃ G : Set ZFSet.{u}, IsMGenericFilter ℙ G ∧ p ∈ G := by
  let 𝒟 := {D : ZFSet.{u} // D ∈ M.carrier ∧ IsDenseIn ℙ D}
  let _ : Countable M.carrier := hM.to_subtype
  let _ : Countable 𝒟 := Function.Injective.countable
    (f := fun D : 𝒟 => (⟨D.1, D.2.1⟩ : M.carrier))
    (fun x y h => Subtype.ext (congrArg (fun z : M.carrier => z.1) h))
  let D0 : 𝒟 := ⟨ℙ.P, ℙ.P_mem, fun q hq =>
    ⟨q, hq, hq, ℙ.le_refl' hq⟩⟩
  let _ : Nonempty 𝒟 := ⟨D0⟩
  obtain ⟨D, hD⟩ := exists_surjective_nat 𝒟
  let E : ℕ → ZFSet.{u} := fun n => ZFSet.sep (fun q => q ∈ (D n).1) ℙ.P
  have hE : ∀ n, IsDenseIn ℙ (E n) := by
    intro n q hq
    obtain ⟨r, hrP, hrD, hrq⟩ := (D n).2.2 q hq
    exact ⟨r, hrP, ZFSet.mem_sep.mpr ⟨hrP, hrD⟩, hrq⟩
  have hEsub : ∀ n, E n ⊆ ℙ.P := by
    intro n q hq
    exact (ZFSet.mem_sep.mp hq).1
  let G := seededFilter ℙ E hE hEsub p hp
  have hfilter : IsFilter ℙ G := seededFilter_isFilter ℙ E hE hEsub p hp
  refine ⟨G, ⟨hfilter.one_mem, hfilter.subset, hfilter.upward, hfilter.compatible, ?_⟩,
    seed_mem_seededFilter ℙ E hE hEsub p hp⟩
  intro A hAM hAdense
  obtain ⟨n, hn⟩ := hD ⟨A, hAM, hAdense⟩
  obtain ⟨q, hqG, hqE⟩ := seededFilter_meets ℙ E hE hEsub p hp n
  have hqA : q ∈ (D n).1 := (ZFSet.mem_sep.mp hqE).2
  have hn' : (D n).1 = A := congrArg Subtype.val hn
  rw [hn'] at hqA
  exact ⟨q, hqA, hqG⟩

#print axioms ZFCCohenLevy.exists_mGenericFilter_of_countable_carrier_containing

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- Every entry of the graph named by parameter `2` is an ordered pair with
 first coordinate in parameter `0` and second coordinate in parameter `1`. -/
def graphBoundFormula : setLanguage.BoundedFormula (Fin 3) 0 :=
  ((SetFormula.mem (SetFormula.bvar 0) (SetFormula.param 2)).imp
    (((SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 0) ⊓
      SetFormula.mem (SetFormula.bvar 2) (SetFormula.param 1)) ⊓
      SetFormula.isKPair (SetFormula.bvar 0) (SetFormula.bvar 1)
        (SetFormula.bvar 2)).ex.ex)).all

/-- Uniqueness of the value at each first coordinate. -/
def graphFunctionalFormula : setLanguage.BoundedFormula (Fin 3) 0 :=
  (((Architecture.pairMem (SetFormula.bvar 0) (SetFormula.bvar 1)
      (SetFormula.param 2) ⊓
    Architecture.pairMem (SetFormula.bvar 0) (SetFormula.bvar 2)
      (SetFormula.param 2))).imp
    (SetFormula.eq (SetFormula.bvar 1) (SetFormula.bvar 2))).all.all.all

/-- The graph has exactly parameter `0` as its domain. -/
def graphDomainFormula : setLanguage.BoundedFormula (Fin 3) 0 :=
  ((SetFormula.mem (SetFormula.bvar 0) (SetFormula.param 0)).iff
    (Architecture.pairMem (SetFormula.bvar 0) (SetFormula.bvar 1)
      (SetFormula.param 2)).ex).all

/-- Every member of parameter `1` has a preimage in the graph. -/
def graphSurjectiveFormula : setLanguage.BoundedFormula (Fin 3) 0 :=
  ((SetFormula.mem (SetFormula.bvar 0) (SetFormula.param 1)).imp
    (Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 0)
      (SetFormula.param 2)).ex).all

/-- First-order formula for a total functional graph surjective onto its
 specified codomain. -/
def mapSurjFormula : setLanguage.BoundedFormula (Fin 3) 0 :=
  graphBoundFormula ⊓ (graphFunctionalFormula ⊓
    (graphDomainFormula ⊓ graphSurjectiveFormula))

theorem realize_mapSurjFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (a b f : C) :
    let _ := carrierStructure C
    mapSurjFormula.Realize ![a, b, f] ![] ↔
      ZFSet.IsFunc a.1 b.1 f.1 ∧ GraphSurjective f.1 b.1 := by
  let _ := carrierStructure C
  change (mapSurjFormula.Realize ![a, b, f] ![] ↔ _)
  simp [mapSurjFormula, graphBoundFormula, graphFunctionalFormula,
    graphDomainFormula, graphSurjectiveFormula,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]
  constructor
  · rintro ⟨hbound, hfun, hdom, hsurj⟩
    refine ⟨?_, ?_⟩
    · constructor
      · intro z hz
        have hzC : z ∈ C := htrans f.2 hz
        obtain ⟨x, hxC, y, ⟨hxa, hyb⟩, hyC, rfl⟩ := hbound z hzC hz
        exact ZFSet.pair_mem_prod.mpr ⟨hxa, hyb⟩
      · intro x hxa
        have hxC : x ∈ C := htrans a.2 hxa
        obtain ⟨y, hyC, hxy⟩ := (hdom x hxC).mp hxa
        refine ⟨y, hxy, ?_⟩
        intro y' hy'
        have hpC : ZFSet.pair x y' ∈ C := htrans f.2 hy'
        have hprC : ({x, y'} : ZFSet.{u}) ∈ C :=
          htrans hpC (by simp [ZFSet.pair])
        have hy'C : y' ∈ C := htrans hprC (by simp)
        exact (hfun x hxC y hyC y' hy'C hxy hy').symm
    · intro y hyb
      have hyC : y ∈ C := htrans b.2 hyb
      obtain ⟨x, hxC, hxy⟩ := hsurj y hyC hyb
      exact ⟨x, hxy⟩
  · rintro ⟨hfunc, hsurj⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hzC hz
      obtain ⟨x, hxa, y, hyb, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hz)
      have hxC : x ∈ C := htrans a.2 hxa
      have hyC : y ∈ C := htrans b.2 hyb
      exact ⟨x, hxC, y, ⟨hxa, hyb⟩, hyC, rfl⟩
    · intro x hxC y hyC z hzC hxy hxz
      obtain ⟨w, hw, huniq⟩ := hfunc.2 x (CHGraphs.pair_mem_left hfunc hxy)
      exact (huniq y hxy).trans (huniq z hxz).symm
    · intro x hxC
      constructor
      · intro hxa
        obtain ⟨y, hxy, _⟩ := hfunc.2 x hxa
        have hyb : y ∈ b.1 := CHGraphs.pair_mem_right hfunc hxy
        exact ⟨y, htrans b.2 hyb, hxy⟩
      · rintro ⟨y, hyC, hxy⟩
        exact CHGraphs.pair_mem_left hfunc hxy
    · intro y hyC hyb
      obtain ⟨x, hxy⟩ := hsurj y hyb
      have hxa : x ∈ a.1 := CHGraphs.pair_mem_left hfunc hxy
      exact ⟨x, htrans a.2 hxa, hxy⟩

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- `mapSurjFormula` has the intended semantics after evaluating its three
 name parameters in a generic extension. -/
theorem realizeVal_mapSurjFormula {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G)
    {a b τ : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    RealizeVal ℙ G mapSurjFormula
      ![checkName ℙ a, checkName ℙ b, τ] ![] ↔
      ZFSet.IsFunc a b (valG G τ) ∧ GraphSurjective (valG G τ) b := by
  have hπ : InternalNames ℙ ![checkName ℙ a, checkName ℙ b, τ] := by
    intro i
    fin_cases i
    · exact ⟨hN.checkName_mem ha, isPName_checkName ℙ a⟩
    · exact ⟨hN.checkName_mem hb, isPName_checkName ℙ b⟩
    · exact ⟨hτ, hτN⟩
  have hxs : InternalNames ℙ (![] : Fin 0 → ZFSet.{u}) := by
    intro i
    exact Fin.elim0 i
  rw [ZFCForcingTheorem.realizeVal_iff_realize ℙ G mapSurjFormula hπ hxs]
  let aV : mgCarrier ℙ G :=
    ⟨a, by
      rw [← valG_checkName ℙ hG.one_mem a]
      exact val_mem_mgCarrier (hN.checkName_mem ha) (isPName_checkName ℙ a)⟩
  let bV : mgCarrier ℙ G :=
    ⟨b, by
      rw [← valG_checkName ℙ hG.one_mem b]
      exact val_mem_mgCarrier (hN.checkName_mem hb) (isPName_checkName ℙ b)⟩
  let fV : mgCarrier ℙ G := ⟨valG G τ, val_mem_mgCarrier hτ hτN⟩
  have hv : ZFCForcingTheorem.valueAssignment ℙ G hπ = ![aV, bV, fV] := by
    funext i
    fin_cases i
    · apply Subtype.ext
      exact valG_checkName ℙ hG.one_mem a
    · apply Subtype.ext
      exact valG_checkName ℙ hG.one_mem b
    · rfl
  have he : ZFCForcingTheorem.valueAssignment ℙ G hxs = ![] := by
    funext i
    exact Fin.elim0 i
  rw [hv, he]
  exact realize_mapSurjFormula mgCarrier_transitive
    (fun hx hy => pair_mem_mgCarrier hG.one_mem hx hy) aV bV fV

#print axioms ZFCCohenLevy.realizeVal_mapSurjFormula

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- Forcing that a name evaluates to a total functional surjective graph. -/
def ForcesMapSurj {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p a b τ : ZFSet.{u}) : Prop :=
  Forces ℙ p mapSurjFormula ![checkName ℙ a, checkName ℙ b, τ] ![]

theorem internalNames_mapSurjParams {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    InternalNames ℙ ![checkName ℙ a, checkName ℙ b, τ] := by
  intro i
  fin_cases i
  · exact ⟨hN.checkName_mem ha, isPName_checkName ℙ a⟩
  · exact ⟨hN.checkName_mem hb, isPName_checkName ℙ b⟩
  · exact ⟨hτ, hτN⟩

theorem forcesMapSurj_truth {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G)
    {a b τ : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ ForcesMapSurj ℙ p a b τ) ↔
      ZFSet.IsFunc a b (valG G τ) ∧ GraphSurjective (valG G τ) b := by
  have hπ := internalNames_mapSurjParams hN ha hb hτ hτN
  have hxs : InternalNames ℙ (![] : Fin 0 → ZFSet.{u}) := by
    intro i
    exact Fin.elim0 i
  have h := (ZFCForcingIntegration.forcingTheoremHolds ℙ).truth hG
    mapSurjFormula ![checkName ℙ a, checkName ℙ b, τ] ![] hπ hxs
  exact h.trans (realizeVal_mapSurjFormula hN hG ha hb hτ hτN)

/-- Any generic containing a condition which forces the map/surjection
 statement evaluates the name to such a graph. -/
theorem mapSurj_of_forcesMapSurj {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G)
    {p a b τ : ZFSet.{u}} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hp : p ∈ G) (hforce : ForcesMapSurj ℙ p a b τ) :
    ZFSet.IsFunc a b (valG G τ) ∧ GraphSurjective (valG G τ) b :=
  (forcesMapSurj_truth hN hG ha hb hτ hτN).mp ⟨p, hp, hforce⟩

/-- Conditions below a condition forcing functionality cannot force two
 different values at the same first coordinate and still have a common
 extension.  The proof uses a generic containing that common extension. -/
theorem value_unique_of_common_extension {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} (hN : NameClosed ℙ)
    {a b τ p x y₁ y₂ q₁ q₂ r : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hx : x ∈ a) (hy₁ : y₁ ∈ b) (hy₂ : y₂ ∈ b)
    (hq₁p : ℙ.le q₁ p) (hrq₁ : ℙ.le r q₁) (hrq₂ : ℙ.le r q₂)
    (hforce : ForcesMapSurj ℙ p a b τ)
    (hf₁ : forcesMem ℙ q₁ (checkName ℙ (ZFSet.pair x y₁)) τ)
    (hf₂ : forcesMem ℙ q₂ (checkName ℙ (ZFSet.pair x y₂)) τ) : y₁ = y₂ := by
  have hq₁ : q₁ ∈ ℙ.P := ℙ.le_left hq₁p
  have hp : p ∈ ℙ.P := ℙ.le_right hq₁p
  have hr : r ∈ ℙ.P := ℙ.le_left hrq₁
  have hq₂ : q₂ ∈ ℙ.P := ℙ.le_right hrq₂
  have hrp : ℙ.le r p := ℙ.le_trans' hr hq₁ hp hrq₁ hq₁p
  obtain ⟨G, hG, hrG⟩ := exists_mGenericFilter_of_countable_carrier_containing hM ℙ hr
  have hq₁G : q₁ ∈ G := hG.upward hrG hq₁ hrq₁
  have hq₂G : q₂ ∈ G := hG.upward hrG hq₂ hrq₂
  have hpG : p ∈ G := hG.upward hrG hp hrp
  have hmap := mapSurj_of_forcesMapSurj hN hG ha hb hτ hτN hpG hforce
  have hxM : x ∈ M.carrier := M.transitive ha hx
  have hy₁M : y₁ ∈ M.carrier := M.transitive hb hy₁
  have hy₂M : y₂ ∈ M.carrier := M.transitive hb hy₂
  have hp₁M : ZFSet.pair x y₁ ∈ M.carrier := kuratowskiPair_mem M hxM hy₁M
  have hp₂M : ZFSet.pair x y₂ ∈ M.carrier := kuratowskiPair_mem M hxM hy₂M
  have hm₁ : ZFSet.pair x y₁ ∈ valG G τ :=
    (ChoiceDirect.forcesMem_checkName_iff
      (ZFCForcingIntegration.forcingTheoremHolds ℙ) hG hN hτ hτN hp₁M).mp
      ⟨q₁, hq₁G, hf₁⟩
  have hm₂ : ZFSet.pair x y₂ ∈ valG G τ :=
    (ChoiceDirect.forcesMem_checkName_iff
      (ZFCForcingIntegration.forcingTheoremHolds ℙ) hG hN hτ hτN hp₂M).mp
      ⟨q₂, hq₂G, hf₂⟩
  exact isFunc_value_unique hmap.1 hm₁ hm₂

#print axioms ZFCCohenLevy.value_unique_of_common_extension

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- A check-name graph `F`, a membership-forcing graph `K`, and the order
 graph represent the predicate that `q` decides the ground pair `z`. -/
def DecisionRel (F K leGraph p z q : ZFSet.{u}) : Prop :=
  ∃ c : ZFSet.{u}, ZFSet.pair z c ∈ F ∧ ZFSet.pair c q ∈ K ∧
    ZFSet.pair q p ∈ leGraph

/-- Binary form of `DecisionRel`; parameters are `F,K,leGraph,p,r`, with
 `r` reserved for the least-condition clause below. -/
def decisionFormula : setLanguage.BoundedFormula (Fin 5) 2 :=
  (Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 2)
      (SetFormula.param 0) ⊓
    (Architecture.pairMem (SetFormula.bvar 2) (SetFormula.bvar 0)
      (SetFormula.param 1) ⊓
      Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 3)
        (SetFormula.param 2))).ex

/-- `q` is the `r`-least condition deciding `z`. -/
def leastDecisionFormula : setLanguage.BoundedFormula (Fin 5) 2 :=
  decisionFormula ⊓
    (((Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 3)
        (SetFormula.param 0) ⊓
      (Architecture.pairMem (SetFormula.bvar 3) (SetFormula.bvar 2)
        (SetFormula.param 1) ⊓
        Architecture.pairMem (SetFormula.bvar 2) (SetFormula.param 3)
          (SetFormula.param 2))).ex).imp
      (Architecture.pairMem (SetFormula.bvar 0) (SetFormula.bvar 2)
        (SetFormula.param 4))).all

/-- Unary form used to separate all conditions deciding a fixed `z`.
 Parameters are `F,K,leGraph,p,z`. -/
def decisionAtFormula : setLanguage.BoundedFormula (Fin 5) 1 :=
  (Architecture.pairMem (SetFormula.param 4) (SetFormula.bvar 1)
      (SetFormula.param 0) ⊓
    (Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 0)
      (SetFormula.param 1) ⊓
      Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 3)
        (SetFormula.param 2))).ex

theorem binaryRealize_decisionFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 5 → C) (q z : C) :
    BinaryRealize C decisionFormula params q z ↔
      ∃ c : C, ZFSet.pair z.1 c.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 q.1 ∈ (params 1).1 ∧
          ZFSet.pair q.1 (params 3).1 ∈ (params 2).1 := by
  let _ := carrierStructure C
  change (decisionFormula.Realize params ![q, z] ↔ _)
  simp [decisionFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair]

theorem binaryRealize_leastDecisionFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 5 → C) (q z : C) :
    BinaryRealize C leastDecisionFormula params q z ↔
      (∃ c : C, ZFSet.pair z.1 c.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 q.1 ∈ (params 1).1 ∧
          ZFSet.pair q.1 (params 3).1 ∈ (params 2).1) ∧
      ∀ q' : C, (∃ c : C, ZFSet.pair z.1 c.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 q'.1 ∈ (params 1).1 ∧
          ZFSet.pair q'.1 (params 3).1 ∈ (params 2).1) →
        ZFSet.pair q.1 q'.1 ∈ (params 4).1 := by
  let _ := carrierStructure C
  change (leastDecisionFormula.Realize params ![q, z] ↔ _)
  simp [leastDecisionFormula, decisionFormula,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    Architecture.realize_pairMem htrans hpair]

theorem unaryRealize_decisionAtFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 5 → C) (q : C) :
    UnaryRealize C decisionAtFormula params q ↔
      ∃ c : C, ZFSet.pair (params 4).1 c.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 q.1 ∈ (params 1).1 ∧
          ZFSet.pair q.1 (params 3).1 ∈ (params 2).1 := by
  let _ := carrierStructure C
  change (decisionAtFormula.Realize params ![q] ↔ _)
  simp [decisionAtFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair]

/-- The graph representation of decision is exactly the atomic membership
 forcing predicate on a check name. -/
theorem decisionRel_iff {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D B F K τ p z q : ZFSet.{u}} (hz : z ∈ D)
    (hfun : ZFSet.IsFunc D B F)
    (hcheck : ∀ x ∈ D, ZFSet.pair x (checkName ℙ x) ∈ F)
    (hK : K = ChoiceDirect.groundMemForcingGraph ℙ B τ) :
    DecisionRel F K ℙ.leGraph p z q ↔
      q ∈ ℙ.P ∧ ℙ.le q p ∧ forcesMem ℙ q (checkName ℙ z) τ := by
  subst K
  constructor
  · rintro ⟨c, hzF, hcq, hqp⟩
    obtain ⟨hcB, hqP, hforce⟩ :=
      ChoiceDirect.pair_mem_groundMemForcingGraph.mp hcq
    obtain ⟨c₀, hc₀, huniq⟩ := hfun.2 z hz
    have hcc : c = checkName ℙ z :=
      (huniq c hzF).trans (huniq (checkName ℙ z) (hcheck z hz)).symm
    subst c
    exact ⟨hqP, hqp, hforce⟩
  · rintro ⟨hqP, hqp, hforce⟩
    have hcF := hcheck z hz
    have hcB : checkName ℙ z ∈ B := (isFunc_pair_mem hfun hcF).2
    exact ⟨checkName ℙ z, hcF,
      ChoiceDirect.pair_mem_groundMemForcingGraph.mpr ⟨hcB, hqP, hforce⟩, hqp⟩

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- Ground pairs which some extension of `p` can force into `τ`, restricted
 to the fixed first coordinate `x`. -/
noncomputable def possiblePairs {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (_a b τ x p : ZFSet.{u}) : ZFSet.{u} :=
  ChoiceDirect.candidateSet ℙ (ZFSet.prod ({x} : ZFSet.{u}) b) τ p

@[simp] theorem mem_possiblePairs {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {a b τ x p z : ZFSet.{u}} :
    z ∈ possiblePairs ℙ a b τ x p ↔
      z ∈ ZFSet.prod ({x} : ZFSet.{u}) b ∧ ∃ q : ZFSet.{u},
        q ∈ ℙ.P ∧ ℙ.le q p ∧ forcesMem ℙ q (checkName ℙ z) τ :=
  ChoiceDirect.mem_candidateSet

theorem possiblePairs_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ x p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hx : x ∈ a)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P) :
    possiblePairs ℙ a b τ x p ∈ M.carrier := by
  have hxM : x ∈ M.carrier := M.transitive ha hx
  have hsx : ({x} : ZFSet.{u}) ∈ M.carrier := singleton_mem M hxM
  have hDeq : internalProd M hsx hb = ZFSet.prod ({x} : ZFSet.{u}) b := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M hsx hb
  have hD : ZFSet.prod ({x} : ZFSet.{u}) b ∈ M.carrier := by
    rw [← hDeq]
    exact internalProd_mem M hsx hb
  obtain ⟨F, B, hF, hB, hfun, hcheck⟩ :=
    ChoiceAssembly.checkNameGraphs ℙ hN _ hD
  exact ChoiceDirect.candidateSet_mem_of_checkGraph
    (ZFCForcingIntegration.canonicalUniformRepresentation ℙ)
    hD hF hB hτ hτN hp hfun hcheck

/-- A decision condition together with its minimality among all decision
 conditions for the same ground pair. -/
def LeastDecisionRel (F K leGraph p r z q : ZFSet.{u}) : Prop :=
  DecisionRel F K leGraph p z q ∧
    ∀ q' : ZFSet.{u}, DecisionRel F K leGraph p z q' → ZFSet.pair q q' ∈ r

/-- Graph assigning to each ground pair its least decision condition. -/
noncomputable def leastDecisionGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (F K p r D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (LeastDecisionRel F K ℙ.leGraph p r) D ℙ.P

@[simp] theorem mem_leastDecisionGraph {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {F K p r D z q : ZFSet.{u}} :
    ZFSet.pair z q ∈ leastDecisionGraph ℙ F K p r D ↔
      z ∈ D ∧ q ∈ ℙ.P ∧ LeastDecisionRel F K ℙ.leGraph p r z q := by
  rw [leastDecisionGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨z', hz, q', hq, he, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hz, hq, hrel⟩
  · rintro ⟨hz, hq, hrel⟩
    exact ⟨z, hz, q, hq, rfl, hrel⟩

/-- All decision conditions for one fixed ground pair. -/
noncomputable def decisionSet {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (F K p z : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (DecisionRel F K ℙ.leGraph p z) ℙ.P

@[simp] theorem mem_decisionSet {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F K p z q : ZFSet.{u}} :
    q ∈ decisionSet ℙ F K p z ↔ q ∈ ℙ.P ∧ DecisionRel F K ℙ.leGraph p z q :=
  ZFSet.mem_sep

theorem decisionSet_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F K p z : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hp : p ∈ ℙ.P) (hz : z ∈ M.carrier) : decisionSet ℙ F K p z ∈ M.carrier := by
  let params : Fin 5 → M.carrier :=
    ![⟨F, hF⟩, ⟨K, hK⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨p, ℙ.mem_carrier hp⟩, ⟨z, hz⟩]
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    decisionAtFormula params
  intro q _hq
  rw [unaryRealize_decisionAtFormula M.transitive M.pair_mem]
  constructor
  · rintro ⟨c, hzF, hcq, hqp⟩
    exact ⟨c.1, hzF, hcq, hqp⟩
  · rintro ⟨c, hzF, hcq, hqp⟩
    exact ⟨⟨c, (mem_carrier_of_pair_mem hF hzF).2⟩, hzF, hcq, hqp⟩

theorem leastDecisionGraph_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F K p r D : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hp : p ∈ ℙ.P) (hr : r ∈ M.carrier) (hD : D ∈ M.carrier) :
    leastDecisionGraph ℙ F K p r D ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hD ℙ.P_mem _ leastDecisionFormula
    ![⟨F, hF⟩, ⟨K, hK⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨p, ℙ.mem_carrier hp⟩, ⟨r, hr⟩]
  intro z q
  rw [binaryRealize_leastDecisionFormula M.transitive M.pair_mem]
  constructor
  · rintro ⟨⟨c, hzF, hcq, hqp⟩, hmin⟩
    refine ⟨⟨c.1, hzF, hcq, hqp⟩, ?_⟩
    intro q' hq'
    obtain ⟨c', hz'F, hc'q', hq'p⟩ := hq'
    have hq'P : q' ∈ ℙ.P := (ℙ.leGraph_spec hq'p).1
    exact hmin ⟨q', ℙ.mem_carrier hq'P⟩
      ⟨⟨c', (mem_carrier_of_pair_mem hF hz'F).2⟩, hz'F, hc'q', hq'p⟩
  · rintro ⟨⟨c, hzF, hcq, hqp⟩, hmin⟩
    refine ⟨⟨⟨c, (mem_carrier_of_pair_mem hF hzF).2⟩, hzF, hcq, hqp⟩, ?_⟩
    intro q' hq'
    obtain ⟨c', hz'F, hc'q', hq'p⟩ := hq'
    exact hmin q'.1 ⟨c'.1, hz'F, hc'q', hq'p⟩

/-- If every point of `D` has a decision condition, the least-decision graph
 is total and functional from `D` to the poset. -/
theorem isFunc_leastDecisionGraph {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F K p r D : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hp : p ∈ ℙ.P) (hs : IsInternalWellOrder M.carrier ℙ.P r)
    (hD : D ∈ M.carrier)
    (hdec : ∀ z ∈ D, ∃ q : ZFSet.{u}, DecisionRel F K ℙ.leGraph p z q) :
    ZFSet.IsFunc D ℙ.P (leastDecisionGraph ℙ F K p r D) := by
  constructor
  · intro z hz
    rw [leastDecisionGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, q, hq, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hq⟩
  · intro z hzD
    have hzM : z ∈ M.carrier := M.transitive hD hzD
    have hQ : decisionSet ℙ F K p z ∈ M.carrier := decisionSet_mem hF hK hp hzM
    have hQsub : decisionSet ℙ F K p z ⊆ ℙ.P := by
      intro q hq
      exact (mem_decisionSet.mp hq).1
    have hQne : decisionSet ℙ F K p z ≠ ∅ := by
      obtain ⟨q, c, hzF, hcq, hqp⟩ := hdec z hzD
      have hqP : q ∈ ℙ.P := (ℙ.leGraph_spec hqp).1
      intro he
      have hq : q ∈ decisionSet ℙ F K p z :=
        mem_decisionSet.mpr ⟨hqP, c, hzF, hcq, hqp⟩
      rw [he] at hq
      exact ZFSet.notMem_empty q hq
    obtain ⟨q, hqQ, hmin⟩ := hs.least _ hQ hQsub hQne
    have hqdata := mem_decisionSet.mp hqQ
    refine ⟨q, mem_leastDecisionGraph.mpr ⟨hzD, hqdata.1, hqdata.2, ?_⟩, ?_⟩
    · intro q' hq'
      have hq'P : q' ∈ ℙ.P := by
        obtain ⟨c', hz'F, hc'q', hq'p⟩ := hq'
        exact (ℙ.leGraph_spec hq'p).1
      exact hmin q' (mem_decisionSet.mpr ⟨hq'P, hq'⟩)
    · intro q' hq'graph
      obtain ⟨-, hq'P, hq'rel, hq'min⟩ := mem_leastDecisionGraph.mp hq'graph
      apply hs.antisymm hq'P hqdata.1
      · exact hq'min q hqdata.2
      · exact hmin q' (mem_decisionSet.mpr ⟨hq'P, hq'rel⟩)

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- An internal graph indexing an antichain.  Distinct indices must have
 incompatible conditions; taking a common lower bound of a condition with
 itself shows in particular that the graph is injective on its domain. -/
def IsAntichainGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D g : ZFSet.{u}) : Prop :=
  ∀ z₁ ∈ D, ∀ z₂ ∈ D, ∀ q₁ q₂ : ZFSet.{u},
    ZFSet.pair z₁ q₁ ∈ g → ZFSet.pair z₂ q₂ ∈ g → z₁ ≠ z₂ →
    ∀ r : ZFSet.{u}, r ∈ ℙ.P → ¬ (ℙ.le r q₁ ∧ ℙ.le r q₂)

/-- Countable chain condition, in the internal indexed-antichain form. -/
def CountableChainCondition {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ D g : ZFSet.{u}, D ∈ M.carrier → g ∈ M.carrier →
    ZFSet.IsFunc D ℙ.P g → IsAntichainGraph ℙ D g → InternalInj M D ZFSet.omega

/-- ccc implies that the ground possible pairs at any one first coordinate
 form an internal countable set.  The countability graph is produced in the
 ground model by choosing least decision conditions. -/
theorem internalInj_possiblePairs_of_ccc {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    {a b τ x p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hx : x ∈ a)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P)
    (hforce : ForcesMapSurj ℙ p a b τ) :
    InternalInj M (possiblePairs ℙ a b τ x p) ZFSet.omega := by
  have hD : possiblePairs ℙ a b τ x p ∈ M.carrier :=
    possiblePairs_mem hN ha hb hx hτ hτN hp
  obtain ⟨F, B, hF, hB, hfun, hcheck⟩ :=
    ChoiceAssembly.checkNameGraphs ℙ hN _ hD
  let K := ChoiceDirect.groundMemForcingGraph ℙ B τ
  have hK : K ∈ M.carrier := ChoiceDirect.groundMemForcingGraph_mem
    (ZFCForcingIntegration.canonicalUniformRepresentation ℙ) hB hτ hτN
  obtain ⟨r, hs⟩ := M.choice ℙ.P_mem
  let D := possiblePairs ℙ a b τ x p
  let g := leastDecisionGraph ℙ F K p r D
  have hg : g ∈ M.carrier := leastDecisionGraph_mem hF hK hp hs.relation_mem hD
  have hdec : ∀ z ∈ D, ∃ q : ZFSet.{u}, DecisionRel F K ℙ.leGraph p z q := by
    intro z hz
    obtain ⟨hzprod, q, hqP, hqp, hf⟩ := mem_possiblePairs.mp hz
    exact ⟨q, (decisionRel_iff (D := D) (B := B) (F := F) (K := K)
      hz hfun hcheck rfl).mpr ⟨hqP, hqp, hf⟩⟩
  have hgfunc : ZFSet.IsFunc D ℙ.P g :=
    isFunc_leastDecisionGraph hF hK hp hs hD hdec
  apply hccc D g hD hg hgfunc
  intro z₁ hz₁ z₂ hz₂ q₁ q₂ hzq₁ hzq₂ hzne s hsP hsle
  have hdata₁ := mem_leastDecisionGraph.mp hzq₁
  have hdata₂ := mem_leastDecisionGraph.mp hzq₂
  have hdec₁ := (decisionRel_iff (D := D) (B := B) (F := F) (K := K)
    hdata₁.1 hfun hcheck rfl).mp hdata₁.2.2.1
  have hdec₂ := (decisionRel_iff (D := D) (B := B) (F := F) (K := K)
    hdata₂.1 hfun hcheck rfl).mp hdata₂.2.2.1
  obtain ⟨x₁, hx₁, y₁, hy₁, hz₁eq⟩ :=
    ZFSet.mem_prod.mp (mem_possiblePairs.mp hz₁).1
  obtain ⟨x₂, hx₂, y₂, hy₂, hz₂eq⟩ :=
    ZFSet.mem_prod.mp (mem_possiblePairs.mp hz₂).1
  have hx₁eq : x₁ = x := by simpa using hx₁
  have hx₂eq : x₂ = x := by simpa using hx₂
  subst x₁
  subst x₂
  subst z₁
  subst z₂
  apply hzne
  have hy : y₁ = y₂ := value_unique_of_common_extension hM hN ha hb hτ hτN
    hx hy₁ hy₂ hdec₁.2.1 hsle.1 hsle.2 hforce hdec₁.2.2 hdec₂.2.2
  rw [hy]

#print axioms ZFCCohenLevy.internalInj_possiblePairs_of_ccc

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- An internal set of pairwise incompatible conditions. -/
def IsSetAntichain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (A : ZFSet.{u}) : Prop :=
  A ⊆ ℙ.P ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    ∀ r : ZFSet.{u}, r ∈ ℙ.P → ¬ (ℙ.le r p ∧ ℙ.le r q)

/-- Set-theoretic internal ccc. -/
def SetCountableChainCondition {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ A : ZFSet.{u}, A ∈ M.carrier → IsSetAntichain ℙ A →
    InternalInj M A ZFSet.omega

/-- Range on conditions of an internal indexing graph. -/
noncomputable def conditionRange {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ z : ZFSet.{u}, z ∈ D ∧ ZFSet.pair z q ∈ g) ℙ.P

@[simp] theorem mem_conditionRange {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D g q : ZFSet.{u}} : q ∈ conditionRange ℙ D g ↔
      q ∈ ℙ.P ∧ ∃ z : ZFSet.{u}, z ∈ D ∧ ZFSet.pair z q ∈ g := ZFSet.mem_sep

/-- Formula for membership in `conditionRange`; parameters are `D,g`.
 The distinguished variable is the condition. -/
def conditionRangeFormula : setLanguage.BoundedFormula (Fin 2) 1 :=
  (SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 0) ⊓
    Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 0)
      (SetFormula.param 1)).ex

theorem unaryRealize_conditionRangeFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 2 → C) (q : C) :
    UnaryRealize C conditionRangeFormula params q ↔
      ∃ z : C, z.1 ∈ (params 0).1 ∧
        ZFSet.pair z.1 q.1 ∈ (params 1).1 := by
  let _ := carrierStructure C
  change (conditionRangeFormula.Realize params ![q] ↔ _)
  simp [conditionRangeFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair]

theorem conditionRange_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {D g : ZFSet.{u}} (hD : D ∈ M.carrier) (hg : g ∈ M.carrier) :
    conditionRange ℙ D g ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    conditionRangeFormula ![⟨D, hD⟩, ⟨g, hg⟩]
  intro q _hq
  rw [unaryRealize_conditionRangeFormula M.transitive M.pair_mem]
  constructor
  · rintro ⟨z, hzD, hzq⟩
    exact ⟨z.1, hzD, hzq⟩
  · rintro ⟨z, hzD, hzq⟩
    exact ⟨⟨z, M.transitive hD hzD⟩, hzD, hzq⟩

/-- Internal set-ccc implies the indexed form used for possible values. -/
theorem countableChainCondition_of_setCCC {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} (hccc : SetCountableChainCondition ℙ) :
    CountableChainCondition ℙ := by
  intro D g hD hg hfunc hanti
  let A := conditionRange ℙ D g
  have hA : A ∈ M.carrier := conditionRange_mem hD hg
  have hAsub : A ⊆ ℙ.P := by
    intro q hq
    exact (mem_conditionRange.mp hq).1
  have hAanti : IsSetAntichain ℙ A := by
    refine ⟨hAsub, ?_⟩
    intro q₁ hq₁ q₂ hq₂ hqne r hrP hrle
    obtain ⟨-, z₁, hz₁D, hz₁q₁⟩ := mem_conditionRange.mp hq₁
    obtain ⟨-, z₂, hz₂D, hz₂q₂⟩ := mem_conditionRange.mp hq₂
    have hzne : z₁ ≠ z₂ := by
      intro he
      subst z₂
      exact hqne (isFunc_value_unique hfunc hz₁q₁ hz₂q₂)
    exact hanti z₁ hz₁D z₂ hz₂D q₁ q₂ hz₁q₁ hz₂q₂ hzne r hrP hrle
  have hDA : InternalInj M D A := by
    refine ⟨g, ⟨⟨hg, ?_⟩, ?_⟩⟩
    · constructor
      · intro z hz
        obtain ⟨x, hxD, q, hqP, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨hxD,
          mem_conditionRange.mpr ⟨hqP, x, hxD, hz⟩⟩
      · intro z hzD
        obtain ⟨q, hzq, huniq⟩ := hfunc.2 z hzD
        exact ⟨q, hzq, huniq⟩
    · intro z₁ hz₁ z₂ hz₂ q hzq₁ hzq₂
      by_contra hzne
      exact hanti z₁ hz₁ z₂ hz₂ q q hzq₁ hzq₂ hzne q
        (CHGraphs.pair_mem_right hfunc hzq₁) ⟨ℙ.le_refl'
          (CHGraphs.pair_mem_right hfunc hzq₁), ℙ.le_refl'
          (CHGraphs.pair_mem_right hfunc hzq₁)⟩
  exact InternalInj.trans hD M.omega_mem hDA (hccc A hA hAanti)

#print axioms ZFCCohenLevy.countableChainCondition_of_setCCC

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- All ground pairs which some extension of `p` can force into `τ`. -/
noncomputable def possibleGraph {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (a b τ p : ZFSet.{u}) : ZFSet.{u} :=
  ChoiceDirect.candidateSet ℙ (ZFSet.prod a b) τ p

@[simp] theorem mem_possibleGraph {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {a b τ p z : ZFSet.{u}} :
    z ∈ possibleGraph ℙ a b τ p ↔ z ∈ ZFSet.prod a b ∧ ∃ q : ZFSet.{u},
      q ∈ ℙ.P ∧ ℙ.le q p ∧ forcesMem ℙ q (checkName ℙ z) τ :=
  ChoiceDirect.mem_candidateSet

theorem possibleGraph_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P) :
    possibleGraph ℙ a b τ p ∈ M.carrier := by
  have hDeq : internalProd M ha hb = ZFSet.prod a b := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M ha hb
  have hD : ZFSet.prod a b ∈ M.carrier := by
    rw [← hDeq]
    exact internalProd_mem M ha hb
  obtain ⟨F, B, hF, hB, hfun, hcheck⟩ :=
    ChoiceAssembly.checkNameGraphs ℙ hN _ hD
  exact ChoiceDirect.candidateSet_mem_of_checkGraph
    (ZFCForcingIntegration.canonicalUniformRepresentation ℙ)
    hD hF hB hτ hτN hp hfun hcheck

/-- A condition forcing a surjection makes its ground possible graph cover the
 whole codomain.  Compatibility in the given generic is used to descend both
 below `p` and below a condition putting the required pair in `τ`. -/
theorem possibleGraph_covers_of_forcesMapSurj {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hpG : p ∈ G) (hforce : ForcesMapSurj ℙ p a b τ) :
    ∀ y ∈ b, ∃ x : ZFSet.{u}, x ∈ a ∧
      ZFSet.pair x y ∈ possibleGraph ℙ a b τ p := by
  have hmap := mapSurj_of_forcesMapSurj hN hG ha hb hτ hτN hpG hforce
  intro y hy
  obtain ⟨x, hxy⟩ := hmap.2 y hy
  have hx : x ∈ a := CHGraphs.pair_mem_left hmap.1 hxy
  have hyM : y ∈ M.carrier := M.transitive hb hy
  have hxM : x ∈ M.carrier := M.transitive ha hx
  have hpxy : ZFSet.pair x y ∈ M.carrier := kuratowskiPair_mem M hxM hyM
  obtain ⟨q, hqG, hf⟩ :=
    (ChoiceDirect.forcesMem_checkName_iff
      (ZFCForcingIntegration.forcingTheoremHolds ℙ) hG hN hτ hτN hpxy).mpr hxy
  obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
  have hqP : q ∈ ℙ.P := hG.subset hqG
  have hrP : r ∈ ℙ.P := hG.subset hrG
  have hfr : forcesMem ℙ r (checkName ℙ (ZFSet.pair x y)) τ :=
    forcesMem_mono ℙ hqP hf hrP hrq
  refine ⟨x, hx, mem_possibleGraph.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩,
    r, hrP, hrp, hfr⟩⟩

/-- The ground cover supplied by ccc: one internal possible graph, a proof
 that it covers `b`, and an internal counting injection for every section. -/
theorem ground_countable_cover_of_ccc {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hpG : p ∈ G) (hforce : ForcesMapSurj ℙ p a b τ) :
    possibleGraph ℙ a b τ p ∈ M.carrier ∧
      (∀ y ∈ b, ∃ x : ZFSet.{u}, x ∈ a ∧
        ZFSet.pair x y ∈ possibleGraph ℙ a b τ p) ∧
      (∀ x ∈ a, InternalInj M (possiblePairs ℙ a b τ x p) ZFSet.omega) := by
  have hp : p ∈ ℙ.P := hG.subset hpG
  exact ⟨possibleGraph_mem hN ha hb hτ hτN hp,
    possibleGraph_covers_of_forcesMapSurj hN hG ha hb hτ hτN hpG hforce,
    fun x hx => internalInj_possiblePairs_of_ccc hM hccc hN ha hb hx hτ hτN hp hforce⟩

#print axioms ZFCCohenLevy.ground_countable_cover_of_ccc

end ZFCCohenLevy

namespace ZFCCohenLevy

open ZFCForcingHL
open ZFCForcingHL.CHGraphs

universe u

/-- At a genuine pair `⟨x,y⟩`, the fixed-coordinate possible set and the
 global possible graph have the same membership predicate. -/
theorem pair_mem_possiblePairs_iff {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {a b τ p x y : ZFSet.{u}} (hx : x ∈ a) (hy : y ∈ b) :
    ZFSet.pair x y ∈ possiblePairs ℙ a b τ x p ↔
      ZFSet.pair x y ∈ possibleGraph ℙ a b τ p := by
  constructor
  · intro h
    obtain ⟨hz, q, hq, hqp, hf⟩ := mem_possiblePairs.mp h
    exact mem_possibleGraph.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩, q, hq, hqp, hf⟩
  · intro h
    obtain ⟨hz, q, hq, hqp, hf⟩ := mem_possibleGraph.mp h
    exact mem_possiblePairs.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨by simp, hy⟩,
      q, hq, hqp, hf⟩

/-- Extract the complete ground countable-cover obstruction from an arbitrary
 internal surjection in the canonical generic extension. -/
theorem exists_ground_countable_cover_of_internalSurj {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hsurj : InternalSurj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      a b) :
    ∃ τ p : ZFSet.{u}, τ ∈ M.carrier ∧ IsPName ℙ τ ∧ p ∈ G ∧
      ForcesMapSurj ℙ p a b τ ∧
      possibleGraph ℙ a b τ p ∈ M.carrier ∧
      (∀ y ∈ b, ∃ x : ZFSet.{u}, x ∈ a ∧
        ZFSet.pair x y ∈ possiblePairs ℙ a b τ x p) ∧
      (∀ x ∈ a, InternalInj M (possiblePairs ℙ a b τ x p) ZFSet.omega) := by
  obtain ⟨f, hf, hfunc, hsf⟩ := hsurj
  obtain ⟨τ, hτ, hτN, hval⟩ := hf
  have hmap : ZFSet.IsFunc a b (valG G τ) ∧ GraphSurjective (valG G τ) b := by
    rw [hval]
    exact ⟨hfunc, hsf⟩
  obtain ⟨p, hpG, hforce⟩ :=
    (forcesMapSurj_truth hN hG ha hb hτ hτN).mpr hmap
  obtain ⟨hC, hcover, hsections⟩ := ground_countable_cover_of_ccc
    hM hccc hN hG ha hb hτ hτN hpG hforce
  refine ⟨τ, p, hτ, hτN, hpG, hforce, hC, ?_, hsections⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hcover y hy
  exact ⟨x, hx, (pair_mem_possiblePairs_iff (p := p) hx hy).mpr hxy⟩

/-- Convenience interface for a ground model satisfying set-theoretic
 internal ccc. -/
theorem internalInj_possiblePairs_of_setCCC {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M}
    (hccc : SetCountableChainCondition ℙ) (hN : NameClosed ℙ)
    {a b τ x p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hx : x ∈ a)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P)
    (hforce : ForcesMapSurj ℙ p a b τ) :
    InternalInj M (possiblePairs ℙ a b τ x p) ZFSet.omega :=
  internalInj_possiblePairs_of_ccc hM (countableChainCondition_of_setCCC hccc)
    hN ha hb hx hτ hτN hp hforce

#print axioms ZFCCohenLevy.exists_ground_countable_cover_of_internalSurj

end ZFCCohenLevy


set_option warningAsError true

namespace ZFCCohenLevy.Coordinates

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

universe u

/-- Adjoin one Boolean value at a fresh graph coordinate. -/
theorem isFinitePartialGraph_insert_fresh {a p x : ZFSet.{u}} (b : Bool)
    (hp : IsFinitePartialGraph a p) (hx : x ∈ a)
    (hfresh : ∀ y : ZFSet.{u}, ZFSet.pair x y ∉ p) :
    IsFinitePartialGraph a (insert (ZFSet.pair x (boolZ b)) p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [ZFSet.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact ZFSet.pair_mem_prod.mpr ⟨hx, boolZ_mem_cohenTwo b⟩
    · exact hp.subset_prod hz
  · have heq : {z | z ∈ insert (ZFSet.pair x (boolZ b)) p} =
        insert (ZFSet.pair x (boolZ b)) {z | z ∈ p} := by
      ext z
      simp
    rw [heq]
    exact hp.finite.insert _
  · intro u y₁ y₂ h₁ h₂
    rw [ZFSet.mem_insert_iff] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact ((ZFSet.pair_inj.mp h₁).2).trans (ZFSet.pair_inj.mp h₂).2.symm
    · have hux : u = x := (ZFSet.pair_inj.mp h₁).1
      subst u
      exact False.elim (hfresh y₂ h₂)
    · have hux : u = x := (ZFSet.pair_inj.mp h₂).1
      subst u
      exact False.elim (hfresh y₁ h₁)
    · exact hp.functional u y₁ y₂ h₁ h₂

/-- A finite partial graph mentions only finitely many natural coordinates. -/
theorem exists_fresh_nat_coordinate {a p : ZFSet.{u}}
    (hp : IsFinitePartialGraph a p) :
    ∃ n : ℕ, ∀ α y : ZFSet.{u}, ZFSet.pair (ZFSet.pair (natZ n) α) y ∉ p := by
  classical
  let S : Set ℕ := {n | ∃ α y : ZFSet.{u},
    ZFSet.pair (ZFSet.pair (natZ n) α) y ∈ p}
  let F : S → GraphDomain p := fun n =>
    ⟨ZFSet.pair (natZ n.1) (Classical.choose n.2),
      ⟨Classical.choose (Classical.choose_spec n.2),
        Classical.choose_spec (Classical.choose_spec n.2)⟩⟩
  have hF : Function.Injective F := by
    intro m n hmn
    apply Subtype.ext
    apply natZ_injective
    have h := congrArg Subtype.val hmn
    exact (ZFSet.pair_inj.mp h).1
  let _ : Finite (GraphDomain p) := (graphDomain_finite hp.finite).to_subtype
  have hSfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective F hF)
  obtain ⟨N, hN⟩ := hSfin.bddAbove
  refine ⟨N + 1, ?_⟩
  intro α y hmem
  have hn : N + 1 ∈ S := ⟨α, y, hmem⟩
  exact (Nat.not_succ_le_self N) (hN hn)

end ZFCCohenLevy.Coordinates

namespace ZFCCohenLevy.Coordinates

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

universe u

/-- Conditions on which the `α` and `β` coordinate reals differ, with an
 explicit natural witness. -/
noncomputable def coordinateDiffDense {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (α β : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ n : ZFSet.{u}, n ∈ ZFSet.omega ∧
    ZFSet.pair (ZFSet.pair n α) (boolZ true) ∈ p ∧
    ZFSet.pair (ZFSet.pair n β) (boolZ false) ∈ p) ℙ.P

/-- Body of the disagreement formula.  Parameters are
 `α,β,true,false,ω`; bounded variables are `p,n,cα,cβ`. -/
def coordinateDiffBody : setLanguage.BoundedFormula (Fin 5) 4 :=
  SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 4) ⊓
    (SetFormula.isKPair (SetFormula.bvar 2) (SetFormula.bvar 1)
      (SetFormula.param 0) ⊓
      (Architecture.pairMem (SetFormula.bvar 2) (SetFormula.param 2)
        (SetFormula.bvar 0) ⊓
        (SetFormula.isKPair (SetFormula.bvar 3) (SetFormula.bvar 1)
          (SetFormula.param 1) ⊓
          Architecture.pairMem (SetFormula.bvar 3) (SetFormula.param 3)
            (SetFormula.bvar 0))))

def coordinateDiffFormula : setLanguage.BoundedFormula (Fin 5) 1 :=
  coordinateDiffBody.ex.ex.ex

theorem unaryRealize_coordinateDiffFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 5 → C) (p : C) :
    UnaryRealize C coordinateDiffFormula params p ↔
      ∃ n cα cβ : C, n.1 ∈ (params 4).1 ∧
        cα.1 = ZFSet.pair n.1 (params 0).1 ∧
        ZFSet.pair cα.1 (params 2).1 ∈ p.1 ∧
        cβ.1 = ZFSet.pair n.1 (params 1).1 ∧
        ZFSet.pair cβ.1 (params 3).1 ∈ p.1 := by
  let _ := carrierStructure C
  change (coordinateDiffFormula.Realize params ![p] ↔ _)
  simp [coordinateDiffFormula, coordinateDiffBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]

theorem coordinateDiffDense_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {α β : ZFSet.{u}} (hα : α ∈ M.carrier) (hβ : β ∈ M.carrier) :
    coordinateDiffDense ℙ α β ∈ M.carrier := by
  have htrue : boolZ.{u} true ∈ M.carrier :=
    M.transitive M.omega_mem (natZ_mem_omega 1)
  have hfalse : boolZ.{u} false ∈ M.carrier :=
    M.transitive M.omega_mem (natZ_mem_omega 0)
  let params : Fin 5 → M.carrier :=
    ![⟨α, hα⟩, ⟨β, hβ⟩, ⟨boolZ true, htrue⟩,
      ⟨boolZ false, hfalse⟩, ⟨ZFSet.omega, M.omega_mem⟩]
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    coordinateDiffFormula params
  intro p _hp
  rw [unaryRealize_coordinateDiffFormula M.transitive M.pair_mem]
  constructor
  · rintro ⟨n, cα, cβ, hn, hcα, hbitα, hcβ, hbitβ⟩
    exact ⟨n.1, hn, by rwa [hcα] at hbitα, by rwa [hcβ] at hbitβ⟩
  · rintro ⟨n, hn, hbitα, hbitβ⟩
    have hnM : n ∈ M.carrier := M.transitive M.omega_mem hn
    have hcα : ZFSet.pair n α ∈ M.carrier := kuratowskiPair_mem M hnM hα
    have hcβ : ZFSet.pair n β ∈ M.carrier := kuratowskiPair_mem M hnM hβ
    exact ⟨⟨n, hnM⟩, ⟨ZFSet.pair n α, hcα⟩, ⟨ZFSet.pair n β, hcβ⟩,
      hn, rfl, hbitα, rfl, hbitβ⟩

/-- Density of coordinate disagreement for concrete finite partial graphs. -/
theorem isDenseIn_coordinateDiffDense {M : ZFCTransModel.{u}} {a α β : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    (hne : α ≠ β) (hcoordα : ∀ n : ℕ, ZFSet.pair (natZ n) α ∈ a)
    (hcoordβ : ∀ n : ℕ, ZFSet.pair (natZ n) β ∈ a) :
    IsDenseIn (cohenAddForcingPosetOfMem M a hP hGraph)
      (coordinateDiffDense (cohenAddForcingPosetOfMem M a hP hGraph) α β) := by
  intro p hpP
  have hp : IsFinitePartialGraph a p := mem_cohenAddCondSet.mp hpP
  obtain ⟨n, hn⟩ := exists_fresh_nat_coordinate hp
  let cα := ZFSet.pair (natZ n) α
  let cβ := ZFSet.pair (natZ n) β
  let pα := insert (ZFSet.pair cα (boolZ true)) p
  have hfreshα : ∀ y : ZFSet.{u}, ZFSet.pair cα y ∉ p := by
    intro y hy
    exact hn α y hy
  have hpα : IsFinitePartialGraph a pα :=
    isFinitePartialGraph_insert_fresh true hp (hcoordα n) hfreshα
  have hcne : cβ ≠ cα := by
    intro he
    exact hne (ZFSet.pair_inj.mp he).2.symm
  have hfreshβ : ∀ y : ZFSet.{u}, ZFSet.pair cβ y ∉ pα := by
    intro y hy
    simp only [pα, ZFSet.mem_insert_iff] at hy
    rcases hy with he | hy
    · exact hcne (ZFSet.pair_inj.mp he).1
    · exact hn β y hy
  let r := insert (ZFSet.pair cβ (boolZ false)) pα
  have hr : IsFinitePartialGraph a r :=
    isFinitePartialGraph_insert_fresh false hpα (hcoordβ n) hfreshβ
  have hrP : r ∈ cohenAddCondSet a := mem_cohenAddCondSet.mpr hr
  refine ⟨r, hrP, ?_, ?_⟩
  · apply ZFSet.mem_sep.mpr
    refine ⟨hrP, natZ n, natZ_mem_omega n, ?_, ?_⟩
    · simp only [r, ZFSet.mem_insert_iff]
      exact Or.inr (ZFSet.mem_insert_iff.mpr (Or.inl rfl))
    · simp only [r, ZFSet.mem_insert_iff]
      exact Or.inl rfl
  · apply cohenAddLe_of_subset hrP hpP
    intro z hz
    simp only [r, pα, ZFSet.mem_insert_iff]
    exact Or.inr (Or.inr hz)

end ZFCCohenLevy.Coordinates

namespace ZFCCohenLevy.Coordinates

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

universe u

open Classical in
/-- The Boolean real read on coordinate `α` from a Cohen filter. -/
noncomputable def coordinateReal (G : Set ZFSet.{u}) (α : ZFSet.{u}) (n : ℕ) : Bool :=
  if ∃ p : ZFSet.{u}, p ∈ G ∧
    ZFSet.pair (ZFSet.pair (natZ n) α) (boolZ true) ∈ p then true else false

/-- A condition in the filter fixes the corresponding coordinate bit. -/
theorem coordinateReal_eq_of_mem {M : ZFCTransModel.{u}} {a α : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {G : Set ZFSet.{u}} {p : ZFSet.{u}}
    (hG : IsFilter (cohenAddForcingPosetOfMem M a hP hGraph) G)
    (hpG : p ∈ G) {n : ℕ} {b : Bool}
    (hpbit : ZFSet.pair (ZFSet.pair (natZ n) α) (boolZ b) ∈ p) :
    coordinateReal G α n = b := by
  cases b
  · unfold coordinateReal
    rw [if_neg]
    intro hex
    obtain ⟨q, hqG, hqbit⟩ := hex
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
    have hrP : r ∈ cohenAddCondSet a := hG.subset hrG
    have hr : IsFinitePartialGraph a r := mem_cohenAddCondSet.mp hrP
    have hpfalse : ZFSet.pair (ZFSet.pair (natZ n) α) (boolZ false) ∈ r :=
      (subset_of_cohenAddLe hrp) hpbit
    have hqtrue : ZFSet.pair (ZFSet.pair (natZ n) α) (boolZ true) ∈ r :=
      (subset_of_cohenAddLe hrq) hqbit
    have heq := hr.functional _ _ _ hpfalse hqtrue
    have : false = true := boolZ_injective heq
    exact Bool.noConfusion this
  · unfold coordinateReal
    rw [if_pos ⟨p, hpG, hpbit⟩]

/-- Genericity separates every pair of distinct coordinates. -/
theorem coordinateReal_ne_of_ne {M : ZFCTransModel.{u}} {a α β : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (cohenAddForcingPosetOfMem M a hP hGraph) G)
    (hαM : α ∈ M.carrier) (hβM : β ∈ M.carrier) (hne : α ≠ β)
    (hcoordα : ∀ n : ℕ, ZFSet.pair (natZ n) α ∈ a)
    (hcoordβ : ∀ n : ℕ, ZFSet.pair (natZ n) β ∈ a) :
    ∃ n : ℕ, coordinateReal G α n ≠ coordinateReal G β n := by
  obtain ⟨p, hpD, hpG⟩ := hG.dense (coordinateDiffDense
    (cohenAddForcingPosetOfMem M a hP hGraph) α β)
    (coordinateDiffDense_mem hαM hβM)
    (isDenseIn_coordinateDiffDense hne hcoordα hcoordβ)
  obtain ⟨hpP, n, hn, hbitα, hbitβ⟩ := ZFSet.mem_sep.mp hpD
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  refine ⟨k, ?_⟩
  have htrue : coordinateReal G α k = true :=
    coordinateReal_eq_of_mem hG.isFilter hpG hbitα
  have hfalse : coordinateReal G β k = false :=
    coordinateReal_eq_of_mem hG.isFilter hpG hbitβ
  rw [htrue, hfalse]
  exact Bool.noConfusion

/-- Consequently the Boolean sets read on two distinct coordinates differ. -/
theorem boolReal_coordinateReal_ne_of_ne {M : ZFCTransModel.{u}} {a α β : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (cohenAddForcingPosetOfMem M a hP hGraph) G)
    (hαM : α ∈ M.carrier) (hβM : β ∈ M.carrier) (hne : α ≠ β)
    (hcoordα : ∀ n : ℕ, ZFSet.pair (natZ n) α ∈ a)
    (hcoordβ : ∀ n : ℕ, ZFSet.pair (natZ n) β ∈ a) :
    boolReal.{u} (coordinateReal G α) ≠ boolReal.{u} (coordinateReal G β) := by
  obtain ⟨n, hn⟩ := coordinateReal_ne_of_ne hG hαM hβM hne hcoordα hcoordβ
  intro heq
  apply hn
  have hmem : natZ n ∈ boolReal.{u} (coordinateReal G α) ↔
      natZ n ∈ boolReal.{u} (coordinateReal G β) := by rw [heq]
  rw [natZ_mem_boolReal, natZ_mem_boolReal] at hmem
  cases hαval : coordinateReal G α n <;> cases hβval : coordinateReal G β n <;>
    simp [hαval, hβval] at hmem ⊢

#print axioms ZFCCohenLevy.Coordinates.coordinateReal_ne_of_ne
#print axioms ZFCCohenLevy.Coordinates.boolReal_coordinateReal_ne_of_ne

end ZFCCohenLevy.Coordinates


set_option warningAsError true

namespace ZFCCohenLevy.Coordinates

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

universe u

/-- The internal set of conditions represented by `GName`. -/
noncomputable def filterObject {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : ZFSet.{u} := valG G (GName ℙ)

theorem mem_filterObject_iff {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) {p : ZFSet.{u}} :
    p ∈ filterObject ℙ G ↔ p ∈ ℙ.P ∧ p ∈ G := by
  rw [filterObject, valG_GName ℙ hone, ZFSet.mem_sep]

/-- The real on coordinate `α`, defined directly from an internal filter
 object rather than from a ground name of the real. -/
noncomputable def coordinateRealSet (g α : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun n => ∃ p : ZFSet.{u}, p ∈ g ∧
    ZFSet.pair (ZFSet.pair n α) (boolZ true) ∈ p) ZFSet.omega

@[simp] theorem mem_coordinateRealSet {g α n : ZFSet.{u}} :
    n ∈ coordinateRealSet g α ↔ n ∈ ZFSet.omega ∧ ∃ p : ZFSet.{u}, p ∈ g ∧
      ZFSet.pair (ZFSet.pair n α) (boolZ true) ∈ p := ZFSet.mem_sep

/-- Unary formula for a natural belonging to a coordinate real.  Parameters
 are `g,α,true`; bounded variables are `n,p,c`. -/
def coordinateRealMemberBody : setLanguage.BoundedFormula (Fin 3) 3 :=
  SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 0) ⊓
    (Architecture.pairMem (SetFormula.bvar 2) (SetFormula.param 2)
      (SetFormula.bvar 1) ⊓
      SetFormula.isKPair (SetFormula.bvar 2) (SetFormula.bvar 0)
        (SetFormula.param 1))

def coordinateRealMemberFormula : setLanguage.BoundedFormula (Fin 3) 1 :=
  coordinateRealMemberBody.ex.ex

theorem unaryRealize_coordinateRealMemberFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 3 → C) (n : C) :
    UnaryRealize C coordinateRealMemberFormula params n ↔
      ∃ p c : C, p.1 ∈ (params 0).1 ∧
        ZFSet.pair c.1 (params 2).1 ∈ p.1 ∧
        c.1 = ZFSet.pair n.1 (params 1).1 := by
  let _ := carrierStructure C
  change (coordinateRealMemberFormula.Realize params ![n] ↔ _)
  simp [coordinateRealMemberFormula, coordinateRealMemberBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]

/-- Every coordinate real is internal to any model containing the filter
 object and its coordinate. -/
theorem coordinateRealSet_mem {N : ZFCTransModel.{u}} {g α : ZFSet.{u}}
    (hg : g ∈ N.carrier) (hα : α ∈ N.carrier) : coordinateRealSet g α ∈ N.carrier := by
  have htrue : boolZ.{u} true ∈ N.carrier :=
    N.transitive N.omega_mem (natZ_mem_omega 1)
  let params : Fin 3 → N.carrier := ![⟨g, hg⟩, ⟨α, hα⟩, ⟨boolZ true, htrue⟩]
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize N.omega_mem _
    coordinateRealMemberFormula params
  intro n _hn
  rw [unaryRealize_coordinateRealMemberFormula N.transitive N.pair_mem]
  constructor
  · rintro ⟨p, c, hpg, hbit, hc⟩
    exact ⟨p.1, by simpa [params] using hpg,
      by simpa [params, hc] using hbit⟩
  · rintro ⟨p, hpg, hbit⟩
    have hp : p ∈ N.carrier := N.transitive hg hpg
    have hc : ZFSet.pair n.1 α ∈ N.carrier := kuratowskiPair_mem N n.2 hα
    exact ⟨⟨p, hp⟩, ⟨ZFSet.pair n.1 α, hc⟩, hpg, hbit, rfl⟩

/-- The internally defined real agrees with the Boolean real read from the
 external generic filter. -/
theorem coordinateRealSet_filterObject_eq {M : ZFCTransModel.{u}} {a α : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (cohenAddForcingPosetOfMem M a hP hGraph) G) :
    coordinateRealSet (filterObject (cohenAddForcingPosetOfMem M a hP hGraph) G) α =
      boolReal.{u} (coordinateReal G α) := by
  classical
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hzω, p, hpg, hpbit⟩ := mem_coordinateRealSet.mp hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hzω
    apply (natZ_mem_boolReal _ _).mpr
    unfold coordinateReal
    rw [if_pos]
    exact ⟨p, (mem_filterObject_iff _ hG.one_mem).mp hpg |>.2, hpbit⟩
  · intro hz
    obtain ⟨n, hn, rfl⟩ := mem_realSet.mp hz
    have hc : coordinateReal G α n = true := hn
    have hex : ∃ p : ZFSet.{u}, p ∈ G ∧
        ZFSet.pair (ZFSet.pair (natZ n) α) (boolZ true) ∈ p := by
      by_contra h
      rw [coordinateReal, if_neg h] at hc
      exact Bool.noConfusion hc
    obtain ⟨p, hpG, hpbit⟩ := hex
    apply mem_coordinateRealSet.mpr
    refine ⟨natZ_mem_omega n, p, ?_, hpbit⟩
    exact (mem_filterObject_iff _ hG.one_mem).mpr ⟨hG.subset hpG, hpG⟩

end ZFCCohenLevy.Coordinates

namespace ZFCCohenLevy.Coordinates

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

universe u

/-- Formula identifying the real on the input coordinate.  Parameters are
 `g,true,ω`; the bounded variables are `α,y`. -/
def coordinateRealSetDefFormula : setLanguage.BoundedFormula (Fin 3) 2 :=
  ((SetFormula.mem (SetFormula.bvar 2) (SetFormula.bvar 1)).iff
    (SetFormula.mem (SetFormula.bvar 2) (SetFormula.param 2) ⊓
      (SetFormula.mem (SetFormula.bvar 3) (SetFormula.param 0) ⊓
        (Architecture.pairMem (SetFormula.bvar 4) (SetFormula.param 1)
          (SetFormula.bvar 3) ⊓
          SetFormula.isKPair (SetFormula.bvar 4) (SetFormula.bvar 2)
            (SetFormula.bvar 0))).ex.ex)).all

theorem binaryRealize_coordinateRealSetDefFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 3 → C) (α y : C) :
    BinaryRealize C coordinateRealSetDefFormula params α y ↔
      ∀ n : C, n.1 ∈ y.1 ↔ n.1 ∈ (params 2).1 ∧
        ∃ p c : C, p.1 ∈ (params 0).1 ∧
          ZFSet.pair c.1 (params 1).1 ∈ p.1 ∧
          c.1 = ZFSet.pair n.1 α.1 := by
  let _ := carrierStructure C
  change (coordinateRealSetDefFormula.Realize params ![α, y] ↔ _)
  simp [coordinateRealSetDefFormula,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]

/-- The formula is functional and picks exactly `coordinateRealSet g α`. -/
theorem coordinateRealSetDef_iff {N : ZFCTransModel.{u}} {g α y : ZFSet.{u}}
    (hg : g ∈ N.carrier) (hα : α ∈ N.carrier) (hy : y ∈ N.carrier) :
    let params : Fin 3 → N.carrier :=
      ![⟨g, hg⟩, ⟨boolZ true, N.transitive N.omega_mem (natZ_mem_omega 1)⟩,
        ⟨ZFSet.omega, N.omega_mem⟩]
    BinaryRealize N.carrier coordinateRealSetDefFormula params
      ⟨α, hα⟩ ⟨y, hy⟩ ↔ y = coordinateRealSet g α := by
  intro params
  rw [binaryRealize_coordinateRealSetDefFormula N.transitive N.pair_mem]
  constructor
  · intro h
    apply ZFSet.ext
    intro n
    constructor
    · intro hn
      have hnN : n ∈ N.carrier := N.transitive hy hn
      obtain ⟨hnω, p, c, hpg, hbit, hc⟩ := (h ⟨n, hnN⟩).mp hn
      apply mem_coordinateRealSet.mpr
      refine ⟨by simpa [params] using hnω, p.1, by simpa [params] using hpg, ?_⟩
      simpa [params, hc] using hbit
    · intro hn
      obtain ⟨hnω, p, hpg, hbit⟩ := mem_coordinateRealSet.mp hn
      have hnN : n ∈ N.carrier := N.transitive N.omega_mem hnω
      apply (h ⟨n, hnN⟩).mpr
      have hpN : p ∈ N.carrier := N.transitive hg (by simpa [params] using hpg)
      have hcN : ZFSet.pair n α ∈ N.carrier := kuratowskiPair_mem N hnN hα
      refine ⟨by simpa [params] using hnω, ⟨p, hpN⟩,
        ⟨ZFSet.pair n α, hcN⟩, by simpa [params] using hpg, ?_, rfl⟩
      simpa [params] using hbit
  · intro heq n
    subst y
    constructor
    · intro hn
      obtain ⟨hnω, p, hpg, hbit⟩ := mem_coordinateRealSet.mp hn
      have hpN : p ∈ N.carrier := N.transitive hg (by simpa [params] using hpg)
      have hcN : ZFSet.pair n.1 α ∈ N.carrier := kuratowskiPair_mem N n.2 hα
      refine ⟨by simpa [params] using hnω, ⟨p, hpN⟩,
        ⟨ZFSet.pair n.1 α, hcN⟩, by simpa [params] using hpg, ?_, rfl⟩
      simpa [params] using hbit
    · rintro ⟨hnω, p, c, hpg, hbit, hc⟩
      apply mem_coordinateRealSet.mpr
      refine ⟨by simpa [params] using hnω, p.1, by simpa [params] using hpg, ?_⟩
      simpa [params, hc] using hbit

/-- Definable graph of all coordinate reals over `w`, constructed inside an
 arbitrary internal model containing `g` and `w`. -/
noncomputable def coordinateGraphInternal (N : ZFCTransModel.{u})
    {g w : ZFSet.{u}} (hg : g ∈ N.carrier) (hw : w ∈ N.carrier) : ZFSet.{u} :=
  CohenLevy.binaryGraph N coordinateRealSetDefFormula
    ![⟨g, hg⟩, ⟨boolZ true, N.transitive N.omega_mem (natZ_mem_omega 1)⟩,
      ⟨ZFSet.omega, N.omega_mem⟩] hw (powersetOmegaObj_mem N)

theorem coordinateGraphInternal_mem {N : ZFCTransModel.{u}}
    {g w : ZFSet.{u}} (hg : g ∈ N.carrier) (hw : w ∈ N.carrier) :
    coordinateGraphInternal N hg hw ∈ N.carrier :=
  CohenLevy.binaryGraph_mem N coordinateRealSetDefFormula _ hw (powersetOmegaObj_mem N)

theorem isInternalMap_coordinateGraphInternal {N : ZFCTransModel.{u}}
    {g w : ZFSet.{u}} (hg : g ∈ N.carrier) (hw : w ∈ N.carrier) :
    IsInternalMap N (coordinateGraphInternal N hg hw) w (powersetOmegaObj N) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro α y hα hrel
    have heq : y.1 = coordinateRealSet g α.1 :=
      (coordinateRealSetDef_iff hg α.2 y.2).mp hrel
    rw [heq]
    apply mem_powersetOmegaObj.mpr
    refine ⟨coordinateRealSet_mem hg α.2, ?_⟩
    intro n hn
    exact (mem_coordinateRealSet.mp hn).1
  · intro α hα
    have hreal : coordinateRealSet g α.1 ∈ N.carrier := coordinateRealSet_mem hg α.2
    refine ⟨⟨coordinateRealSet g α.1, hreal⟩, ?_, ?_⟩
    · exact (coordinateRealSetDef_iff hg α.2 hreal).mpr rfl
    · intro y hy
      apply Subtype.ext
      exact (coordinateRealSetDef_iff hg α.2 y.2).mp hy

/-- The coordinate graph is internally injective in the canonical Cohen
 extension, with no ground coordinate-name or family-name premise. -/
theorem internalInj_coordinateGraphInternal {M : ZFCTransModel.{u}} {a w : ZFSet.{u}}
    {hP : cohenAddCondSet a ∈ M.carrier} {hGraph : cohenAddLeGraph a ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (hN : NameClosed (cohenAddForcingPosetOfMem M a hP hGraph))
    (hG : IsMGenericFilter (cohenAddForcingPosetOfMem M a hP hGraph) G)
    (hw : w ∈ M.carrier)
    (hcoord : ∀ α ∈ w, ∀ n : ℕ, ZFSet.pair (natZ n) α ∈ a) :
    let E := ChoiceAssembly.pNameGenericExtension hN hG
    InternalInj E.toZFCTransModel w (powersetOmegaObj E.toZFCTransModel) := by
  let ℙ := cohenAddForcingPosetOfMem M a hP hGraph
  let E := ChoiceAssembly.pNameGenericExtension hN hG
  have hsub : M.carrier ⊆ E.toZFCTransModel.carrier := E.ext_toModel
  have hwN : w ∈ E.toZFCTransModel.carrier := hsub hw
  have hg : filterObject ℙ G ∈ E.toZFCTransModel.carrier := E.gName_mem_model
  let F := coordinateGraphInternal E.toZFCTransModel hg hwN
  have hmap : IsInternalMap E.toZFCTransModel F w
      (powersetOmegaObj E.toZFCTransModel) :=
    isInternalMap_coordinateGraphInternal hg hwN
  refine ⟨F, hmap, ?_⟩
  intro α₁ hα₁ α₂ hα₂ y hy₁ hy₂
  have hα₁M : α₁ ∈ M.carrier := M.transitive hw hα₁
  have hα₂M : α₂ ∈ M.carrier := M.transitive hw hα₂
  have hα₁N : α₁ ∈ E.toZFCTransModel.carrier := hsub hα₁M
  have hα₂N : α₂ ∈ E.toZFCTransModel.carrier := hsub hα₂M
  have hyN : y ∈ E.toZFCTransModel.carrier :=
    (mem_powersetOmegaObj.mp (hmap.mem_cod hy₁)).1
  have hrel₁ := (CohenLevy.pair_mem_binaryGraph E.toZFCTransModel
    coordinateRealSetDefFormula _ hwN (powersetOmegaObj_mem E.toZFCTransModel)
    ⟨α₁, hα₁N⟩ ⟨y, hyN⟩).mp hy₁
  have hrel₂ := (CohenLevy.pair_mem_binaryGraph E.toZFCTransModel
    coordinateRealSetDefFormula _ hwN (powersetOmegaObj_mem E.toZFCTransModel)
    ⟨α₂, hα₂N⟩ ⟨y, hyN⟩).mp hy₂
  have heq₁ : y = coordinateRealSet (filterObject ℙ G) α₁ :=
    (coordinateRealSetDef_iff hg hα₁N hyN).mp hrel₁.2.2
  have heq₂ : y = coordinateRealSet (filterObject ℙ G) α₂ :=
    (coordinateRealSetDef_iff hg hα₂N hyN).mp hrel₂.2.2
  by_contra hne
  apply boolReal_coordinateReal_ne_of_ne hG hα₁M hα₂M hne
    (hcoord α₁ hα₁) (hcoord α₂ hα₂)
  rw [← coordinateRealSet_filterObject_eq (α := α₁) hG,
    ← coordinateRealSet_filterObject_eq (α := α₂) hG]
  exact heq₁.symm.trans heq₂

#print axioms ZFCCohenLevy.Coordinates.internalInj_coordinateGraphInternal

end ZFCCohenLevy.Coordinates


set_option warningAsError true

namespace ZFCCohenLevy.Packaging

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

universe u

/-- Cohen packaging with the coordinate-real injection proved, rather than
 assumed.  Only the two internal cardinal-preservation conclusions remain as
 combinatorial inputs. -/
theorem cohenOmegaTwo_forcingExtends_not_CH {M : ZFCTransModel.{u}}
    {w₁ w₂ : ZFSet.{u}} {G : Set ZFSet.{u}} (h₂ : IsInternalOmega2 M w₁ w₂)
    (hN : NameClosed (cohenOmegaTwoForcingPoset M h₂.ordinal.1))
    (hG : IsMGenericFilter (cohenOmegaTwoForcingPoset M h₂.ordinal.1) G)
    (hpres₁ : ¬ InternalInj
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₁ ZFSet.omega)
    (hpres₂ : ¬ InternalInj
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₂ w₁) :
    ForcingExtends M (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel ∧
      IsInternalOmega2 (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₁ w₂ ∧
      ¬ CH_internal (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel := by
  let a := ZFSet.prod ZFSet.omega w₂
  have ha : a ∈ M.carrier := prod_mem M M.omega_mem h₂.ordinal.1
  have hP : cohenAddCondSet a ∈ M.carrier := cohenAddCondSet_mem M ha
  have hGraph : cohenAddLeGraph a ∈ M.carrier := cohenAddLeGraph_mem M ha
  have hN' : NameClosed (cohenAddForcingPosetOfMem M a hP hGraph) := hN
  have hG' : IsMGenericFilter (cohenAddForcingPosetOfMem M a hP hGraph) G := hG
  have hlarge : InternalInj
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₂
      (powersetOmegaObj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel) := by
    apply Coordinates.internalInj_coordinateGraphInternal hN' hG' h₂.ordinal.1
    intro α hα n
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_omega n, hα⟩
  exact canonical_cohen_forcingExtends_not_CH hN hG h₂ hpres₁ hpres₂ hlarge

/-- Existential packaged Cohen extension over a countable ground model.  The
 generic filter is produced by Rasiowa--Sikorski; the coordinate injection is
 again proved by `internalInj_coordinateGraphInternal`. -/
theorem exists_cohenOmegaTwo_forcingExtends_not_CH {M : ZFCTransModel.{u}}
    {w₁ w₂ : ZFSet.{u}} (hM : M.carrier.Countable) (h₂ : IsInternalOmega2 M w₁ w₂)
    (hN : NameClosed (cohenOmegaTwoForcingPoset M h₂.ordinal.1))
    (hpres : ∀ G : Set ZFSet.{u},
      ∀ hG : IsMGenericFilter (cohenOmegaTwoForcingPoset M h₂.ordinal.1) G,
        (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
          w₁ ZFSet.omega) ∧
        (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
          w₂ w₁)) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧
      IsInternalOmega2 N w₁ w₂ ∧ ¬ CH_internal N := by
  obtain ⟨G, hG⟩ := exists_mGenericFilter_of_countable_carrier hM
    (cohenOmegaTwoForcingPoset M h₂.ordinal.1)
  obtain ⟨hpres₁, hpres₂⟩ := hpres G hG
  exact ⟨_, cohenOmegaTwo_forcingExtends_not_CH h₂ hN hG hpres₁ hpres₂⟩

#print axioms ZFCCohenLevy.Packaging.cohenOmegaTwo_forcingExtends_not_CH
#print axioms ZFCCohenLevy.Packaging.exists_cohenOmegaTwo_forcingExtends_not_CH

end ZFCCohenLevy.Packaging


/-! ## Unbounded name recursion, trivial reflexivity and iteration interface -/


set_option warningAsError true

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open InternalNames.SetFormula (allMem exMem isTransitive subset)

universe u

/-- Least transitive closure, with arbitrary terms. -/
def minTC {α : Type} {n : ℕ} (x A : Term α n) : setLanguage.BoundedFormula α n :=
  mem x A ⊓ (isTransitive A ⊓
    (((isTransitive (newVar n) ⊓ mem (lift x) (newVar n)).imp
      (subset (lift A) (newVar n)))).all)

/-- Every entry of a graph is an ordered pair. -/
def entriesShape {α : Type} {n : ℕ} (F : Term α n) : setLanguage.BoundedFormula α n :=
  allMem F ((isKPair (lift (lift (newVar n))) (lift (newVar (n + 1)))
    (newVar (n + 2))).ex.ex)

/-- A graph has at most one value at each node. -/
def functional {α : Type} {n : ℕ} (F : Term α n) : setLanguage.BoundedFormula α n :=
  (((pairMem (lift (lift (newVar n))) (lift (newVar (n + 1)))
        (lift (lift (lift F))) ⊓
      pairMem (lift (lift (newVar n))) (newVar (n + 2))
        (lift (lift (lift F)))).imp
    (eq (lift (newVar (n + 1))) (newVar (n + 2)))).all.all.all)

/-- The domain of `F` is exactly `A`. -/
def domainExact {α : Type} {n : ℕ} (A F : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift A)).iff
    ((pairMem (lift (newVar n)) (newVar (n + 1)) (lift (lift F))).ex)).all

/-- Every value satisfies the canonical-name recursion equation. -/
def recursive {α : Type} {n : ℕ} (o F : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((pairMem (lift (newVar n)) (newVar (n + 1)) (lift (lift F))).imp
    (ChoiceCheck.CheckRecursion.SetFormula.entries
      (lift (newVar n)) (lift (lift F)) (newVar (n + 1)) (lift (lift o)))).all.all

/-- A total functional graph on `A` satisfying the `checkName` recursion. -/
def goodGraph {α : Type} {n : ℕ} (A o F : Term α n) :
    setLanguage.BoundedFormula α n :=
  entriesShape F ⊓ (functional F ⊓ (domainExact A F ⊓ recursive o F))

/-- `F` is a total recursive canonical-name graph on `TC(x)`. -/
def graphFormula {α : Type} {n : ℕ} (o x F : Term α n) :
    setLanguage.BoundedFormula α n :=
  (minTC (lift x) (newVar n) ⊓
    goodGraph (newVar n) (lift o) (lift F)).ex

/-- `c` is the value of the canonical-name graph at `x`. -/
def valueFormula {α : Type} {n : ℕ} (o x c : Term α n) :
    setLanguage.BoundedFormula α n :=
  (graphFormula (lift o) (lift x) (newVar n) ⊓
    pairMem (lift x) (lift c) (newVar n)).ex

/-- Semantic form of `goodGraph`. -/
def GoodGraph (C : Set ZFSet.{u}) (A o F : ZFSet.{u}) : Prop :=
  (∀ z : C, z.1 ∈ F → ∃ x y : C, z.1 = ZFSet.pair x.1 y.1) ∧
  (∀ x y z : C, ZFSet.pair x.1 y.1 ∈ F → ZFSet.pair x.1 z.1 ∈ F → y = z) ∧
  (∀ x : C, x.1 ∈ A ↔ ∃ y : C, ZFSet.pair x.1 y.1 ∈ F) ∧
  (∀ x y : C, ZFSet.pair x.1 y.1 ∈ F →
    ChoiceCheck.CheckRecursion.EntriesOn C x.1 F y.1 o)

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_minTC
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (x A : Term α n) :
    (minTC x A).Realize v xs ↔
      (x.realize (Sum.elim v xs)).1 ∈ (A.realize (Sum.elim v xs)).1 ∧
        (A.realize (Sum.elim v xs)).1.IsTransitive ∧
        ∀ S : C, S.1.IsTransitive → (x.realize (Sum.elim v xs)).1 ∈ S.1 →
          (A.realize (Sum.elim v xs)).1 ⊆ S.1 := by
  simp [minTC, InternalNames.realize_isTransitive_of_mem htrans,
    InternalNames.realize_subset_of_mem htrans]

theorem realize_entriesShape
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (F : Term α n) :
    (entriesShape F).Realize v xs ↔
      ∀ z : C, z.1 ∈ (F.realize (Sum.elim v xs)).1 →
        ∃ x y : C, z.1 = ZFSet.pair x.1 y.1 := by
  simp [entriesShape, allMem,
    realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair)]

theorem realize_functional
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (F : Term α n) :
    (functional F).Realize v xs ↔
      ∀ x y z : C, ZFSet.pair x.1 y.1 ∈ (F.realize (Sum.elim v xs)).1 →
        ZFSet.pair x.1 z.1 ∈ (F.realize (Sum.elim v xs)).1 → y = z := by
  simp [functional, realize_pairMem htrans hpair]

theorem realize_domainExact
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (A F : Term α n) :
    (domainExact A F).Realize v xs ↔
      ∀ x : C, x.1 ∈ (A.realize (Sum.elim v xs)).1 ↔
        ∃ y : C, ZFSet.pair x.1 y.1 ∈ (F.realize (Sum.elim v xs)).1 := by
  simp [domainExact, realize_pairMem htrans hpair]

theorem realize_recursive
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (o F : Term α n) :
    (recursive o F).Realize v xs ↔
      ∀ x y : C, ZFSet.pair x.1 y.1 ∈ (F.realize (Sum.elim v xs)).1 →
        ChoiceCheck.CheckRecursion.EntriesOn C x.1 (F.realize (Sum.elim v xs)).1
          y.1 (o.realize (Sum.elim v xs)).1 := by
  simp [recursive, realize_pairMem htrans hpair,
    ChoiceCheck.CheckRecursion.realize_entries htrans hpair]

theorem realize_goodGraph
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (A o F : Term α n) :
    (goodGraph A o F).Realize v xs ↔
      GoodGraph C (A.realize (Sum.elim v xs)).1 (o.realize (Sum.elim v xs)).1
        (F.realize (Sum.elim v xs)).1 := by
  simp [goodGraph, GoodGraph, realize_entriesShape htrans hpair,
    realize_functional htrans hpair, realize_domainExact htrans hpair,
    realize_recursive htrans hpair]

theorem realize_graphFormula
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (o x F : Term α n) :
    (graphFormula o x F).Realize v xs ↔
      ∃ A : C,
        ((x.realize (Sum.elim v xs)).1 ∈ A.1 ∧ A.1.IsTransitive ∧
          ∀ S : C, S.1.IsTransitive → (x.realize (Sum.elim v xs)).1 ∈ S.1 → A.1 ⊆ S.1) ∧
        GoodGraph C A.1 (o.realize (Sum.elim v xs)).1
          (F.realize (Sum.elim v xs)).1 := by
  simp [graphFormula, realize_minTC htrans, realize_goodGraph htrans hpair]

theorem realize_valueFormula
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (o x c : Term α n) :
    (valueFormula o x c).Realize v xs ↔
      ∃ F : C,
        (∃ A : C,
          ((x.realize (Sum.elim v xs)).1 ∈ A.1 ∧ A.1.IsTransitive ∧
            ∀ S : C, S.1.IsTransitive → (x.realize (Sum.elim v xs)).1 ∈ S.1 → A.1 ⊆ S.1) ∧
          GoodGraph C A.1 (o.realize (Sum.elim v xs)).1 F.1) ∧
        ZFSet.pair (x.realize (Sum.elim v xs)).1 (c.realize (Sum.elim v xs)).1 ∈ F.1 := by
  simp [valueFormula, realize_graphFormula htrans hpair, realize_pairMem htrans hpair]

end Semantics

end ZFCCohenLevy.UnboundedRecursion

namespace ZFCCohenLevy.UnboundedRecursion

open ZFCForcingHL

section GoodGraph

variable (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)

/-- Recursive graphs agree at every node lying in both their transitive domains. -/
theorem goodGraph_value_unique {A B F G o : ZFSet.{u}}
    (hA : A.IsTransitive) (hB : B.IsTransitive)
    (hF : GoodGraph M.carrier A o F) (hG : GoodGraph M.carrier B o G) :
    ∀ x : ZFSet.{u}, x ∈ M.carrier → x ∈ A → x ∈ B →
      ∀ y z : M.carrier, ZFSet.pair x y.1 ∈ F → ZFSet.pair x z.1 ∈ G → y = z := by
  intro x
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hxM hxA hxB y z hyF hzG
    apply Subtype.ext
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      obtain ⟨w, hwx, v, hvF, rfl⟩ :=
        (hF.2.2.2 ⟨x, hxM⟩ y hyF).1 ⟨t, M.transitive y.2 ht⟩ ht
      have hwA : w.1 ∈ A := hA.mem_trans hwx hxA
      have hwB : w.1 ∈ B := hB.mem_trans hwx hxB
      obtain ⟨u, huG⟩ := (hG.2.2.1 w).mp hwB
      have huv : v = u := ih w.1 (ZFSet.rank_lt_of_mem hwx) w.2 hwA hwB v u hvF huG
      have htG := (hG.2.2.2 ⟨x, hxM⟩ z hzG).2 w hwx u huG
      simpa [huv] using htG
    · intro ht
      obtain ⟨w, hwx, v, hvG, rfl⟩ :=
        (hG.2.2.2 ⟨x, hxM⟩ z hzG).1 ⟨t, M.transitive z.2 ht⟩ ht
      have hwA : w.1 ∈ A := hA.mem_trans hwx hxA
      have hwB : w.1 ∈ B := hB.mem_trans hwx hxB
      obtain ⟨u, huF⟩ := (hF.2.2.1 w).mp hwA
      have huv : u = v := ih w.1 (ZFSet.rank_lt_of_mem hwx) w.2 hwA hwB u v huF hvG
      have htF := (hF.2.2.2 ⟨x, hxM⟩ y hyF).2 w hwx u huF
      simpa [huv] using htF

/-- Two total recursive graphs on the same transitive domain are equal. -/
theorem goodGraph_eq {A F G o : ZFSet.{u}} (hFM : F ∈ M.carrier)
    (hGM : G ∈ M.carrier) (hA : A.IsTransitive)
    (hF : GoodGraph M.carrier A o F) (hG : GoodGraph M.carrier A o G) : F = G := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := hF.1 ⟨z, M.transitive hFM hz⟩ hz
    have hxA : x.1 ∈ A := (hF.2.2.1 x).mpr ⟨y, hz⟩
    obtain ⟨w, hwG⟩ := (hG.2.2.1 x).mp hxA
    have hyw : y = w := goodGraph_value_unique M hA hA hF hG x.1 x.2 hxA hxA y w hz hwG
    rwa [← hyw] at hwG
  · intro hz
    obtain ⟨x, y, rfl⟩ := hG.1 ⟨z, M.transitive hGM hz⟩ hz
    have hxA : x.1 ∈ A := (hG.2.2.1 x).mpr ⟨y, hz⟩
    obtain ⟨w, hwF⟩ := (hF.2.2.1 x).mp hxA
    have hyw : y = w := goodGraph_value_unique M hA hA hG hF x.1 x.2 hxA hxA y w hz hwF
    rwa [← hyw] at hwF

/-- A total recursive graph really computes `checkName`. -/
theorem pair_checkName_mem_of_goodGraph {A F : ZFSet.{u}} (hFM : F ∈ M.carrier)
    (hA : A.IsTransitive) (hF : GoodGraph M.carrier A ℙ.one F) :
    ∀ x : ZFSet.{u}, x ∈ M.carrier → x ∈ A →
      ZFSet.pair x (checkName ℙ x) ∈ F := by
  intro x
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hxM hxA
    obtain ⟨y, hyF⟩ := (hF.2.2.1 ⟨x, hxM⟩).mp hxA
    have hyM : y.1 ∈ M.carrier := (mem_carrier_of_pair_mem hFM hyF).2
    have hy_eq : y.1 = checkName ℙ x := by
      apply ZFSet.ext
      intro t
      constructor
      · intro ht
        obtain ⟨w, hwx, v, hvF, htv⟩ :=
          (hF.2.2.2 ⟨x, hxM⟩ ⟨y.1, hyM⟩ hyF).1 ⟨t, M.transitive hyM ht⟩ ht
        have hwA : w.1 ∈ A := hA.mem_trans hwx hxA
        have hwcheck := ih w.1 (ZFSet.rank_lt_of_mem hwx) w.2 hwA
        have hvc : v.1 = checkName ℙ w.1 := by
          have heq := hF.2.1 w v ⟨checkName ℙ w.1,
            (mem_carrier_of_pair_mem hFM hwcheck).2⟩ hvF hwcheck
          exact congrArg Subtype.val heq
        change t = ZFSet.pair v.1 ℙ.one at htv
        rw [htv, hvc]
        exact mem_checkName.mpr ⟨w.1, hwx, rfl⟩
      · intro ht
        obtain ⟨w, hwx, htw⟩ := mem_checkName.mp ht
        have hwM : w ∈ M.carrier := M.transitive hxM hwx
        have hwA : w ∈ A := hA.mem_trans hwx hxA
        have hwcheck := ih w (ZFSet.rank_lt_of_mem hwx) hwM hwA
        have hcM : checkName ℙ w ∈ M.carrier :=
          (mem_carrier_of_pair_mem hFM hwcheck).2
        rw [htw]
        exact (hF.2.2.2 ⟨x, hxM⟩ ⟨y.1, hyM⟩ hyF).2
          ⟨w, hwM⟩ hwx ⟨checkName ℙ w, hcM⟩ hwcheck
    rwa [hy_eq] at hyF

end GoodGraph

end ZFCCohenLevy.UnboundedRecursion

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

section TransitiveClosure

variable (M : ZFCTransModel.{u})

/-- The full specification of the chosen least transitive closure. -/
theorem internalTransitiveClosure_spec (x : ZFSet.{u}) (hx : x ∈ M.carrier) :
    x ∈ InternalNames.internalTransitiveClosure M x hx ∧
      (InternalNames.internalTransitiveClosure M x hx).IsTransitive ∧
      ∀ S : M.carrier, S.1.IsTransitive → x ∈ S.1 →
        InternalNames.internalTransitiveClosure M x hx ⊆ S.1 :=
  Classical.choose_spec (InternalNames.exists_minTransitiveClosure M x hx)

/-- Exact membership in the least transitive closure. -/
theorem mem_internalTransitiveClosure_iff (x : ZFSet.{u}) (hx : x ∈ M.carrier)
    {z : ZFSet.{u}} :
    z ∈ InternalNames.internalTransitiveClosure M x hx ↔
      z = x ∨ ∃ w : ZFSet.{u}, ∃ hw : w ∈ x,
        z ∈ InternalNames.internalTransitiveClosure M w (M.transitive hx hw) := by
  let A : M.carrier := ⟨InternalNames.internalTransitiveClosure M x hx,
    InternalNames.internalTransitiveClosure_carrier M x hx⟩
  have hA := internalTransitiveClosure_spec M x hx
  constructor
  · intro hzA
    have hfun : ∀ y : M.carrier, y.1 ∈ x → ∃! T : M.carrier,
        BinaryRealize M.carrier InternalNames.SetFormula.minTransitiveClosure
          (fun i => Fin.elim0 i) y T := by
      intro y _hy
      obtain ⟨T, hT⟩ := InternalNames.exists_minTransitiveClosure M y.1 y.2
      refine ⟨T, (InternalNames.binaryRealize_minTransitiveClosure M y T).mpr hT, ?_⟩
      intro S hS
      have hS' := (InternalNames.binaryRealize_minTransitiveClosure M y S).mp hS
      apply Subtype.ext
      exact subset_antisymm (hS'.2.2 T hT.2.1 hT.1) (hT.2.2 S hS'.2.1 hS'.1)
    obtain ⟨b, hb, hspec⟩ := M.replacement InternalNames.SetFormula.minTransitiveClosure
      (fun i => Fin.elim0 i) hx hfun
    let S : ZFSet.{u} := ({x} : ZFSet.{u}) ∪ b.sUnion
    have hSM : S ∈ M.carrier :=
      union_pair_mem M (singleton_mem M hx) (M.union_mem hb)
    have hxS : x ∈ S := by simp [S]
    have hStrans : S.IsTransitive := by
      intro y hy z hz
      rw [show S = ({x} : ZFSet.{u}) ∪ b.sUnion from rfl, ZFSet.mem_union] at hy ⊢
      rcases hy with hy | hy
      · have hyx : y = x := by simpa using hy
        subst y
        obtain ⟨U, hU, _⟩ := hfun ⟨z, M.transitive hx hz⟩ hz
        have hU' := (InternalNames.binaryRealize_minTransitiveClosure M ⟨z, M.transitive hx hz⟩ U).mp hU
        have hUb : U.1 ∈ b := (hspec U).mpr ⟨⟨z, M.transitive hx hz⟩, hz, hU⟩
        exact Or.inr (ZFSet.mem_sUnion.mpr ⟨U.1, hUb, hU'.1⟩)
      · obtain ⟨U, hUb, hyU⟩ := ZFSet.mem_sUnion.mp hy
        have hUM : U ∈ M.carrier := M.transitive hb hUb
        obtain ⟨w, hwx, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
        have hU' := (InternalNames.binaryRealize_minTransitiveClosure M w ⟨U, hUM⟩).mp hwU
        exact Or.inr (ZFSet.mem_sUnion.mpr ⟨U, hUb, hU'.2.1 y hyU hz⟩)
    have hAS : A.1 ⊆ S := hA.2.2 ⟨S, hSM⟩ hStrans hxS
    have hzS := hAS hzA
    rw [show S = ({x} : ZFSet.{u}) ∪ b.sUnion from rfl, ZFSet.mem_union] at hzS
    rcases hzS with hzx | hzU
    · exact Or.inl (by simpa using hzx)
    · obtain ⟨U, hUb, hzU⟩ := ZFSet.mem_sUnion.mp hzU
      have hUM : U ∈ M.carrier := M.transitive hb hUb
      obtain ⟨w, hwx, hwU⟩ := (hspec ⟨U, hUM⟩).mp hUb
      have hU' := (InternalNames.binaryRealize_minTransitiveClosure M w ⟨U, hUM⟩).mp hwU
      let T : M.carrier := ⟨InternalNames.internalTransitiveClosure M w.1 (M.transitive hx hwx),
        InternalNames.internalTransitiveClosure_carrier M w.1 (M.transitive hx hwx)⟩
      have hT := internalTransitiveClosure_spec M w.1 (M.transitive hx hwx)
      have hUT : U = T.1 := subset_antisymm
        (hU'.2.2 T hT.2.1 hT.1) (hT.2.2 ⟨U, hUM⟩ hU'.2.1 hU'.1)
      change U = InternalNames.internalTransitiveClosure M w.1 (M.transitive hx hwx) at hUT
      exact Or.inr ⟨w.1, hwx, hUT ▸ hzU⟩
  · rintro (rfl | ⟨w, hwx, hzw⟩)
    · exact hA.1
    · have hwM : w ∈ M.carrier := M.transitive hx hwx
      have hwA : w ∈ A.1 := hA.2.1.mem_trans hwx hA.1
      exact InternalNames.internalTransitiveClosure_min M w hwM A hA.2.1 hwA hzw

/-- Every proper member of `TC(x)` has strictly smaller rank than `x`. -/
theorem rank_lt_of_mem_internalTransitiveClosure_ne (x : ZFSet.{u}) :
    ∀ hx : x ∈ M.carrier, ∀ z : ZFSet.{u},
      z ∈ InternalNames.internalTransitiveClosure M x hx → z ≠ x →
      ZFSet.rank z < ZFSet.rank x := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hx z hzA hzx
    obtain rfl | ⟨w, hwx, hzw⟩ := (mem_internalTransitiveClosure_iff M x hx).mp hzA
    · exact False.elim (hzx rfl)
    · by_cases hzw' : z = w
      · subst z
        exact ZFSet.rank_lt_of_mem hwx
      · exact (ih w (ZFSet.rank_lt_of_mem hwx) (M.transitive hx hwx) z hzw hzw').trans
          (ZFSet.rank_lt_of_mem hwx)

/-- The internal set of proper descendants in `TC(x)`. -/
noncomputable def properTC (x : ZFSet.{u}) (hx : x ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun z => z ≠ x) (InternalNames.internalTransitiveClosure M x hx)

theorem properTC_mem (x : ZFSet.{u}) (hx : x ∈ M.carrier) : properTC M x hx ∈ M.carrier := by
  let φ : setLanguage.BoundedFormula (Fin 1) 1 := (eq (bvar 0) (param 0)).not
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (InternalNames.internalTransitiveClosure_carrier M x hx) (fun z => z ≠ x) φ
    ![⟨x, hx⟩]
  intro z _hz
  simp [φ, UnaryRealize, Subtype.ext_iff]

@[simp] theorem mem_properTC {x : ZFSet.{u}} {hx : x ∈ M.carrier} {z : ZFSet.{u}} :
    z ∈ properTC M x hx ↔
      z ∈ InternalNames.internalTransitiveClosure M x hx ∧ z ≠ x := by
  rw [properTC, ZFSet.mem_sep]

end TransitiveClosure

end ZFCCohenLevy.UnboundedRecursion

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

section GraphFormula

variable (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)

/-- Binary form used by Replacement. -/
def graphBF : setLanguage.BoundedFormula (Fin 1) 2 :=
  graphFormula (param 0) (bvar 0) (bvar 1)

/-- Binary form for the value of the canonical-name graph. -/
def valueBF : setLanguage.BoundedFormula (Fin 1) 2 :=
  valueFormula (param 0) (bvar 0) (bvar 1)

theorem binaryRealize_graphBF (x F : M.carrier) :
    BinaryRealize M.carrier (graphBF) ![⟨ℙ.one, ℙ.one_mem_carrier⟩] x F ↔
      ∃ A : M.carrier,
        (x.1 ∈ A.1 ∧ A.1.IsTransitive ∧
          ∀ S : M.carrier, S.1.IsTransitive → x.1 ∈ S.1 → A.1 ⊆ S.1) ∧
        GoodGraph M.carrier A.1 ℙ.one F.1 := by
  simpa [graphBF, BinaryRealize] using
    (realize_graphFormula (C := M.carrier) M.transitive M.pair_mem
      (param 0) (bvar 0) (bvar 1)
      (v := ![⟨ℙ.one, ℙ.one_mem_carrier⟩]) (xs := ![x, F]))

theorem binaryRealize_valueBF (x c : M.carrier) :
    BinaryRealize M.carrier (valueBF) ![⟨ℙ.one, ℙ.one_mem_carrier⟩] x c ↔
      ∃ F : M.carrier,
        (∃ A : M.carrier,
          (x.1 ∈ A.1 ∧ A.1.IsTransitive ∧
            ∀ S : M.carrier, S.1.IsTransitive → x.1 ∈ S.1 → A.1 ⊆ S.1) ∧
          GoodGraph M.carrier A.1 ℙ.one F.1) ∧
        ZFSet.pair x.1 c.1 ∈ F.1 := by
  simpa [valueBF, BinaryRealize] using
    (realize_valueFormula (C := M.carrier) M.transitive M.pair_mem
      (param 0) (bvar 0) (bvar 1)
      (v := ![⟨ℙ.one, ℙ.one_mem_carrier⟩]) (xs := ![x, c]))

theorem graphBF_unique {x F G : M.carrier}
    (hF : BinaryRealize M.carrier (graphBF)
      ![⟨ℙ.one, ℙ.one_mem_carrier⟩] x F)
    (hG : BinaryRealize M.carrier (graphBF)
      ![⟨ℙ.one, ℙ.one_mem_carrier⟩] x G) : F = G := by
  obtain ⟨A, hA, hFG⟩ := (binaryRealize_graphBF M ℙ x F).mp hF
  obtain ⟨B, hB, hGG⟩ := (binaryRealize_graphBF M ℙ x G).mp hG
  have hAB : A = B := by
    apply Subtype.ext
    exact subset_antisymm (hA.2.2 B hB.2.1 hB.1) (hB.2.2 A hA.2.1 hA.1)
  subst B
  apply Subtype.ext
  exact goodGraph_eq M F.2 G.2 hA.2.1 hFG hGG

/-- The output of the existing bounded recursion theorem is a `GoodGraph`. -/
theorem goodGraph_of_isFunc {A B F : ZFSet.{u}}
    (hAM : A ∈ M.carrier) (hBM : B ∈ M.carrier) (hFM : F ∈ M.carrier)
    (hA : A.IsTransitive) (hFfunc : ZFSet.IsFunc A B F)
    (hFcheck : ∀ x ∈ A, ZFSet.pair x (checkName ℙ x) ∈ F) :
    GoodGraph M.carrier A ℙ.one F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, hz⟩ := ZFSet.mem_prod.mp (hFfunc.1 hz)
    exact ⟨⟨x, M.transitive hAM hx⟩, ⟨y, M.transitive hBM hy⟩, hz⟩
  · intro x y z hxy hxz
    have hxA : x.1 ∈ A := (ZFSet.pair_mem_prod.mp (hFfunc.1 hxy)).1
    obtain ⟨w, _hw, huniq⟩ := hFfunc.2 x.1 hxA
    exact Subtype.ext ((huniq y.1 hxy).trans (huniq z.1 hxz).symm)
  · intro x
    constructor
    · intro hxA
      obtain ⟨y, hy, _huniq⟩ := hFfunc.2 x.1 hxA
      have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem hFM hy).2
      exact ⟨⟨y, hyM⟩, hy⟩
    · rintro ⟨y, hy⟩
      exact (ZFSet.pair_mem_prod.mp (hFfunc.1 hy)).1
  · intro x y hxy
    have hxA : x.1 ∈ A := (ZFSet.pair_mem_prod.mp (hFfunc.1 hxy)).1
    have hcheck := hFcheck x.1 hxA
    have hy_eq : y.1 = checkName ℙ x.1 := by
      obtain ⟨w, _hw, huniq⟩ := hFfunc.2 x.1 hxA
      exact (huniq y.1 hxy).trans (huniq (checkName ℙ x.1) hcheck).symm
    rw [hy_eq]
    constructor
    · intro t ht
      obtain ⟨w, hwx, htw⟩ := mem_checkName.mp ht
      have hwM : w ∈ M.carrier := M.transitive x.2 hwx
      have hwA : w ∈ A := hA.mem_trans hwx hxA
      have hwcheck := hFcheck w hwA
      have hcM : checkName ℙ w ∈ M.carrier := (mem_carrier_of_pair_mem hFM hwcheck).2
      exact ⟨⟨w, hwM⟩, hwx, ⟨checkName ℙ w, hcM⟩, hwcheck, htw⟩
    · intro w hwx v hvF
      have hwA : w.1 ∈ A := hA.mem_trans hwx hxA
      have hwcheck := hFcheck w.1 hwA
      have hvc : v.1 = checkName ℙ w.1 := by
        obtain ⟨u, _hu, huniq⟩ := hFfunc.2 w.1 hwA
        exact (huniq v.1 hvF).trans (huniq (checkName ℙ w.1) hwcheck).symm
      rw [hvc]
      exact mem_checkName.mpr ⟨w.1, hwx, rfl⟩

end GraphFormula

end ZFCCohenLevy.UnboundedRecursion

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula

section MainRecursion

variable (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)

/-- The second components of ordered pairs in `U` lie in two iterated unions. -/
theorem pair_right_mem_sUnion_sUnion {U w v : ZFSet.{u}}
    (h : ZFSet.pair w v ∈ U) : v ∈ U.sUnion.sUnion := by
  rw [ZFSet.mem_sUnion]
  refine ⟨{w, v}, ?_, by simp⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.pair w v, h, by simp [ZFSet.pair]⟩

/-- Internal recursive canonical-name graphs exist, and all canonical names are
internal, with no `NameClosed` hypothesis. -/
theorem checkName_mem_and_graphBF_exists (x : ZFSet.{u}) :
    ∀ hx : x ∈ M.carrier, checkName ℙ x ∈ M.carrier ∧
      ∃ F : M.carrier, BinaryRealize M.carrier graphBF
        ![⟨ℙ.one, ℙ.one_mem_carrier⟩] ⟨x, hx⟩ F := by
  induction x using wf_rankLt.induction with
  | h x ih =>
    intro hx
    let A : M.carrier := ⟨InternalNames.internalTransitiveClosure M x hx,
      InternalNames.internalTransitiveClosure_carrier M x hx⟩
    have hA := internalTransitiveClosure_spec M x hx
    let D : M.carrier := ⟨properTC M x hx, properTC_mem M x hx⟩
    have hproper {z : ZFSet.{u}} (hzA : z ∈ A.1) (hzx : z ≠ x) : z ∈ D.1 :=
      (mem_properTC (M := M) (x := x) (hx := hx) (z := z)).mpr ⟨hzA, hzx⟩
    have hmemTC_of_mem {w : ZFSet.{u}} (hwx : w ∈ x) : w ∈ A.1 :=
      hA.2.1.mem_trans hwx hA.1
    have hne_of_mem {w : ZFSet.{u}} (hwx : w ∈ x) : w ≠ x := by
      intro h
      subst w
      exact ZFSet.mem_irrefl x hwx
    have hDfun : ∀ z : M.carrier, z.1 ∈ D.1 → ∃! F : M.carrier,
        BinaryRealize M.carrier graphBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] z F := by
      intro z hzD
      have hzProper := (mem_properTC (M := M) (x := x) (hx := hx) (z := z.1)).mp hzD
      have hrank := rank_lt_of_mem_internalTransitiveClosure_ne M x hx z.1
        hzProper.1 hzProper.2
      obtain ⟨F, hF⟩ := (ih z.1 hrank z.2).2
      exact ⟨F, hF, fun G hG => graphBF_unique M ℙ hG hF⟩
    obtain ⟨G, hGM, hGspec⟩ := M.replacement graphBF
      ![⟨ℙ.one, ℙ.one_mem_carrier⟩] D.2 hDfun
    let U : M.carrier := ⟨G.sUnion, M.union_mem hGM⟩
    have hUcheck (z : M.carrier) (hzD : z.1 ∈ D.1) :
        ZFSet.pair z.1 (checkName ℙ z.1) ∈ U.1 := by
      have hzProper := (mem_properTC (M := M) (x := x) (hx := hx) (z := z.1)).mp hzD
      have hrank := rank_lt_of_mem_internalTransitiveClosure_ne M x hx z.1
        hzProper.1 hzProper.2
      obtain ⟨F, hF⟩ := (ih z.1 hrank z.2).2
      have hFG : F.1 ∈ G := (hGspec F).mpr ⟨z, hzD, hF⟩
      obtain ⟨B, hB, hGood⟩ := (binaryRealize_graphBF M ℙ z F).mp hF
      have hcheck := pair_checkName_mem_of_goodGraph M ℙ F.2 hB.2.1 hGood z.1 z.2 hB.1
      exact ZFSet.mem_sUnion.mpr ⟨F.1, hFG, hcheck⟩
    have hUfunctional : ∀ z v w : M.carrier,
        ZFSet.pair z.1 v.1 ∈ U.1 → ZFSet.pair z.1 w.1 ∈ U.1 → v = w := by
      intro z v w hv hw
      obtain ⟨F, hFG, hvF⟩ := ZFSet.mem_sUnion.mp hv
      have hFM : F ∈ M.carrier := M.transitive hGM hFG
      obtain ⟨a, haD, hFa⟩ := (hGspec ⟨F, hFM⟩).mp hFG
      obtain ⟨A', hA', hGoodF⟩ := (binaryRealize_graphBF M ℙ a ⟨F, hFM⟩).mp hFa
      obtain ⟨H, hHG, hwH⟩ := ZFSet.mem_sUnion.mp hw
      have hHM : H ∈ M.carrier := M.transitive hGM hHG
      obtain ⟨b, hbD, hGb⟩ := (hGspec ⟨H, hHM⟩).mp hHG
      obtain ⟨B', hB', hGoodH⟩ := (binaryRealize_graphBF M ℙ b ⟨H, hHM⟩).mp hGb
      have hzA : z.1 ∈ A'.1 := (hGoodF.2.2.1 z).mpr ⟨v, hvF⟩
      have hzB : z.1 ∈ B'.1 := (hGoodH.2.2.1 z).mpr ⟨w, hwH⟩
      exact goodGraph_value_unique M hA'.2.1 hB'.2.1 hGoodF hGoodH
        z.1 z.2 hzA hzB v w hvF hwH
    let B₀ : M.carrier := ⟨U.1.sUnion.sUnion, M.union_mem (M.union_mem U.2)⟩
    have hvalid : ChoiceCheck.CheckRecursion.ValidOn M.carrier A.1 B₀.1 x U.1 := by
      refine ⟨hA.1, ?_⟩
      intro w _hwx v hvU
      exact pair_right_mem_sUnion_sUnion hvU
    obtain ⟨y, _hyB, hsy⟩ := ChoiceCheck.CheckRecursion.step_total M A B₀
      ⟨ℙ.one, ℙ.one_mem_carrier⟩ ⟨x, hx⟩ U
    have hyE : ChoiceCheck.CheckRecursion.EntriesOn M.carrier x U.1 y.1 ℙ.one := by
      rw [ChoiceCheck.CheckRecursion.stepRealize_step] at hsy
      rcases hsy with ⟨_hv, hyE⟩ | ⟨hnv, _hye⟩
      · exact hyE
      · exact False.elim (hnv hvalid)
    have hy_eq : y.1 = checkName ℙ x := by
      apply ZFSet.ext
      intro t
      constructor
      · intro ht
        obtain ⟨w, hwx, v, hvU, rfl⟩ := hyE.1 ⟨t, M.transitive y.2 ht⟩ ht
        have hwM : w.1 ∈ M.carrier := w.2
        have hwD : w.1 ∈ D.1 := hproper (hmemTC_of_mem hwx) (hne_of_mem hwx)
        have hwcheck := hUcheck w hwD
        have hvc : v = ⟨checkName ℙ w.1, (mem_carrier_of_pair_mem U.2 hwcheck).2⟩ :=
          hUfunctional w v _ hvU hwcheck
        change ZFSet.pair v.1 ℙ.one ∈ checkName ℙ x
        rw [hvc]
        exact mem_checkName.mpr ⟨w.1, hwx, rfl⟩
      · intro ht
        obtain ⟨w, hwx, htw⟩ := mem_checkName.mp ht
        have hwM : w ∈ M.carrier := M.transitive hx hwx
        have hwD : w ∈ D.1 := hproper (hmemTC_of_mem hwx) (hne_of_mem hwx)
        have hwcheck := hUcheck ⟨w, hwM⟩ hwD
        have hcM : checkName ℙ w ∈ M.carrier := (mem_carrier_of_pair_mem U.2 hwcheck).2
        rw [htw]
        exact hyE.2 ⟨w, hwM⟩ hwx ⟨checkName ℙ w, hcM⟩ hwcheck
    let B₁ : M.carrier := ⟨B₀.1 ∪ ({y.1} : ZFSet.{u}),
      union_pair_mem M B₀.2 (singleton_mem M y.2)⟩
    have hcover : ∀ z ∈ A.1, checkName ℙ z ∈ B₁.1 := by
      intro z hzA
      by_cases hzx : z = x
      · subst z
        change checkName ℙ x ∈ B₀.1 ∪ ({y.1} : ZFSet.{u})
        rw [← hy_eq]
        simp
      · have hzM : z ∈ M.carrier := M.transitive A.2 hzA
        have hzD : z ∈ D.1 := hproper hzA hzx
        have hzU := hUcheck ⟨z, hzM⟩ hzD
        have hzB₀ : checkName ℙ z ∈ B₀.1 := pair_right_mem_sUnion_sUnion hzU
        change checkName ℙ z ∈ B₀.1 ∪ ({y.1} : ZFSet.{u})
        exact ZFSet.mem_union.mpr (Or.inl hzB₀)
    obtain ⟨F, hFM, hFfunc, hFcheck⟩ :=
      ChoiceCheck.CheckRecursion.exists_checkNameGraph_on M ℙ A B₁ hA.2.1 hcover
    refine ⟨M.transitive B₁.2 (hcover x hA.1), ⟨F, hFM⟩, ?_⟩
    apply (binaryRealize_graphBF M ℙ ⟨x, hx⟩ ⟨F, hFM⟩).mpr
    refine ⟨A, hA, goodGraph_of_isFunc M ℙ A.2
      (ChoiceCheck.CheckRecursion.stepCodomain M B₁
        ⟨ℙ.one, ℙ.one_mem_carrier⟩).2 hFM hA.2.1 hFfunc hFcheck⟩

end MainRecursion

end ZFCCohenLevy.UnboundedRecursion

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

section NameClosed

variable (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)

/-- Replacement entry for the generic-filter name. -/
def gNameEntryBF : setLanguage.BoundedFormula (Fin 1) 2 :=
  (valueFormula (lift (param 0)) (lift (bvar 0)) (newVar 2) ⊓
    isKPair (lift (bvar 1)) (newVar 2) (lift (bvar 0))).ex

theorem binaryRealize_gNameEntryBF (p z : M.carrier) :
    BinaryRealize M.carrier gNameEntryBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] p z ↔
      ∃ c : M.carrier,
        BinaryRealize M.carrier valueBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] p c ∧
        z.1 = ZFSet.pair c.1 p.1 := by
  simp [gNameEntryBF, valueBF, BinaryRealize,
    realize_valueFormula M.transitive M.pair_mem,
    realize_isKPair_carrier (C := M.carrier) (htrans := M.transitive) (hpair := M.pair_mem),
    SetFormula.lift, SetFormula.newVar, SetFormula.bvar, SetFormula.param]

theorem valueBF_unique {p c d : M.carrier}
    (hc : BinaryRealize M.carrier valueBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] p c)
    (hd : BinaryRealize M.carrier valueBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] p d) : c = d := by
  obtain ⟨F, ⟨A, hA, hF⟩, hcF⟩ := (binaryRealize_valueBF M ℙ p c).mp hc
  obtain ⟨H, ⟨B, hB, hH⟩, hdH⟩ := (binaryRealize_valueBF M ℙ p d).mp hd
  exact goodGraph_value_unique M hA.2.1 hB.2.1 hF hH p.1 p.2 hA.1 hB.1 c d hcF hdH

theorem valueBF_checkName (p : M.carrier) :
    BinaryRealize M.carrier valueBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] p
      ⟨checkName ℙ p.1, (checkName_mem_and_graphBF_exists M ℙ p.1 p.2).1⟩ := by
  obtain ⟨F, hF⟩ := (checkName_mem_and_graphBF_exists M ℙ p.1 p.2).2
  obtain ⟨A, hA, hGood⟩ := (binaryRealize_graphBF M ℙ p F).mp hF
  apply (binaryRealize_valueBF M ℙ p _).mpr
  exact ⟨F, ⟨A, hA, hGood⟩,
    pair_checkName_mem_of_goodGraph M ℙ F.2 hA.2.1 hGood p.1 p.2 hA.1⟩

/-- Every forcing poset on a transitive ZFC carrier has the required name closure. -/
theorem nameClosed (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M) : NameClosed ℙ where
  checkName_mem := fun hx => (checkName_mem_and_graphBF_exists M ℙ _ hx).1
  gName_mem := by
    have hfun : ∀ p : M.carrier, p.1 ∈ ℙ.P → ∃! z : M.carrier,
        BinaryRealize M.carrier gNameEntryBF ![⟨ℙ.one, ℙ.one_mem_carrier⟩] p z := by
      intro p _hpP
      let c : M.carrier := ⟨checkName ℙ p.1,
        (checkName_mem_and_graphBF_exists M ℙ p.1 p.2).1⟩
      let z : M.carrier := ⟨ZFSet.pair c.1 p.1, kuratowskiPair_mem M c.2 p.2⟩
      refine ⟨z, (binaryRealize_gNameEntryBF M ℙ p z).mpr
        ⟨c, valueBF_checkName M ℙ p, rfl⟩, ?_⟩
      intro w hw
      obtain ⟨d, hd, hwz⟩ := (binaryRealize_gNameEntryBF M ℙ p w).mp hw
      have hdc : d = c := valueBF_unique M ℙ hd (valueBF_checkName M ℙ p)
      apply Subtype.ext
      rw [hwz, hdc]
    obtain ⟨H, hHM, hspec⟩ := M.replacement gNameEntryBF
      ![⟨ℙ.one, ℙ.one_mem_carrier⟩] ℙ.P_mem hfun
    have hHG : H = GName ℙ := by
      apply ZFSet.ext
      intro z
      rw [mem_replacement_iff_ambient M.transitive hHM hspec, mem_GName]
      constructor
      · rintro ⟨hzM, p, hpP, hz⟩
        obtain ⟨c, hc, hzc⟩ := (binaryRealize_gNameEntryBF M ℙ p ⟨z, hzM⟩).mp hz
        have hcc : c = ⟨checkName ℙ p.1,
            (checkName_mem_and_graphBF_exists M ℙ p.1 p.2).1⟩ :=
          valueBF_unique M ℙ hc (valueBF_checkName M ℙ p)
        change z = ZFSet.pair c.1 p.1 at hzc
        exact ⟨p.1, hpP, by rw [hzc, hcc]⟩
      · rintro ⟨p, hpP, rfl⟩
        have hpM : p ∈ M.carrier := ℙ.mem_carrier hpP
        have hcM : checkName ℙ p ∈ M.carrier :=
          (checkName_mem_and_graphBF_exists M ℙ p hpM).1
        have hzM : ZFSet.pair (checkName ℙ p) p ∈ M.carrier :=
          kuratowskiPair_mem M hcM hpM
        refine ⟨hzM, ⟨⟨p, hpM⟩, hpP, ?_⟩⟩
        apply (binaryRealize_gNameEntryBF M ℙ ⟨p, hpM⟩ _).mpr
        exact ⟨⟨checkName ℙ p, hcM⟩, valueBF_checkName M ℙ ⟨p, hpM⟩, rfl⟩
    rwa [hHG] at hHM

end NameClosed

end ZFCCohenLevy.UnboundedRecursion

#print axioms ZFCCohenLevy.UnboundedRecursion.checkName_mem_and_graphBF_exists
#print axioms ZFCCohenLevy.UnboundedRecursion.nameClosed

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

section TrivialEvaluation

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- Variables for equality forcing in the context `[σ,y,c]`. -/
def trivialForceVars (m : ℕ) : Fin m ⊕ Fin 3 → Fin (m + 1) ⊕ Fin 3 :=
  Sum.elim (fun i => Sum.inl (Fin.castAdd 1 i))
    (fun j => ![Sum.inl (Fin.natAdd m 0), Sum.inr 0, Sum.inr 2] j)

/-- Internal relation meaning `valG {ω} σ = y` on the trivial poset. -/
noncomputable def trivialValueBF : setLanguage.BoundedFormula
    (Fin ((ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep (trivialPoset M)).m + 1)) 2 :=
  let E := ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep (trivialPoset M)
  (valueFormula (param (Fin.natAdd E.m 0)) (lift (bvar 1)) (newVar 2) ⊓
    ZFCForcingTruth.compile 3 E.formula (trivialForceVars E.m)).ex

/-- Parameters of `trivialValueBF`. -/
noncomputable def trivialValueParams : Fin ((ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep
    (trivialPoset M)).m + 1) → M.carrier :=
  Fin.append (ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep (trivialPoset M)).params
    ![⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩]

theorem binaryRealize_trivialValueBF (σ y : M.carrier) :
    BinaryRealize M.carrier (trivialValueBF M) (trivialValueParams M) σ y ↔
      ∃ c : M.carrier,
        BinaryRealize M.carrier valueBF
          ![⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩] y c ∧
        forcesEq (trivialPoset M) (trivialPoset M).one σ.1 c.1 := by
  let E := ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep (trivialPoset M)
  let params := trivialValueParams M
  change (trivialValueBF M).Realize params ![σ, y] ↔ _
  simp only [trivialValueBF, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf]
  apply exists_congr
  intro c
  rw [realize_valueFormula M.transitive M.pair_mem]
  have hc := ZFCForcingTruth.realize_compile E.formula (trivialForceVars E.m) params
    (Fin.snoc ![σ, y] c)
  change (ZFCForcingTruth.compile 3 E.formula (trivialForceVars E.m)).Realize
    params (Fin.snoc ![σ, y] c) ↔
    E.formula.Realize (Sum.elim params (Fin.snoc ![σ, y] c) ∘ trivialForceVars E.m) ![] at hc
  rw [hc]
  have hvars : (Sum.elim params (Fin.snoc ![σ, y] c) ∘ trivialForceVars E.m) =
      Sum.elim E.params ![⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩, σ, c] := by
    funext a
    cases a with
    | inl i => simp [trivialForceVars, params, trivialValueParams, E]
    | inr j => fin_cases j <;> simp [trivialForceVars, params, trivialValueParams, E]
  rw [hvars]
  have hspec := E.spec ![⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩, σ, c]
  change (E.formula.Realize
    (Sum.elim E.params ![⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩, σ, c]) ![] ↔ _)
    at hspec
  rw [hspec]
  rw [binaryRealize_valueBF M (trivialPoset M) y c]
  have hone : params (Fin.natAdd E.m 0) =
      ⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩ := by
    simp [params, trivialValueParams, E]
  have hone' : params (Fin.natAdd
      (ZFCForcingHL.PositiveTriples.DirectMem.forcesEqFreeRep (trivialPoset M)).m 0) =
      ⟨(trivialPoset M).one, (trivialPoset M).one_mem_carrier⟩ := hone
  simp [SetFormula.lift, SetFormula.newVar, SetFormula.bvar, SetFormula.param, hone']

/-- The intended output really satisfies the internal value relation. -/
theorem trivialValueBF_of_valG {σ : ZFSet.{u}} (hσM : σ ∈ M.carrier)
    (hσN : IsPName (trivialPoset M) σ)
    (hyM : valG ({ZFSet.omega} : Set ZFSet.{u}) σ ∈ M.carrier) :
    BinaryRealize M.carrier (trivialValueBF M) (trivialValueParams M)
      ⟨σ, hσM⟩ ⟨valG ({ZFSet.omega} : Set ZFSet.{u}) σ, hyM⟩ := by
  let y : M.carrier := ⟨valG ({ZFSet.omega} : Set ZFSet.{u}) σ, hyM⟩
  have hval : valG ({ZFSet.omega} : Set ZFSet.{u}) σ =
      valG ({ZFSet.omega} : Set ZFSet.{u}) (checkName (trivialPoset M) y.1) := by
    rw [valG_checkName (trivialPoset M) (by simp [trivialPoset])]
  have hcM : checkName (trivialPoset M) y.1 ∈ M.carrier :=
    (checkName_mem_and_graphBF_exists M (trivialPoset M) y.1 y.2).1
  obtain ⟨p, hpG, hpforce⟩ :=
    (ZFCForcingHL.AtomicTruth.atomic_truth_eq_trivial M hσM hcM hσN
      (isPName_checkName (trivialPoset M) y.1)).mpr hval
  have hp : p = ZFSet.omega := by simpa using hpG
  apply (binaryRealize_trivialValueBF M ⟨σ, hσM⟩ y).mpr
  refine ⟨⟨checkName (trivialPoset M) y.1, hcM⟩,
    valueBF_checkName M (trivialPoset M) y, ?_⟩
  simpa [trivialPoset, hp] using hpforce

/-- Any output of the internal value relation is the actual trivial valuation. -/
theorem eq_valG_of_trivialValueBF {σ z : M.carrier}
    (hσN : IsPName (trivialPoset M) σ.1)
    (hz : BinaryRealize M.carrier (trivialValueBF M) (trivialValueParams M) σ z) :
    valG ({ZFSet.omega} : Set ZFSet.{u}) σ.1 = z.1 := by
  obtain ⟨c, hc, hforce⟩ := (binaryRealize_trivialValueBF M σ z).mp hz
  have hcM : checkName (trivialPoset M) z.1 ∈ M.carrier :=
    (checkName_mem_and_graphBF_exists M (trivialPoset M) z.1 z.2).1
  have hcc : c = ⟨checkName (trivialPoset M) z.1, hcM⟩ :=
    valueBF_unique M (trivialPoset M) hc (valueBF_checkName M (trivialPoset M) z)
  have hval := (ZFCForcingHL.AtomicTruth.atomic_truth_eq_trivial M σ.2 hcM hσN
    (isPName_checkName (trivialPoset M) z.1)).mp
    ⟨(trivialPoset M).one, by simp [trivialPoset], by simpa [hcc] using hforce⟩
  rwa [valG_checkName (trivialPoset M) (by simp [trivialPoset])] at hval

end TrivialEvaluation

end ZFCCohenLevy.UnboundedRecursion

namespace ZFCCohenLevy.UnboundedRecursion

open FirstOrder
open ZFCForcingHL

section TrivialCarrier

variable (M : ZFCTransModel.{u})

/-- Every internal name on the one-condition poset evaluates back into the ground
model under its genuine singleton generic filter. -/
theorem valG_trivial_mem (τ : ZFSet.{u}) :
    ∀ (_hτM : τ ∈ M.carrier) (_hτN : IsPName (trivialPoset M) τ),
      valG ({ZFSet.omega} : Set ZFSet.{u}) τ ∈ M.carrier := by
  induction τ using wf_rankLt.induction with
  | h τ ih =>
    intro hτM hτN
    let D : M.carrier := ⟨pNameDomain τ hτM hτN, pNameDomain_mem hτM hτN⟩
    have hDfun : ∀ σ : M.carrier, σ.1 ∈ D.1 → ∃! y : M.carrier,
        BinaryRealize M.carrier (trivialValueBF M) (trivialValueParams M) σ y := by
      intro σ hσD
      obtain ⟨p, hp⟩ := (mem_pNameDomain hτM hτN σ).mp hσD
      have hσN : IsPName (trivialPoset M) σ.1 :=
        isPName_of_mem_pNameDomain hτM hτN σ.2 hσD
      have hyM := ih σ.1 (rank_lt_of_pair_mem hp) σ.2 hσN
      refine ⟨⟨valG ({ZFSet.omega} : Set ZFSet.{u}) σ.1, hyM⟩,
        trivialValueBF_of_valG M σ.2 hσN hyM, ?_⟩
      intro z hz
      apply Subtype.ext
      exact (eq_valG_of_trivialValueBF M hσN hz).symm
    obtain ⟨V, hVM, hVspec⟩ := M.replacement (trivialValueBF M) (trivialValueParams M)
      D.2 hDfun
    have hVval : V = valG ({ZFSet.omega} : Set ZFSet.{u}) τ := by
      apply ZFSet.ext
      intro y
      rw [mem_replacement_iff_ambient M.transitive hVM hVspec]
      constructor
      · rintro ⟨hyM, σ, hσD, hrel⟩
        have hσN : IsPName (trivialPoset M) σ.1 :=
          isPName_of_mem_pNameDomain hτM hτN σ.2 hσD
        have hval := eq_valG_of_trivialValueBF M hσN hrel
        obtain ⟨p, hp⟩ := (mem_pNameDomain hτM hτN σ).mp hσD
        have hpP : p.1 ∈ (trivialPoset M).P := isPName_cond_mem hτN hp
        have hpone : p.1 = ZFSet.omega := by simpa [trivialPoset] using hpP
        exact mem_valG.mpr ⟨σ.1, p.1, hp, by simp [hpone], hval.symm⟩
      · intro hy
        obtain ⟨σ, p, hp, _hpG, rfl⟩ := mem_valG.mp hy
        have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hτM hp).1
        have hσN : IsPName (trivialPoset M) σ := IsPName.of_pair_mem hτN hp
        have hyM := ih σ (rank_lt_of_pair_mem hp) hσM hσN
        have hσD : σ ∈ D.1 := mem_pNameDomain_of_pair_mem hτM hτN hp
        refine ⟨hyM, ⟨⟨σ, hσM⟩, hσD, ?_⟩⟩
        exact trivialValueBF_of_valG M hσM hσN hyM
    rwa [hVval] at hVM

/-- The trivial generic extension has exactly the ground carrier. -/
theorem mgCarrier_trivial_eq :
    mgCarrier (trivialPoset M) ({ZFSet.omega} : Set ZFSet.{u}) = M.carrier := by
  apply Set.Subset.antisymm
  · rintro x ⟨τ, hτM, hτN, rfl⟩
    exact valG_trivial_mem M τ hτM hτN
  · exact subset_mgCarrier (nameClosed M (trivialPoset M)) (trivialPoset_generic M).one_mem

/-- The canonical packaged trivial extension is the ground model itself. -/
theorem trivialExtension_eq :
    (ChoiceAssembly.pNameGenericExtension (nameClosed M (trivialPoset M))
      (trivialPoset_generic M)).toZFCTransModel = M :=
  zfcTransModel_ext (mgCarrier_trivial_eq M)

/-- Reflexivity of genuine forcing extension on every transitive ZFC carrier. -/
theorem forcingExtends_refl (M : ZFCTransModel.{u}) : ForcingExtends M M := by
  exact ⟨trivialPoset M, ({ZFSet.omega} : Set ZFSet.{u}),
    ChoiceAssembly.pNameGenericExtension (nameClosed M (trivialPoset M))
      (trivialPoset_generic M), (trivialExtension_eq M).symm⟩

end TrivialCarrier

end ZFCCohenLevy.UnboundedRecursion

#print axioms ZFCCohenLevy.UnboundedRecursion.valG_trivial_mem
#print axioms ZFCCohenLevy.UnboundedRecursion.mgCarrier_trivial_eq
#print axioms ZFCCohenLevy.UnboundedRecursion.forcingExtends_refl

namespace ZFCCohenLevy.Iteration

open ZFCForcingHL
open ZFCCohenLevy.UnboundedRecursion

universe u

/-- The exact residual data for a two-step forcing iteration: a genuine generic
filter on a poset of the original ground model and the carrier computation. -/
structure IteratedGeneric (M K : ZFCTransModel.{u}) : Type (u + 1) where
  poset : ForcingPoset M
  filter : Set ZFSet.{u}
  generic : IsMGenericFilter poset filter
  carrier_eq : mgCarrier poset filter = K.carrier

namespace IteratedGeneric

variable {M K : ZFCTransModel.{u}}

/-- The ZFC package is now automatic; only the iterated generic and its carrier
computation remain as input. -/
theorem extension (I : IteratedGeneric M K) : PNameGenericExtension I.poset I.filter :=
  ChoiceAssembly.pNameGenericExtension (nameClosed M I.poset) I.generic

theorem extension_eq (I : IteratedGeneric M K) : I.extension.toZFCTransModel = K :=
  zfcTransModel_ext I.carrier_eq

theorem toForcingExtends (I : IteratedGeneric M K) : ForcingExtends M K :=
  ⟨I.poset, I.filter, I.extension, I.extension_eq.symm⟩

end IteratedGeneric

/-- Precise reduction of transitivity to the genuine two-step iteration data. -/
theorem forcingExtends_trans_of_iteratedGeneric {M N K : ZFCTransModel.{u}}
    (_hMN : ForcingExtends M N) (_hNK : ForcingExtends N K)
    (I : IteratedGeneric M K) : ForcingExtends M K :=
  I.toForcingExtends

/-- The one-condition iteration is a nontrivial consistency check of the interface. -/
noncomputable def trivial (M : ZFCTransModel.{u}) : IteratedGeneric M M where
  poset := trivialPoset M
  filter := {ZFSet.omega}
  generic := trivialPoset_generic M
  carrier_eq := mgCarrier_trivial_eq M

#print axioms ZFCCohenLevy.Iteration.IteratedGeneric.toForcingExtends
#print axioms ZFCCohenLevy.Iteration.forcingExtends_trans_of_iteratedGeneric
#print axioms ZFCCohenLevy.Iteration.trivial

end ZFCCohenLevy.Iteration


/-! ## Internal chains, omega pairing and Lévy sigma-closure -/

namespace ZFCCohenLevy

open FirstOrder
open ZFCForcingHL

universe u

noncomputable def domainSequenceUnion (M : ZFCTransModel.{u}) {w d : ZFSet.{u}}
    (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w d) : ZFSet.{u} :=
  (graphRange M M.omega_mem hdM hd).sUnion

theorem domainSequenceUnion_mem (M : ZFCTransModel.{u}) {w d : ZFSet.{u}}
    (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w d) :
    domainSequenceUnion M hdM hd ∈ M.carrier :=
  graphRange_sUnion_mem M M.omega_mem hdM hd

@[simp] theorem mem_domainSequenceUnion (M : ZFCTransModel.{u}) {w d : ZFSet.{u}}
    (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w d) {x : ZFSet.{u}} :
    x ∈ domainSequenceUnion M hdM hd ↔ ∃ n δ : ZFSet.{u},
      n ∈ ZFSet.omega ∧ ZFSet.pair n δ ∈ d ∧ x ∈ δ := by
  constructor
  · intro hx
    obtain ⟨δ, hδR, hxδ⟩ := ZFSet.mem_sUnion.mp hx
    have hδM : δ ∈ M.carrier := M.transitive (graphRange_mem M M.omega_mem hdM hd) hδR
    obtain ⟨n, hnω, hnδ⟩ := (mem_graphRange M M.omega_mem hdM hd ⟨δ, hδM⟩).mp hδR
    exact ⟨n.1, δ, hnω, hnδ, hxδ⟩
  · rintro ⟨n, δ, hnω, hnδ, hxδ⟩
    have hnM : n ∈ M.carrier := M.transitive M.omega_mem hnω
    have hδM : δ ∈ M.carrier := (mem_carrier_of_pair_mem hdM hnδ).2
    apply ZFSet.mem_sUnion.mpr
    refine ⟨δ, ?_, hxδ⟩
    exact (mem_graphRange M M.omega_mem hdM hd ⟨δ, hδM⟩).mpr ⟨⟨n, hnM⟩, hnω, hnδ⟩

section InverseCoverProperties

variable {M : ZFCTransModel.{u}} {w R dseq gseq F : ZFSet.{u}}

/-- A value linked to a code really lies in the union of the domains. -/
theorem inverse_value_mem_domainUnion
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w dseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega)
    {n g x m : ZFSet.{u}} (hng : ZFSet.pair n g ∈ gseq)
    (hxm : ZFSet.pair x m ∈ g) : x ∈ domainSequenceUnion M hdM hd := by
  obtain ⟨δ, hnδ, hδg⟩ := hlink hng
  have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
  have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
  have hnω : n ∈ ZFSet.omega := (ZFSet.pair_mem_prod.mp (hd.1 hnδ)).1
  exact (mem_domainSequenceUnion M hdM hd).mpr ⟨n, δ, hnω, hnδ, hxδ⟩

/-- The inverse-code cover is total and functional on the union domain. -/
theorem isFunc_inverseCodeCover
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w dseq)
    (hs : ZFSet.IsFunc ZFSet.omega R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    ZFSet.IsFunc (inverseCodeSet M gseq) (domainSequenceUnion M hdM hd)
      (inverseCodeCover M gseq (domainSequenceUnion M hdM hd)) := by
  constructor
  · intro z hz
    obtain ⟨e, he, x, hx, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨he, hx⟩
  · intro e he
    obtain ⟨n, m, g, x, heq, hng, hxm⟩ := (mem_inverseCodeSet M).mp he |>.2
    have hxU : x ∈ domainSequenceUnion M hdM hd :=
      inverse_value_mem_domainUnion hdM hd hlink hF hng hxm
    refine ⟨x, (pair_mem_inverseCodeCover M).mpr
      ⟨he, hxU, n, m, g, heq, hng, hxm⟩, ?_⟩
    intro y hy
    obtain ⟨_he, _hyU, n', m', g', heq', hng', hym'⟩ :=
      (pair_mem_inverseCodeCover M).mp hy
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
    have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
    have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
    have hyδ : y ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hym')).1
    exact (hi.2 x hxδ y hyδ m hxm hym').symm

/-- Every point of the union domain has an inverse code. -/
theorem inverseCodeCover_surjective
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w dseq)
    (hs : ZFSet.IsFunc ZFSet.omega R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    ZFCForcingHL.CHGraphs.GraphSurjective
      (inverseCodeCover M gseq (domainSequenceUnion M hdM hd))
      (domainSequenceUnion M hdM hd) := by
  intro x hx
  obtain ⟨n, δ, hnω, hnδ, hxδ⟩ := (mem_domainSequenceUnion M hdM hd).mp hx
  obtain ⟨g, hng, _⟩ := hs.2 n hnω
  obtain ⟨δ', hnδ', hδg⟩ := hlink hng
  have hδδ : δ = δ' := isFunc_value_unique hd hnδ hnδ'
  subst δ'
  have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
  obtain ⟨m, hxm, _⟩ := hi.isInternalMap.2.2 x hxδ
  have hmω : m ∈ ZFSet.omega :=
    (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).2
  have heD : ZFSet.pair n m ∈ inverseCodeSet M gseq := by
    apply (mem_inverseCodeSet M).mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hmω⟩, n, m, g, x, rfl, hng, hxm⟩
  exact ⟨ZFSet.pair n m, (pair_mem_inverseCodeCover M).mpr
    ⟨heD, hx, n, m, g, rfl, hng, hxm⟩⟩

/-- The union of an internally enumerated family of countable ordinal domains
injects internally into `ω × ω`, without any arithmetic pairing code. -/
theorem internalInj_domainSequenceUnion_omegaProd
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega w dseq)
    (hsM : gseq ∈ M.carrier) (hs : ZFSet.IsFunc ZFSet.omega R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    InternalInj M (domainSequenceUnion M hdM hd)
      (ZFSet.prod ZFSet.omega ZFSet.omega) := by
  let D := inverseCodeSet M gseq
  let U := domainSequenceUnion M hdM hd
  let cover := inverseCodeCover M gseq U
  have hDM : D ∈ M.carrier := inverseCodeSet_mem M hsM
  have hUM : U ∈ M.carrier := domainSequenceUnion_mem M hdM hd
  have hcoverM : cover ∈ M.carrier := inverseCodeCover_mem M hsM hUM
  have hcover : ZFSet.IsFunc D U cover := isFunc_inverseCodeCover hdM hd hs hlink hF
  have hsurj : ZFCForcingHL.CHGraphs.GraphSurjective cover U :=
    inverseCodeCover_surjective hdM hd hs hlink hF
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
    have hyprod : y ∈ ZFSet.prod ZFSet.omega ZFSet.omega :=
      ((mem_inverseCodeSet M).mp hyD).1
    exact ZFSet.pair_mem_prod.mpr ⟨hxU, hyprod⟩
  · intro x hx
    obtain ⟨y, hxy, huniq⟩ := hsec.2 x hx
    exact ⟨y, hxy, huniq⟩

end InverseCoverProperties

/-- The value graph at a numeral belongs to any internal sequence with domain `ω`. -/
theorem pair_natZ_funcVal {a s : ZFSet.{u}} (hs : ZFSet.IsFunc ZFSet.omega a s)
    (n : ℕ) : ZFSet.pair (natZ n) (funcVal s (natZ n)) ∈ s := by
  obtain ⟨p, hp, _⟩ := hs.2 (natZ n) (natZ_mem_omega n)
  rw [isFunc_funcVal_eq hs hp]
  exact hp

/-- Numeral-indexed membership in the union of an internal sequence range. -/
theorem mem_domainSequenceUnion_nat (M : ZFCTransModel.{u}) {a d : ZFSet.{u}}
    (hdM : d ∈ M.carrier) (hd : ZFSet.IsFunc ZFSet.omega a d) {x : ZFSet.{u}} :
    x ∈ domainSequenceUnion M hdM hd ↔ ∃ n : ℕ, x ∈ funcVal d (natZ n) := by
  rw [mem_domainSequenceUnion]
  constructor
  · rintro ⟨n, δ, hnω, hnδ, hxδ⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hnω
    exact ⟨k, by rwa [isFunc_funcVal_eq hd hnδ]⟩
  · rintro ⟨n, hx⟩
    exact ⟨natZ n, funcVal d (natZ n), natZ_mem_omega n,
      pair_natZ_funcVal hd n, hx⟩

/-- The indexed union of the values is the union of the graph range. -/
theorem iUnion_funcVal_eq_domainSequenceUnion (M : ZFCTransModel.{u})
    {a d : ZFSet.{u}} (hdM : d ∈ M.carrier)
    (hd : ZFSet.IsFunc ZFSet.omega a d) :
    ZFSet.iUnion (fun n : ℕ => funcVal d (natZ n)) =
      domainSequenceUnion M hdM hd := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_iUnion, mem_domainSequenceUnion_nat]

/-- Decreasingness of an internal sequence of Lévy conditions, using values at
the metatheoretic numerals only in the external interface. -/
def LevyDecreasing (M : ZFCTransModel.{u}) {w s : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : Prop :=
  ∀ {m n : ℕ}, m ≤ n → (levyForcingPoset M hw).le
    (funcVal s (natZ n)) (funcVal s (natZ m))

/-- The union of an internal decreasing sequence of Lévy conditions is an
internal total graph on the union of the exact domains. -/
theorem isFunc_levyChainUnion (M : ZFCTransModel.{u}) {w s : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hsM : s ∈ M.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s)
    (hdec : LevyDecreasing M hw (s := s)) :
    ZFSet.IsFunc
      (domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
        (isFunc_comp_levyDomainGraph M hs))
      (powersetOmegaObj M) (domainSequenceUnion M hsM hs) := by
  let dseq := compGraph s (levyDomainGraph M hw.ordinal) ZFSet.omega w
  have hdM : dseq ∈ M.carrier := comp_levyDomainGraph_mem M hsM
  have hd : ZFSet.IsFunc ZFSet.omega w dseq := isFunc_comp_levyDomainGraph M hs
  have hfunc : ∀ n : ℕ, ZFSet.IsFunc (funcVal dseq (natZ n))
      (powersetOmegaObj M) (funcVal s (natZ n)) := by
    intro n
    have hnd := pair_natZ_funcVal hd n
    obtain ⟨_hnω, _hδw, p, hnp, hpδ⟩ := mem_compGraph.mp hnd
    have hps : p = funcVal s (natZ n) := isFunc_value_unique hs hnp (pair_natZ_funcVal hs n)
    rw [← hps]
    exact isFunc_of_pair_mem_levyDomainGraph M hpδ
  have hmono : ∀ {m n : ℕ}, m ≤ n →
      funcVal s (natZ m) ⊆ funcVal s (natZ n) := by
    intro m n hmn
    exact subset_of_levyLe (hdec hmn)
  have H := isFunc_iUnion_of_monotone hfunc hmono
  rw [iUnion_funcVal_eq_domainSequenceUnion M hdM hd,
    iUnion_funcVal_eq_domainSequenceUnion M hsM hs] at H
  exact H

/-- The union of the condition graphs is internal. -/
theorem levyChainUnion_mem (M : ZFCTransModel.{u}) {a s : ZFSet.{u}}
    (hsM : s ∈ M.carrier) (hs : ZFSet.IsFunc ZFSet.omega a s) :
    domainSequenceUnion M hsM hs ∈ M.carrier :=
  domainSequenceUnion_mem M hsM hs

/-- The supremum of the domains is an ordinal. -/
theorem isOrdinal_levyChainDomain (M : ZFCTransModel.{u}) {w s : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hsM : s ∈ M.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s) :
    ZFSet.IsOrdinal (domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
      (isFunc_comp_levyDomainGraph M hs)) := by
  rw [domainSequenceUnion]
  apply RankHierarchy.isOrdinal_sUnion
  intro δ hδR
  let dseq := compGraph s (levyDomainGraph M hw.ordinal) ZFSet.omega w
  have hdM : dseq ∈ M.carrier := comp_levyDomainGraph_mem M hsM
  have hd : ZFSet.IsFunc ZFSet.omega w dseq := isFunc_comp_levyDomainGraph M hs
  have hδM : δ ∈ M.carrier := M.transitive (graphRange_mem M M.omega_mem hdM hd) hδR
  obtain ⟨n, _hnω, hnδ⟩ := (mem_graphRange M M.omega_mem hdM hd ⟨δ, hδM⟩).mp hδR
  have hδw : δ ∈ w := (ZFSet.pair_mem_prod.mp (hd.1 hnδ)).2
  exact hw.ordinal.2.mem hδw

/-- The domain supremum is contained in `w`. -/
theorem levyChainDomain_subset_w (M : ZFCTransModel.{u}) {w s : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hsM : s ∈ M.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s) :
    domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
      (isFunc_comp_levyDomainGraph M hs) ⊆ w := by
  intro x hx
  obtain ⟨n, δ, _hnω, hnδ, hxδ⟩ :=
    (mem_domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
      (isFunc_comp_levyDomainGraph M hs)).mp hx
  have hδw : δ ∈ w := (ZFSet.pair_mem_prod.mp
    ((isFunc_comp_levyDomainGraph M hs).1 hnδ)).2
  exact hw.ordinal.2.mem_trans hxδ hδw

/-- Consequently the domain supremum is either `w` itself or a predecessor. -/
theorem levyChainDomain_eq_or_mem_w (M : ZFCTransModel.{u}) {w s : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hsM : s ∈ M.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s) :
    domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
        (isFunc_comp_levyDomainGraph M hs) = w ∨
      domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
        (isFunc_comp_levyDomainGraph M hs) ∈ w :=
  (ZFSet.IsOrdinal.subset_iff_eq_or_mem (isOrdinal_levyChainDomain M hw hsM hs)
    hw.ordinal.2).mp (levyChainDomain_subset_w M hw hsM hs)

/-- For an actual internal sequence of Lévy conditions, the union of its
ordinal domains injects internally into `ω × ω`. -/
theorem levy_domainSequenceUnion_inj_omegaProd (M : ZFCTransModel.{u})
    {w s : ZFSet.{u}} (hw : IsInternalOmega1 M w) (hsM : s ∈ M.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s) :
    InternalInj M
      (domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
        (isFunc_comp_levyDomainGraph M hs))
      (ZFSet.prod ZFSet.omega ZFSet.omega) := by
  obtain ⟨F, hFM, hF, hFi⟩ := exists_uniformLevyInjectionGraph M hw
  let dseq := compGraph s (levyDomainGraph M hw.ordinal) ZFSet.omega w
  let gseq := compGraph dseq F ZFSet.omega (injectionBound M hw.ordinal)
  have hdM : dseq ∈ M.carrier := comp_levyDomainGraph_mem M hsM
  have hd : ZFSet.IsFunc ZFSet.omega w dseq := isFunc_comp_levyDomainGraph M hs
  have hsM' : gseq ∈ M.carrier :=
    compGraph_mem M hdM hFM M.omega_mem (injectionBound_mem M hw.ordinal)
  have hs' : ZFSet.IsFunc ZFSet.omega (injectionBound M hw.ordinal) gseq :=
    ZFCForcingHL.CHGraphs.isFunc_compGraph hd hF
  have hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F := by
    intro n g hng
    obtain ⟨_hnω, _hgR, δ, hnδ, hδg⟩ := mem_compGraph.mp hng
    exact ⟨δ, hnδ, hδg⟩
  exact internalInj_domainSequenceUnion_omegaProd hdM hd hsM' hs' hlink hFi

/-- The only remaining combinatorial input for the chain lower bound is an
internal pairing injection `ω × ω → ω`.  This theorem is intentionally named
as a conditional bridge, not as the completed closure theorem. -/
theorem levyChain_hasLowerBound_of_omegaPairing (M : ZFCTransModel.{u})
    {w s : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hcode : InternalInj M (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega)
    (hsM : s ∈ M.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s)
    (hdec : LevyDecreasing M hw (s := s)) :
    ∃ p : ZFSet.{u}, p ∈ levyCondSet M hw.ordinal ∧
      ∀ {n : ℕ} {q : ZFSet.{u}}, ZFSet.pair (natZ n) q ∈ s →
        (levyForcingPoset M hw).le p q := by
  let dseq := compGraph s (levyDomainGraph M hw.ordinal) ZFSet.omega w
  let U := domainSequenceUnion M hsM hs
  let D := domainSequenceUnion M (comp_levyDomainGraph_mem M hsM)
    (isFunc_comp_levyDomainGraph M hs)
  have hDprod : InternalInj M D (ZFSet.prod ZFSet.omega ZFSet.omega) :=
    levy_domainSequenceUnion_inj_omegaProd M hw hsM hs
  have hDM : D ∈ M.carrier := domainSequenceUnion_mem M
    (comp_levyDomainGraph_mem M hsM) (isFunc_comp_levyDomainGraph M hs)
  have hDomega : InternalInj M D ZFSet.omega :=
    InternalInj.trans hDM M.omega_mem hDprod hcode
  have hDw : D ∈ w := by
    rcases levyChainDomain_eq_or_mem_w M hw hsM hs with heq | hmem
    · exact False.elim (hw.uncountable (heq ▸ hDomega))
    · exact hmem
  have hUM : U ∈ M.carrier := levyChainUnion_mem M hsM hs
  have hfunc : ZFSet.IsFunc D (powersetOmegaObj M) U :=
    isFunc_levyChainUnion M hw hsM hs hdec
  have hUP : U ∈ levyCondSet M hw.ordinal := by
    apply (mem_levyCondSet_iff M hw.ordinal).mpr
    exact ⟨hUM, D, hDw, hfunc⟩
  refine ⟨U, hUP, ?_⟩
  intro n q hnq
  have hqM : q ∈ M.carrier := (mem_carrier_of_pair_mem hsM hnq).2
  have hqP : q ∈ levyCondSet M hw.ordinal :=
    (ZFSet.pair_mem_prod.mp (hs.1 hnq)).2
  apply levyLe_of_subset hUP hqP
  intro z hz
  have hqR : q ∈ graphRange M M.omega_mem hsM hs := by
    apply (mem_graphRange M M.omega_mem hsM hs ⟨q, hqM⟩).mpr
    exact ⟨⟨natZ n, M.transitive M.omega_mem (natZ_mem_omega n)⟩,
      natZ_mem_omega n, hnq⟩
  exact ZFSet.mem_sUnion_of_mem hz hqR

/-- Faithful internal `ω`-closure for the concrete Lévy poset: only sequences
which are themselves elements of the ground model are quantified. -/
def LevySigmaClosed (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : Prop :=
  ∀ s : ZFSet.{u}, s ∈ M.carrier →
    ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s →
    LevyDecreasing M hw (s := s) →
    ∃ p : ZFSet.{u}, p ∈ levyCondSet M hw.ordinal ∧
      ∀ {n : ℕ} {q : ZFSet.{u}}, ZFSet.pair (natZ n) q ∈ s →
        (levyForcingPoset M hw).le p q

/-- Conditional closure bridge.  The missing unconditional input is exactly
an internal pairing injection, not an additional chain or forcing premise. -/
theorem levySigmaClosed_of_omegaPairing (M : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hcode : InternalInj M (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega) :
    LevySigmaClosed M hw := by
  intro s hsM hs hdec
  exact levyChain_hasLowerBound_of_omegaPairing M hw hcode hsM hs hdec

#print axioms ZFCCohenLevy.levyCondSet_mem
#print axioms ZFCCohenLevy.internalInj_domainSequenceUnion_omegaProd
#print axioms ZFCCohenLevy.levy_domainSequenceUnion_inj_omegaProd
#print axioms ZFCCohenLevy.inverseCodeCover_mem
#print axioms ZFCCohenLevy.exists_uniformLevyInjectionGraph
#print axioms ZFCCohenLevy.levyLeGraph_mem
#print axioms ZFCCohenLevy.levyForcingPoset
#print axioms ZFCCohenLevy.isFunc_iUnion_of_monotone
#print axioms ZFCCohenLevy.graphRange_sUnion_mem
#print axioms ZFCCohenLevy.levySigmaClosed_of_omegaPairing

end ZFCCohenLevy

namespace ZFCCohenLevy.OmegaPairing

open FirstOrder
open ZFCForcingHL

universe u

/-- Strict max-lexicographic order on pairs of natural numbers. -/
def NatMaxLex (a b c d : ℕ) : Prop :=
  max a b < max c d ∨ (max a b = max c d ∧ (a < c ∨ (a = c ∧ b < d)))

/-- The same order on von Neumann ordinals, using union for maximum. -/
def SetMaxLex (a b c d : ZFSet.{u}) : Prop :=
  (a ∪ b) ∈ (c ∪ d) ∨ ((a ∪ b) = (c ∪ d) ∧ (a ∈ c ∨ (a = c ∧ b ∈ d)))

/-- Decomposition of two pair-nodes and their max-lexicographic comparison. -/
def MaxLexGeneral (e₁ e₂ : ZFSet.{u}) : Prop :=
  ∃ a b c d : ZFSet.{u}, e₁ = ZFSet.pair a b ∧ e₂ = ZFSet.pair c d ∧
    SetMaxLex a b c d

/-- Numeric encoding of a node of `ω × ω`. -/
noncomputable def nodeCode (p : ℕ × ℕ) : ZFSet.{u} := ZFSet.pair (natZ p.1) (natZ p.2)

theorem nodeCode_injective : Function.Injective (nodeCode : ℕ × ℕ → ZFSet.{u}) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨ha, hb⟩ := ZFSet.pair_inj.mp h
  have ha' : a = c := natZ_injective ha
  have hb' : b = d := natZ_injective hb
  simp [ha', hb']

/-- Union of two finite von Neumann ordinals is their maximum. -/
theorem natZ_union_max (a b : ℕ) : (natZ a ∪ natZ b : ZFSet.{u}) = natZ (max a b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_union]
    constructor
    · rintro (hx | hx)
      · exact natZ_subset_natZ_iff.mpr hab hx
      · exact hx
    · exact fun hx => Or.inr hx
  · rw [max_eq_left hba]
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_union]
    constructor
    · rintro (hx | hx)
      · exact hx
      · exact natZ_subset_natZ_iff.mpr hba hx
    · exact fun hx => Or.inl hx

/-- Set-theoretic and arithmetic max-lexicographic orders agree on numerals. -/
theorem setMaxLex_natZ_iff (a b c d : ℕ) :
    SetMaxLex (natZ a) (natZ b) (natZ c) (natZ d) ↔ NatMaxLex a b c d := by
  simp only [SetMaxLex, NatMaxLex, natZ_union_max, natZ_mem_natZ_iff,
    natZ_injective.eq_iff]

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- `u = a ∪ b`. -/
def union2 {α : Type} {n : ℕ} (u a b : Term α n) : setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift u)).iff
    ((mem (newVar n) (lift a)) ⊔ (mem (newVar n) (lift b)))).all

/-- Max-lexicographic comparison of the pair-node in `bvar 1` with the one in
`bvar 0`, after decomposing both nodes and forming the two maxima. -/
def maxLexBody : setLanguage.BoundedFormula (Fin 0) 8 :=
  (isKPair (bvar 1) (bvar 2) (bvar 3)) ⊓
    ((isKPair (bvar 0) (bvar 4) (bvar 5)) ⊓
      ((union2 (bvar 6) (bvar 2) (bvar 3)) ⊓
        ((union2 (bvar 7) (bvar 4) (bvar 5)) ⊓
          ((mem (bvar 6) (bvar 7)) ⊔
            ((eq (bvar 6) (bvar 7)) ⊓
              ((mem (bvar 2) (bvar 4)) ⊔
                ((eq (bvar 2) (bvar 4)) ⊓ (mem (bvar 3) (bvar 5)))))))))

def maxLexFormula : setLanguage.BoundedFormula (Fin 0) 2 :=
  maxLexBody.ex.ex.ex.ex.ex.ex

end SetFormula

section FormulaSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

theorem realize_union2 (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (u a b : Term α n) :
    (SetFormula.union2 u a b).Realize v xs ↔
      (u.realize (Sum.elim v xs)).1 =
        (a.realize (Sum.elim v xs)).1 ∪ (b.realize (Sum.elim v xs)).1 := by
  rw [SetFormula.union2]
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_sup,
    realize_mem, realize_lift, realize_newVar]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzC := htrans (u.realize (Sum.elim v xs)).2 hz
      rw [ZFSet.mem_union]
      exact (h ⟨z, hzC⟩).mp hz
    · intro hz
      rw [ZFSet.mem_union] at hz
      rcases hz with hz | hz
      · have hzC := htrans (a.realize (Sum.elim v xs)).2 hz
        exact (h ⟨z, hzC⟩).mpr (Or.inl hz)
      · have hzC := htrans (b.realize (Sum.elim v xs)).2 hz
        exact (h ⟨z, hzC⟩).mpr (Or.inr hz)
  · intro h z
    rw [h, ZFSet.mem_union]

end FormulaSemantics

section Model

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

/-- Semantic form of the max-lexicographic formula. -/
theorem binaryRealize_maxLexFormula (e₂ e₁ : M.carrier) :
    BinaryRealize M.carrier SetFormula.maxLexFormula (fun i => Fin.elim0 i) e₂ e₁ ↔
      ∃ a b c d u v : M.carrier,
        e₁.1 = ZFSet.pair a.1 b.1 ∧ e₂.1 = ZFSet.pair c.1 d.1 ∧
        u.1 = a.1 ∪ b.1 ∧ v.1 = c.1 ∪ d.1 ∧
        (u.1 ∈ v.1 ∨ (u.1 = v.1 ∧ (a.1 ∈ c.1 ∨ (a.1 = c.1 ∧ b.1 ∈ d.1)))) := by
  change (SetFormula.maxLexBody.ex.ex.ex.ex.ex.ex.Realize
    (fun i => Fin.elim0 i) ![e₂, e₁] ↔ _)
  simp [SetFormula.maxLexBody,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    realize_union2 M.transitive]

/-- Components of an internal Kuratowski pair are internal. -/
theorem mem_components_of_pair_eq {e x y : ZFSet.{u}}
    (he : e ∈ M.carrier) (h : e = ZFSet.pair x y) : x ∈ M.carrier ∧ y ∈ M.carrier := by
  have hp : ZFSet.pair x y ∈ ({e} : ZFSet.{u}) := by simp [h]
  exact mem_carrier_of_pair_mem (singleton_mem M he) hp

/-- The internal max-lexicographic relation on `ω × ω`. -/
noncomputable def maxLexRelation : ZFSet.{u} :=
  ZFSet.pairSep MaxLexGeneral
    (internalProd M M.omega_mem M.omega_mem)
    (internalProd M M.omega_mem M.omega_mem)

theorem maxLexRelation_mem : maxLexRelation M ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (internalProd_mem M M.omega_mem M.omega_mem)
    (internalProd_mem M M.omega_mem M.omega_mem) MaxLexGeneral
    SetFormula.maxLexFormula (fun i => Fin.elim0 i)
  intro e₁ e₂
  rw [binaryRealize_maxLexFormula]
  constructor
  · rintro ⟨a, b, c, d, u, v, he₁, he₂, hu, hv, h⟩
    exact ⟨a.1, b.1, c.1, d.1, he₁, he₂,
      by simpa only [SetMaxLex, ← hu, ← hv] using h⟩
  · rintro ⟨a, b, c, d, he₁, he₂, h⟩
    have hab : a ∪ b ∈ M.carrier := union_pair_mem M
      (mem_components_of_pair_eq M e₁.2 he₁).1 (mem_components_of_pair_eq M e₁.2 he₁).2
    have hcd : c ∪ d ∈ M.carrier := union_pair_mem M
      (mem_components_of_pair_eq M e₂.2 he₂).1 (mem_components_of_pair_eq M e₂.2 he₂).2
    exact ⟨⟨a, (mem_components_of_pair_eq M e₁.2 he₁).1⟩,
      ⟨b, (mem_components_of_pair_eq M e₁.2 he₁).2⟩,
      ⟨c, (mem_components_of_pair_eq M e₂.2 he₂).1⟩,
      ⟨d, (mem_components_of_pair_eq M e₂.2 he₂).2⟩,
      ⟨a ∪ b, hab⟩, ⟨c ∪ d, hcd⟩, he₁, he₂, rfl, rfl, h⟩

@[simp] theorem pair_mem_maxLexRelation {e₁ e₂ : ZFSet.{u}} :
    ZFSet.pair e₁ e₂ ∈ maxLexRelation M ↔
      e₁ ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧
      e₂ ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧ MaxLexGeneral e₁ e₂ := by
  rw [maxLexRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨(mem_internalProd M M.omega_mem M.omega_mem).mp hx,
      (mem_internalProd M M.omega_mem M.omega_mem).mp hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨e₁, (mem_internalProd M M.omega_mem M.omega_mem).mpr hx,
      e₂, (mem_internalProd M M.omega_mem M.omega_mem).mpr hy, rfl, h⟩

theorem nodeCode_mem_prod (a b : ℕ) :
    nodeCode (a, b) ∈ ZFSet.prod ZFSet.omega ZFSet.omega :=
  ZFSet.pair_mem_prod.mpr ⟨natZ_mem_omega a, natZ_mem_omega b⟩

/-- Exact numeric specification of the max-lexicographic relation. -/
theorem pair_mem_maxLexRelation_nodeCode (a b c d : ℕ) :
    ZFSet.pair (nodeCode (a, b)) (nodeCode (c, d)) ∈ maxLexRelation M ↔
      NatMaxLex a b c d := by
  rw [pair_mem_maxLexRelation]
  constructor
  · rintro ⟨_, _, a', b', c', d', h₁, h₂, h⟩
    change ZFSet.pair (natZ a) (natZ b) = ZFSet.pair a' b' at h₁
    change ZFSet.pair (natZ c) (natZ d) = ZFSet.pair c' d' at h₂
    obtain ⟨ha, hb⟩ := ZFSet.pair_inj.mp h₁
    obtain ⟨hc, hd⟩ := ZFSet.pair_inj.mp h₂
    subst a'
    subst b'
    subst c'
    subst d'
    exact (setMaxLex_natZ_iff a b c d).mp h
  · intro h
    exact ⟨nodeCode_mem_prod a b, nodeCode_mem_prod c d,
      natZ a, natZ b, natZ c, natZ d, rfl, rfl,
      (setMaxLex_natZ_iff a b c d).mpr h⟩

end Model

/-- A measure in the well-founded type `ℕ ×ₗ (ℕ ×ₗ ℕ)`. -/
def lexMeasure (a b : ℕ) : ℕ × (ℕ × ℕ) := (max a b, (a, b))

/-- Max-lexicographic order is exactly the nested product lexicographic order. -/
def LexNodeRel : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem lexMeasure_rel_of_natMaxLex {a b c d : ℕ}
    (h : NatMaxLex a b c d) : LexNodeRel (lexMeasure a b) (lexMeasure c d) := by
  simpa only [LexNodeRel, lexMeasure, Prod.lex_def, NatMaxLex] using h

open Classical in
/-- Measure of an arbitrary set, using its numeric node code when available. -/
noncomputable def nodeMeasure (e : ZFSet.{u}) : ℕ × (ℕ × ℕ) :=
  if h : ∃ p : ℕ × ℕ, e = nodeCode p then
    lexMeasure (Classical.choose h).1 (Classical.choose h).2
  else (0, (0, 0))

@[simp] theorem nodeMeasure_nodeCode (a b : ℕ) :
    nodeMeasure (nodeCode (a, b)) = lexMeasure a b := by
  classical
  unfold nodeMeasure
  split_ifs with h
  · have hc : Classical.choose h = (a, b) :=
      nodeCode_injective (Classical.choose_spec h).symm
    rw [hc]
  · exact False.elim (h ⟨(a, b), rfl⟩)

/-- Every node of the ambient product has a numeric code. -/
theorem exists_nodeCode_of_mem_prod {e : ZFSet.{u}}
    (he : e ∈ ZFSet.prod ZFSet.omega ZFSet.omega) :
    ∃ a b : ℕ, e = nodeCode (a, b) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp he
  obtain ⟨a, rfl⟩ := mem_omega_iff.mp hx
  obtain ⟨b, rfl⟩ := mem_omega_iff.mp hy
  exact ⟨a, b, rfl⟩

/-- Totality of numeric max-lexicographic order. -/
theorem natMaxLex_total (a b c d : ℕ) :
    (a = c ∧ b = d) ∨ NatMaxLex a b c d ∨ NatMaxLex c d a b := by
  unfold NatMaxLex
  rcases lt_trichotomy (max a b) (max c d) with h | h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · rcases lt_trichotomy a c with hac | rfl | hca
    · exact Or.inr (Or.inl (Or.inr ⟨h, Or.inl hac⟩))
    · rcases lt_trichotomy b d with hbd | hbd | hbd
      · exact Or.inr (Or.inl (Or.inr ⟨h, Or.inr ⟨rfl, hbd⟩⟩))
      · exact Or.inl ⟨rfl, hbd⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨rfl, hbd⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl hca⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Totality on the internal product. -/
theorem maxLex_total (M : ZFCTransModel.{u}) {e₁ e₂ : ZFSet.{u}}
    (he₁ : e₁ ∈ ZFSet.prod ZFSet.omega ZFSet.omega)
    (he₂ : e₂ ∈ ZFSet.prod ZFSet.omega ZFSet.omega) :
    e₁ = e₂ ∨ ZFSet.pair e₁ e₂ ∈ maxLexRelation M ∨
      ZFSet.pair e₂ e₁ ∈ maxLexRelation M := by
  obtain ⟨a, b, rfl⟩ := exists_nodeCode_of_mem_prod he₁
  obtain ⟨c, d, rfl⟩ := exists_nodeCode_of_mem_prod he₂
  rcases natMaxLex_total a b c d with ⟨rfl, rfl⟩ | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ((pair_mem_maxLexRelation_nodeCode M a b c d).mpr h))
  · exact Or.inr (Or.inr ((pair_mem_maxLexRelation_nodeCode M c d a b).mpr h))

/-- The nested lexicographic relation is well-founded. -/
theorem lexNodeRel_wf : WellFounded LexNodeRel := by
  rw [LexNodeRel]
  exact wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)

/-- The internal max-lexicographic relation is well-founded. -/
theorem wellFounded_maxLexRelation (M : ZFCTransModel.{u}) :
    WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ maxLexRelation M) := by
  refine Subrelation.wf (r := InvImage LexNodeRel nodeMeasure) ?_
    (InvImage.wf nodeMeasure lexNodeRel_wf)
  intro x y hxy
  have hdata := (pair_mem_maxLexRelation M).mp hxy
  obtain ⟨a, b, rfl⟩ := exists_nodeCode_of_mem_prod hdata.1
  obtain ⟨c, d, rfl⟩ := exists_nodeCode_of_mem_prod hdata.2.1
  have hnat := (pair_mem_maxLexRelation_nodeCode M a b c d).mp hxy
  simpa only [InvImage, nodeMeasure_nodeCode] using lexMeasure_rel_of_natMaxLex hnat

/-- The relation is contained in the square of the internal product. -/
theorem maxLexRelation_subset (M : ZFCTransModel.{u}) :
    maxLexRelation M ⊆ ZFSet.prod
      (internalProd M M.omega_mem M.omega_mem)
      (internalProd M M.omega_mem M.omega_mem) := by
  intro z hz
  rw [maxLexRelation, ZFSet.mem_pairSep] at hz
  obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

/-- A value used at a predecessor of `x`. -/
def Uses (R f x v : ZFSet.{u}) : Prop :=
  ∃ w : ZFSet.{u}, ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ f

/-- `y` is the least unused natural, if one exists. -/
def LeastFresh (R f x y : ZFSet.{u}) : Prop :=
  y ∈ ZFSet.omega ∧ (∀ v : ZFSet.{u}, Uses R f x v → v ≠ y) ∧
    ∀ k : ZFSet.{u}, k ∈ ZFSet.omega → k ∈ y → Uses R f x k

/-- No natural is unused. -/
def NoFresh (R f x : ZFSet.{u}) : Prop :=
  ∀ k : ZFSet.{u}, k ∈ ZFSet.omega → Uses R f x k

/-- Total least-fresh step, with `0` as the default in the degenerate case. -/
def FreshStep (R f x y : ZFSet.{u}) : Prop :=
  LeastFresh R f x y ∨ (y = ∅ ∧ NoFresh R f x)

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

abbrev StepVars := Fin 2 ⊕ Fin 3

def Rp {n : ℕ} : Term StepVars n := param (Sum.inl 0)
def Op {n : ℕ} : Term StepVars n := param (Sum.inl 1)
def Xp {n : ℕ} : Term StepVars n := param (Sum.inr 0)
def Fp {n : ℕ} : Term StepVars n := param (Sum.inr 1)
def Yp {n : ℕ} : Term StepVars n := param (Sum.inr 2)

/-- No value at a predecessor equals `y`. -/
def freshFormula : setLanguage.BoundedFormula StepVars 0 :=
  ((((pairMem (bvar 0) Xp Rp) ⊓ (pairMem (bvar 0) (bvar 1) Fp)).imp
    ((eq (bvar 1) Yp).imp .falsum)).all.all)

/-- There is a predecessor carrying the value in `bvar 0`. -/
def usedExists : setLanguage.BoundedFormula StepVars 1 :=
  (((pairMem (bvar 1) Xp Rp) ⊓ (pairMem (bvar 1) (bvar 2) Fp)) ⊓
    (eq (bvar 2) (bvar 0))).ex.ex

/-- Every natural strictly below `y` is used. -/
def belowUsedFormula : setLanguage.BoundedFormula StepVars 0 :=
  ((((mem (bvar 0) Op) ⊓ (mem (bvar 0) Yp)).imp usedExists).all)

/-- `y = ∅`. -/
def emptyFormula : setLanguage.BoundedFormula StepVars 0 :=
  (((mem (bvar 0) Yp).imp .falsum).all)

/-- Every natural is used. -/
def noFreshFormula : setLanguage.BoundedFormula StepVars 0 :=
  (((mem (bvar 0) Op).imp usedExists).all)

/-- The total recursive step. -/
def freshStepFormula : setLanguage.BoundedFormula StepVars 0 :=
  ((mem Yp Op) ⊓ (freshFormula ⊓ belowUsedFormula)) ⊔
    (emptyFormula ⊓ noFreshFormula)

end SetFormula

section StepSemantics

variable (M : ZFCTransModel.{u}) (R x f y : M.carrier)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

open ZFCForcingHL.SetFormula

/-- Semantics of the freshness conjunct. -/
theorem realize_freshFormula :
    (SetFormula.freshFormula.Realize (Sum.elim ![R, ⟨ZFSet.omega, M.omega_mem⟩] ![x, f, y]) ![]) ↔
      ∀ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 →
        ZFSet.pair w.1 v.1 ∈ f.1 → v ≠ y := by
  simp [SetFormula.freshFormula, SetFormula.Rp, SetFormula.Xp,
    SetFormula.Fp, SetFormula.Yp, SetFormula.realize_param,
    SetFormula.realize_bvar, FirstOrder.Language.BoundedFormula.Realize,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the used-value existential. -/
theorem realize_usedExists (k : M.carrier) :
    (SetFormula.usedExists.Realize (Sum.elim ![R, ⟨ZFSet.omega, M.omega_mem⟩] ![x, f, y]) ![k]) ↔
      ∃ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 ∧
        ZFSet.pair w.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.usedExists, SetFormula.Rp, SetFormula.Xp,
    SetFormula.Fp, SetFormula.realize_param, SetFormula.realize_bvar,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the minimality clause below a fresh output. -/
theorem realize_belowUsedFormula :
    (SetFormula.belowUsedFormula.Realize
      (Sum.elim ![R, ⟨ZFSet.omega, M.omega_mem⟩] ![x, f, y]) ![]) ↔
      ∀ k : M.carrier, k.1 ∈ ZFSet.omega → k.1 ∈ y.1 →
        ∃ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 ∧
          ZFSet.pair w.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.belowUsedFormula, SetFormula.Op, SetFormula.Yp,
    realize_usedExists]

/-- Semantics of the empty-output test. -/
theorem realize_emptyFormula :
    (SetFormula.emptyFormula.Realize
      (Sum.elim ![R, ⟨ZFSet.omega, M.omega_mem⟩] ![x, f, y]) ![]) ↔ y.1 = ∅ := by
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

/-- Semantics of the degenerate no-fresh-output clause. -/
theorem realize_noFreshFormula :
    (SetFormula.noFreshFormula.Realize
      (Sum.elim ![R, ⟨ZFSet.omega, M.omega_mem⟩] ![x, f, y]) ![]) ↔
      ∀ k : M.carrier, k.1 ∈ ZFSet.omega →
        ∃ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 ∧
          ZFSet.pair w.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.noFreshFormula, SetFormula.Op, realize_usedExists]

/-- Carrier and ambient formulations of `Uses` agree. -/
theorem uses_iff (v : M.carrier) :
    Uses R.1 f.1 x.1 v.1 ↔ ∃ w : M.carrier,
      ZFSet.pair w.1 x.1 ∈ R.1 ∧ ZFSet.pair w.1 v.1 ∈ f.1 := by
  constructor
  · rintro ⟨w, hwR, hwf⟩
    have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
    exact ⟨⟨w, hwM⟩, hwR, hwf⟩
  · rintro ⟨w, hwR, hwf⟩
    exact ⟨w.1, hwR, hwf⟩

/-- Exact semantics of the total recursive step. -/
theorem stepRealize_freshStep :
    InternalRecursion.StepRealize M.carrier SetFormula.freshStepFormula
      ![R, ⟨ZFSet.omega, M.omega_mem⟩] x f y ↔ FreshStep R.1 f.1 x.1 y.1 := by
  let v := Sum.elim ![R, ⟨ZFSet.omega, M.omega_mem⟩] ![x, f, y]
  change (SetFormula.freshStepFormula.Realize v ![] ↔ _)
  simp only [SetFormula.freshStepFormula,
    FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.Op, SetFormula.Yp,
    SetFormula.realize_param]
  rw [realize_freshFormula, realize_belowUsedFormula,
    realize_emptyFormula, realize_noFreshFormula]
  constructor
  · rintro (⟨hyω, hfresh, hbelow⟩ | ⟨hempty, hno⟩)
    · left
      refine ⟨hyω, ?_, ?_⟩
      · intro z hz
        obtain ⟨w, hwR, hwf⟩ := hz
        have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hwf).2
        have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
        intro heq
        exact hfresh ⟨w, hwM⟩ ⟨z, hzM⟩ hwR hwf (Subtype.ext heq)
      · intro k hkω hky
        have hkM : k ∈ M.carrier := M.transitive M.omega_mem hkω
        obtain ⟨w, v, hwR, hwf, hvk⟩ := hbelow ⟨k, hkM⟩ hkω hky
        exact ⟨w.1, hwR, by simpa [hvk] using hwf⟩
    · right
      exact ⟨hempty, by
        intro k hkω
        have hkM : k ∈ M.carrier := M.transitive M.omega_mem hkω
        obtain ⟨w, v, hwR, hwf, hvk⟩ := hno ⟨k, hkM⟩ hkω
        exact ⟨w.1, hwR, by simpa [hvk] using hwf⟩⟩
  · rintro (⟨hyω, hfresh, hbelow⟩ | ⟨hempty, hno⟩)
    · refine Or.inl ⟨hyω, ?_, ?_⟩
      · intro w v hwR hwf hv
        exact hfresh v.1 ((uses_iff M R x f v).mpr ⟨w, hwR, hwf⟩)
          (congrArg Subtype.val hv)
      · intro k hkω hky
        obtain ⟨w, hwR, hwf⟩ := hbelow k.1 hkω hky
        have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
        exact ⟨⟨w, hwM⟩, k, hwR, hwf, rfl⟩
    · refine Or.inr ⟨hempty, ?_⟩
      intro k hkω
      obtain ⟨w, hwR, hwf⟩ := hno k.1 hkω
      have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
      exact ⟨⟨w, hwM⟩, k, hwR, hwf, rfl⟩

end StepSemantics

section StepProperties

variable (M : ZFCTransModel.{u}) (R : M.carrier)

/-- The least-fresh step depends only on predecessor values. -/
theorem freshStep_extensional :
    InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, ⟨ZFSet.omega, M.omega_mem⟩] R := by
  intro x f g y hfg
  rw [stepRealize_freshStep, stepRealize_freshStep]
  have hu (v : ZFSet.{u}) : Uses R.1 f.1 x.1 v ↔ Uses R.1 g.1 x.1 v := by
    constructor <;> rintro ⟨w, hwR, hwv⟩
    · have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
      have hvM : v ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hwv).2
      exact ⟨w, hwR, (hfg ⟨w, hwM⟩ ⟨v, hvM⟩ hwR).mp hwv⟩
    · have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
      have hvM : v ∈ M.carrier := (mem_carrier_of_pair_mem g.2 hwv).2
      exact ⟨w, hwR, (hfg ⟨w, hwM⟩ ⟨v, hvM⟩ hwR).mpr hwv⟩
  simp only [FreshStep, LeastFresh, NoFresh, hu]

/-- The least-fresh step has a unique output. -/
theorem freshStep_unique :
    InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, ⟨ZFSet.omega, M.omega_mem⟩] ⟨ZFSet.omega, M.omega_mem⟩ := by
  intro x f y z hyω hzω hy hz
  rw [stepRealize_freshStep] at hy hz
  apply Subtype.ext
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · obtain h | h | h := ZFSet.IsOrdinal.mem_trichotomous
      (isOrdinal_omega.mem hyω) (isOrdinal_omega.mem hzω)
    · exact False.elim (hy.2.1 y.1 (hz.2.2 y.1 hyω h) rfl)
    · exact h
    · exact False.elim (hz.2.1 z.1 (hy.2.2 z.1 hzω h) rfl)
  · exact False.elim (hy.2.1 y.1 (hz.2 y.1 hy.1) rfl)
  · exact False.elim (hz.2.1 z.1 (hy.2 z.1 hz.1) rfl)
  · exact hy.1.trans hz.1.symm

/-- The least-fresh step is total, using `Nat.find` when a fresh numeral exists. -/
theorem freshStep_total :
    InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, ⟨ZFSet.omega, M.omega_mem⟩] ⟨ZFSet.omega, M.omega_mem⟩ := by
  classical
  intro x f
  by_cases h : ∃ k : ZFSet.{u}, k ∈ ZFSet.omega ∧
      ∀ v : ZFSet.{u}, Uses R.1 f.1 x.1 v → v ≠ k
  · obtain ⟨k, hkω, hfresh⟩ := h
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hkω
    let Q : ℕ → Prop := fun n => ∀ v : ZFSet.{u}, Uses R.1 f.1 x.1 v → v ≠ natZ n
    have hQ : ∃ n, Q n := ⟨n, hfresh⟩
    let N := Nat.find hQ
    have hNM : natZ N ∈ M.carrier := M.transitive M.omega_mem (natZ_mem_omega N)
    refine ⟨⟨natZ N, hNM⟩, natZ_mem_omega N, ?_⟩
    apply (stepRealize_freshStep M R x f ⟨natZ N, hNM⟩).mpr
    left
    refine ⟨natZ_mem_omega N, Nat.find_spec hQ, ?_⟩
    intro k hkω hky
    obtain ⟨j, rfl⟩ := mem_omega_iff.mp hkω
    have hjN : j < N := natZ_mem_natZ_iff.mp hky
    by_contra hnot
    have hQj : Q j := by
      intro v hv heq
      apply hnot
      simpa [heq] using hv
    exact (Nat.find_min hQ hjN) hQj
  · refine ⟨⟨∅, empty_mem M⟩, ZFSet.omega_zero, ?_⟩
    apply (stepRealize_freshStep M R x f ⟨∅, empty_mem M⟩).mpr
    right
    refine ⟨rfl, ?_⟩
    intro k hkω
    by_contra hnot
    apply h
    refine ⟨k, hkω, ?_⟩
    intro v hv heq
    apply hnot
    simpa [heq] using hv

end StepProperties

/-- The set of predecessors of a node is finite. -/
theorem predecessors_finite (M : ZFCTransModel.{u}) {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.prod ZFSet.omega ZFSet.omega) :
    {w : ZFSet.{u} | ZFSet.pair w x ∈ maxLexRelation M}.Finite := by
  obtain ⟨c, d, rfl⟩ := exists_nodeCode_of_mem_prod hx
  let K := max c d
  let S := (Set.Iic K) ×ˢ (Set.Iic K)
  have hS : S.Finite := (Set.finite_Iic K).prod (Set.finite_Iic K)
  apply (hS.image nodeCode).subset
  intro w hw
  have hwD := (pair_mem_maxLexRelation M).mp hw |>.1
  obtain ⟨a, b, rfl⟩ := exists_nodeCode_of_mem_prod hwD
  have hnat := (pair_mem_maxLexRelation_nodeCode M a b c d).mp hw
  have hmax : max a b ≤ K := by
    rcases hnat with h | ⟨h, _⟩
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq h
  refine ⟨(a, b), ?_, rfl⟩
  exact ⟨le_trans (Nat.le_max_left a b) hmax,
    le_trans (Nat.le_max_right a b) hmax⟩

/-- A functional graph has only finitely many values at the predecessors of a
node of the max-lexicographic product. -/
theorem used_finite_of_func (M : ZFCTransModel.{u}) {D f x : ZFSet.{u}}
    (hD : D = internalProd M M.omega_mem M.omega_mem)
    (hf : ZFSet.IsFunc D ZFSet.omega f) :
    {v : ZFSet.{u} | Uses (maxLexRelation M) f x v}.Finite := by
  have heq : {v : ZFSet.{u} | Uses (maxLexRelation M) f x v} =
      (fun w => funcVal f w) ''
        {w : ZFSet.{u} | ZFSet.pair w x ∈ maxLexRelation M} := by
    apply Set.ext
    intro v
    constructor
    · rintro ⟨w, hwR, hwv⟩
      exact ⟨w, hwR, isFunc_funcVal_eq hf hwv⟩
    · rintro ⟨w, hwR, rfl⟩
      have hwD : w ∈ D := by
        have hp := maxLexRelation_subset M hwR
        rw [hD]
        exact (ZFSet.pair_mem_prod.mp hp).1
      obtain ⟨v, hv, _⟩ := hf.2 w hwD
      exact ⟨w, hwR, by
        change ZFSet.pair w (funcVal f w) ∈ f
        rw [isFunc_funcVal_eq hf hv]
        exact hv⟩
  rw [heq]
  by_cases hx : x ∈ ZFSet.prod ZFSet.omega ZFSet.omega
  · exact (predecessors_finite M hx).image _
  · have hempty : {w : ZFSet.{u} | ZFSet.pair w x ∈ maxLexRelation M} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hx ((pair_mem_maxLexRelation M).mp hw).2.1
    rw [hempty]
    exact Set.finite_empty.image _

/-- A fresh numeral exists outside the finitely many predecessor values. -/
theorem exists_fresh_of_func (M : ZFCTransModel.{u}) {D f x : ZFSet.{u}}
    (hD : D = internalProd M M.omega_mem M.omega_mem)
    (hf : ZFSet.IsFunc D ZFSet.omega f) :
    ∃ k : ZFSet.{u}, k ∈ ZFSet.omega ∧
      ∀ v : ZFSet.{u}, Uses (maxLexRelation M) f x v → v ≠ k := by
  let U := {v : ZFSet.{u} | Uses (maxLexRelation M) f x v}
  have hU : U.Finite := used_finite_of_func M hD hf
  let S : Set ℕ := natZ ⁻¹' U
  have hS : S.Finite := Set.Finite.preimage natZ_injective.injOn hU
  obtain ⟨a, ha⟩ := hS.bddAbove
  refine ⟨natZ (a + 1), natZ_mem_omega (a + 1), ?_⟩
  intro v hv heq
  obtain ⟨w, hwR, hwv⟩ := hv
  have hvω : v ∈ ZFSet.omega := (ZFSet.pair_mem_prod.mp (hf.1 hwv)).2
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hvω
  have hnS : n ∈ S := ⟨w, hwR, hwv⟩
  have hnle : n ≤ a := ha hnS
  have hn : n = a + 1 := natZ_injective heq
  subst n
  exact (Nat.not_succ_le_self a) hnle

/-- Along a functional graph, the total step always takes its genuine
least-fresh branch rather than the degenerate default branch. -/
theorem leastFresh_of_freshStep_of_func (M : ZFCTransModel.{u})
    {D f x y : ZFSet.{u}} (hD : D = internalProd M M.omega_mem M.omega_mem)
    (hf : ZFSet.IsFunc D ZFSet.omega f) (h : FreshStep (maxLexRelation M) f x y) :
    LeastFresh (maxLexRelation M) f x y := by
  rcases h with h | h
  · exact h
  · exfalso
    obtain ⟨k, hkω, hfresh⟩ := exists_fresh_of_func M hD hf (x := x)
    exact hfresh k (h.2 k hkω) rfl

/-- An internal injection `ω × ω → ω`, obtained by least-fresh recursion on
max-lexicographic order. -/
theorem internalInj_omegaProd (M : ZFCTransModel.{u}) :
    InternalInj M (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega := by
  let D : M.carrier := ⟨internalProd M M.omega_mem M.omega_mem,
    internalProd_mem M M.omega_mem M.omega_mem⟩
  let R : M.carrier := ⟨maxLexRelation M, maxLexRelation_mem M⟩
  let B : M.carrier := ⟨ZFSet.omega, M.omega_mem⟩
  have hwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) :=
    wellFounded_maxLexRelation M
  have hext : InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, B] R := freshStep_extensional M R
  have hunique : InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, B] B := freshStep_unique M R
  have htotal : InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, B] B := freshStep_total M R
  obtain ⟨F, hF, hFrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.freshStepFormula ![R, B] D B R hwf hext hunique htotal
    (maxLexRelation_subset M)
  change ZFSet.IsFunc D.1 ZFSet.omega F.1 at hF
  have hInj : IsInternalInj M F.1 D.1 ZFSet.omega := by
    refine ⟨⟨F.2, hF⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hx₁M : x₁ ∈ M.carrier := M.transitive D.2 hx₁
    have hx₂M : x₂ ∈ M.carrier := M.transitive D.2 hx₂
    have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem F.2 h₂).2
    have hx₁raw : x₁ ∈ ZFSet.prod ZFSet.omega ZFSet.omega :=
      (mem_internalProd M M.omega_mem M.omega_mem).mp hx₁
    have hx₂raw : x₂ ∈ ZFSet.prod ZFSet.omega ZFSet.omega :=
      (mem_internalProd M M.omega_mem M.omega_mem).mp hx₂
    rcases maxLex_total M hx₁raw hx₂raw with heq | h12 | h21
    · exact heq
    · exfalso
      have hs := hFrec ⟨x₂, hx₂M⟩ ⟨y, hyM⟩ h₂
      have hfresh : FreshStep R.1 F.1 x₂ y :=
        (stepRealize_freshStep M R ⟨x₂, hx₂M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFresh R.1 F.1 x₂ y :=
        leastFresh_of_freshStep_of_func M (D := D.1) (f := F.1) (x := x₂)
          (y := y) rfl hF hfresh
      exact hleast.2.1 y ⟨x₁, h12, h₁⟩ rfl
    · exfalso
      have hs := hFrec ⟨x₁, hx₁M⟩ ⟨y, hyM⟩ h₁
      have hfresh : FreshStep R.1 F.1 x₁ y :=
        (stepRealize_freshStep M R ⟨x₁, hx₁M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFresh R.1 F.1 x₁ y :=
        leastFresh_of_freshStep_of_func M (D := D.1) (f := F.1) (x := x₁)
          (y := y) rfl hF hfresh
      exact hleast.2.1 y ⟨x₂, h21, h₂⟩ rfl
  have hprod : D.1 = ZFSet.prod ZFSet.omega ZFSet.omega := by
    change internalProd M M.omega_mem M.omega_mem =
      ZFSet.prod ZFSet.omega ZFSet.omega
    apply ZFSet.ext
    intro z
    exact mem_internalProd M M.omega_mem M.omega_mem
  rw [hprod] at hInj
  exact ⟨F.1, hInj⟩

#print axioms ZFCCohenLevy.OmegaPairing.internalInj_omegaProd

end ZFCCohenLevy.OmegaPairing


namespace ZFCCohenLevy

open FirstOrder
open ZFCForcingHL

universe u

/-- Unconditional internal countable closure of the concrete Lévy poset.
The pairing injection is constructed by max-lexicographic recursion. -/
theorem levySigmaClosed (M : ZFCTransModel.{u}) {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : LevySigmaClosed M hw :=
  levySigmaClosed_of_omegaPairing M hw (OmegaPairing.internalInj_omegaProd M)

#print axioms ZFCCohenLevy.levySigmaClosed

end ZFCCohenLevy


/-! ## Countable-cover arithmetic and cardinal preservation -/


set_option warningAsError true

namespace ZFCCohenLevy.OmegaOnePairing

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy
open ZFCCohenLevy.OmegaPairing

universe u

section MaxLex

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- Max-lexicographic relation on a prescribed product. -/
noncomputable def maxLexRelationOn {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.pairSep MaxLexGeneral (internalProd M ha hb) (internalProd M ha hb)

theorem maxLexRelationOn_mem {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : maxLexRelationOn M ha hb ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (internalProd_mem M ha hb) (internalProd_mem M ha hb) MaxLexGeneral
    SetFormula.maxLexFormula (fun i => Fin.elim0 i)
  intro e₁ e₂
  rw [binaryRealize_maxLexFormula]
  constructor
  · rintro ⟨a, b, c, d, u, v, he₁, he₂, hu, hv, h⟩
    exact ⟨a.1, b.1, c.1, d.1, he₁, he₂,
      by simpa only [SetMaxLex, ← hu, ← hv] using h⟩
  · rintro ⟨a, b, c, d, he₁, he₂, h⟩
    have hab : a ∪ b ∈ M.carrier := union_pair_mem M
      (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₁.2 he₁).1 (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₁.2 he₁).2
    have hcd : c ∪ d ∈ M.carrier := union_pair_mem M
      (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₂.2 he₂).1 (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₂.2 he₂).2
    exact ⟨⟨a, (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₁.2 he₁).1⟩,
      ⟨b, (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₁.2 he₁).2⟩,
      ⟨c, (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₂.2 he₂).1⟩,
      ⟨d, (ZFCCohenLevy.mem_components_of_pair_eq (M := M) e₂.2 he₂).2⟩,
      ⟨a ∪ b, hab⟩, ⟨c ∪ d, hcd⟩, he₁, he₂, rfl, rfl, h⟩

@[simp] theorem pair_mem_maxLexRelationOn {a b e₁ e₂ : ZFSet.{u}}
    {ha : a ∈ M.carrier} {hb : b ∈ M.carrier} :
    ZFSet.pair e₁ e₂ ∈ maxLexRelationOn M ha hb ↔
      e₁ ∈ ZFSet.prod a b ∧ e₂ ∈ ZFSet.prod a b ∧ MaxLexGeneral e₁ e₂ := by
  rw [maxLexRelationOn, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨(mem_internalProd M ha hb).mp hx, (mem_internalProd M ha hb).mp hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨e₁, (mem_internalProd M ha hb).mpr hx,
      e₂, (mem_internalProd M ha hb).mpr hy, rfl, h⟩

/-- Union of two ordinals is their maximum. -/
theorem ordinal_union_eq {a b : ZFSet.{u}}
    (ha : ZFSet.IsOrdinal a) (hb : ZFSet.IsOrdinal b) : a ∪ b = a ∨ a ∪ b = b := by
  rcases ZFSet.IsOrdinal.mem_trichotomous ha hb with hab | rfl | hba
  · right
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_union]
    constructor
    · rintro (hx | hx)
      · exact hb.mem_trans hx hab
      · exact hx
    · exact fun hx => Or.inr hx
  · left
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_union, or_self]
  · left
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_union]
    constructor
    · rintro (hx | hx)
      · exact hx
      · exact ha.mem_trans hx hba
    · exact fun hx => Or.inl hx

/-- The union of two ordinals is an ordinal. -/
theorem isOrdinal_union {a b : ZFSet.{u}}
    (ha : ZFSet.IsOrdinal a) (hb : ZFSet.IsOrdinal b) : ZFSet.IsOrdinal (a ∪ b) := by
  rcases ordinal_union_eq ha hb with h | h
  · rw [h]
    exact ha
  · rw [h]
    exact hb

/-- A measure into a nested lexicographic product of ordinals. -/
noncomputable def lexMeasureOrdinal (a b : ZFSet.{u}) : Ordinal × (Ordinal × Ordinal) :=
  (max (ZFSet.rank a) (ZFSet.rank b), (ZFSet.rank a, ZFSet.rank b))

/-- Nested product lexicographic relation on the measure. -/
def LexNodeRelOrdinal : Ordinal × (Ordinal × Ordinal) →
    Ordinal × (Ordinal × Ordinal) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem lexMeasure_rel_of_maxLex {a b c d : ZFSet.{u}}
    (h : MaxLexGeneral (ZFSet.pair a b) (ZFSet.pair c d)) :
    LexNodeRelOrdinal (lexMeasureOrdinal a b) (lexMeasureOrdinal c d) := by
  obtain ⟨a', b', c', d', he₁, he₂, h⟩ := h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
  have hr : max (ZFSet.rank a) (ZFSet.rank b) < max (ZFSet.rank c) (ZFSet.rank d) ∨
      (max (ZFSet.rank a) (ZFSet.rank b) = max (ZFSet.rank c) (ZFSet.rank d) ∧
        (ZFSet.rank a < ZFSet.rank c ∨
          (ZFSet.rank a = ZFSet.rank c ∧ ZFSet.rank b < ZFSet.rank d))) := by
    rcases h with huv | ⟨huv, hrest⟩
    · exact Or.inl (by
        simpa only [ZFSet.rank_union] using ZFSet.rank_lt_of_mem huv)
    · refine Or.inr ⟨?_, ?_⟩
      · simpa only [ZFSet.rank_union] using congrArg ZFSet.rank huv
      · rcases hrest with hac | ⟨hac, hbd⟩
        · exact Or.inl (ZFSet.rank_lt_of_mem hac)
        · exact Or.inr ⟨congrArg ZFSet.rank hac, ZFSet.rank_lt_of_mem hbd⟩
  simpa only [LexNodeRelOrdinal, lexMeasureOrdinal, Prod.lex_def] using hr

open Classical in
/-- Measure of an arbitrary set, using its ordered-pair decomposition. -/
noncomputable def nodeMeasureOrdinal (e : ZFSet.{u}) : Ordinal × (Ordinal × Ordinal) :=
  if h : ∃ a b : ZFSet.{u}, e = ZFSet.pair a b then
    lexMeasureOrdinal (Classical.choose h)
      (Classical.choose (Classical.choose_spec h))
  else (0, (0, 0))

@[simp] theorem nodeMeasureOrdinal_pair (a b : ZFSet.{u}) :
    nodeMeasureOrdinal (ZFSet.pair a b) = lexMeasureOrdinal a b := by
  classical
  unfold nodeMeasureOrdinal
  split_ifs with h
  · obtain ⟨ha, hb⟩ := ZFSet.pair_inj.mp
      (Classical.choose_spec (Classical.choose_spec h)).symm
    have heq : (Classical.choose h, Classical.choose (Classical.choose_spec h)) = (a, b) :=
      Prod.ext ha hb
    exact congrArg (fun p : ZFSet.{u} × ZFSet.{u} => lexMeasureOrdinal p.1 p.2) heq
  · exact False.elim (h ⟨a, b, rfl⟩)

/-- The nested lexicographic relation is well-founded. -/
theorem lexNodeRelOrdinal_wf : WellFounded LexNodeRelOrdinal := by
  rw [LexNodeRelOrdinal]
  exact wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)

/-- The max-lexicographic relation on a product is well-founded whenever both
 factors consist of ordinals. -/
theorem wellFounded_maxLexRelationOn {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (_haord : ∀ x ∈ a, ZFSet.IsOrdinal x) (_hbord : ∀ x ∈ b, ZFSet.IsOrdinal x) :
    WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ maxLexRelationOn M ha hb) := by
  refine Subrelation.wf (r := InvImage LexNodeRelOrdinal nodeMeasureOrdinal) ?_
    (InvImage.wf nodeMeasureOrdinal lexNodeRelOrdinal_wf)
  intro x y hxy
  have hdata := (pair_mem_maxLexRelationOn M).mp hxy
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hdata.1
  obtain ⟨c, hc, d, hd, rfl⟩ := ZFSet.mem_prod.mp hdata.2.1
  simpa only [InvImage, nodeMeasureOrdinal_pair] using
    lexMeasure_rel_of_maxLex hdata.2.2

/-- The relation is contained in the square of the internal product. -/
theorem maxLexRelationOn_subset {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    maxLexRelationOn M ha hb ⊆ ZFSet.prod
      (internalProd M ha hb) (internalProd M ha hb) := by
  intro z hz
  rw [maxLexRelationOn, ZFSet.mem_pairSep] at hz
  obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

/-- Totality of max-lexicographic order on ordinal pairs. -/
theorem maxLexGeneral_total {a b c d : ZFSet.{u}}
    (ha : ZFSet.IsOrdinal a) (hb : ZFSet.IsOrdinal b)
    (hc : ZFSet.IsOrdinal c) (hd : ZFSet.IsOrdinal d) :
    (a = c ∧ b = d) ∨ MaxLexGeneral (ZFSet.pair a b) (ZFSet.pair c d) ∨
      MaxLexGeneral (ZFSet.pair c d) (ZFSet.pair a b) := by
  have hu : ZFSet.IsOrdinal (a ∪ b) := isOrdinal_union ha hb
  have hv : ZFSet.IsOrdinal (c ∪ d) := isOrdinal_union hc hd
  have htotal : (a = c ∧ b = d) ∨ SetMaxLex a b c d ∨ SetMaxLex c d a b := by
    unfold SetMaxLex
    rcases ZFSet.IsOrdinal.mem_trichotomous hu hv with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases ZFSet.IsOrdinal.mem_trichotomous ha hc with hac | rfl | hca
      · exact Or.inr (Or.inl (Or.inr ⟨h, Or.inl hac⟩))
      · rcases ZFSet.IsOrdinal.mem_trichotomous hb hd with hbd | hbd | hbd
        · exact Or.inr (Or.inl (Or.inr ⟨h, Or.inr ⟨rfl, hbd⟩⟩))
        · exact Or.inl ⟨rfl, hbd⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨rfl, hbd⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl hca⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  rcases htotal with heq | h12 | h21
  · exact Or.inl heq
  · exact Or.inr (Or.inl ⟨a, b, c, d, rfl, rfl, h12⟩)
  · exact Or.inr (Or.inr ⟨c, d, a, b, rfl, rfl, h21⟩)

/-- Totality on the internal product. -/
theorem maxLex_totalOn {a b e₁ e₂ : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (haord : ∀ x ∈ a, ZFSet.IsOrdinal x) (hbord : ∀ x ∈ b, ZFSet.IsOrdinal x)
    (he₁ : e₁ ∈ ZFSet.prod a b) (he₂ : e₂ ∈ ZFSet.prod a b) :
    e₁ = e₂ ∨ ZFSet.pair e₁ e₂ ∈ maxLexRelationOn M ha hb ∨
      ZFSet.pair e₂ e₁ ∈ maxLexRelationOn M ha hb := by
  obtain ⟨a', ha', b', hb', rfl⟩ := ZFSet.mem_prod.mp he₁
  obtain ⟨c', hc', d', hd', rfl⟩ := ZFSet.mem_prod.mp he₂
  rcases maxLexGeneral_total (haord a' ha') (hbord b' hb') (haord c' hc') (hbord d' hd') with
    ⟨rfl, rfl⟩ | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ((pair_mem_maxLexRelationOn M).mpr ⟨he₁, he₂, h⟩))
  · exact Or.inr (Or.inr ((pair_mem_maxLexRelationOn M).mpr ⟨he₂, he₁, h⟩))

end MaxLex

section ProductMaps

variable {M : ZFCTransModel.{u}}

/-- Body of the graph of `j × j` on ordered pairs. -/
def productMapBody : setLanguage.BoundedFormula (Fin 1) 6 :=
  SetFormula.isKPair (SetFormula.bvar 0) (SetFormula.bvar 2)
      (SetFormula.bvar 3) ⊓
    (SetFormula.isKPair (SetFormula.bvar 1) (SetFormula.bvar 4)
      (SetFormula.bvar 5) ⊓
      (Architecture.pairMem (SetFormula.bvar 2) (SetFormula.bvar 4)
        (SetFormula.param 0) ⊓
        Architecture.pairMem (SetFormula.bvar 3) (SetFormula.bvar 5)
          (SetFormula.param 0)))

/-- The graph of `j × j` on ordered pairs. -/
def productMapFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  productMapBody.ex.ex.ex.ex

theorem binaryRealize_productMapFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 1 → C) (e o : C) :
    BinaryRealize C productMapFormula params e o ↔
      ∃ a b c d : C, e.1 = ZFSet.pair a.1 b.1 ∧ o.1 = ZFSet.pair c.1 d.1 ∧
        ZFSet.pair a.1 c.1 ∈ (params 0).1 ∧ ZFSet.pair b.1 d.1 ∈ (params 0).1 := by
  let _ := carrierStructure C
  change (productMapFormula.Realize params ![e, o] ↔ _)
  simp [productMapFormula, productMapBody, FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]

/-- The graph of `j × j`, constructed by Separation. -/
noncomputable def productMapGraph (M : ZFCTransModel.{u}) {j K : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hj : IsInternalMap M j K ZFSet.omega) : ZFSet.{u} :=
  CohenLevy.binaryGraph M productMapFormula ![⟨j, hj.1⟩]
    (CohenAdd.prod_mem M hK hK)
    (CohenAdd.prod_mem M M.omega_mem M.omega_mem)

theorem productMapGraph_mem (M : ZFCTransModel.{u}) {j K : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hj : IsInternalMap M j K ZFSet.omega) : productMapGraph M hK hj ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M productMapFormula _ _ _

theorem isInternalMap_productMapGraph (M : ZFCTransModel.{u}) {j K : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hj : IsInternalMap M j K ZFSet.omega) :
    IsInternalMap M (productMapGraph M hK hj) (ZFSet.prod K K)
      (ZFSet.prod ZFSet.omega ZFSet.omega) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro e o he hrel
    obtain ⟨a, b, c, d, heq, hoe, hac, hbd⟩ :=
      (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel
    have hc : c.1 ∈ ZFSet.omega := hj.mem_cod hac
    have hd : d.1 ∈ ZFSet.omega := hj.mem_cod hbd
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
theorem isInternalInj_productMapGraph (M : ZFCTransModel.{u}) {j K : ZFSet.{u}}
    (hK : K ∈ M.carrier) (hj : IsInternalInj M j K ZFSet.omega) :
    IsInternalInj M (productMapGraph M hK hj.isInternalMap) (ZFSet.prod K K)
      (ZFSet.prod ZFSet.omega ZFSet.omega) := by
  refine ⟨isInternalMap_productMapGraph M hK hj.isInternalMap, ?_⟩
  intro e₁ he₁ e₂ he₂ o h₁ h₂
  have he₁M : e₁ ∈ M.carrier := (mem_carrier_of_pair_mem
    (productMapGraph_mem M hK hj.isInternalMap) h₁).1
  have he₂M : e₂ ∈ M.carrier := (mem_carrier_of_pair_mem
    (productMapGraph_mem M hK hj.isInternalMap) h₂).1
  have hoM : o ∈ M.carrier := (mem_carrier_of_pair_mem
    (productMapGraph_mem M hK hj.isInternalMap) h₁).2
  have hrel₁ := (CohenLevy.pair_mem_binaryGraph M productMapFormula _
    (CohenAdd.prod_mem M hK hK) (CohenAdd.prod_mem M M.omega_mem M.omega_mem)
    ⟨e₁, he₁M⟩ ⟨o, hoM⟩).mp h₁
  have hrel₂ := (CohenLevy.pair_mem_binaryGraph M productMapFormula _
    (CohenAdd.prod_mem M hK hK) (CohenAdd.prod_mem M M.omega_mem M.omega_mem)
    ⟨e₂, he₂M⟩ ⟨o, hoM⟩).mp h₂
  obtain ⟨a₁, b₁, c₁, d₁, he₁q, ho₁, hac₁, hbd₁⟩ :=
    (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel₁.2.2
  obtain ⟨a₂, b₂, c₂, d₂, he₂q, ho₂, hac₂, hbd₂⟩ :=
    (binaryRealize_productMapFormula M.transitive M.pair_mem _ _ _).mp hrel₂.2.2
  have ho : ZFSet.pair c₁ d₁ = ZFSet.pair c₂ d₂ := ho₁.symm.trans ho₂
  obtain ⟨hc, hd⟩ := ZFSet.pair_inj.mp ho
  have hac₂' : ZFSet.pair a₂.1 c₁.1 ∈ j := by rwa [← hc] at hac₂
  have hbd₂' : ZFSet.pair b₂.1 d₁.1 ∈ j := by rwa [← hd] at hbd₂
  have he₁' : ZFSet.pair a₁.1 b₁.1 ∈ ZFSet.prod K K := by
    simpa only [← he₁q] using he₁
  have he₂' : ZFSet.pair a₂.1 b₂.1 ∈ ZFSet.prod K K := by
    simpa only [← he₂q] using he₂
  have ha : a₁.1 = a₂.1 := hj.2 a₁ (ZFSet.pair_mem_prod.mp he₁').1
    a₂ (ZFSet.pair_mem_prod.mp he₂').1 c₁ hac₁ hac₂'
  have hb : b₁.1 = b₂.1 := hj.2 b₁ (ZFSet.pair_mem_prod.mp he₁').2
    b₂ (ZFSet.pair_mem_prod.mp he₂').2 d₁ hbd₁ hbd₂'
  exact he₁q.trans ((congrArg₂ ZFSet.pair ha hb).trans he₂q.symm)

end ProductMaps

section Predecessors

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- Predecessors of `x` in the prescribed product. -/
noncomputable def predecessorSet {a b : ZFSet.{u}} (R x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun w => ZFSet.pair w x ∈ R) (internalProd M ha hb)

theorem predecessorSet_mem {a b : ZFSet.{u}} (R x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hx : x ∈ M.carrier) (hR : R ∈ M.carrier) : ZFCCohenLevy.OmegaOnePairing.predecessorSet M R x ha hb ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (internalProd_mem M ha hb) (fun w => ZFSet.pair w x ∈ R)
    (Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 0)
      (SetFormula.param 1)) ![⟨x, hx⟩, ⟨R, hR⟩]
  intro w _hw
  change ((Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 0)
    (SetFormula.param 1)).Realize ![⟨x, hx⟩, ⟨R, hR⟩] ![w] ↔ _)
  rw [Architecture.realize_pairMem M.transitive M.pair_mem]
  simp only [SetFormula.realize_bvar, SetFormula.realize_param, Matrix.cons_val_zero,
    Matrix.cons_val_one]

@[simp] theorem mem_predecessorSet {a b : ZFSet.{u}} (R x w : ZFSet.{u})
    {ha : a ∈ M.carrier} {hb : b ∈ M.carrier} :
    w ∈ ZFCCohenLevy.OmegaOnePairing.predecessorSet M R x ha hb ↔ w ∈ ZFSet.prod a b ∧ ZFSet.pair w x ∈ R := by
  rw [predecessorSet, ZFSet.mem_sep]
  exact and_congr_left (fun _ => mem_internalProd M ha hb)

/-- Predecessors of a node in `w × ω` are internally countable. -/
theorem internalInj_predecessorSet_omega {w c d R : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (hR : R ∈ M.carrier)
    (hRdef : R = maxLexRelationOn M hw.ordinal.1 M.omega_mem)
    (hc : c ∈ w) (hd : d ∈ ZFSet.omega) :
    InternalInj M (ZFCCohenLevy.OmegaOnePairing.predecessorSet M (maxLexRelationOn M hw.ordinal.1 M.omega_mem) (ZFSet.pair c d) hw.ordinal.1 M.omega_mem) ZFSet.omega := by
  subst R
  let K := c ∪ d
  have hcord : ZFSet.IsOrdinal c := hw.ordinal.2.mem hc
  have hdord : ZFSet.IsOrdinal d := isOrdinal_omega.mem hd
  have hK : K = c ∨ K = d := ordinal_union_eq hcord hdord
  have hKw : K ∈ w := by
    rcases hK with hK | hK
    · rw [hK]
      exact hc
    · rw [hK]
      exact hw.omega_subset hd
  let Ks := insert K K
  have hKsw : Ks ∈ w := ZFCCohenLevy.IsInternalOmega1.succ_mem M hw hKw
  have hcount : InternalInj M Ks ZFSet.omega :=
    hw.predecessors_countable Ks ⟨M.transitive hw.ordinal.1 hKsw, hw.ordinal.2.mem hKsw⟩ hKsw
  obtain ⟨j, hj⟩ := hcount
  let P := productMapGraph M (M.transitive hw.ordinal.1 hKsw) hj.isInternalMap
  have hP : IsInternalInj M P (ZFSet.prod Ks Ks)
      (ZFSet.prod ZFSet.omega ZFSet.omega) :=
    isInternalInj_productMapGraph M (M.transitive hw.ordinal.1 hKsw) hj
  have hsub : ZFCCohenLevy.OmegaOnePairing.predecessorSet M (maxLexRelationOn M hw.ordinal.1 M.omega_mem) (ZFSet.pair c d) hw.ordinal.1 M.omega_mem ⊆ ZFSet.prod Ks Ks := by
    intro e he
    obtain ⟨heprod, hrel⟩ := (mem_predecessorSet M
      (maxLexRelationOn M hw.ordinal.1 M.omega_mem) (ZFSet.pair c d) e).mp he
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp heprod
    obtain ⟨a', b', c', d', he₁, he₂, h⟩ :=
      (pair_mem_maxLexRelationOn M).mp hrel |>.2.2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    have haord : ZFSet.IsOrdinal a := hw.ordinal.2.mem ha
    have hbord : ZFSet.IsOrdinal b := isOrdinal_omega.mem hb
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
  have hpredM : ZFCCohenLevy.OmegaOnePairing.predecessorSet M (maxLexRelationOn M hw.ordinal.1 M.omega_mem) (ZFSet.pair c d) hw.ordinal.1 M.omega_mem ∈ M.carrier :=
    ZFCCohenLevy.OmegaOnePairing.predecessorSet_mem M
      (maxLexRelationOn M hw.ordinal.1 M.omega_mem) (ZFSet.pair c d)
      hw.ordinal.1 M.omega_mem (kuratowskiPair_mem M
      (M.transitive hw.ordinal.1 hc) (M.transitive M.omega_mem hd)) hR
  have hrestrict := CohenLevy.isInternalMap_restrictGraph (M := M) hP.isInternalMap hpredM hsub
  refine InternalInj.trans hpredM M.omega_mem
    ⟨CohenLevy.restrictGraph M hP.isInternalMap.1 hpredM, hrestrict, ?_⟩
    (OmegaPairing.internalInj_omegaProd M)
  intro e₁ he₁ e₂ he₂ o h₁ h₂
  exact hP.2 e₁ (hsub he₁) e₂ (hsub he₂) o
    ((CohenLevy.pair_mem_restrictGraph M hP.isInternalMap.1 hpredM).mp h₁).1
    ((CohenLevy.pair_mem_restrictGraph M hP.isInternalMap.1 hpredM).mp h₂).1

end Predecessors

section UsedValues

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- The set of values used at predecessors of `x`. -/
noncomputable def usedSet {a b : ZFSet.{u}} (R f x : ZFSet.{u})
    (_ha : a ∈ M.carrier) (_hb : b ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.sep (Uses R f x) b

/-- Formula for a used value; parameters are `R,x,f`. -/
def usedMemberBody : setLanguage.BoundedFormula (Fin 3) 2 :=
  Architecture.pairMem (SetFormula.bvar 1) (SetFormula.param 1)
      (SetFormula.param 0) ⊓
    Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 0)
      (SetFormula.param 2)

def usedMemberFormula : setLanguage.BoundedFormula (Fin 3) 1 :=
  usedMemberBody.ex

theorem unaryRealize_usedMemberFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 3 → C) (v : C) :
    UnaryRealize C usedMemberFormula params v ↔
      ∃ w : C, ZFSet.pair w.1 (params 1).1 ∈ (params 0).1 ∧
        ZFSet.pair w.1 v.1 ∈ (params 2).1 := by
  let _ := carrierStructure C
  change (usedMemberFormula.Realize params ![v] ↔ _)
  simp [usedMemberFormula, usedMemberBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair]

theorem usedSet_mem {a b : ZFSet.{u}} (R f x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hR : R ∈ M.carrier) (hx : x ∈ M.carrier) (hf : f ∈ M.carrier) :
    usedSet M R f x ha hb ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hb (Uses R f x)
    usedMemberFormula ![⟨R, hR⟩, ⟨x, hx⟩, ⟨f, hf⟩]
  intro v _hv
  rw [unaryRealize_usedMemberFormula M.transitive M.pair_mem]
  constructor
  · rintro ⟨w, hwR, hwf⟩
    exact ⟨w.1, hwR, hwf⟩
  · rintro ⟨w, hwR, hwf⟩
    have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem hR hwR).1
    exact ⟨⟨w, hwM⟩, hwR, hwf⟩

@[simp] theorem mem_usedSet {a b : ZFSet.{u}} (R f x v : ZFSet.{u})
    {ha : a ∈ M.carrier} {hb : b ∈ M.carrier} :
    v ∈ usedSet M R f x ha hb ↔ v ∈ b ∧ Uses R f x v := ZFSet.mem_sep

/-- The cover from predecessors to used values. -/
noncomputable def usedCover {a b c : ZFSet.{u}} (R f x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.pairSep (fun w v => ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ f)
    (predecessorSet M R x ha hb) (usedSet M R f x ha hc)

/-- Binary formula for the used cover; parameters are `R,x,f`. -/
def usedCoverFormula : setLanguage.BoundedFormula (Fin 3) 2 :=
  Architecture.pairMem (SetFormula.bvar 1) (SetFormula.param 1)
      (SetFormula.param 0) ⊓
    Architecture.pairMem (SetFormula.bvar 1) (SetFormula.bvar 0)
      (SetFormula.param 2)

theorem binaryRealize_usedCoverFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 3 → C) (v w : C) :
    BinaryRealize C usedCoverFormula params v w ↔
      ZFSet.pair w.1 (params 1).1 ∈ (params 0).1 ∧
        ZFSet.pair w.1 v.1 ∈ (params 2).1 := by
  let _ := carrierStructure C
  change (usedCoverFormula.Realize params ![v, w] ↔ _)
  simp [usedCoverFormula, Architecture.realize_pairMem htrans hpair]

theorem usedCover_mem {a b c : ZFSet.{u}} (R f x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (hR : R ∈ M.carrier) (hx : x ∈ M.carrier) (hf : f ∈ M.carrier) :
    usedCover M R f x ha hb hc ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (predecessorSet_mem M R x ha hb hx hR) (usedSet_mem M R f x ha hc hR hx hf)
    (fun w v => ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ f)
    usedCoverFormula ![⟨R, hR⟩, ⟨x, hx⟩, ⟨f, hf⟩]
  intro v w
  rw [binaryRealize_usedCoverFormula M.transitive M.pair_mem]
  rfl

@[simp] theorem pair_mem_usedCover {a b c : ZFSet.{u}} (R f x w v : ZFSet.{u})
    {ha : a ∈ M.carrier} {hb : b ∈ M.carrier} {hc : c ∈ M.carrier} :
    ZFSet.pair w v ∈ usedCover M R f x ha hb hc ↔
      w ∈ predecessorSet M R x ha hb ∧ v ∈ usedSet M R f x ha hc ∧
        ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ f := by
  rw [usedCover, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨w', hw, v', hv, he, h₁, h₂⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hw, hv, h₁, h₂⟩
  · rintro ⟨hw, hv, h₁, h₂⟩
    exact ⟨w, hw, v, hv, rfl, h₁, h₂⟩

/-- The used cover is functional and total. -/
theorem isFunc_usedCover {a b c : ZFSet.{u}} (R f x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (hRsub : R ⊆ ZFSet.prod (internalProd M ha hb) (internalProd M ha hb))
    (hf : ZFSet.IsFunc (internalProd M ha hb) c f) :
    ZFSet.IsFunc (predecessorSet M R x ha hb) (usedSet M R f x ha hc)
      (usedCover M R f x ha hb hc) := by
  constructor
  · intro z hz
    obtain ⟨w, hw, v, hv, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hw, hv⟩
  · intro w hw
    obtain ⟨hwP, hwR⟩ := (mem_predecessorSet M R x w).mp hw
    have hwD : w ∈ internalProd M ha hb := (ZFSet.pair_mem_prod.mp (hRsub hwR)).1
    obtain ⟨v, hwv, huniq⟩ := hf.2 w hwD
    have hvU : v ∈ usedSet M R f x ha hc := (mem_usedSet M R f x v).mpr
      ⟨(ZFSet.pair_mem_prod.mp (hf.1 hwv)).2, w, hwR, hwv⟩
    refine ⟨v, (pair_mem_usedCover M R f x w v).mpr ⟨hw, hvU, hwR, hwv⟩, ?_⟩
    intro u hwu
    obtain ⟨_, _, _, hwu'⟩ := (pair_mem_usedCover M R f x w u).mp hwu
    exact huniq u hwu'

/-- Every used value has a predecessor carrying it. -/
theorem usedCover_surjective {a b c : ZFSet.{u}} (R f x : ZFSet.{u})
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (hRsub : R ⊆ ZFSet.prod (internalProd M ha hb) (internalProd M ha hb)) :
    CHGraphs.GraphSurjective (usedCover M R f x ha hb hc) (usedSet M R f x ha hc) := by
  intro v hv
  obtain ⟨_hbv, w, hwR, hwv⟩ := (mem_usedSet M R f x v).mp hv
  have hwP : w ∈ predecessorSet M R x ha hb := (mem_predecessorSet M R x w).mpr
    ⟨(mem_internalProd M ha hb).mp ((ZFSet.pair_mem_prod.mp (hRsub hwR)).1), hwR⟩
  exact ⟨w, (pair_mem_usedCover M R f x w v).mpr ⟨hwP, hv, hwR, hwv⟩⟩

/-- Used values form an internally countable set. -/
theorem internalInj_usedSet_omega {w c d R f : ZFSet.{u}}
    (hw : IsInternalOmega1 M w)
    (hR : R ∈ M.carrier) (hRdef : R = maxLexRelationOn M hw.ordinal.1 M.omega_mem)
    (hRsub : R ⊆ ZFSet.prod (internalProd M hw.ordinal.1 M.omega_mem)
      (internalProd M hw.ordinal.1 M.omega_mem))
    (hfM : f ∈ M.carrier)
    (hf : ZFSet.IsFunc (internalProd M hw.ordinal.1 M.omega_mem) w f)
    (hc : c ∈ w) (hd : d ∈ ZFSet.omega) {x : ZFSet.{u}}
    (hx : x = ZFSet.pair c d) :
    InternalInj M (usedSet M R f x hw.ordinal.1 hw.ordinal.1) ZFSet.omega := by
  have hUsedM : usedSet M R f x hw.ordinal.1 hw.ordinal.1 ∈ M.carrier :=
    usedSet_mem M R f x hw.ordinal.1 hw.ordinal.1 hR
      (by
        rw [hx]
        exact kuratowskiPair_mem M (M.transitive hw.ordinal.1 hc)
          (M.transitive M.omega_mem hd)) hfM
  have hcoverM : usedCover M R f x hw.ordinal.1 M.omega_mem hw.ordinal.1 ∈ M.carrier :=
    usedCover_mem M R f x hw.ordinal.1 M.omega_mem hw.ordinal.1 hR
      (by
        rw [hx]
        exact kuratowskiPair_mem M (M.transitive hw.ordinal.1 hc)
          (M.transitive M.omega_mem hd)) hfM
  have hcover : ZFSet.IsFunc (predecessorSet M R (ZFSet.pair c d)
      hw.ordinal.1 M.omega_mem) (usedSet M R f x hw.ordinal.1 hw.ordinal.1)
      (usedCover M R f x hw.ordinal.1 M.omega_mem hw.ordinal.1) := by
    rw [← hx]
    exact isFunc_usedCover M R f x hw.ordinal.1 M.omega_mem hw.ordinal.1 hRsub hf
  have hsurj : CHGraphs.GraphSurjective
      (usedCover M R f x hw.ordinal.1 M.omega_mem hw.ordinal.1)
      (usedSet M R f x hw.ordinal.1 hw.ordinal.1) :=
    usedCover_surjective M R f x hw.ordinal.1 M.omega_mem hw.ordinal.1 hRsub
  have hback : InternalInj M (usedSet M R f x hw.ordinal.1 hw.ordinal.1)
      (predecessorSet M R (ZFSet.pair c d) hw.ordinal.1 M.omega_mem) :=
    ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
      ⟨hcoverM, hcover⟩ hsurj hUsedM
  have hpred : InternalInj M (predecessorSet M R (ZFSet.pair c d)
      hw.ordinal.1 M.omega_mem) ZFSet.omega := by
    rw [hRdef]
    exact internalInj_predecessorSet_omega M hw hR hRdef hc hd
  exact InternalInj.trans hUsedM M.omega_mem hback hpred

end UsedValues

section FreshStep

variable (M : ZFCTransModel.{u}) (R : M.carrier)

/-- `y` is the least unused ordinal below `w`. -/
def LeastFreshO (w f x y : ZFSet.{u}) : Prop :=
  y ∈ w ∧ (∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ y) ∧
    ∀ k : ZFSet.{u}, k ∈ w → k ∈ y → Uses R.1 f x k

/-- Every ordinal of `w` is used. -/
def NoFreshO (w f x : ZFSet.{u}) : Prop :=
  ∀ k : ZFSet.{u}, k ∈ w → Uses R.1 f x k

/-- Total least-fresh step with empty default in the degenerate case. -/
def FreshStepO (w f x y : ZFSet.{u}) : Prop :=
  LeastFreshO M R w f x y ∨ (y = ∅ ∧ NoFreshO M R w f x)

section StepSemantics

variable {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) (x f y : M.carrier)

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- Semantics of the freshness conjunct on an arbitrary internal ordinal. -/
theorem realize_freshFormulaO :
    (SetFormula.freshFormula.Realize (Sum.elim ![R, ⟨w, hw.ordinal.1⟩] ![x, f, y]) ![]) ↔
      ∀ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 →
        ZFSet.pair w.1 v.1 ∈ f.1 → v ≠ y := by
  simp [SetFormula.freshFormula, SetFormula.Rp, SetFormula.Xp,
    SetFormula.Fp, SetFormula.Yp, SetFormula.realize_param,
    SetFormula.realize_bvar, FirstOrder.Language.BoundedFormula.Realize,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the used-value existential on an arbitrary internal ordinal. -/
theorem realize_usedExistsO (k : M.carrier) :
    (SetFormula.usedExists.Realize (Sum.elim ![R, ⟨w, hw.ordinal.1⟩] ![x, f, y]) ![k]) ↔
      ∃ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 ∧
        ZFSet.pair w.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.usedExists, SetFormula.Rp, SetFormula.Xp,
    SetFormula.Fp, SetFormula.realize_param, SetFormula.realize_bvar,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Semantics of the minimality clause on an arbitrary internal ordinal. -/
theorem realize_belowUsedFormulaO :
    (SetFormula.belowUsedFormula.Realize
      (Sum.elim ![R, ⟨w, hw.ordinal.1⟩] ![x, f, y]) ![]) ↔
      ∀ k : M.carrier, k.1 ∈ w → k.1 ∈ y.1 →
        ∃ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 ∧
          ZFSet.pair w.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.belowUsedFormula, SetFormula.Op, SetFormula.Yp]
  constructor
  · intro h a b ha hay
    obtain ⟨w, v, hwR, hwf, hvk⟩ :=
      (realize_usedExistsO M R hw x f y ⟨a, b⟩).mp (h a b ha hay)
    exact ⟨w.1, hwR, by simpa [hvk] using hwf⟩
  · intro h a b ha hay
    obtain ⟨w, hwR, hwM, hwf⟩ := h a b ha hay
    exact (realize_usedExistsO M R hw x f y ⟨a, b⟩).mpr
      ⟨⟨w, hwM⟩, ⟨a, b⟩, hwR, hwf, rfl⟩

/-- Semantics of the empty-output test. -/
theorem realize_emptyFormulaO :
    (SetFormula.emptyFormula.Realize
      (Sum.elim ![R, ⟨w, hw.ordinal.1⟩] ![x, f, y]) ![]) ↔ y.1 = ∅ := by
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

/-- Semantics of the degenerate no-fresh-output clause on `w`. -/
theorem realize_noFreshFormulaO :
    (SetFormula.noFreshFormula.Realize
      (Sum.elim ![R, ⟨w, hw.ordinal.1⟩] ![x, f, y]) ![]) ↔
      ∀ k : M.carrier, k.1 ∈ w →
        ∃ w v : M.carrier, ZFSet.pair w.1 x.1 ∈ R.1 ∧
          ZFSet.pair w.1 v.1 ∈ f.1 ∧ v = k := by
  simp [SetFormula.noFreshFormula, SetFormula.Op]
  constructor
  · intro h a b ha
    obtain ⟨w, v, hwR, hwf, hvk⟩ :=
      (realize_usedExistsO M R hw x f y ⟨a, b⟩).mp (h a b ha)
    exact ⟨w.1, hwR, by simpa [hvk] using hwf⟩
  · intro h a b ha
    obtain ⟨w, hwR, hwM, hwf⟩ := h a b ha
    exact (realize_usedExistsO M R hw x f y ⟨a, b⟩).mpr
      ⟨⟨w, hwM⟩, ⟨a, b⟩, hwR, hwf, rfl⟩

/-- Exact semantics of the total recursive step on an internal `ω₁`. -/
theorem stepRealize_freshStepO :
    InternalRecursion.StepRealize M.carrier SetFormula.freshStepFormula
      ![R, ⟨w, hw.ordinal.1⟩] x f y ↔ FreshStepO M R w f.1 x.1 y.1 := by
  let v := Sum.elim ![R, ⟨w, hw.ordinal.1⟩] ![x, f, y]
  change (SetFormula.freshStepFormula.Realize v ![] ↔ _)
  simp only [SetFormula.freshStepFormula,
    FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf,
    SetFormula.realize_mem, SetFormula.Op, SetFormula.Yp,
    SetFormula.realize_param]
  rw [realize_freshFormulaO M R hw x f y, realize_belowUsedFormulaO M R hw x f y,
    realize_emptyFormulaO M R hw x f y, realize_noFreshFormulaO M R hw x f y]
  constructor
  · rintro (⟨hyw, hfresh, hbelow⟩ | ⟨hempty, hno⟩)
    · left
      refine ⟨hyw, ?_, ?_⟩
      · intro z hz
        obtain ⟨w, hwR, hwf⟩ := hz
        have hzM : z ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hwf).2
        have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
        intro heq
        exact hfresh ⟨w, hwM⟩ ⟨z, hzM⟩ hwR hwf (Subtype.ext heq)
      · intro k hkw hky
        have hkM : k ∈ M.carrier := M.transitive hw.ordinal.1 hkw
        obtain ⟨w, v, hwR, hwf, hvk⟩ := hbelow ⟨k, hkM⟩ hkw hky
        exact ⟨w.1, hwR, by simpa [hvk] using hwf⟩
    · right
      exact ⟨hempty, by
        intro k hkw
        have hkM : k ∈ M.carrier := M.transitive hw.ordinal.1 hkw
        obtain ⟨w, v, hwR, hwf, hvk⟩ := hno ⟨k, hkM⟩ hkw
        exact ⟨w.1, hwR, by simpa [hvk] using hwf⟩⟩
  · rintro (⟨hyw, hfresh, hbelow⟩ | ⟨hempty, hno⟩)
    · refine Or.inl ⟨hyw, ?_, ?_⟩
      · intro w v hwR hwf hv
        exact hfresh v.1 ((uses_iff M R x f v).mpr ⟨w, hwR, hwf⟩)
          (congrArg Subtype.val hv)
      · intro k hkw hky
        obtain ⟨w, hwR, hwf⟩ := hbelow k.1 hkw hky
        have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
        exact ⟨⟨w, hwM⟩, k, hwR, hwf, rfl⟩
    · refine Or.inr ⟨hempty, ?_⟩
      intro k hkw
      obtain ⟨w, hwR, hwf⟩ := hno k.1 hkw
      have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
      exact ⟨⟨w, hwM⟩, k, hwR, hwf, rfl⟩

end StepSemantics

section StepProperties

variable {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)

/-- The least-fresh step depends only on predecessor values. -/
theorem freshStep_extensionalO :
    InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, ⟨w, hw.ordinal.1⟩] R := by
  intro x f g y hfg
  rw [stepRealize_freshStepO M R hw, stepRealize_freshStepO M R hw]
  have hu (v : ZFSet.{u}) : Uses R.1 f x v ↔ Uses R.1 g.1 x.1 v := by
    constructor <;> rintro ⟨w, hwR, hwv⟩
    · have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
      have hvM : v ∈ M.carrier := (mem_carrier_of_pair_mem f.2 hwv).2
      exact ⟨w, hwR, (hfg ⟨w, hwM⟩ ⟨v, hvM⟩ hwR).mp hwv⟩
    · have hwM : w ∈ M.carrier := (mem_carrier_of_pair_mem R.2 hwR).1
      have hvM : v ∈ M.carrier := (mem_carrier_of_pair_mem g.2 hwv).2
      exact ⟨w, hwR, (hfg ⟨w, hwM⟩ ⟨v, hvM⟩ hwR).mpr hwv⟩
  simp only [FreshStepO, LeastFreshO, NoFreshO, hu]

/-- The least-fresh step has a unique output. -/
theorem freshStep_uniqueO :
    InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, ⟨w, hw.ordinal.1⟩] ⟨w, hw.ordinal.1⟩ := by
  intro x f y z hyw hzw hy hz
  rw [stepRealize_freshStepO M R hw] at hy hz
  apply Subtype.ext
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · obtain h | h | h := ZFSet.IsOrdinal.mem_trichotomous
      (hw.ordinal.2.mem hyw) (hw.ordinal.2.mem hzw)
    · exact False.elim (hy.2.1 y.1 (hz.2.2 y.1 hyw h) rfl)
    · exact h
    · exact False.elim (hz.2.1 z.1 (hy.2.2 z.1 hzw h) rfl)
  · exact False.elim (hy.2.1 y.1 (hz.2 y.1 hy.1) rfl)
  · exact False.elim (hz.2.1 z.1 (hy.2 z.1 hz.1) rfl)
  · exact hy.1.trans hz.1.symm

/-- There is always an unused ordinal in `w`. -/
theorem exists_freshO {D f x : ZFSet.{u}}
    (hD : D = internalProd M hw.ordinal.1 M.omega_mem)
    (hxD : x ∈ D)
    (hRdef : R.1 = maxLexRelationOn M hw.ordinal.1 M.omega_mem)
    (hRsub : R.1 ⊆ ZFSet.prod (internalProd M hw.ordinal.1 M.omega_mem)
      (internalProd M hw.ordinal.1 M.omega_mem))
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
  have hxD' : x ∈ internalProd M hw.ordinal.1 M.omega_mem := by rwa [hD] at hxD
  obtain ⟨c, hc, d, hd, hx⟩ := ZFSet.mem_prod.mp
    ((mem_internalProd M hw.ordinal.1 M.omega_mem).mp hxD')
  have hcount := internalInj_usedSet_omega M hw R.2 hRdef
    hRsub hfM (by rw [hD] at hf; exact hf) hc hd hx
  exact hw.uncountable (hUsed ▸ hcount)

/-- The least-fresh step is total, using the well-order of `w`. -/
theorem freshStep_totalO :
    InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, ⟨w, hw.ordinal.1⟩] ⟨w, hw.ordinal.1⟩ := by
  classical
  intro x f
  by_cases h : ∃ k : ZFSet.{u}, k ∈ w ∧
      ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ k
  · let Q : Set ↥w := {k | ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ k.1}
    have hQ : Q.Nonempty := by
      obtain ⟨k, hk, hfresh⟩ := h
      exact ⟨⟨k, hk⟩, hfresh⟩
    have hwf : WellFounded (Subrel (· ∈ ·) (· ∈ w)) := hw.ordinal.2.isWellOrder.wf
    obtain ⟨k, hkQ, hmin⟩ := hwf.has_min Q hQ
    have hkM : k.1 ∈ M.carrier := M.transitive hw.ordinal.1 k.2
    refine ⟨⟨k.1, hkM⟩, k.2, ?_⟩
    apply (stepRealize_freshStepO M R hw x f ⟨k.1, hkM⟩).mpr
    left
    refine ⟨k.2, hkQ, ?_⟩
    intro l hlw hlk
    by_contra hnot
    have hlQ : ∀ v : ZFSet.{u}, Uses R.1 f x v → v ≠ l := by
      intro v hv heq
      apply hnot
      simpa [heq] using hv
    exact hmin ⟨l, hlw⟩ hlQ hlk
  · refine ⟨⟨∅, empty_mem M⟩, hw.omega_subset ZFSet.omega_zero, ?_⟩
    apply (stepRealize_freshStepO M R hw x f ⟨∅, empty_mem M⟩).mpr
    right
    refine ⟨rfl, ?_⟩
    intro k hkw
    by_contra hnot
    apply h
    refine ⟨k, hkw, ?_⟩
    intro v hv heq
    apply hnot
    simpa [heq] using hv

/-- A functional graph always takes the genuine least-fresh branch. -/
theorem leastFresh_of_freshStep_of_funcO {D f x y : ZFSet.{u}}
    (hD : D = internalProd M hw.ordinal.1 M.omega_mem) (hxD : x ∈ D)
    (hRdef : R.1 = maxLexRelationOn M hw.ordinal.1 M.omega_mem)
    (hRsub : R.1 ⊆ ZFSet.prod (internalProd M hw.ordinal.1 M.omega_mem)
      (internalProd M hw.ordinal.1 M.omega_mem))
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc D w f)
    (h : FreshStepO M R w f x y) : LeastFreshO M R w f x y := by
  rcases h with h | h
  · exact h
  · exfalso
    obtain ⟨k, hkw, hfresh⟩ := exists_freshO M R hw hD hxD hRdef hRsub hfM hf
    exact hfresh k (h.2 k hkw) rfl

end StepProperties

end FreshStep

section Main

variable {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)

include hw

/-- An internal injection `w × ω → w`, by least-fresh recursion on the
 max-lexicographic order. -/
theorem internalInj_omegaOneProd : InternalInj M (ZFSet.prod w ZFSet.omega) w := by
  let D : M.carrier := ⟨internalProd M hw.ordinal.1 M.omega_mem,
    internalProd_mem M hw.ordinal.1 M.omega_mem⟩
  let R : M.carrier := ⟨maxLexRelationOn M hw.ordinal.1 M.omega_mem,
    maxLexRelationOn_mem M hw.ordinal.1 M.omega_mem⟩
  let B : M.carrier := ⟨w, hw.ordinal.1⟩
  have hwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) :=
    wellFounded_maxLexRelationOn M hw.ordinal.1 M.omega_mem
      (fun x hx => hw.ordinal.2.mem hx) (fun x hx => isOrdinal_omega.mem hx)
  have hext : InternalRecursion.StepExtensional M SetFormula.freshStepFormula
      ![R, B] R := freshStep_extensionalO M R hw
  have hunique : InternalRecursion.StepUnique M SetFormula.freshStepFormula
      ![R, B] B := freshStep_uniqueO M R hw
  have htotal : InternalRecursion.StepTotal M SetFormula.freshStepFormula
      ![R, B] B := freshStep_totalO M R hw
  obtain ⟨F, hF, hFrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.freshStepFormula ![R, B] D B R hwf hext hunique htotal
    (maxLexRelationOn_subset M hw.ordinal.1 M.omega_mem)
  change ZFSet.IsFunc D.1 w F.1 at hF
  have hInj : IsInternalInj M F.1 D.1 w := by
    refine ⟨⟨F.2, hF⟩, ?_⟩
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hx₁M : x₁ ∈ M.carrier := M.transitive D.2 hx₁
    have hx₂M : x₂ ∈ M.carrier := M.transitive D.2 hx₂
    have hyM : y ∈ M.carrier := (mem_carrier_of_pair_mem F.2 h₂).2
    have hx₁raw : x₁ ∈ ZFSet.prod w ZFSet.omega :=
      (mem_internalProd M hw.ordinal.1 M.omega_mem).mp hx₁
    have hx₂raw : x₂ ∈ ZFSet.prod w ZFSet.omega :=
      (mem_internalProd M hw.ordinal.1 M.omega_mem).mp hx₂
    rcases maxLex_totalOn M hw.ordinal.1 M.omega_mem
      (fun x hx => hw.ordinal.2.mem hx) (fun x hx => isOrdinal_omega.mem hx)
      hx₁raw hx₂raw with heq | h12 | h21
    · exact heq
    · exfalso
      have hs := hFrec ⟨x₂, hx₂M⟩ ⟨y, hyM⟩ h₂
      have hfresh : FreshStepO M R w F.1 x₂ y :=
        (stepRealize_freshStepO M R hw ⟨x₂, hx₂M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFreshO M R w F.1 x₂ y :=
        leastFresh_of_freshStep_of_funcO M R hw rfl hx₂ rfl
          (maxLexRelationOn_subset M hw.ordinal.1 M.omega_mem) F.2 hF hfresh
      exact hleast.2.1 y ⟨x₁, h12, h₁⟩ rfl
    · exfalso
      have hs := hFrec ⟨x₁, hx₁M⟩ ⟨y, hyM⟩ h₁
      have hfresh : FreshStepO M R w F.1 x₁ y :=
        (stepRealize_freshStepO M R hw ⟨x₁, hx₁M⟩ F ⟨y, hyM⟩).mp hs
      have hleast : LeastFreshO M R w F.1 x₁ y :=
        leastFresh_of_freshStep_of_funcO M R hw rfl hx₁ rfl
          (maxLexRelationOn_subset M hw.ordinal.1 M.omega_mem) F.2 hF hfresh
      exact hleast.2.1 y ⟨x₂, h21, h₂⟩ rfl
  have hprod : D.1 = ZFSet.prod w ZFSet.omega := by
    apply ZFSet.ext
    intro z
    exact mem_internalProd M hw.ordinal.1 M.omega_mem
  rw [hprod] at hInj
  exact ⟨F.1, hInj⟩

#print axioms ZFCCohenLevy.OmegaOnePairing.internalInj_omegaOneProd

end Main

end ZFCCohenLevy.OmegaOnePairing


/-! ## Countable-cover arithmetic (reused from the verified,
not-yet-integrated smy6232o4/m3 artifact). -/


set_option warningAsError true

namespace ZFCCohenLevy.CoverArithmetic

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy

universe u

section UniformFamilies

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- A common bound for graphs into `ω` on subfamilies of `C`. -/
noncomputable def coverInjectionBound {C : ZFSet.{u}} (hC : C ∈ M.carrier) : ZFSet.{u} :=
  internalPowerset M (internalProd M hC M.omega_mem)
    (internalProd_mem M hC M.omega_mem)

theorem coverInjectionBound_mem {C : ZFSet.{u}} (hC : C ∈ M.carrier) :
    coverInjectionBound M hC ∈ M.carrier := internalPowerset_mem M _

@[simp] theorem mem_coverInjectionBound {C g : ZFSet.{u}} {hC : C ∈ M.carrier} :
    g ∈ coverInjectionBound M hC ↔ g ∈ M.carrier ∧ g ⊆ ZFSet.prod C ZFSet.omega := by
  rw [coverInjectionBound, mem_internalPowerset]
  apply and_congr_right
  intro _hgM
  constructor <;> intro h z hz
  · exact (mem_internalProd M hC M.omega_mem).mp (h hz)
  · exact (mem_internalProd M hC M.omega_mem).mpr (h hz)

/-- Tagged pairs `(D,g)` with `g : D ↪ ω`. -/
noncomputable def coverInjectionRelations {S C : ZFSet.{u}}
    (_hS : S ∈ M.carrier) (hC : C ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.pairSep (fun D g => ZFSet.IsFunc D ZFSet.omega g ∧
    CHGraphs.GraphInjective g D) S (coverInjectionBound M hC)

theorem coverInjectionRelations_mem {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier) :
    coverInjectionRelations M hS hC ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hS (coverInjectionBound_mem M hC)
    (fun D g => ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D)
    ZFCCohenLevy.SetFormula.levyInjectionBody
    ![⟨ZFSet.omega, M.omega_mem⟩, ⟨S, hS⟩]
  intro D g
  change (ZFCCohenLevy.SetFormula.levyInjectionBody.Realize
    ![⟨ZFSet.omega, M.omega_mem⟩, ⟨S, hS⟩] ![g, D] ↔ _)
  simp only [ZFCCohenLevy.SetFormula.levyInjectionBody,
    FirstOrder.Language.BoundedFormula.realize_inf]
  rw [realize_levyEntries, realize_levyFunctional, realize_levyDomain,
    realize_levyInjective]
  constructor
  · rintro ⟨he, hf, hd, hi⟩
    have hfunc : ZFSet.IsFunc D.1 ZFSet.omega g.1 :=
      (internalIsFunc_iff _ _ _).mp ⟨he, hf, hd⟩
    exact ⟨hfunc, (internalGraphInjective_iff M D g hfunc).mp hi⟩
  · rintro ⟨hfunc, hinj⟩
    have hi : InternalIsFunc M.carrier ZFSet.omega D.1 g.1 :=
      (internalIsFunc_iff (M := M) ⟨ZFSet.omega, M.omega_mem⟩ D g).mpr hfunc
    exact ⟨hi.1, hi.2.1, hi.2.2,
      (internalGraphInjective_iff M D g hfunc).mpr hinj⟩

@[simp] theorem pair_mem_coverInjectionRelations {S C D g : ZFSet.{u}}
    {hS : S ∈ M.carrier} {hC : C ∈ M.carrier} :
    ZFSet.pair D g ∈ coverInjectionRelations M hS hC ↔
      D ∈ S ∧ g ∈ coverInjectionBound M hC ∧ ZFSet.IsFunc D ZFSet.omega g ∧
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
      (firstProjectionGraph (coverInjectionRelations M hS hC) S) r S
        (coverInjectionRelations M hS hC))
    (secondProjectionGraph (coverInjectionRelations M hS hC)
      (coverInjectionBound M hC)) S (coverInjectionBound M hC)

theorem uniformCoverInjectionGraph_spec {S C r : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier)
    (hr : IsInternalWellOrder M.carrier (coverInjectionRelations M hS hC) r)
    (hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C ZFSet.omega) :
    uniformCoverInjectionGraph M hS hC r ∈ M.carrier ∧
      ZFSet.IsFunc S (coverInjectionBound M hC)
        (uniformCoverInjectionGraph M hS hC r) ∧
      ∀ {D g : ZFSet.{u}}, ZFSet.pair D g ∈ uniformCoverInjectionGraph M hS hC r →
        IsInternalInj M g D ZFSet.omega := by
  let T := coverInjectionRelations M hS hC
  let B := coverInjectionBound M hC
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
    have hgB : g ∈ B := (mem_coverInjectionBound M).mpr ⟨hgM, hsub⟩
    have hp : ZFSet.pair D g ∈ T := (pair_mem_coverInjectionRelations (hS := hS) (hC := hC)).mpr
      ⟨hD, hgB, hfunc, hinj⟩
    exact ⟨ZFSet.pair D g, pair_mem_firstProjectionGraph.mpr ⟨hp, hD, g, rfl⟩⟩
  let sec := ZFCForcingAudit.leastPreimageGraph (firstProjectionGraph T S) r S T
  have hsecM : sec ∈ M.carrier :=
    ZFCForcingAudit.leastPreimageGraph_mem (asPreChoiceModel M)
      (firstProjectionGraph_mem M (coverInjectionRelations_mem M hS hC) hS) hr.relation_mem hS
      (coverInjectionRelations_mem M hS hC) hfirst
  have hsec : ZFSet.IsFunc S T sec :=
    ZFCForcingAudit.isFunc_leastPreimageGraph (asPreChoiceModel M)
      (firstProjectionGraph_mem M (coverInjectionRelations_mem M hS hC) hS) hr hS
      (coverInjectionRelations_mem M hS hC) hfirst hsurj
  have hFM : uniformCoverInjectionGraph M hS hC r ∈ M.carrier :=
    compGraph_mem M hsecM (secondProjectionGraph_mem M (coverInjectionRelations_mem M hS hC)
      (coverInjectionBound_mem M hC)) hS (coverInjectionBound_mem M hC)
  have hF : ZFSet.IsFunc S B (uniformCoverInjectionGraph M hS hC r) :=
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
  have hd := (pair_mem_coverInjectionRelations (hS := hS) (hC := hC)).mp hpT
  have hgM : g ∈ M.carrier := (mem_carrier_of_pair_mem hFM hDg).2
  exact ⟨⟨hgM, hd.2.2.1⟩, hd.2.2.2⟩

/-- Choice in the ground model supplies the tagged-injection well-order. -/
theorem exists_uniformCoverInjectionGraph {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier)
    (hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C ZFSet.omega) :
    ∃ F : ZFSet.{u}, F ∈ M.carrier ∧
      ZFSet.IsFunc S (coverInjectionBound M hC) F ∧
      ∀ {D g : ZFSet.{u}}, ZFSet.pair D g ∈ F → IsInternalInj M g D ZFSet.omega := by
  obtain ⟨r, hr⟩ := M.choice (coverInjectionRelations_mem M hS hC)
  exact ⟨uniformCoverInjectionGraph M hS hC r,
    uniformCoverInjectionGraph_spec M hS hC hr hcover⟩

end UniformFamilies

section FamilyCodes

variable (M : ZFCTransModel.{u})

/-- Codes in the inverse relations of a family indexed by `a`. -/
noncomputable def familyCodeSet {a : ZFSet.{u}} (ha : a ∈ M.carrier)
    (s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (InverseCodePred s) (internalProd M ha M.omega_mem)

theorem familyCodeSet_mem {a s : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hsM : s ∈ M.carrier) : familyCodeSet M ha s ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (internalProd_mem M ha M.omega_mem) (InverseCodePred s)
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
    e ∈ familyCodeSet M ha s ↔
      e ∈ ZFSet.prod a ZFSet.omega ∧ InverseCodePred s e := by
  rw [familyCodeSet, ZFSet.mem_sep]
  exact and_congr_left (fun _ => mem_internalProd M ha M.omega_mem)

/-- The cover from inverse codes to the union domain. -/
noncomputable def familyCodeCover {a : ZFSet.{u}} (ha : a ∈ M.carrier)
    (s d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (InverseCoverPred s) (familyCodeSet M ha s) d

theorem familyCodeCover_mem {a s d : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hsM : s ∈ M.carrier) (hdM : d ∈ M.carrier) :
    familyCodeCover M ha s d ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (familyCodeSet_mem M ha hsM) hdM (InverseCoverPred s)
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
    ZFSet.pair e x ∈ familyCodeCover M ha s d ↔
      e ∈ familyCodeSet M ha s ∧ x ∈ d ∧ InverseCoverPred s e x := by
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

variable {M : ZFCTransModel.{u}} {a w R dseq gseq F : ZFSet.{u}}

/-- A value linked to a code lies in the family union. -/
theorem family_value_mem_union (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega)
    {n g x m : ZFSet.{u}} (hng : ZFSet.pair n g ∈ gseq)
    (hxm : ZFSet.pair x m ∈ g) : x ∈ familyUnion M ha dseq hdM hd := by
  obtain ⟨δ, hnδ, hδg⟩ := hlink hng
  have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
  have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
  have hn : n ∈ a := (ZFSet.pair_mem_prod.mp (hd.1 hnδ)).1
  exact (mem_familyUnion M ha hdM hd).mpr ⟨n, δ, hn, hnδ, hxδ⟩

/-- The inverse-code cover is total and functional on the family union. -/
theorem isFunc_familyCodeCover (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    ZFSet.IsFunc (familyCodeSet M ha gseq) (familyUnion M ha dseq hdM hd)
      (familyCodeCover M ha gseq (familyUnion M ha dseq hdM hd)) := by
  constructor
  · intro z hz
    obtain ⟨e, he, x, hx, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨he, hx⟩
  · intro e he
    obtain ⟨n, m, g, x, heq, hng, hxm⟩ := (mem_familyCodeSet M).mp he |>.2
    have hxU : x ∈ familyUnion M ha dseq hdM hd :=
      family_value_mem_union ha hdM hd hlink hF hng hxm
    refine ⟨x, (pair_mem_familyCodeCover M).mpr
      ⟨he, hxU, n, m, g, heq, hng, hxm⟩, ?_⟩
    intro y hy
    obtain ⟨_he, _hyU, n', m', g', heq', hng', hym'⟩ :=
      (pair_mem_familyCodeCover M).mp hy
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
    have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
    have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
    have hyδ : y ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hym')).1
    exact (hi.2 x hxδ y hyδ m hxm hym').symm

/-- Every point of the family union has an inverse code. -/
theorem familyCodeCover_surjective (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    CHGraphs.GraphSurjective
      (familyCodeCover M ha gseq (familyUnion M ha dseq hdM hd))
      (familyUnion M ha dseq hdM hd) := by
  intro x hx
  obtain ⟨n, δ, hn, hnδ, hxδ⟩ := (mem_familyUnion M ha hdM hd).mp hx
  obtain ⟨g, hng, _⟩ := hs.2 n hn
  obtain ⟨δ', hnδ', hδg⟩ := hlink hng
  have hδδ : δ = δ' := isFunc_value_unique hd hnδ hnδ'
  subst δ'
  have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
  obtain ⟨m, hxm, _⟩ := hi.isInternalMap.2.2 x hxδ
  have hmω : m ∈ ZFSet.omega :=
    (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).2
  have heD : ZFSet.pair n m ∈ familyCodeSet M ha gseq := by
    apply (mem_familyCodeSet M).mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hmω⟩, n, m, g, x, rfl, hng, hxm⟩
  exact ⟨ZFSet.pair n m, (pair_mem_familyCodeCover M).mpr
    ⟨heD, hx, n, m, g, rfl, hng, hxm⟩⟩

/-- An internally indexed family of countable domains injects into `a × ω`. -/
theorem internalInj_familyUnion_omegaProd (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hsM : gseq ∈ M.carrier) (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    InternalInj M (familyUnion M ha dseq hdM hd)
      (ZFSet.prod a ZFSet.omega) := by
  let D := familyCodeSet M ha gseq
  let U := familyUnion M ha dseq hdM hd
  let cover := familyCodeCover M ha gseq U
  have hDM : D ∈ M.carrier := familyCodeSet_mem M ha hsM
  have hUM : U ∈ M.carrier := familyUnion_mem M ha hdM hd
  have hcoverM : cover ∈ M.carrier := familyCodeCover_mem M ha hsM hUM
  have hcover : ZFSet.IsFunc D U cover := isFunc_familyCodeCover ha hdM hd hs hlink hF
  have hsurj : CHGraphs.GraphSurjective cover U :=
    familyCodeCover_surjective ha hdM hd hs hlink hF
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
    have hyprod : y ∈ ZFSet.prod a ZFSet.omega := ((mem_familyCodeSet M).mp hyD).1
    exact ZFSet.pair_mem_prod.mpr ⟨hxU, hyprod⟩
  · intro x hx
    obtain ⟨y, hxy, huniq⟩ := hsec.2 x hx
    exact ⟨y, hxy, huniq⟩

end FamilyCoverProperties

section PossibleSections

variable {M : ZFCTransModel.{u}}

/-- The distinguished output is the fibre of `C` at the input coordinate. -/
def sectionDefFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  ((SetFormula.mem (SetFormula.bvar 2) (SetFormula.bvar 1)).iff
    (SetFormula.mem (SetFormula.bvar 2) (SetFormula.param 0) ⊓
      (SetFormula.isKPair (SetFormula.bvar 2) (SetFormula.bvar 0)
        (SetFormula.bvar 3)).ex)).all

theorem binaryRealize_sectionDefFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 1 → C) (x D : C) :
    BinaryRealize C sectionDefFormula params x D ↔
      ∀ z : C, z.1 ∈ D.1 ↔ z.1 ∈ (params 0).1 ∧
        ∃ y : C, z.1 = ZFSet.pair x.1 y.1 := by
  let _ := carrierStructure C
  change (sectionDefFormula.Realize params ![x, D] ↔ _)
  simp [sectionDefFormula, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]

/-- `possiblePairs` is the corresponding restriction of the global possible
 graph. -/
theorem possiblePairs_eq_restrict {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ x p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hx : x ∈ a)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P) :
    possiblePairs ℙ a b τ x p =
      CohenLevy.restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp)
        (singleton_mem M (M.transitive ha hx)) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hzprod, q, hq, hqp, hf⟩ := mem_possiblePairs.mp hz
    obtain ⟨x', hx', y, hy, rfl⟩ := ZFSet.mem_prod.mp hzprod
    have hxeq : x' = x := by simpa using hx'
    subst x'
    apply (CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp) (singleton_mem M (M.transitive ha hx))).mpr
    exact ⟨mem_possibleGraph.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩,
      q, hq, hqp, hf⟩, x, y, rfl, by simp⟩
  · intro hz
    obtain ⟨hzC, x', y, rfl, hx'⟩ := (CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp) (singleton_mem M (M.transitive ha hx))).mp hz
    obtain ⟨hzprod, q, hq, hqp, hf⟩ := mem_possibleGraph.mp hzC
    apply mem_possiblePairs.mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hx', (ZFSet.pair_mem_prod.mp hzprod).2⟩,
      q, hq, hqp, hf⟩

/-- Semantics of `sectionDefFormula` is exactly the `possiblePairs` fibre. -/
theorem sectionDef_possiblePairs {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ x p D : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hx : x ∈ a)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P)
    (hD : D ∈ M.carrier) :
    BinaryRealize M.carrier sectionDefFormula
      ![⟨possibleGraph ℙ a b τ p, possibleGraph_mem hN ha hb hτ hτN hp⟩]
      ⟨x, M.transitive ha hx⟩ ⟨D, hD⟩ ↔ D = possiblePairs ℙ a b τ x p := by
  rw [binaryRealize_sectionDefFormula M.transitive M.pair_mem]
  rw [possiblePairs_eq_restrict hN ha hb hx hτ hτN hp]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzM : z ∈ M.carrier := M.transitive hD hz
      obtain ⟨hzC, y, hzxy⟩ := (h ⟨z, hzM⟩).mp hz
      apply (CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp) (singleton_mem M (M.transitive ha hx))).mpr
      exact ⟨hzC, x, y.1, hzxy, by simp⟩
    · intro hz
      have hzM : z ∈ M.carrier := M.transitive
        (CohenLevy.restrictGraph_mem M _ _) hz
      obtain ⟨hzC, x', y, hzxy, hx'⟩ := (CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp) (singleton_mem M (M.transitive ha hx))).mp hz
      have hxeq : x' = x := by simpa using hx'
      have hpairC : ZFSet.pair x' y ∈ possibleGraph ℙ a b τ p := by rwa [← hzxy]
      have hyM : y ∈ M.carrier :=
        (mem_carrier_of_pair_mem (possibleGraph_mem hN ha hb hτ hτN hp) hpairC).2
      rw [← hzxy] at hpairC
      exact (h ⟨z, hzM⟩).mpr
        ⟨hpairC, ⟨y, hyM⟩, hzxy.trans (congrArg (fun t => ZFSet.pair t y) hxeq)⟩
  · intro heq z
    subst D
    constructor
    · intro hz
      obtain ⟨hzC, x', y, hzxy, hx'⟩ := (CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp) (singleton_mem M (M.transitive ha hx))).mp hz
      have hxeq : x' = x := by simpa using hx'
      have hpairC : ZFSet.pair x' y ∈ possibleGraph ℙ a b τ p := by rwa [← hzxy]
      have hyM : y ∈ M.carrier :=
        (mem_carrier_of_pair_mem (possibleGraph_mem hN ha hb hτ hτN hp) hpairC).2
      rw [← hzxy] at hpairC
      exact ⟨hpairC, ⟨y, hyM⟩, hzxy.trans (congrArg (fun t => ZFSet.pair t y) hxeq)⟩
    · rintro ⟨hzC, y, hzxy⟩
      apply (CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp)
        (singleton_mem M (M.transitive ha hx))).mpr
      exact ⟨hzC, x, y.1, hzxy, by simp⟩

/-- The internal graph of all `possiblePairs` fibres. -/
noncomputable def possibleSectionGraph {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P) : ZFSet.{u} :=
  CohenLevy.binaryGraph M sectionDefFormula
    ![⟨possibleGraph ℙ a b τ p, possibleGraph_mem hN ha hb hτ hτN hp⟩] ha
    (internalPowerset_mem M (possibleGraph_mem hN ha hb hτ hτN hp))

theorem possibleSectionGraph_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P) :
    possibleSectionGraph hN ha hb hτ hτN hp ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M sectionDefFormula _ ha
    (internalPowerset_mem M (possibleGraph_mem hN ha hb hτ hτN hp))

theorem isInternalMap_possibleSectionGraph {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (hN : NameClosed ℙ) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ) (hp : p ∈ ℙ.P) :
    IsInternalMap M (possibleSectionGraph hN ha hb hτ hτN hp) a
      (internalPowerset M (possibleGraph ℙ a b τ p)
        (possibleGraph_mem hN ha hb hτ hτN hp)) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro x D hx hrel
    have heq : D.1 = possiblePairs ℙ a b τ x.1 p :=
      (sectionDef_possiblePairs hN ha hb hx hτ hτN hp D.2).mp hrel
    rw [heq]
    apply (mem_internalPowerset M _).mpr
    refine ⟨possiblePairs_mem hN ha hb hx hτ hτN hp, ?_⟩
    intro z hz
    rw [possiblePairs_eq_restrict hN ha hb hx hτ hτN hp] at hz
    exact ((CohenLevy.mem_restrictGraph M (possibleGraph_mem hN ha hb hτ hτN hp) (singleton_mem M (M.transitive ha hx))).mp hz).1
  · intro x hx
    have hD : possiblePairs ℙ a b τ x.1 p ∈ M.carrier :=
      possiblePairs_mem hN ha hb hx hτ hτN hp
    refine ⟨⟨possiblePairs ℙ a b τ x.1 p, hD⟩, ?_, ?_⟩
    · exact (sectionDef_possiblePairs hN ha hb hx hτ hτN hp hD).mpr rfl
    · intro D hrel
      apply Subtype.ext
      exact (sectionDef_possiblePairs hN ha hb hx hτ hτN hp D.2).mp hrel

end PossibleSections

section CardinalConsequences

/-- The global possible graph injects into `a × ω` whenever ccc supplies
 countable fibres. -/
theorem internalInj_possibleGraph_omegaProd {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hpG : p ∈ G) (hforce : ForcesMapSurj ℙ p a b τ) :
    InternalInj M (possibleGraph ℙ a b τ p) (ZFSet.prod a ZFSet.omega) := by
  have hp : p ∈ ℙ.P := hG.subset hpG
  let C := possibleGraph ℙ a b τ p
  have hC : C ∈ M.carrier := possibleGraph_mem hN ha hb hτ hτN hp
  let dseq := possibleSectionGraph hN ha hb hτ hτN hp
  have hdseqM : dseq ∈ M.carrier := possibleSectionGraph_mem hN ha hb hτ hτN hp
  have hdseq : ZFSet.IsFunc a
      (internalPowerset M C (possibleGraph_mem hN ha hb hτ hτN hp)) dseq :=
    isInternalMap_possibleSectionGraph hN ha hb hτ hτN hp |>.2
  let S := graphRange M ha hdseqM hdseq
  have hS : S ∈ M.carrier := graphRange_mem M ha hdseqM hdseq
  have hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C ZFSet.omega := by
    intro D hD
    have hDM : D ∈ M.carrier := M.transitive hS hD
    obtain ⟨x, hx, hxD⟩ := (mem_graphRange M ha hdseqM hdseq ⟨D, hDM⟩).mp hD
    have hxDrel := (CohenLevy.pair_mem_binaryGraph M sectionDefFormula _ ha
      (internalPowerset_mem M (possibleGraph_mem hN ha hb hτ hτN hp))
      ⟨x, x.2⟩ ⟨D, hDM⟩).mp hxD
    have heq : D = possiblePairs ℙ a b τ x.1 p :=
      (sectionDef_possiblePairs hN ha hb hx hτ hτN hp hDM).mp hxDrel.2.2
    have hcount := internalInj_possiblePairs_of_ccc hM hccc hN ha hb hx hτ hτN hp hforce
    subst D
    obtain ⟨g, hg⟩ := hcount
    refine ⟨g, hg.isInternalMap.1, hg.isInternalMap.2, hg.2, ?_⟩
    intro z hz
    obtain ⟨d, hd, m, hm, rfl⟩ := ZFSet.mem_prod.mp (hg.isInternalMap.2.1 hz)
    have hdC : d ∈ C := by
      rw [possiblePairs_eq_restrict hN ha hb hx hτ hτN hp] at hd
      exact ((CohenLevy.mem_restrictGraph M _ _).mp hd).1
    exact ZFSet.pair_mem_prod.mpr ⟨hdC, hm⟩
  obtain ⟨F, hFM, hFfunc, hFi⟩ := exists_uniformCoverInjectionGraph M hS hC hcover
  have hdseqS : ZFSet.IsFunc a S dseq := by
    constructor
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hdseq.1 hz)
      have hyM : y ∈ M.carrier := (mem_internalPowerset M _).mp hy |>.1
      have hyS : y ∈ S := (mem_graphRange M ha hdseqM hdseq ⟨y, hyM⟩).mpr
        ⟨⟨x, M.transitive ha hx⟩, hx, hz⟩
      exact ZFSet.pair_mem_prod.mpr ⟨hx, hyS⟩
    · intro x hx
      obtain ⟨D, hxD, huniq⟩ := hdseq.2 x hx
      exact ⟨D, hxD, huniq⟩
  let B := coverInjectionBound M hC
  let gseq := compGraph dseq F a B
  have hgseqM : gseq ∈ M.carrier := compGraph_mem M hdseqM hFM ha (coverInjectionBound_mem M hC)
  have hgseq : ZFSet.IsFunc a B gseq := CHGraphs.isFunc_compGraph hdseqS hFfunc
  have hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F := by
    intro n g hng
    obtain ⟨_hn, _hg, δ, hnδ, hδg⟩ := mem_compGraph.mp hng
    exact ⟨δ, hnδ, hδg⟩
  have hinj := internalInj_familyUnion_omegaProd ha hdseqM hdseq hgseqM hgseq hlink hFi
  have hUC : familyUnion M ha dseq hdseqM hdseq = C := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨x, D, hx, hxD, hzD⟩ := (mem_familyUnion M ha hdseqM hdseq).mp hz
      have hxDrel := (CohenLevy.pair_mem_binaryGraph M sectionDefFormula _ ha
        (internalPowerset_mem M (possibleGraph_mem hN ha hb hτ hτN hp))
        ⟨x, M.transitive ha hx⟩ ⟨D, (mem_carrier_of_pair_mem hdseqM hxD).2⟩).mp hxD
      have heq : D = possiblePairs ℙ a b τ x p :=
        (sectionDef_possiblePairs hN ha hb hx hτ hτN hp
          ((mem_carrier_of_pair_mem hdseqM hxD).2)).mp hxDrel.2.2
      rw [heq, possiblePairs_eq_restrict hN ha hb hx hτ hτN hp] at hzD
      exact ((CohenLevy.mem_restrictGraph M _ _).mp hzD).1
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (mem_possibleGraph.mp hz).1
      have hD : possiblePairs ℙ a b τ x p ∈ M.carrier :=
        possiblePairs_mem hN ha hb hx hτ hτN hp
      have hDP : possiblePairs ℙ a b τ x p ∈ internalPowerset M C
          (possibleGraph_mem hN ha hb hτ hτN hp) := by
        apply (mem_internalPowerset M _).mpr
        refine ⟨hD, ?_⟩
        intro z hz
        rw [possiblePairs_eq_restrict hN ha hb hx hτ hτN hp] at hz
        exact ((CohenLevy.mem_restrictGraph M _ _).mp hz).1
      apply (mem_familyUnion M ha hdseqM hdseq).mpr
      refine ⟨x, possiblePairs ℙ a b τ x p, hx, ?_, ?_⟩
      · exact (CohenLevy.pair_mem_binaryGraph M sectionDefFormula _ ha
          (internalPowerset_mem M (possibleGraph_mem hN ha hb hτ hτN hp))
          ⟨x, M.transitive ha hx⟩ ⟨possiblePairs ℙ a b τ x p, hD⟩).mpr
          ⟨hx, hDP, (sectionDef_possiblePairs hN ha hb hx hτ hτN hp hD).mpr rfl⟩
      · exact (pair_mem_possiblePairs_iff (p := p) hx hy).mpr hz
  rw [hUC] at hinj
  exact hinj

/-- A surjection produced by ccc gives a ground injection of its codomain into
 `a × ω`. -/
theorem internalInj_codomain_omegaProd {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b τ p : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hτ : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hpG : p ∈ G) (hforce : ForcesMapSurj ℙ p a b τ) :
    InternalInj M b (ZFSet.prod a ZFSet.omega) := by
  let C := possibleGraph ℙ a b τ p
  have hp : p ∈ ℙ.P := hG.subset hpG
  have hC : C ∈ M.carrier := possibleGraph_mem hN ha hb hτ hτN hp
  have hCinj : InternalInj M C (ZFSet.prod a ZFSet.omega) :=
    internalInj_possibleGraph_omegaProd hM hccc hN hG ha hb hτ hτN hpG hforce
  have hcover : ∀ y ∈ b, ∃ x : ZFSet.{u}, x ∈ a ∧ ZFSet.pair x y ∈ C :=
    possibleGraph_covers_of_forcesMapSurj hN hG ha hb hτ hτN hpG hforce
  have hsec : ZFSet.IsFunc C b (secondProjectionGraph C b) := by
    apply isFunc_secondProjectionGraph
    intro e he
    obtain ⟨x, hx, y, hy, heq⟩ := ZFSet.mem_prod.mp (mem_possibleGraph.mp he).1
    exact ⟨x, y, hy, heq⟩
  have hsurj : CHGraphs.GraphSurjective (secondProjectionGraph C b) b := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hcover y hy
    exact ⟨ZFSet.pair x y, pair_mem_secondProjectionGraph.mpr ⟨hxy, hy, x, rfl⟩⟩
  have hback : InternalInj M b C :=
    ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
      ⟨secondProjectionGraph_mem M hC hb, hsec⟩ hsurj hb
  exact InternalInj.trans hb (CohenAdd.prod_mem M ha M.omega_mem) hback hCinj

#print axioms ZFCCohenLevy.CoverArithmetic.internalInj_possibleGraph_omegaProd
#print axioms ZFCCohenLevy.CoverArithmetic.internalInj_codomain_omegaProd

/-- Extract a ground injection `b ↪ a × ω` directly from an arbitrary
 internal surjection in the canonical extension. -/
theorem internalInj_codomain_of_internalSurj {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hsurj : InternalSurj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      a b) : InternalInj M b (ZFSet.prod a ZFSet.omega) := by
  obtain ⟨f, hf, hfunc, hsf⟩ := hsurj
  obtain ⟨τ, hτ, hτN, hval⟩ := hf
  have hmap : ZFSet.IsFunc a b (valG G τ) ∧ CHGraphs.GraphSurjective (valG G τ) b := by
    rw [hval]
    exact ⟨hfunc, hsf⟩
  obtain ⟨p, hpG, hforce⟩ := (forcesMapSurj_truth hN hG ha hb hτ hτN).mpr hmap
  exact internalInj_codomain_omegaProd hM hccc hN hG ha hb hτ hτN hpG hforce

/-- Ground obstruction to an internal surjection: an injection of the codomain
 into `a × ω` already in `M`. -/
theorem not_internalSurj_of_ground_obstruction {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (hob : ¬ InternalInj M b (ZFSet.prod a ZFSet.omega)) :
    ¬ InternalSurj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel a b := by
  intro hsurj
  exact hob (internalInj_codomain_of_internalSurj hM hccc hN hG ha hb hsurj)

/-- ccc preserves a designated internal `ω₁`. -/
theorem not_internalInj_omega1_omega_of_ccc {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w ZFSet.omega := by
  intro hinj
  have hsub : M.carrier ⊆
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel.carrier :=
    (ChoiceAssembly.pNameGenericExtension hN hG).ext_toModel
  have hsurj : InternalSurj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      ZFSet.omega w :=
    internalSurj_of_internalInj (hsub hw.ordinal.1) (hsub M.omega_mem) hw.omega_mem hinj
  have hground : InternalInj M w (ZFSet.prod ZFSet.omega ZFSet.omega) :=
    internalInj_codomain_of_internalSurj hM hccc hN hG M.omega_mem hw.ordinal.1 hsurj
  exact hw.uncountable (InternalInj.trans hw.ordinal.1 M.omega_mem hground
    (OmegaPairing.internalInj_omegaProd M))

/-- ccc plus the ground code `w₁ × ω ↪ w₁` also preserves `w₂`. -/
theorem not_internalInj_omega2_omega1_of_ccc {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂)
    (hcode : InternalInj M (ZFSet.prod w₁ ZFSet.omega) w₁) :
    ¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₂ w₁ := by
  intro hinj
  have hsub : M.carrier ⊆
      (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel.carrier :=
    (ChoiceAssembly.pNameGenericExtension hN hG).ext_toModel
  have hsurj : InternalSurj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel w₁ w₂ :=
    internalSurj_of_internalInj (hsub h₂.ordinal.1) (hsub h₂.omega1.ordinal.1) h₂.gt hinj
  have hground : InternalInj M w₂ (ZFSet.prod w₁ ZFSet.omega) :=
    internalInj_codomain_of_internalSurj hM hccc hN hG h₂.omega1.ordinal.1 h₂.ordinal.1 hsurj
  exact h₂.not_inj (InternalInj.trans h₂.ordinal.1 h₂.omega1.ordinal.1 hground hcode)

#print axioms ZFCCohenLevy.CoverArithmetic.internalInj_codomain_of_internalSurj
#print axioms ZFCCohenLevy.CoverArithmetic.not_internalInj_omega1_omega_of_ccc
#print axioms ZFCCohenLevy.CoverArithmetic.not_internalInj_omega2_omega1_of_ccc

end CardinalConsequences

end ZFCCohenLevy.CoverArithmetic


/-! ## Closed preservation interface. -/


set_option warningAsError true

namespace ZFCCohenLevy.CoverArithmetic

open ZFCForcingHL
open ZFCForcingHL.CohenAdd
open ZFCCohenLevy

universe u

/-- ccc preserves the designated internal `ω₂`; the ground code
`w₁ × ω ↪ w₁` is proved by max-lexicographic recursion, not assumed. -/
theorem not_internalInj_omega2_omega1_of_ccc_complete
    {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) :
    ¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₂ w₁ :=
  not_internalInj_omega2_omega1_of_ccc hM hccc hN hG h₂
    (OmegaOnePairing.internalInj_omegaOneProd h₂.omega1)

/-- Both cardinal-preservation premises for the Cohen packaging, from ccc
 alone.  `NameClosed` remains an explicit generic-extension parameter here;
 the concrete theorem below discharges it by the accepted recursion theorem. -/
theorem preservation_of_ccc {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : CountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) :
    (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₁ ZFSet.omega) ∧
    (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₂ w₁) :=
  ⟨not_internalInj_omega1_omega_of_ccc hM hccc hN hG h₂.omega1,
    not_internalInj_omega2_omega1_of_ccc_complete hM hccc hN hG h₂⟩

/-- Set-theoretic internal ccc is sufficient for both preservation claims. -/
theorem preservation_of_setCCC {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (hccc : SetCountableChainCondition ℙ) (hN : NameClosed ℙ)
    (hG : IsMGenericFilter ℙ G) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) :
    (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₁ ZFSet.omega) ∧
    (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₂ w₁) :=
  preservation_of_ccc hM (countableChainCondition_of_setCCC hccc) hN hG h₂

/-- Concrete Cohen preservation.  The only remaining combinatorial input is
 concrete set-ccc; name closure is supplied by the accepted unbounded name
 recursion, and both ground cardinal-code obligations are proved. -/
theorem cohenOmegaTwo_preservation_of_setCCC {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {w₁ w₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂)
    (hccc : SetCountableChainCondition (cohenOmegaTwoForcingPoset M h₂.ordinal.1))
    {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (cohenOmegaTwoForcingPoset M h₂.ordinal.1) G) :
    let hN := UnboundedRecursion.nameClosed M
      (cohenOmegaTwoForcingPoset M h₂.ordinal.1)
    (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₁ ZFSet.omega) ∧
    (¬ InternalInj (ChoiceAssembly.pNameGenericExtension hN hG).toZFCTransModel
      w₂ w₁) := by
  exact preservation_of_setCCC hM hccc
    (UnboundedRecursion.nameClosed M (cohenOmegaTwoForcingPoset M h₂.ordinal.1))
    hG h₂

#print axioms ZFCCohenLevy.CoverArithmetic.not_internalInj_omega2_omega1_of_ccc_complete
#print axioms ZFCCohenLevy.CoverArithmetic.preservation_of_ccc
#print axioms ZFCCohenLevy.CoverArithmetic.preservation_of_setCCC
#print axioms ZFCCohenLevy.CoverArithmetic.cohenOmegaTwo_preservation_of_setCCC

end ZFCCohenLevy.CoverArithmetic


/-! ## Ground–ground product genericity and the carrier-equality boundary -/


set_option warningAsError true

namespace ZFCCohenLevy.GroundProduct

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

universe u

variable {M N : ZFCTransModel.{u}}

/-- A poset internal to a smaller transitive carrier, viewed over a larger one. -/
def liftPoset (h : M.carrier ⊆ N.carrier) (P : ForcingPoset M) : ForcingPoset N where
  P := P.P
  P_mem := h P.P_mem
  leGraph := P.leGraph
  leGraph_mem := h P.leGraph_mem
  leGraph_spec := P.leGraph_spec
  one := P.one
  one_mem := P.one_mem
  le_refl := P.le_refl
  le_trans := P.le_trans
  one_le := P.one_le

@[simp] theorem liftPoset_le (h : M.carrier ⊆ N.carrier) (P : ForcingPoset M)
    {p q : ZFSet.{u}} : (liftPoset h P).le p q ↔ P.le p q := Iff.rfl

/-- Componentwise strengthening for two possibly different posets. -/
def ProductLe (P Q : ForcingPoset M) (z w : ZFSet.{u}) : Prop :=
  ∃ p q r s : ZFSet.{u}, z = ZFSet.pair p q ∧ w = ZFSet.pair r s ∧
    P.le p r ∧ Q.le q s

/-- The internal graph of the two-poset product order. -/
noncomputable def productLeGraph (P Q : ForcingPoset M) : ZFSet.{u} :=
  ZFSet.pairSep (ProductLe P Q) (ZFSet.prod P.P Q.P) (ZFSet.prod P.P Q.P)

@[simp] theorem pair_mem_productLeGraph {P Q : ForcingPoset M} {z w : ZFSet.{u}} :
    ZFSet.pair z w ∈ productLeGraph P Q ↔
      z ∈ ZFSet.prod P.P Q.P ∧ w ∈ ZFSet.prod P.P Q.P ∧ ProductLe P Q z w := by
  rw [productLeGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, h, hle⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
    exact ⟨hx, hy, hle⟩
  · rintro ⟨hz, hw, hle⟩
    exact ⟨z, hz, w, hw, rfl, hle⟩

namespace SetFormula

/-- Body of componentwise strengthening, with separate parameters for the two
order graphs. -/
def productLeBody : setLanguage.BoundedFormula (Fin 2) 6 :=
  isKPair (bvar 1) (bvar 2) (bvar 3) ⊓
    (isKPair (bvar 0) (bvar 4) (bvar 5) ⊓
      (Architecture.pairMem (bvar 2) (bvar 4) (param 0) ⊓
        Architecture.pairMem (bvar 3) (bvar 5) (param 1)))

def productLePredicate : setLanguage.BoundedFormula (Fin 2) 2 :=
  productLeBody.ex.ex.ex.ex

end SetFormula

/-- Components of an internal ordered pair are internal. -/
theorem pair_components_mem (M : ZFCTransModel.{u}) {z x y : ZFSet.{u}}
    (hz : z ∈ M.carrier) (heq : z = ZFSet.pair x y) :
    x ∈ M.carrier ∧ y ∈ M.carrier := by
  subst z
  have hs : ({x} : ZFSet.{u}) ∈ M.carrier := M.transitive hz (by simp [ZFSet.pair])
  have hp : ({x, y} : ZFSet.{u}) ∈ M.carrier := M.transitive hz (by simp [ZFSet.pair])
  exact ⟨M.transitive hs (by simp), M.transitive hp (by simp)⟩

theorem binaryRealize_productLePredicate {P Q : ForcingPoset M} (z w : M.carrier) :
    BinaryRealize M.carrier SetFormula.productLePredicate
      ![⟨P.leGraph, P.leGraph_mem⟩, ⟨Q.leGraph, Q.leGraph_mem⟩] w z ↔
      ProductLe P Q z.1 w.1 := by
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, SetFormula.productLePredicate, SetFormula.productLeBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem,
    Architecture.realize_pairMem M.transitive M.pair_mem, ProductLe]
  constructor
  · rintro ⟨p, _hpM, q, hzeq, _hqM, r, _hrM, s, hweq, hpr, _hsM, hqs⟩
    exact ⟨p, q, hzeq, r, s, hweq, hpr, hqs⟩
  · rintro ⟨p, q, hzeq, r, s, hweq, hpr, hqs⟩
    have hpM := (pair_components_mem M z.2 hzeq).1
    have hqM := (pair_components_mem M z.2 hzeq).2
    have hrM := (pair_components_mem M w.2 hweq).1
    have hsM := (pair_components_mem M w.2 hweq).2
    exact ⟨p, hpM, q, hzeq, hqM, r, hrM, s, hweq, hpr, hsM, hqs⟩

/-- The product order graph is internal by bounded Separation. -/
theorem productLeGraph_mem (P Q : ForcingPoset M) : productLeGraph P Q ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (ZFCCohenLevyAudit.prod_mem_internal M P.P_mem Q.P_mem)
    (ZFCCohenLevyAudit.prod_mem_internal M P.P_mem Q.P_mem)
    (ProductLe P Q) SetFormula.productLePredicate
    ![⟨P.leGraph, P.leGraph_mem⟩, ⟨Q.leGraph, Q.leGraph_mem⟩]
  intro z w
  exact binaryRealize_productLePredicate z w

/-- The actual product poset, with all internality fields constructed. -/
noncomputable def productPoset (P Q : ForcingPoset M) : ForcingPoset M where
  P := ZFSet.prod P.P Q.P
  P_mem := ZFCCohenLevyAudit.prod_mem_internal M P.P_mem Q.P_mem
  leGraph := productLeGraph P Q
  leGraph_mem := productLeGraph_mem P Q
  leGraph_spec := by
    intro z w h
    have h' := pair_mem_productLeGraph.mp h
    exact ⟨h'.1, h'.2.1⟩
  one := ZFSet.pair P.one Q.one
  one_mem := ZFSet.pair_mem_prod.mpr ⟨P.one_mem, Q.one_mem⟩
  le_refl := by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp hz
    apply pair_mem_productLeGraph.mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩,
      ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩, p, q, p, q, rfl, rfl,
      P.le_refl hp, Q.le_refl hq⟩
  le_trans := by
    intro z w v hz hw hv hzw hwv
    rw [pair_mem_productLeGraph] at hzw hwv ⊢
    obtain ⟨hzP, -, p, q, r, s, hzeq, hweq, hpr, hqs⟩ := hzw
    obtain ⟨-, hvP, r', s', t, u, hweq', hveq, hrt, hsu⟩ := hwv
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hweq.symm.trans hweq')
    refine ⟨hzP, hvP, p, q, t, u, hzeq, hveq, ?_, ?_⟩
    · exact P.le_trans (P.le_left hpr) (P.le_right hpr) (P.le_right hrt) hpr hrt
    · exact Q.le_trans (Q.le_left hqs) (Q.le_right hqs) (Q.le_right hsu) hqs hsu
  one_le := by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp hz
    apply pair_mem_productLeGraph.mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hq⟩,
      ZFSet.pair_mem_prod.mpr ⟨P.one_mem, Q.one_mem⟩,
      p, q, P.one, Q.one, rfl, rfl, P.one_le hp, Q.one_le hq⟩

/-- The literal product of two filters, not the diagonal `G × G`. -/
def productFilter (G H : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | ∃ p q : ZFSet.{u}, p ∈ G ∧ q ∈ H ∧ z = ZFSet.pair p q}

@[simp] theorem mem_productFilter {G H : Set ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ productFilter G H ↔ ∃ p q : ZFSet.{u}, p ∈ G ∧ q ∈ H ∧ z = ZFSet.pair p q :=
  Iff.rfl

/-- Ground dense set used in the first stage. -/
noncomputable def stageOneSet (P Q : ForcingPoset M) (D q₀ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ q : ZFSet.{u}, ZFSet.pair p q ∈ D ∧ Q.le q q₀) P.P

@[simp] theorem mem_stageOneSet {P Q : ForcingPoset M} {D q₀ p : ZFSet.{u}} :
    p ∈ stageOneSet P Q D q₀ ↔
      p ∈ P.P ∧ ∃ q : ZFSet.{u}, ZFSet.pair p q ∈ D ∧ Q.le q q₀ := by
  simp [stageOneSet]

/-- Dense set in the second stage, defined using the internalized first filter. -/
noncomputable def stageTwoSet (Q : ForcingPoset M) (D g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ p : ZFSet.{u}, p ∈ g ∧ ZFSet.pair p q ∈ D) Q.P

@[simp] theorem mem_stageTwoSet {Q : ForcingPoset M} {D g q : ZFSet.{u}} :
    q ∈ stageTwoSet Q D g ↔
      q ∈ Q.P ∧ ∃ p : ZFSet.{u}, p ∈ g ∧ ZFSet.pair p q ∈ D := by
  simp [stageTwoSet]

namespace SetFormula

/-- Parameters: `D`, the second order graph, and `q₀`. -/
def stageOneBody : setLanguage.BoundedFormula (Fin 3) 2 :=
  Architecture.pairMem (bvar 0) (bvar 1) (param 0) ⊓
    Architecture.pairMem (bvar 1) (param 2) (param 1)

def stageOnePredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  stageOneBody.ex

/-- Parameters: the ground dense set `D` and the internal first-stage filter. -/
def stageTwoBody : setLanguage.BoundedFormula (Fin 2) 2 :=
  mem (bvar 1) (param 1) ⊓ Architecture.pairMem (bvar 1) (bvar 0) (param 0)

def stageTwoPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  stageTwoBody.ex

end SetFormula

theorem unaryRealize_stageOnePredicate {Q : ForcingPoset M}
    {D q₀ : ZFSet.{u}} (hD : D ∈ M.carrier) (hq₀ : q₀ ∈ M.carrier) (p : M.carrier) :
    UnaryRealize M.carrier SetFormula.stageOnePredicate
      ![⟨D, hD⟩, ⟨Q.leGraph, Q.leGraph_mem⟩, ⟨q₀, hq₀⟩] p ↔
      ∃ q : ZFSet.{u}, ZFSet.pair p.1 q ∈ D ∧ Q.le q q₀ := by
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.stageOnePredicate, SetFormula.stageOneBody,
    Architecture.realize_pairMem M.transitive M.pair_mem]
  constructor
  · rintro ⟨q, hpq, _hqM, hq⟩
    exact ⟨q, hpq, hq⟩
  · rintro ⟨q, hpq, hq⟩
    have hqM := (pair_components_mem M (M.transitive hD hpq) rfl).2
    exact ⟨q, hpq, hqM, hq⟩

theorem unaryRealize_stageTwoPredicate
    {D g : ZFSet.{u}} (hD : D ∈ N.carrier) (hg : g ∈ N.carrier) (q : N.carrier) :
    UnaryRealize N.carrier SetFormula.stageTwoPredicate ![⟨D, hD⟩, ⟨g, hg⟩] q ↔
      ∃ p : ZFSet.{u}, p ∈ g ∧ ZFSet.pair p q.1 ∈ D := by
  let _ := carrierStructure N.carrier
  simp [UnaryRealize, SetFormula.stageTwoPredicate, SetFormula.stageTwoBody,
    Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨p, hpg, _hpN, hpq⟩
    exact ⟨p, hpg, hpq⟩
  · rintro ⟨p, hpg, hpq⟩
    exact ⟨p, hpg, N.transitive hg hpg, hpq⟩

/-- The first auxiliary dense set is internal to the ground model. -/
theorem stageOneSet_mem (P Q : ForcingPoset M) {D q₀ : ZFSet.{u}}
    (hD : D ∈ M.carrier) (hq₀ : q₀ ∈ M.carrier) : stageOneSet P Q D q₀ ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize P.P_mem _
    SetFormula.stageOnePredicate
    ![⟨D, hD⟩, ⟨Q.leGraph, Q.leGraph_mem⟩, ⟨q₀, hq₀⟩]
  intro p _hp
  exact unaryRealize_stageOnePredicate hD hq₀ p

/-- The second auxiliary dense set is internal to the first extension. -/
theorem stageTwoSet_mem (Q : ForcingPoset M) {D g : ZFSet.{u}}
    (hD : D ∈ N.carrier) (hg : g ∈ N.carrier) (hQ : Q.P ∈ N.carrier) :
    stageTwoSet Q D g ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hQ _
    SetFormula.stageTwoPredicate ![⟨D, hD⟩, ⟨g, hg⟩]
  intro q _hq
  exact unaryRealize_stageTwoPredicate hD hg q

/-- Density of the first-stage projection below a fixed second coordinate. -/
theorem stageOneSet_dense {P Q : ForcingPoset M} {D : ZFSet.{u}}
    (hD : IsDenseIn (productPoset P Q) D) {q₀ : ZFSet.{u}} (hq₀ : q₀ ∈ Q.P) :
    IsDenseIn P (stageOneSet P Q D q₀) := by
  intro p₀ hp₀
  obtain ⟨z, hzP, hzD, hzle⟩ :=
    hD (ZFSet.pair p₀ q₀) (ZFSet.pair_mem_prod.mpr ⟨hp₀, hq₀⟩)
  change ZFSet.pair z (ZFSet.pair p₀ q₀) ∈ productLeGraph P Q at hzle
  obtain ⟨p, q, r, s, hzeq, hp₀eq, hpp₀, hqq₀⟩ :=
    (pair_mem_productLeGraph.mp hzle).2.2
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp₀eq
  subst z
  refine ⟨p, P.le_left hpp₀, mem_stageOneSet.mpr ⟨P.le_left hpp₀, q, hzD, hqq₀⟩,
    hpp₀⟩

/-- Product genericity for a second-stage poset already present in the ground
model.  The second filter is generic over the actual first extension. -/
theorem productFilter_generic {P Q : ForcingPoset M} {G H : Set ZFSet.{u}}
    (E : PNameGenericExtension P G)
    (hH : IsMGenericFilter (liftPoset E.ext_toModel Q) H) :
    IsMGenericFilter (productPoset P Q) (productFilter G H) := by
  let N := E.toZFCTransModel
  have hG : IsMGenericFilter P G := E.generic
  have hgN : ZFCCohenLevy.Coordinates.filterObject P G ∈ N.carrier := E.gName_mem_model
  have hsub : M.carrier ⊆ N.carrier := E.ext_toModel
  refine {
    one_mem := ⟨P.one, Q.one, hG.one_mem, hH.one_mem, rfl⟩
    subset := ?_
    upward := ?_
    compatible := ?_
    dense := ?_ }
  · intro z hz
    obtain ⟨p, q, hpG, hqH, rfl⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hG.subset hpG, hH.subset hqH⟩
  · intro z w hz hwP hzw
    obtain ⟨p, q, hpG, hqH, rfl⟩ := hz
    obtain ⟨p', hp', q', hq', rfl⟩ := ZFSet.mem_prod.mp hwP
    obtain ⟨-, -, p₀, q₀, r₀, s₀, he₁, he₂, hple, hqle⟩ :=
      pair_mem_productLeGraph.mp hzw
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₁
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he₂
    exact ⟨p', q', hG.upward hpG hp' hple, hH.upward hqH hq' hqle, rfl⟩
  · intro z w hz hw
    obtain ⟨p, q, hpG, hqH, rfl⟩ := hz
    obtain ⟨r, s, hrG, hsH, rfl⟩ := hw
    obtain ⟨a, haG, hap, har⟩ := hG.compatible hpG hrG
    obtain ⟨b, hbH, hbq, hbs⟩ := hH.compatible hqH hsH
    refine ⟨ZFSet.pair a b, ⟨a, b, haG, hbH, rfl⟩, ?_, ?_⟩
    · apply pair_mem_productLeGraph.mpr
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hG.subset haG, hH.subset hbH⟩,
        ZFSet.pair_mem_prod.mpr ⟨hG.subset hpG, hH.subset hqH⟩,
        a, b, p, q, rfl, rfl, hap, hbq⟩
    · apply pair_mem_productLeGraph.mpr
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hG.subset haG, hH.subset hbH⟩,
        ZFSet.pair_mem_prod.mpr ⟨hG.subset hrG, hH.subset hsH⟩,
        a, b, r, s, rfl, rfl, har, hbs⟩
  · intro D hDM hD
    have hDN : D ∈ N.carrier := hsub hDM
    have hQ_N : Q.P ∈ N.carrier := hsub Q.P_mem
    have hdenseTwo : IsDenseIn (liftPoset E.ext_toModel Q)
        (stageTwoSet Q D (ZFCCohenLevy.Coordinates.filterObject P G)) := by
      intro q₀ hq₀
      have hq₀M : q₀ ∈ M.carrier := Q.mem_carrier hq₀
      obtain ⟨p, hpOne, hpG⟩ := hG.dense (stageOneSet P Q D q₀)
        (stageOneSet_mem P Q hDM hq₀M) (stageOneSet_dense hD hq₀)
      obtain ⟨hpP, q, hpqD, hqq₀⟩ := mem_stageOneSet.mp hpOne
      refine ⟨q, Q.le_left hqq₀, mem_stageTwoSet.mpr ⟨Q.le_left hqq₀, p, ?_, hpqD⟩, hqq₀⟩
      exact (ZFCCohenLevy.Coordinates.mem_filterObject_iff P hG.one_mem).mpr ⟨hpP, hpG⟩
    obtain ⟨q, hqTwo, hqH⟩ := hH.dense _ (stageTwoSet_mem Q hDN hgN hQ_N) hdenseTwo
    obtain ⟨hqQ, p, hpg, hpqD⟩ := mem_stageTwoSet.mp hqTwo
    have hpG : p ∈ G :=
      ((ZFCCohenLevy.Coordinates.mem_filterObject_iff P hG.one_mem).mp hpg).2
    exact ⟨ZFSet.pair p q, hpqD, ⟨p, q, hpG, hqH, rfl⟩⟩

/-- The canonical iteration interface is exactly a repackaging of its desired
conclusion.  In particular it does not mention an intermediate model or compile
two given extensions into one. -/
theorem iteratedGeneric_iff_forcingExtends (M K : ZFCTransModel.{u}) :
    Nonempty (ZFCCohenLevy.Iteration.IteratedGeneric M K) ↔ ForcingExtends M K := by
  constructor
  · rintro ⟨I⟩
    exact I.toForcingExtends
  · rintro ⟨P, G, E, rfl⟩
    exact ⟨{
      poset := P
      filter := G
      generic := E.generic
      carrier_eq := rfl }⟩

#print axioms ZFCCohenLevy.GroundProduct.productLeGraph_mem
#print axioms ZFCCohenLevy.GroundProduct.productPoset
#print axioms ZFCCohenLevy.GroundProduct.stageOneSet_mem
#print axioms ZFCCohenLevy.GroundProduct.stageTwoSet_mem
#print axioms ZFCCohenLevy.GroundProduct.productFilter_generic
#print axioms ZFCCohenLevy.GroundProduct.iteratedGeneric_iff_forcingExtends

end ZFCCohenLevy.GroundProduct


/-! ## Concrete internal Cohen chain condition -/


set_option warningAsError true

universe u

namespace ZFCCohenLevy.InternalCohen.CoverCore

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy


section UniformFamilies

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

/-- A common bound for graphs into `ω` on subfamilies of `C`. -/
noncomputable def coverInjectionBound {C : ZFSet.{u}} (hC : C ∈ M.carrier) : ZFSet.{u} :=
  internalPowerset M (internalProd M hC M.omega_mem)
    (internalProd_mem M hC M.omega_mem)

theorem coverInjectionBound_mem {C : ZFSet.{u}} (hC : C ∈ M.carrier) :
    coverInjectionBound M hC ∈ M.carrier := internalPowerset_mem M _

@[simp] theorem mem_coverInjectionBound {C g : ZFSet.{u}} {hC : C ∈ M.carrier} :
    g ∈ coverInjectionBound M hC ↔ g ∈ M.carrier ∧ g ⊆ ZFSet.prod C ZFSet.omega := by
  rw [coverInjectionBound, mem_internalPowerset]
  apply and_congr_right
  intro _hgM
  constructor <;> intro h z hz
  · exact (mem_internalProd M hC M.omega_mem).mp (h hz)
  · exact (mem_internalProd M hC M.omega_mem).mpr (h hz)

/-- Tagged pairs `(D,g)` with `g : D ↪ ω`. -/
noncomputable def coverInjectionRelations {S C : ZFSet.{u}}
    (_hS : S ∈ M.carrier) (hC : C ∈ M.carrier) : ZFSet.{u} :=
  ZFSet.pairSep (fun D g => ZFSet.IsFunc D ZFSet.omega g ∧
    CHGraphs.GraphInjective g D) S (coverInjectionBound M hC)

theorem coverInjectionRelations_mem {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier) :
    coverInjectionRelations M hS hC ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hS (coverInjectionBound_mem M hC)
    (fun D g => ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D)
    ZFCCohenLevy.SetFormula.levyInjectionBody
    ![⟨ZFSet.omega, M.omega_mem⟩, ⟨S, hS⟩]
  intro D g
  change (ZFCCohenLevy.SetFormula.levyInjectionBody.Realize
    ![⟨ZFSet.omega, M.omega_mem⟩, ⟨S, hS⟩] ![g, D] ↔ _)
  simp only [ZFCCohenLevy.SetFormula.levyInjectionBody,
    FirstOrder.Language.BoundedFormula.realize_inf]
  rw [realize_levyEntries, realize_levyFunctional, realize_levyDomain,
    realize_levyInjective]
  constructor
  · rintro ⟨he, hf, hd, hi⟩
    have hfunc : ZFSet.IsFunc D.1 ZFSet.omega g.1 :=
      (internalIsFunc_iff _ _ _).mp ⟨he, hf, hd⟩
    exact ⟨hfunc, (internalGraphInjective_iff M D g hfunc).mp hi⟩
  · rintro ⟨hfunc, hinj⟩
    have hi : InternalIsFunc M.carrier ZFSet.omega D.1 g.1 :=
      (internalIsFunc_iff (M := M) ⟨ZFSet.omega, M.omega_mem⟩ D g).mpr hfunc
    exact ⟨hi.1, hi.2.1, hi.2.2,
      (internalGraphInjective_iff M D g hfunc).mpr hinj⟩

@[simp] theorem pair_mem_coverInjectionRelations {S C D g : ZFSet.{u}}
    {hS : S ∈ M.carrier} {hC : C ∈ M.carrier} :
    ZFSet.pair D g ∈ coverInjectionRelations M hS hC ↔
      D ∈ S ∧ g ∈ coverInjectionBound M hC ∧ ZFSet.IsFunc D ZFSet.omega g ∧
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
      (firstProjectionGraph (coverInjectionRelations M hS hC) S) r S
        (coverInjectionRelations M hS hC))
    (secondProjectionGraph (coverInjectionRelations M hS hC)
      (coverInjectionBound M hC)) S (coverInjectionBound M hC)

theorem uniformCoverInjectionGraph_spec {S C r : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier)
    (hr : IsInternalWellOrder M.carrier (coverInjectionRelations M hS hC) r)
    (hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C ZFSet.omega) :
    uniformCoverInjectionGraph M hS hC r ∈ M.carrier ∧
      ZFSet.IsFunc S (coverInjectionBound M hC)
        (uniformCoverInjectionGraph M hS hC r) ∧
      ∀ {D g : ZFSet.{u}}, ZFSet.pair D g ∈ uniformCoverInjectionGraph M hS hC r →
        IsInternalInj M g D ZFSet.omega := by
  let T := coverInjectionRelations M hS hC
  let B := coverInjectionBound M hC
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
    have hgB : g ∈ B := (mem_coverInjectionBound M).mpr ⟨hgM, hsub⟩
    have hp : ZFSet.pair D g ∈ T := (pair_mem_coverInjectionRelations (hS := hS) (hC := hC)).mpr
      ⟨hD, hgB, hfunc, hinj⟩
    exact ⟨ZFSet.pair D g, pair_mem_firstProjectionGraph.mpr ⟨hp, hD, g, rfl⟩⟩
  let sec := ZFCForcingAudit.leastPreimageGraph (firstProjectionGraph T S) r S T
  have hsecM : sec ∈ M.carrier :=
    ZFCForcingAudit.leastPreimageGraph_mem (asPreChoiceModel M)
      (firstProjectionGraph_mem M (coverInjectionRelations_mem M hS hC) hS) hr.relation_mem hS
      (coverInjectionRelations_mem M hS hC) hfirst
  have hsec : ZFSet.IsFunc S T sec :=
    ZFCForcingAudit.isFunc_leastPreimageGraph (asPreChoiceModel M)
      (firstProjectionGraph_mem M (coverInjectionRelations_mem M hS hC) hS) hr hS
      (coverInjectionRelations_mem M hS hC) hfirst hsurj
  have hFM : uniformCoverInjectionGraph M hS hC r ∈ M.carrier :=
    compGraph_mem M hsecM (secondProjectionGraph_mem M (coverInjectionRelations_mem M hS hC)
      (coverInjectionBound_mem M hC)) hS (coverInjectionBound_mem M hC)
  have hF : ZFSet.IsFunc S B (uniformCoverInjectionGraph M hS hC r) :=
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
  have hd := (pair_mem_coverInjectionRelations (hS := hS) (hC := hC)).mp hpT
  have hgM : g ∈ M.carrier := (mem_carrier_of_pair_mem hFM hDg).2
  exact ⟨⟨hgM, hd.2.2.1⟩, hd.2.2.2⟩

/-- Choice in the ground model supplies the tagged-injection well-order. -/
theorem exists_uniformCoverInjectionGraph {S C : ZFSet.{u}}
    (hS : S ∈ M.carrier) (hC : C ∈ M.carrier)
    (hcover : ∀ D ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc D ZFSet.omega g ∧ CHGraphs.GraphInjective g D ∧
      g ⊆ ZFSet.prod C ZFSet.omega) :
    ∃ F : ZFSet.{u}, F ∈ M.carrier ∧
      ZFSet.IsFunc S (coverInjectionBound M hC) F ∧
      ∀ {D g : ZFSet.{u}}, ZFSet.pair D g ∈ F → IsInternalInj M g D ZFSet.omega := by
  obtain ⟨r, hr⟩ := M.choice (coverInjectionRelations_mem M hS hC)
  exact ⟨uniformCoverInjectionGraph M hS hC r,
    uniformCoverInjectionGraph_spec M hS hC hr hcover⟩

end UniformFamilies

section FamilyCodes

variable (M : ZFCTransModel.{u})

/-- Codes in the inverse relations of a family indexed by `a`. -/
noncomputable def familyCodeSet {a : ZFSet.{u}} (ha : a ∈ M.carrier)
    (s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (InverseCodePred s) (internalProd M ha M.omega_mem)

theorem familyCodeSet_mem {a s : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hsM : s ∈ M.carrier) : familyCodeSet M ha s ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize
    (internalProd_mem M ha M.omega_mem) (InverseCodePred s)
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
    e ∈ familyCodeSet M ha s ↔
      e ∈ ZFSet.prod a ZFSet.omega ∧ InverseCodePred s e := by
  rw [familyCodeSet, ZFSet.mem_sep]
  exact and_congr_left (fun _ => mem_internalProd M ha M.omega_mem)

/-- The cover from inverse codes to the union domain. -/
noncomputable def familyCodeCover {a : ZFSet.{u}} (ha : a ∈ M.carrier)
    (s d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (InverseCoverPred s) (familyCodeSet M ha s) d

theorem familyCodeCover_mem {a s d : ZFSet.{u}} (ha : a ∈ M.carrier)
    (hsM : s ∈ M.carrier) (hdM : d ∈ M.carrier) :
    familyCodeCover M ha s d ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (familyCodeSet_mem M ha hsM) hdM (InverseCoverPred s)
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
    ZFSet.pair e x ∈ familyCodeCover M ha s d ↔
      e ∈ familyCodeSet M ha s ∧ x ∈ d ∧ InverseCoverPred s e x := by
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

variable {M : ZFCTransModel.{u}} {a w R dseq gseq F : ZFSet.{u}}

/-- A value linked to a code lies in the family union. -/
theorem family_value_mem_union (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega)
    {n g x m : ZFSet.{u}} (hng : ZFSet.pair n g ∈ gseq)
    (hxm : ZFSet.pair x m ∈ g) : x ∈ familyUnion M ha dseq hdM hd := by
  obtain ⟨δ, hnδ, hδg⟩ := hlink hng
  have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
  have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
  have hn : n ∈ a := (ZFSet.pair_mem_prod.mp (hd.1 hnδ)).1
  exact (mem_familyUnion M ha hdM hd).mpr ⟨n, δ, hn, hnδ, hxδ⟩

/-- The inverse-code cover is total and functional on the family union. -/
theorem isFunc_familyCodeCover (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    ZFSet.IsFunc (familyCodeSet M ha gseq) (familyUnion M ha dseq hdM hd)
      (familyCodeCover M ha gseq (familyUnion M ha dseq hdM hd)) := by
  constructor
  · intro z hz
    obtain ⟨e, he, x, hx, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨he, hx⟩
  · intro e he
    obtain ⟨n, m, g, x, heq, hng, hxm⟩ := (mem_familyCodeSet M).mp he |>.2
    have hxU : x ∈ familyUnion M ha dseq hdM hd :=
      family_value_mem_union ha hdM hd hlink hF hng hxm
    refine ⟨x, (pair_mem_familyCodeCover M).mpr
      ⟨he, hxU, n, m, g, heq, hng, hxm⟩, ?_⟩
    intro y hy
    obtain ⟨_he, _hyU, n', m', g', heq', hng', hym'⟩ :=
      (pair_mem_familyCodeCover M).mp hy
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
    have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
    have hxδ : x ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).1
    have hyδ : y ∈ δ := (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hym')).1
    exact (hi.2 x hxδ y hyδ m hxm hym').symm

/-- Every point of the family union has an inverse code. -/
theorem familyCodeCover_surjective (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    CHGraphs.GraphSurjective
      (familyCodeCover M ha gseq (familyUnion M ha dseq hdM hd))
      (familyUnion M ha dseq hdM hd) := by
  intro x hx
  obtain ⟨n, δ, hn, hnδ, hxδ⟩ := (mem_familyUnion M ha hdM hd).mp hx
  obtain ⟨g, hng, _⟩ := hs.2 n hn
  obtain ⟨δ', hnδ', hδg⟩ := hlink hng
  have hδδ : δ = δ' := isFunc_value_unique hd hnδ hnδ'
  subst δ'
  have hi : IsInternalInj M g δ ZFSet.omega := hF hδg
  obtain ⟨m, hxm, _⟩ := hi.isInternalMap.2.2 x hxδ
  have hmω : m ∈ ZFSet.omega :=
    (ZFSet.pair_mem_prod.mp (hi.isInternalMap.2.1 hxm)).2
  have heD : ZFSet.pair n m ∈ familyCodeSet M ha gseq := by
    apply (mem_familyCodeSet M).mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hmω⟩, n, m, g, x, rfl, hng, hxm⟩
  exact ⟨ZFSet.pair n m, (pair_mem_familyCodeCover M).mpr
    ⟨heD, hx, n, m, g, rfl, hng, hxm⟩⟩

/-- An internally indexed family of countable domains injects into `a × ω`. -/
theorem internalInj_familyUnion_omegaProd (ha : a ∈ M.carrier)
    (hdM : dseq ∈ M.carrier) (hd : ZFSet.IsFunc a w dseq)
    (hsM : gseq ∈ M.carrier) (hs : ZFSet.IsFunc a R gseq)
    (hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ δ : ZFSet.{u}, ZFSet.pair n δ ∈ dseq ∧ ZFSet.pair δ g ∈ F)
    (hF : ∀ {δ g : ZFSet.{u}}, ZFSet.pair δ g ∈ F → IsInternalInj M g δ ZFSet.omega) :
    InternalInj M (familyUnion M ha dseq hdM hd)
      (ZFSet.prod a ZFSet.omega) := by
  let D := familyCodeSet M ha gseq
  let U := familyUnion M ha dseq hdM hd
  let cover := familyCodeCover M ha gseq U
  have hDM : D ∈ M.carrier := familyCodeSet_mem M ha hsM
  have hUM : U ∈ M.carrier := familyUnion_mem M ha hdM hd
  have hcoverM : cover ∈ M.carrier := familyCodeCover_mem M ha hsM hUM
  have hcover : ZFSet.IsFunc D U cover := isFunc_familyCodeCover ha hdM hd hs hlink hF
  have hsurj : CHGraphs.GraphSurjective cover U :=
    familyCodeCover_surjective ha hdM hd hs hlink hF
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
    have hyprod : y ∈ ZFSet.prod a ZFSet.omega := ((mem_familyCodeSet M).mp hyD).1
    exact ZFSet.pair_mem_prod.mpr ⟨hxU, hyprod⟩
  · intro x hx
    obtain ⟨y, hxy, huniq⟩ := hsec.2 x hx
    exact ⟨y, hxy, huniq⟩

end FamilyCoverProperties
end ZFCCohenLevy.InternalCohen.CoverCore
namespace ZFCCohenLevy.DisjointSelection

open FirstOrder
open ZFCForcingHL

/-- Two graphs have no common first coordinate. -/
def GraphDisjoint (p q : ZFSet.{u}) : Prop :=
  ∀ x a b : ZFSet.{u}, ZFSet.pair x a ∈ p → ZFSet.pair x b ∈ q → False

/-- `y` is a value in `P` not used at any `R`-predecessor of `x` in `f`. -/
def DisjointFresh (C : Set ZFSet.{u}) (P R x f y : ZFSet.{u}) : Prop :=
  y ∈ P ∧ (∀ u : C, ZFSet.pair u.1 x ∈ R → ZFSet.pair u.1 y ∉ f) ∧
    ∀ u v : C, ZFSet.pair u.1 x ∈ R → ZFSet.pair u.1 v ∈ f →
      GraphDisjoint y v

/-- `y` is the `s`-least fresh value. -/
def LeastDisjointFresh (C : Set ZFSet.{u}) (P s R x f y : ZFSet.{u}) : Prop :=
  DisjointFresh C P R x f y ∧ ∀ z : C, DisjointFresh C P R x f z.1 → ZFSet.pair y z.1 ∈ s

/-- No value in `P` is fresh. -/
def NoDisjointFresh (C : Set ZFSet.{u}) (P R x f : ZFSet.{u}) : Prop :=
  ∀ z : C, ¬ DisjointFresh C P R x f z.1

/-- Emptiness checked on a transitive carrier. -/
def EmptyOn (C : Set ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  ∀ z : C, z.1 ∉ y

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Some predecessor of `x` already has value `y` in `f`. -/
def usedAt {α : Type} {n : ℕ} (R x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.Architecture.pairMem (newVar n) (lift x) (lift R)) ⊓
    (ZFCForcingHL.Architecture.pairMem (newVar n) (lift y) (lift f))).ex

/-- No common first coordinate between two graphs. -/
def lift2 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 2) := lift (lift t)
def lift3 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 3) := lift (lift2 t)

def disjointGraphAt {α : Type} {n : ℕ} (p q : Term α n) :
    setLanguage.BoundedFormula α n :=
  (((ZFCForcingHL.Architecture.pairMem (lift2 (newVar n)) (lift (newVar (n + 1))) (lift3 p) ⊓
    ZFCForcingHL.Architecture.pairMem (lift2 (newVar n)) (newVar (n + 2)) (lift3 q)).ex.ex.ex).not)

/-- A graph in `P` disjoint from every previously used graph. -/
def disjointFreshAt {α : Type} {n : ℕ} (P R x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem y P ⊓ ((usedAt R x f y).not ⊓
    ((usedAt (lift R) (lift x) (lift f) (newVar n)).imp
      (disjointGraphAt (lift y) (newVar n))).all)

/-- There is no fresh value. -/
def noDisjointDisjointFreshAt {α : Type} {n : ℕ} (P R x f : Term α n) :
    setLanguage.BoundedFormula α n :=
  (disjointFreshAt (lift P) (lift R) (lift x) (lift f) (newVar n)).not.all

/-- The `s`-least fresh value. -/
def leastDisjointDisjointFreshAt {α : Type} {n : ℕ} (P s R x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  disjointFreshAt P R x f y ⊓
    ((disjointFreshAt (lift P) (lift R) (lift x) (lift f) (newVar n)).imp
      (ZFCForcingHL.Architecture.pairMem (lift y) (newVar n) (lift s))).all

/-- First-order emptiness of a term. -/
def emptyAt {α : Type} {n : ℕ} (y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (mem (newVar n) (lift y)).not.all

/-- Static parameters are `P,s,R`; distinguished variables are `x,f,y`. -/
def disjointSelectionStep : setLanguage.BoundedFormula (Fin 3 ⊕ Fin 3) 0 :=
  leastDisjointDisjointFreshAt (param (Sum.inl 0)) (param (Sum.inl 1)) (param (Sum.inl 2))
      (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2)) ⊔
    (noDisjointDisjointFreshAt (param (Sum.inl 0)) (param (Sum.inl 2))
      (param (Sum.inr 0)) (param (Sum.inr 1)) ⊓
      emptyAt (param (Sum.inr 2)))

/-- Unary freshness predicate with parameters `P,s,R,x,f`. -/
def disjointDisjointFreshPredicate : setLanguage.BoundedFormula (Fin 5) 1 :=
  disjointFreshAt (param 0) (param 2) (param 3) (param 4) (bvar 0)

/-- The output is a fresh value prescribed by the collapse graph `c`. -/
def preferredAt {α : Type} {n : ℕ} (P R c x f y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (((ZFCForcingHL.Architecture.pairMem (lift x) (newVar n) (lift c)) ⊓
      disjointFreshAt (lift P) (lift R) (lift x) (lift f) (newVar n)) ⊓
    eq (lift y) (newVar n)).ex

/-- Some value prescribed by `c` is fresh. -/
def hasPreferredAt {α : Type} {n : ℕ} (P R c x f : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((ZFCForcingHL.Architecture.pairMem (lift x) (newVar n) (lift c)) ⊓
    disjointFreshAt (lift P) (lift R) (lift x) (lift f) (newVar n)).ex

/-- Static parameters are `P,s,R,c`; distinguished variables are `x,f,y`. -/
def levyCollapseStep : setLanguage.BoundedFormula (Fin 4 ⊕ Fin 3) 0 :=
  preferredAt (param (Sum.inl 0)) (param (Sum.inl 2)) (param (Sum.inl 3))
      (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2)) ⊔
    ((hasPreferredAt (param (Sum.inl 0)) (param (Sum.inl 2)) (param (Sum.inl 3))
        (param (Sum.inr 0)) (param (Sum.inr 1))).not ⊓
      (leastDisjointDisjointFreshAt (param (Sum.inl 0)) (param (Sum.inl 1)) (param (Sum.inl 2))
          (param (Sum.inr 0)) (param (Sum.inr 1)) (param (Sum.inr 2)) ⊔
        (noDisjointDisjointFreshAt (param (Sum.inl 0)) (param (Sum.inl 2))
          (param (Sum.inr 0)) (param (Sum.inr 1)) ⊓
          emptyAt (param (Sum.inr 2)))))

end SetFormula

section DisjointFreshStepSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_usedAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.usedAt R x f y).Realize v xs ↔
      ∃ u : C, ZFSet.pair u.1 (x.realize (Sum.elim v xs)).1 ∈
          (R.realize (Sum.elim v xs)).1 ∧
        ZFSet.pair u.1 (y.realize (Sum.elim v xs)).1 ∈
          (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.usedAt, ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

theorem realize_disjointGraphAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (p q : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.disjointGraphAt p q).Realize v xs ↔
      GraphDisjoint (p.realize (Sum.elim v xs)).1 (q.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.disjointGraphAt, SetFormula.lift2, SetFormula.lift3,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingHL.SetFormula.realize_lift, ZFCForcingHL.SetFormula.realize_newVar,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]
  have hcomp : ∀ {a b : ZFSet.{u}}, ZFSet.pair a b ∈ C → a ∈ C ∧ b ∈ C := by
    intro a b h
    have hsing : ({a} : ZFSet.{u}) ∈ C := htrans h (by simp [ZFSet.pair])
    have hpr : ({a, b} : ZFSet.{u}) ∈ C := htrans h (by simp [ZFSet.pair])
    exact ⟨htrans hsing (by simp), htrans hpr (by simp)⟩
  constructor
  · intro h x a b hxa hxb
    apply h
    have hpa : ZFSet.pair x a ∈ C := htrans (p.realize (Sum.elim v xs)).2 hxa
    have hpb : ZFSet.pair x b ∈ C := htrans (q.realize (Sum.elim v xs)).2 hxb
    exact ⟨⟨x, (hcomp hpa).1⟩, ⟨a, (hcomp hpa).2⟩, ⟨b, (hcomp hpb).2⟩, hxa, hxb⟩
  · rintro h ⟨x, a, b, hxa, hxb⟩
    exact h x.1 a.1 b.1 hxa hxb

lemma not_usedAt_iff {C : Set ZFSet.{u}} {R x f y : ZFSet.{u}} :
    (¬ ∃ u : C, ZFSet.pair u.1 x ∈ R ∧ ZFSet.pair u.1 y ∈ f) ↔
      ∀ u : C, ZFSet.pair u.1 x ∈ R → ZFSet.pair u.1 y ∉ f := by
  constructor
  · intro h u hR huy
    exact h ⟨u, hR, huy⟩
  · intro h ⟨u, hR, huy⟩
    exact h u hR huy

lemma used_disjoint_iff {C : Set ZFSet.{u}} {R x f y : ZFSet.{u}} :
    (∀ a : C, (∃ u : C, ZFSet.pair u.1 x ∈ R ∧ ZFSet.pair u.1 a.1 ∈ f) →
      GraphDisjoint y a.1) ↔
      ∀ u v : C, ZFSet.pair u.1 x ∈ R → ZFSet.pair u.1 v.1 ∈ f →
        GraphDisjoint y v.1 := by
  constructor
  · intro h u v hR hv
    exact h v ⟨u, hR, hv⟩
  · intro h a ⟨u, hR, hv⟩
    exact h u a hR hv

theorem realize_disjointFreshAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.disjointFreshAt P R x f y).Realize v xs ↔
      DisjointFresh C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 := by
  simp only [SetFormula.disjointFreshAt, DisjointFresh,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    ZFCForcingHL.SetFormula.realize_mem, ZFCForcingHL.SetFormula.realize_lift,
    ZFCForcingHL.SetFormula.realize_newVar,
    realize_usedAt htrans hpair, realize_disjointGraphAt htrans hpair]
  simp only [not_usedAt_iff, used_disjoint_iff]

theorem realize_noDisjointDisjointFreshAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R x f : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.noDisjointDisjointFreshAt P R x f).Realize v xs ↔
      NoDisjointFresh C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.noDisjointDisjointFreshAt, NoDisjointFresh, realize_disjointFreshAt htrans hpair]

theorem realize_leastDisjointDisjointFreshAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P s R x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.leastDisjointDisjointFreshAt P s R x f y).Realize v xs ↔
      LeastDisjointFresh C (P.realize (Sum.elim v xs)).1 (s.realize (Sum.elim v xs)).1
        (R.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.leastDisjointDisjointFreshAt, LeastDisjointFresh, realize_disjointFreshAt htrans hpair,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

theorem realize_emptyAt (y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.emptyAt y).Realize v xs ↔
      EmptyOn C (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.emptyAt, EmptyOn]

end DisjointFreshStepSemantics

theorem stepRealize_disjointSelectionStep (N : ZFCTransModel.{u})
    (π : Fin 3 → N.carrier) (x f y : N.carrier) :
    InternalRecursion.StepRealize N.carrier SetFormula.disjointSelectionStep π x f y ↔
      LeastDisjointFresh N.carrier (π 0).1 (π 1).1 (π 2).1 x.1 f.1 y.1 ∨
        (NoDisjointFresh N.carrier (π 0).1 (π 2).1 x.1 f.1 ∧ EmptyOn N.carrier y.1) := by
  let _ := carrierStructure N.carrier
  simp [InternalRecursion.StepRealize, SetFormula.disjointSelectionStep,
    realize_leastDisjointDisjointFreshAt N.transitive N.pair_mem,
    realize_noDisjointDisjointFreshAt N.transitive N.pair_mem, realize_emptyAt]

/-- A preferred fresh output of the collapse graph. -/
def PreferredOutput (C : Set ZFSet.{u}) (P R c x f y : ZFSet.{u}) : Prop :=
  ∃ p : C, ZFSet.pair x p.1 ∈ c ∧ DisjointFresh C P R x f p.1 ∧ y = p.1

/-- Some prescribed value is fresh. -/
def HasPreferred (C : Set ZFSet.{u}) (P R c x f : ZFSet.{u}) : Prop :=
  ∃ p : C, ZFSet.pair x p.1 ∈ c ∧ DisjointFresh C P R x f p.1

section CollapseStepSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

theorem realize_preferredAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R c x f y : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.preferredAt P R c x f y).Realize v xs ↔
      PreferredOutput C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.preferredAt, PreferredOutput,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    realize_disjointFreshAt htrans hpair]

theorem realize_hasPreferredAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (P R c x f : ZFCForcingHL.SetFormula.Term α n) :
    (SetFormula.hasPreferredAt P R c x f).Realize v xs ↔
      HasPreferred C (P.realize (Sum.elim v xs)).1 (R.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.hasPreferredAt, HasPreferred,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    realize_disjointFreshAt htrans hpair]

end CollapseStepSemantics

theorem stepRealize_levyCollapseStep (N : ZFCTransModel.{u})
    (π : Fin 4 → N.carrier) (x f y : N.carrier) :
    InternalRecursion.StepRealize N.carrier SetFormula.levyCollapseStep π x f y ↔
      PreferredOutput N.carrier (π 0).1 (π 2).1 (π 3).1 x.1 f.1 y.1 ∨
        (¬ HasPreferred N.carrier (π 0).1 (π 2).1 (π 3).1 x.1 f.1 ∧
          (LeastDisjointFresh N.carrier (π 0).1 (π 1).1 (π 2).1 x.1 f.1 y.1 ∨
            (NoDisjointFresh N.carrier (π 0).1 (π 2).1 x.1 f.1 ∧ EmptyOn N.carrier y.1))) := by
  let _ := carrierStructure N.carrier
  simp [InternalRecursion.StepRealize, SetFormula.levyCollapseStep,
    realize_preferredAt N.transitive N.pair_mem,
    realize_hasPreferredAt N.transitive N.pair_mem,
    realize_leastDisjointDisjointFreshAt N.transitive N.pair_mem,
    realize_noDisjointDisjointFreshAt N.transitive N.pair_mem, realize_emptyAt]

theorem levyCollapseStep_extensional (N : ZFCTransModel.{u})
    (P S R C : N.carrier) :
    InternalRecursion.StepExtensional N SetFormula.levyCollapseStep ![P, S, R, C] R := by
  intro x f g y hagree
  rw [stepRealize_levyCollapseStep, stepRealize_levyCollapseStep]
  have hfresh (z : N.carrier) :
      DisjointFresh N.carrier P.1 R.1 x.1 f.1 z.1 ↔ DisjointFresh N.carrier P.1 R.1 x.1 g.1 z.1 := by
    constructor
    · rintro ⟨hzP, hzUnused, hz⟩
      refine ⟨hzP, ?_, ?_⟩
      · intro u hux huy
        exact hzUnused u hux ((hagree u z hux).mpr huy)
      · intro u v hux huy
        exact hz u v hux ((hagree u v hux).mpr huy)
    · rintro ⟨hzP, hzUnused, hz⟩
      refine ⟨hzP, ?_, ?_⟩
      · intro u hux huy
        exact hzUnused u hux ((hagree u z hux).mp huy)
      · intro u v hux huy
        exact hz u v hux ((hagree u v hux).mp huy)
  have hpref (z : N.carrier) :
      PreferredOutput N.carrier P.1 R.1 C.1 x.1 f.1 z.1 ↔
        PreferredOutput N.carrier P.1 R.1 C.1 x.1 g.1 z.1 := by
    constructor
    · rintro ⟨p, hxp, hp, hz⟩
      exact ⟨p, hxp, (hfresh p).mp hp, hz⟩
    · rintro ⟨p, hxp, hp, hz⟩
      exact ⟨p, hxp, (hfresh p).mpr hp, hz⟩
  have hhas : HasPreferred N.carrier P.1 R.1 C.1 x.1 f.1 ↔
      HasPreferred N.carrier P.1 R.1 C.1 x.1 g.1 := by
    constructor
    · rintro ⟨p, hxp, hp⟩
      exact ⟨p, hxp, (hfresh p).mp hp⟩
    · rintro ⟨p, hxp, hp⟩
      exact ⟨p, hxp, (hfresh p).mpr hp⟩
  apply or_congr
  · exact hpref y
  · apply and_congr
    · exact not_congr hhas
    · apply or_congr
      · apply and_congr
        · exact hfresh y
        · apply forall_congr'
          intro z
          exact imp_congr (hfresh z) Iff.rfl
      · apply and_congr
        · apply forall_congr'
          intro z
          exact not_congr (hfresh z)
        · exact Iff.rfl

theorem levyCollapseStep_unique (N : ZFCTransModel.{u})
    (P S R C B : N.carrier) {w : ZFSet.{u}}
    (hs : IsInternalWellOrder N.carrier P.1 S.1)
    (hc : ZFSet.IsFunc w P.1 C.1) :
    InternalRecursion.StepUnique N SetFormula.levyCollapseStep ![P, S, R, C] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_levyCollapseStep] at hy hz
  rcases hy with hy | ⟨hny, hy⟩ <;> rcases hz with hz | ⟨hnz, hz⟩
  · obtain ⟨p, hxp, _hp, hy⟩ := hy
    obtain ⟨q, hxq, _hq, hz⟩ := hz
    apply Subtype.ext
    exact hy.trans ((isFunc_value_unique' hc hxp hxq).trans hz.symm)
  · obtain ⟨p, hxp, hp, _⟩ := hy
    exact False.elim (hnz ⟨p, hxp, hp⟩)
  · obtain ⟨p, hxp, hp, _⟩ := hz
    exact False.elim (hny ⟨p, hxp, hp⟩)
  · rcases hy with hy | hy <;> rcases hz with hz | hz
    · apply Subtype.ext
      exact hs.antisymm hy.1.1 hz.1.1 (hy.2 z hz.1) (hz.2 y hy.1)
    · exact False.elim (hz.1 y hy.1)
    · exact False.elim (hy.1 z hz.1)
    · apply Subtype.ext
      apply ZFSet.ext
      intro t
      constructor
      · intro ht
        exact False.elim (hy.2 ⟨t, N.transitive y.2 ht⟩ ht)
      · intro ht
        exact False.elim (hz.2 ⟨t, N.transitive z.2 ht⟩ ht)

theorem exists_leastDisjointFresh_of_exists_fresh (N : ZFCTransModel.{u})
    (P S R : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 S.1)
    (x f : N.carrier)
    (hex : ∃ y : N.carrier, DisjointFresh N.carrier P.1 R.1 x.1 f.1 y.1) :
    ∃ y : N.carrier, y.1 ∈ P.1 ∧ LeastDisjointFresh N.carrier P.1 S.1 R.1 x.1 f.1 y.1 := by
  let b : ZFSet.{u} := ZFSet.sep
    (fun y => DisjointFresh N.carrier P.1 R.1 x.1 f.1 y) P.1
  have hbM : b ∈ N.carrier := by
    apply ZFCForcingTheorem.sep_mem_of_unaryRealize P.2 _
      SetFormula.disjointDisjointFreshPredicate ![P, S, R, x, f]
    intro z _hz
    let _ := carrierStructure N.carrier
    simp [UnaryRealize, SetFormula.disjointDisjointFreshPredicate,
      realize_disjointFreshAt N.transitive N.pair_mem]
  have hbsub : b ⊆ P.1 := by
    intro z hz
    exact (ZFSet.mem_sep.mp hz).1
  have hbne : b ≠ ∅ := by
    obtain ⟨y, hy⟩ := hex
    intro hbe
    have hyb : y.1 ∈ b := ZFSet.mem_sep.mpr ⟨hy.1, hy⟩
    rw [hbe] at hyb
    exact ZFSet.notMem_empty y.1 hyb
  obtain ⟨m, hmb, hmin⟩ := hs.least b hbM hbsub hbne
  have hmM : m ∈ N.carrier := N.transitive hbM hmb
  have hmDisjointFresh : DisjointFresh N.carrier P.1 R.1 x.1 f.1 m := (ZFSet.mem_sep.mp hmb).2
  let mc : N.carrier := ⟨m, hmM⟩
  refine ⟨mc, hmDisjointFresh.1, hmDisjointFresh, ?_⟩
  intro z hz
  exact hmin z.1 (ZFSet.mem_sep.mpr ⟨hz.1, hz⟩)

theorem levyCollapseStep_total (N : ZFCTransModel.{u})
    (P S R C : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 S.1)
    (hempty : (∅ : ZFSet.{u}) ∈ P.1) :
    InternalRecursion.StepTotal N SetFormula.levyCollapseStep ![P, S, R, C] P := by
  intro x f
  by_cases hp : HasPreferred N.carrier P.1 R.1 C.1 x.1 f.1
  · obtain ⟨p, hxp, hfresh⟩ := hp
    refine ⟨p, hfresh.1,
      (stepRealize_levyCollapseStep N ![P, S, R, C] x f p).mpr
        (Or.inl ⟨p, hxp, hfresh, rfl⟩)⟩
  · by_cases hex : ∃ y : N.carrier, DisjointFresh N.carrier P.1 R.1 x.1 f.1 y.1
    · obtain ⟨y, hyP, hy⟩ := exists_leastDisjointFresh_of_exists_fresh N P S R hs x f hex
      refine ⟨y, hyP, (stepRealize_levyCollapseStep N ![P, S, R, C] x f y).mpr
        (Or.inr ⟨hp, Or.inl hy⟩)⟩
    · let y : N.carrier := ⟨∅, empty_mem N⟩
      refine ⟨y, hempty, (stepRealize_levyCollapseStep N ![P, S, R, C] x f y).mpr
        (Or.inr ⟨hp, Or.inr ⟨?_, ?_⟩⟩)⟩
      · intro z hz
        exact hex ⟨z, hz⟩
      · intro z hz
        exact ZFSet.notMem_empty z.1 hz

theorem disjointSelectionStep_extensional (N : ZFCTransModel.{u})
    (P s R : N.carrier) :
    InternalRecursion.StepExtensional N SetFormula.disjointSelectionStep ![P, s, R] R := by
  intro x f g y hagree
  rw [stepRealize_disjointSelectionStep, stepRealize_disjointSelectionStep]
  have hfresh (z : N.carrier) :
      DisjointFresh N.carrier P.1 R.1 x.1 f.1 z.1 ↔ DisjointFresh N.carrier P.1 R.1 x.1 g.1 z.1 := by
    constructor
    · rintro ⟨hzP, hzUnused, hz⟩
      refine ⟨hzP, ?_, ?_⟩
      · intro u hux huy
        exact hzUnused u hux ((hagree u z hux).mpr huy)
      · intro u v hux huy
        exact hz u v hux ((hagree u v hux).mpr huy)
    · rintro ⟨hzP, hzUnused, hz⟩
      refine ⟨hzP, ?_, ?_⟩
      · intro u hux huy
        exact hzUnused u hux ((hagree u z hux).mp huy)
      · intro u v hux huy
        exact hz u v hux ((hagree u v hux).mp huy)
  apply or_congr
  · apply and_congr
    · exact hfresh y
    · apply forall_congr'
      intro z
      exact imp_congr (hfresh z) Iff.rfl
  · apply and_congr
    · apply forall_congr'
      intro z
      exact not_congr (hfresh z)
    · exact Iff.rfl

theorem disjointSelectionStep_unique (N : ZFCTransModel.{u})
    (P s R B : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 s.1) :
    InternalRecursion.StepUnique N SetFormula.disjointSelectionStep ![P, s, R] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_disjointSelectionStep] at hy hz
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · apply Subtype.ext
    exact hs.antisymm hy.1.1 hz.1.1 (hy.2 z hz.1) (hz.2 y hy.1)
  · exact False.elim (hz.1 y hy.1)
  · exact False.elim (hy.1 z hz.1)
  · apply Subtype.ext
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      exact False.elim (hy.2 ⟨t, N.transitive y.2 ht⟩ ht)
    · intro ht
      exact False.elim (hz.2 ⟨t, N.transitive z.2 ht⟩ ht)

theorem disjointSelectionStep_total (N : ZFCTransModel.{u})
    (P s R : N.carrier) (hs : IsInternalWellOrder N.carrier P.1 s.1)
    (hempty : (∅ : ZFSet.{u}) ∈ P.1) :
    InternalRecursion.StepTotal N SetFormula.disjointSelectionStep ![P, s, R] P := by
  intro x f
  by_cases hex : ∃ y : N.carrier, DisjointFresh N.carrier P.1 R.1 x.1 f.1 y.1
  · let b : ZFSet.{u} := ZFSet.sep
      (fun y => DisjointFresh N.carrier P.1 R.1 x.1 f.1 y) P.1
    have hbM : b ∈ N.carrier := by
      apply ZFCForcingTheorem.sep_mem_of_unaryRealize P.2 _
        SetFormula.disjointDisjointFreshPredicate ![P, s, R, x, f]
      intro z _hz
      let _ := carrierStructure N.carrier
      simp [UnaryRealize, SetFormula.disjointDisjointFreshPredicate,
        realize_disjointFreshAt N.transitive N.pair_mem]
    have hbsub : b ⊆ P.1 := by
      intro z hz
      exact (ZFSet.mem_sep.mp hz).1
    have hbne : b ≠ ∅ := by
      obtain ⟨y, hy⟩ := hex
      intro hbe
      have hyb : y.1 ∈ b := ZFSet.mem_sep.mpr ⟨hy.1, hy⟩
      rw [hbe] at hyb
      exact ZFSet.notMem_empty y.1 hyb
    obtain ⟨m, hmb, hmin⟩ := hs.least b hbM hbsub hbne
    have hmM : m ∈ N.carrier := N.transitive hbM hmb
    have hmDisjointFresh : DisjointFresh N.carrier P.1 R.1 x.1 f.1 m := (ZFSet.mem_sep.mp hmb).2
    let mc : N.carrier := ⟨m, hmM⟩
    refine ⟨mc, hmDisjointFresh.1, (stepRealize_disjointSelectionStep N ![P, s, R] x f mc).mpr
      (Or.inl ⟨hmDisjointFresh, ?_⟩)⟩
    intro z hz
    exact hmin z.1 (ZFSet.mem_sep.mpr ⟨hz.1, hz⟩)
  · let y : N.carrier := ⟨∅, empty_mem N⟩
    refine ⟨y, hempty, (stepRealize_disjointSelectionStep N ![P, s, R] x f y).mpr
      (Or.inr ⟨?_, ?_⟩)⟩
    · intro z hz
      exact hex ⟨z, hz⟩
    · intro z hz
      exact ZFSet.notMem_empty z.1 hz

end ZFCCohenLevy.DisjointSelection

/-! Internal CCC for concrete Cohen forcing, via an `ω`-greedy disjoint selection. -/
namespace ZFCCohenLevy.InternalCohen

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy
open ZFCCohenLevy.DisjointSelection
open ZFCForcingHL.CohenAdd

variable (M : ZFCTransModel.{u})

/-- The empty default can be adjoined to the codomain without changing the
candidate set used by the disjoint-fresh step. -/
theorem disjointSelectionStep_total_with_default (D s R : M.carrier)
    (hs : IsInternalWellOrder M.carrier D.1 s.1) :
    InternalRecursion.StepTotal M DisjointSelection.SetFormula.disjointSelectionStep
      ![D, s, R] ⟨insert ∅ D.1, by
        rw [ZFSet.insert_eq]
        exact union_pair_mem M (singleton_mem M (empty_mem M)) D.2⟩ := by
  intro x f
  by_cases hex : ∃ y : M.carrier, DisjointFresh M.carrier D.1 R.1 x.1 f.1 y.1
  · obtain ⟨y, hyD, hy⟩ := exists_leastDisjointFresh_of_exists_fresh M D s R hs x f hex
    refine ⟨y, ZFSet.mem_insert_of_mem _ hyD,
      (stepRealize_disjointSelectionStep M ![D, s, R] x f y).mpr (Or.inl hy)⟩
  · let y : M.carrier := ⟨∅, empty_mem M⟩
    refine ⟨y, ZFSet.mem_insert_iff.mpr (Or.inl rfl),
      (stepRealize_disjointSelectionStep M ![D, s, R] x f y).mpr
        (Or.inr ⟨?_, ?_⟩)⟩
    · intro z hz
      exact hex ⟨z, hz⟩
    · intro z hz
      exact ZFSet.notMem_empty z.1 hz

/-- The range of an internal graph on `ω` is internally countable. -/
theorem internalInj_graphRange_omega {F C : ZFSet.{u}}
    (hF : F ∈ M.carrier) (hC : C ∈ M.carrier)
    (hfunc : ZFSet.IsFunc ZFSet.omega C F) :
    InternalInj M (CohenLevy.graphRange M hF hC) ZFSet.omega := by
  let B := CohenLevy.graphRange M hF hC
  have hB : B ∈ M.carrier := CohenLevy.graphRange_mem M hF hC
  have hfuncB : ZFSet.IsFunc ZFSet.omega B F := by
    constructor
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hz)
      apply ZFSet.pair_mem_prod.mpr
      refine ⟨hx, (CohenLevy.mem_graphRange M hF hC).mpr ⟨hy, x, ?_⟩⟩
      exact hz
    · intro x hx
      obtain ⟨y, hxy, huniq⟩ := hfunc.2 x hx
      exact ⟨y, hxy, huniq⟩
  have hsurj : CHGraphs.GraphSurjective F B := by
    intro y hy
    exact ((CohenLevy.mem_graphRange M hF hC).mp hy).2
  exact exists_internalInj_section_of_ordinal_surjection M hB
    ⟨M.omega_mem, isOrdinal_omega⟩ hF hfuncB hsurj

/-- On a transitive carrier, first-order emptiness is actual emptiness. -/
lemma eq_empty_of_emptyOn_model {y : ZFSet.{u}}
    (hy : y ∈ M.carrier) (h : EmptyOn M.carrier y) : y = ∅ := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact False.elim (h ⟨z, M.transitive hy hz⟩ hz)
  · intro hz
    exact False.elim (ZFSet.notMem_empty z hz)

lemma graphDisjoint_symm {p q : ZFSet.{u}} :
    GraphDisjoint p q → GraphDisjoint q p := by
  intro h x a b hqa hpb
  exact h x b a hpb hqa

lemma not_graphDisjoint_self_of_mem {p x b : ZFSet.{u}}
    (hx : ZFSet.pair x b ∈ p) : ¬ GraphDisjoint p p := by
  intro h
  exact h x b b hx hx

/-- Body of the graph of `j × id` on `C × ω`. -/
def leftProductMapBody : setLanguage.BoundedFormula (Fin 1) 6 :=
  ZFCForcingHL.SetFormula.isKPair (ZFCForcingHL.SetFormula.bvar 0)
      (ZFCForcingHL.SetFormula.bvar 2) (ZFCForcingHL.SetFormula.bvar 3) ⊓
    (ZFCForcingHL.SetFormula.isKPair (ZFCForcingHL.SetFormula.bvar 1)
      (ZFCForcingHL.SetFormula.bvar 4) (ZFCForcingHL.SetFormula.bvar 5) ⊓
      (ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 2)
        (ZFCForcingHL.SetFormula.bvar 4) (ZFCForcingHL.SetFormula.param 0) ⊓
        ZFCForcingHL.SetFormula.eq (ZFCForcingHL.SetFormula.bvar 3)
          (ZFCForcingHL.SetFormula.bvar 5)))

def leftProductMapFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  leftProductMapBody.ex.ex.ex.ex

theorem binaryRealize_leftProductMapFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 1 → C) (e o : C) :
    BinaryRealize C leftProductMapFormula params e o ↔
      ∃ a b c d : C, e.1 = ZFSet.pair a.1 b.1 ∧ o.1 = ZFSet.pair c.1 d.1 ∧
        ZFSet.pair a.1 c.1 ∈ (params 0).1 ∧ b.1 = d.1 := by
  let _ := carrierStructure C
  change (leftProductMapFormula.Realize params ![e, o] ↔ _)
  simp [leftProductMapFormula, leftProductMapBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]

/-- The internal graph of `j × id`, for `j : C → ω`. -/
noncomputable def leftProductMapGraph {j C : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hj : IsInternalMap M j C ZFSet.omega) : ZFSet.{u} :=
  CohenLevy.binaryGraph M leftProductMapFormula ![⟨j, hj.1⟩]
    (CohenAdd.prod_mem M hC M.omega_mem) (CohenAdd.prod_mem M M.omega_mem M.omega_mem)

theorem leftProductMapGraph_mem {j C : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hj : IsInternalMap M j C ZFSet.omega) :
    leftProductMapGraph M hC hj ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M leftProductMapFormula _ _ _

theorem isInternalInj_leftProductMapGraph {j C : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hj : IsInternalInj M j C ZFSet.omega) :
    IsInternalInj M (leftProductMapGraph M hC hj.isInternalMap)
      (ZFSet.prod C ZFSet.omega) (ZFSet.prod ZFSet.omega ZFSet.omega) := by
  have hmap : IsInternalMap M (leftProductMapGraph M hC hj.isInternalMap)
      (ZFSet.prod C ZFSet.omega) (ZFSet.prod ZFSet.omega ZFSet.omega) := by
    apply CohenLevy.isInternalMap_binaryGraph
    · intro e o he hrel
      obtain ⟨a, b, c, d, heq, hoe, hac, hbd⟩ :=
        (binaryRealize_leftProductMapFormula M.transitive M.pair_mem _ _ _).mp hrel
      have hb : b.1 ∈ ZFSet.omega := by
        rw [heq] at he
        exact (ZFSet.pair_mem_prod.mp he).2
      rw [hoe, ← hbd]
      exact ZFSet.pair_mem_prod.mpr ⟨hj.isInternalMap.mem_cod hac, hb⟩
    · intro e he
      obtain ⟨a, ha, b, hb, heq⟩ := ZFSet.mem_prod.mp he
      have haM : a ∈ M.carrier := M.transitive hC ha
      have hbM : b ∈ M.carrier := M.transitive M.omega_mem hb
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
    (leftProductMapGraph_mem M hC hj.isInternalMap) h₁).1
  have he₂M : e₂ ∈ M.carrier := (mem_carrier_of_pair_mem
    (leftProductMapGraph_mem M hC hj.isInternalMap) h₂).1
  have hoM : o ∈ M.carrier := (mem_carrier_of_pair_mem
    (leftProductMapGraph_mem M hC hj.isInternalMap) h₁).2
  have hrel₁ := (CohenLevy.pair_mem_binaryGraph M leftProductMapFormula _
    (CohenAdd.prod_mem M hC M.omega_mem) (CohenAdd.prod_mem M M.omega_mem M.omega_mem)
    ⟨e₁, he₁M⟩ ⟨o, hoM⟩).mp h₁
  have hrel₂ := (CohenLevy.pair_mem_binaryGraph M leftProductMapFormula _
    (CohenAdd.prod_mem M hC M.omega_mem) (CohenAdd.prod_mem M M.omega_mem M.omega_mem)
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

/-- Lift a counting injection to the product with `ω`, then pair. -/
theorem internalInj_prod_omega_of_internalInj {C : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hj : InternalInj M C ZFSet.omega) :
    InternalInj M (ZFSet.prod C ZFSet.omega) ZFSet.omega := by
  obtain ⟨j, hj⟩ := hj
  have hprod : InternalInj M (ZFSet.prod C ZFSet.omega)
      (ZFSet.prod ZFSet.omega ZFSet.omega) :=
    ⟨leftProductMapGraph M hC hj.isInternalMap,
      isInternalInj_leftProductMapGraph M hC hj⟩
  exact InternalInj.trans (CohenAdd.prod_mem M hC M.omega_mem) M.omega_mem hprod
    (OmegaPairing.internalInj_omegaProd M)

/-- The fibre of an internal relation `E` over a coordinate `x`. -/
noncomputable def countableSection (E D x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ZFSet.pair x p ∈ E) D

@[simp] theorem mem_countableSection {E D x p : ZFSet.{u}} :
    p ∈ countableSection E D x ↔ p ∈ D ∧ ZFSet.pair x p ∈ E := ZFSet.mem_sep

/-- Unary membership formula for a fibre. -/
def countableSectionPredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.param 0)
    (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.param 1)

theorem countableSection_mem {E D x : ZFSet.{u}}
    (hE : E ∈ M.carrier) (hD : D ∈ M.carrier) (hx : x ∈ M.carrier) :
    countableSection E D x ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hD _ countableSectionPredicate
    ![⟨x, hx⟩, ⟨E, hE⟩]
  intro p _hp
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, countableSectionPredicate,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Formula saying that the output is exactly the input fibre. -/
def countableSectionDef : setLanguage.BoundedFormula (Fin 2) 2 :=
  ((ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar 2)
    (ZFCForcingHL.SetFormula.bvar 1)).iff
    (ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar 2)
      (ZFCForcingHL.SetFormula.param 0) ⊓
      ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 0)
        (ZFCForcingHL.SetFormula.bvar 2) (ZFCForcingHL.SetFormula.param 1))).all

theorem binaryRealize_countableSectionDef {D E : ZFSet.{u}}
    (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) (x A : M.carrier) :
    BinaryRealize M.carrier countableSectionDef ![⟨D, hD⟩, ⟨E, hE⟩] x A ↔
      ∀ z : M.carrier, z.1 ∈ A.1 ↔ z.1 ∈ D ∧ ZFSet.pair x.1 z.1 ∈ E := by
  let _ := carrierStructure M.carrier
  change (countableSectionDef.Realize ![⟨D, hD⟩, ⟨E, hE⟩] ![x, A] ↔ _)
  simp [countableSectionDef,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

theorem countableSection_def {D E x A : ZFSet.{u}}
    (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) (hx : x ∈ M.carrier)
    (hA : A ∈ M.carrier) :
    BinaryRealize M.carrier countableSectionDef ![⟨D, hD⟩, ⟨E, hE⟩]
      ⟨x, hx⟩ ⟨A, hA⟩ ↔ A = countableSection E D x := by
  rw [binaryRealize_countableSectionDef M hD hE]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact mem_countableSection.mpr ((h ⟨z, M.transitive hA hz⟩).mp hz)
    · intro hz
      have hzD := (mem_countableSection.mp hz).1
      exact (h ⟨z, M.transitive hD hzD⟩).mpr (mem_countableSection.mp hz)
  · intro heq z
    subst A
    exact mem_countableSection

/-- Internal graph of all fibres of `E`, indexed by `C`. -/
noncomputable def countableSectionGraph {C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) : ZFSet.{u} :=
  CohenLevy.binaryGraph M countableSectionDef ![⟨D, hD⟩, ⟨E, hE⟩] hC
    (internalPowerset_mem M hD)

theorem countableSectionGraph_mem {C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) :
    countableSectionGraph M hC hD hE ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M countableSectionDef _ hC (internalPowerset_mem M hD)

theorem isInternalMap_countableSectionGraph {C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier) :
    IsInternalMap M (countableSectionGraph M hC hD hE) C
      (internalPowerset M D hD) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro x A hx hrel
    have heq : A.1 = countableSection E D x.1 :=
      (countableSection_def M hD hE x.2 A.2).mp hrel
    rw [heq]
    apply (mem_internalPowerset M hD).mpr
    refine ⟨countableSection_mem M hE hD x.2, ?_⟩
    intro z hz
    exact (mem_countableSection.mp hz).1
  · intro x hx
    have hxM : x.1 ∈ M.carrier := x.2
    let A : M.carrier := ⟨countableSection E D x.1,
      countableSection_mem M hE hD hxM⟩
    refine ⟨A, ?_, ?_⟩
    · exact (countableSection_def M hD hE x.2 A.2).mpr rfl
    · intro B hrel
      apply Subtype.ext
      exact (countableSection_def M hD hE x.2 B.2).mp hrel

theorem countableSectionGraph_spec {C D E x A : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier)
    (hxA : ZFSet.pair x A ∈ countableSectionGraph M hC hD hE) :
    A = countableSection E D x := by
  have hxM : x ∈ M.carrier := (mem_carrier_of_pair_mem
    (countableSectionGraph_mem M hC hD hE) hxA).1
  have hAM : A ∈ M.carrier := (mem_carrier_of_pair_mem
    (countableSectionGraph_mem M hC hD hE) hxA).2
  have hrel := (CohenLevy.pair_mem_binaryGraph M countableSectionDef _
    hC (internalPowerset_mem M hD) ⟨x, hxM⟩ ⟨A, hAM⟩).mp hxA
  exact (countableSection_def M hD hE hxM hAM).mp hrel.2.2

/-- Countable-union lemma for internal relations: a countable index and
countable fibres covering `D` give an internal counting injection for `D`. -/
theorem internalInj_of_countable_fiber_cover {C D E : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) (hE : E ∈ M.carrier)
    (hCinj : InternalInj M C ZFSet.omega)
    (hcover : ∀ p ∈ D, ∃ x : ZFSet.{u}, x ∈ C ∧ ZFSet.pair x p ∈ E)
    (hsec : ∀ x ∈ C, InternalInj M (countableSection E D x) ZFSet.omega) :
    InternalInj M D ZFSet.omega := by
  let dseq := countableSectionGraph M hC hD hE
  have hdM : dseq ∈ M.carrier := countableSectionGraph_mem M hC hD hE
  have hd : ZFSet.IsFunc C (internalPowerset M D hD) dseq :=
    (isInternalMap_countableSectionGraph M hC hD hE).2
  let S := ZFCCohenLevy.graphRange M hC hdM hd
  have hSM : S ∈ M.carrier := ZFCCohenLevy.graphRange_mem M hC hdM hd
  have hdS : ZFSet.IsFunc C S dseq := by
    constructor
    · intro z hz
      obtain ⟨x, hx, A, hA, rfl⟩ := ZFSet.mem_prod.mp (hd.1 hz)
      have hAM : A ∈ M.carrier := M.transitive (internalPowerset_mem M hD) hA
      apply ZFSet.pair_mem_prod.mpr
      refine ⟨hx, (ZFCCohenLevy.mem_graphRange M hC hdM hd ⟨A, hAM⟩).mpr ?_⟩
      exact ⟨⟨x, M.transitive hC hx⟩, hx, hz⟩
    · intro x hx
      obtain ⟨A, hxA, huniq⟩ := hd.2 x hx
      exact ⟨A, hxA, huniq⟩
  have hcoverS : ∀ A ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc A ZFSet.omega g ∧ CHGraphs.GraphInjective g A ∧
      g ⊆ ZFSet.prod D ZFSet.omega := by
    intro A hA
    have hAM : A ∈ M.carrier := M.transitive hSM hA
    obtain ⟨x, hx, hxA⟩ := (ZFCCohenLevy.mem_graphRange M hC hdM hd ⟨A, hAM⟩).mp hA
    have heq : A = countableSection E D x.1 := countableSectionGraph_spec M hC hD hE hxA
    obtain ⟨g, hg⟩ := hsec x.1 hx
    rw [← heq] at hg
    refine ⟨g, hg.isInternalMap.1, hg.isInternalMap.2, hg.2, ?_⟩
    intro z hz
    obtain ⟨p, hp, n, hn, rfl⟩ := ZFSet.mem_prod.mp (hg.isInternalMap.2.1 hz)
    apply ZFSet.pair_mem_prod.mpr
    refine ⟨?_, hn⟩
    rw [heq] at hp
    exact (mem_countableSection.mp hp).1
  obtain ⟨F, hFM, hFfunc, hFi⟩ :=
    CoverCore.exists_uniformCoverInjectionGraph M hSM hD hcoverS
  let B := CoverCore.coverInjectionBound M hD
  let gseq := compGraph dseq F C B
  have hgseqM : gseq ∈ M.carrier :=
    compGraph_mem M hdM hFM hC (CoverCore.coverInjectionBound_mem M hD)
  have hgseq : ZFSet.IsFunc C B gseq := CHGraphs.isFunc_compGraph hdS hFfunc
  have hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ A : ZFSet.{u}, ZFSet.pair n A ∈ dseq ∧ ZFSet.pair A g ∈ F := by
    intro n g hng
    obtain ⟨_hn, _hg, A, hnA, hAg⟩ := mem_compGraph.mp hng
    exact ⟨A, hnA, hAg⟩
  have hunion := CoverCore.internalInj_familyUnion_omegaProd
    hC hdM hd hgseqM hgseq hlink hFi
  have heq : CoverCore.familyUnion M hC dseq hdM hd = D := by
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, A, hx, hxA, hpA⟩ :=
        (CoverCore.mem_familyUnion M hC hdM hd).mp hp
      have hAeq : A = countableSection E D x := countableSectionGraph_spec M hC hD hE hxA
      rw [hAeq] at hpA
      exact (mem_countableSection.mp hpA).1
    · intro hp
      obtain ⟨x, hx, hxp⟩ := hcover p hp
      have hxM : x ∈ M.carrier := M.transitive hC hx
      have hAM : countableSection E D x ∈ M.carrier := countableSection_mem M hE hD hxM
      have hApower : countableSection E D x ∈ internalPowerset M D hD := by
        apply (mem_internalPowerset M hD).mpr
        refine ⟨hAM, fun z hz => (mem_countableSection.mp hz).1⟩
      apply (CoverCore.mem_familyUnion M hC hdM hd).mpr
      refine ⟨x, countableSection E D x, hx, ?_, mem_countableSection.mpr ⟨hp, hxp⟩⟩
      exact (CohenLevy.pair_mem_binaryGraph M countableSectionDef _
        hC (internalPowerset_mem M hD) ⟨x, hxM⟩ ⟨countableSection E D x, hAM⟩).mpr
        ⟨hx, hApower, (countableSection_def M hD hE hxM hAM).mpr rfl⟩
  rw [heq] at hunion
  exact InternalInj.trans hD M.omega_mem hunion
    (internalInj_prod_omega_of_internalInj M hC hCinj)

/-- Pointwise agreement of two partial graphs. -/
def GraphAgree (p q : ZFSet.{u}) : Prop :=
  ∀ x b c : ZFSet.{u}, ZFSet.pair x b ∈ p → ZFSet.pair x c ∈ q → b = c

lemma graphAgree_of_disjoint {p q : ZFSet.{u}} (h : GraphDisjoint p q) : GraphAgree p q := by
  intro x b c hp hq
  exact False.elim (h x b c hp hq)

lemma graphCompatible_of_graphAgree {a p q : ZFSet.{u}}
    (hp : IsFinitePartialGraph a p) (hq : IsFinitePartialGraph a q)
    (h : GraphAgree p q) : GraphCompatible a p q := by
  apply (graphCompatible_iff_compatible hp hq).mpr
  intro x hxp hxq
  obtain ⟨yp, hp'⟩ := (mem_toFinPart_support hp).mp hxp
  obtain ⟨yq, hq'⟩ := (mem_toFinPart_support hq).mp hxq
  obtain ⟨bp, rfl⟩ := exists_bool_of_pair_mem hp hp'
  obtain ⟨bq, rfl⟩ := exists_bool_of_pair_mem hq hq'
  rw [toFinPart_value_eq hp hp', toFinPart_value_eq hq hq']
  exact boolZ_injective (h x _ _ hp' hq')

lemma graphAgree_erase_shared {p q x b : ZFSet.{u}}
    (hp : ∀ y c₁ c₂ : ZFSet.{u}, ZFSet.pair y c₁ ∈ p → ZFSet.pair y c₂ ∈ p → c₁ = c₂)
    (hq : ∀ y c₁ c₂ : ZFSet.{u}, ZFSet.pair y c₁ ∈ q → ZFSet.pair y c₂ ∈ q → c₁ = c₂)
    (hpb : ZFSet.pair x b ∈ p) (hqb : ZFSet.pair x b ∈ q)
    (h : GraphAgree (p \ ({ZFSet.pair x b} : ZFSet.{u}))
      (q \ ({ZFSet.pair x b} : ZFSet.{u}))) : GraphAgree p q := by
  intro y c d hpc hqd
  by_cases hy : y = x
  · subst y
    exact (hp x c b hpc hpb).trans (hq x b d hqb hqd)
  · apply h y c d
    · exact ZFSet.mem_sdiff.mpr ⟨hpc, by
        intro heq
        exact hy (ZFSet.pair_inj.mp (ZFSet.mem_singleton.mp heq)).1⟩
    · exact ZFSet.mem_sdiff.mpr ⟨hqd, by
        intro heq
        exact hy (ZFSet.pair_inj.mp (ZFSet.mem_singleton.mp heq)).1⟩

/-- Internal inclusion graph on `a ⊆ b`. -/
noncomputable def internalInclusion {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.{u} :=
  CohenLevy.binaryGraph M
    (ZFCForcingHL.SetFormula.eq (ZFCForcingHL.SetFormula.bvar 0)
      (ZFCForcingHL.SetFormula.bvar 1)) ![] ha hb

theorem isInternalInj_internalInclusion {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hab : a ⊆ b) :
    IsInternalInj M (internalInclusion M ha hb) a b := by
  have hmap : IsInternalMap M (internalInclusion M ha hb) a b := by
    apply CohenLevy.isInternalMap_binaryGraph
    · intro x y hx hrel
      have hrelSub : x = y := by simpa [BinaryRealize] using hrel
      rw [← congrArg Subtype.val hrelSub]
      exact hab hx
    · intro x hx
      refine ⟨⟨x.1, M.transitive hb (hab hx)⟩, rfl, ?_⟩
      intro y hrel
      have hrelSub : x = y := by simpa [BinaryRealize] using hrel
      exact hrelSub.symm
  refine ⟨hmap, ?_⟩
  intro x₁ hx₁ x₂ hx₂ y h₁ h₂
  have hM₁ := (mem_carrier_of_pair_mem hmap.1 h₁).1
  have hM₂ := (mem_carrier_of_pair_mem hmap.1 h₂).1
  have hyM := (mem_carrier_of_pair_mem hmap.1 h₁).2
  have hr₁ := (CohenLevy.pair_mem_binaryGraph M _ ![] ha hb
    ⟨x₁, hM₁⟩ ⟨y, hyM⟩).mp h₁ |>.2.2
  have hr₂ := (CohenLevy.pair_mem_binaryGraph M _ ![] ha hb
    ⟨x₂, hM₂⟩ ⟨y, hyM⟩).mp h₂ |>.2.2
  have hr₁Sub : (⟨x₁, hM₁⟩ : M.carrier) = ⟨y, hyM⟩ := by
    simpa [BinaryRealize] using hr₁
  have hr₂Sub : (⟨x₂, hM₂⟩ : M.carrier) = ⟨y, hyM⟩ := by
    simpa [BinaryRealize] using hr₂
  exact (congrArg Subtype.val hr₁Sub).trans (congrArg Subtype.val hr₂Sub).symm

/-- The cardinality of a numeral as an ambient set. -/
lemma ncard_natZ (n : ℕ) : {x : ZFSet.{u} | x ∈ natZ n}.ncard = n := by
  apply Set.ncard_eq_of_bijective (fun i _hi => natZ i)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_natZ_iff.mp hx
    exact ⟨i, hi, rfl⟩
  · intro i hi
    exact natZ_mem_natZ_iff.mpr hi
  · intro i j _hi _hj heq
    exact natZ_injective heq

/-- An internal bijection with a numeral computes ambient `Set.ncard`. -/
lemma ncard_of_internalBij_natZ {p : ZFSet.{u}} (n : ℕ)
    (h : InternalBij M (natZ n) p) : {z : ZFSet.{u} | z ∈ p}.ncard = n := by
  obtain ⟨g, hg⟩ := h
  rw [← ncard_natZ n]
  symm
  apply Set.ncard_congr (fun x hx => Classical.choose (hg.isInternalMap.2.2 x hx))
  · intro x hx
    exact hg.isInternalMap.mem_cod (Classical.choose_spec (hg.isInternalMap.2.2 x hx)).1
  · intro x y hx hy heq
    apply hg.isInternalInj.2 x hx y hy (Classical.choose (hg.isInternalMap.2.2 x hx))
    · exact (Classical.choose_spec (hg.isInternalMap.2.2 x hx)).1
    · have hgy := (Classical.choose_spec (hg.isInternalMap.2.2 y hy)).1
      rw [heq]
      exact hgy
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hg.2 y hy
    refine ⟨x, hx, ?_⟩
    exact hg.isInternalMap.value_unique
      (Classical.choose_spec (hg.isInternalMap.2.2 x hx)).1 hxy

/-- Removing an entry from a graph of cardinal `n+1` gives cardinal `n`. -/
lemma internalBij_natZ_erase_of_succ {p e : ZFSet.{u}} (n : ℕ)
    (hpM : p ∈ M.carrier) (heM : e ∈ M.carrier) (he : e ∈ p)
    (hcard : InternalBij M (natZ (n + 1)) p) :
    InternalBij M (natZ n) (p \ ({e} : ZFSet.{u})) := by
  have hpfin : {z : ZFSet.{u} | z ∈ p}.Finite :=
    finite_of_internallyFinite_omega M ⟨⟨natZ (n + 1),
      M.transitive M.omega_mem (natZ_mem_omega (n + 1))⟩, natZ_mem_omega (n + 1), hcard⟩
  have heqset : {z : ZFSet.{u} | z ∈ p \ ({e} : ZFSet.{u})} =
      {z : ZFSet.{u} | z ∈ p} \ ({e} : Set ZFSet.{u}) := by
    ext z
    simp
  have herasefin : {z : ZFSet.{u} | z ∈ p \ ({e} : ZFSet.{u})}.Finite := by
    rw [heqset]
    exact hpfin.sdiff
  have heraseM : p \ ({e} : ZFSet.{u}) ∈ M.carrier :=
    internalSdiff_mem M hpM (singleton_mem M heM)
  obtain ⟨d, hdω, hbi⟩ := internallyFinite_omega_of_finite M heraseM herasefin
  obtain ⟨m, hm⟩ := mem_omega_iff.mp hdω
  rw [hm] at hbi
  have hncard : {z : ZFSet.{u} | z ∈ p \ ({e} : ZFSet.{u})}.ncard = n := by
    have he' : e ∈ {z : ZFSet.{u} | z ∈ p} := he
    rw [heqset, Set.ncard_sdiff_singleton_of_mem (s := {z : ZFSet.{u} | z ∈ p}) he',
      ncard_of_internalBij_natZ M (n + 1) hcard]
    simp
  have hm : m = n := by
    rw [← ncard_of_internalBij_natZ M m hbi, hncard]
  subst m
  exact hbi

/-- Fixed-cardinal zero families are internally countable. -/
lemma internalInj_of_card_zero {D : ZFSet.{u}} (hD : D ∈ M.carrier)
    (hcard : ∀ p ∈ D, InternalBij M (natZ 0) p) : InternalInj M D ZFSet.omega := by
  have hempty : ∀ p ∈ D, p = ∅ := by
    intro p hp
    obtain ⟨g, hg⟩ := hcard p hp
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    obtain ⟨x, hx, _⟩ := hg.2 z hz
    simp [natZ_zero] at hx
  let f := ZFSet.prod D ({∅} : ZFSet.{u})
  have hfM : f ∈ M.carrier := CohenAdd.prod_mem M hD (singleton_mem M (empty_mem M))
  refine ⟨f, ⟨⟨hfM, ?_⟩, ?_⟩⟩
  · constructor
    · intro z hz
      obtain ⟨p, hp, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
      have hy0 : y = ∅ := ZFSet.mem_singleton.mp hy
      subst y
      exact ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.omega_zero⟩
    · intro p hp
      refine ⟨∅, ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.mem_singleton.mpr rfl⟩, ?_⟩
      intro y hy
      exact ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2
  · intro p₁ hp₁ p₂ hp₂ y _h₁ _h₂
    exact (hempty p₁ hp₁).trans (hempty p₂ hp₂).symm

/-- Every internally finite set has an internal counting injection. -/
theorem internalInj_of_finite {f : ZFSet.{u}} (hfM : f ∈ M.carrier)
    (hf : {z : ZFSet.{u} | z ∈ f}.Finite) : InternalInj M f ZFSet.omega := by
  obtain ⟨d, hdω, hbi⟩ := internallyFinite_omega_of_finite M hfM hf
  obtain ⟨n, hn⟩ := mem_omega_iff.mp hdω
  rw [hn] at hbi
  have hnatM : natZ n ∈ M.carrier := M.transitive M.omega_mem (natZ_mem_omega n)
  have hback : InternalBij M f (natZ n) := InternalBij.symm hnatM hfM hbi
  have hsub : natZ n ⊆ ZFSet.omega := by
    intro x hx
    exact isOrdinal_omega.mem_trans hx (natZ_mem_omega n)
  exact InternalInj.trans hfM M.omega_mem hback.internalInj
    ⟨internalInclusion M hnatM M.omega_mem,
      isInternalInj_internalInclusion M hnatM M.omega_mem hsub⟩

/-- Membership of a coordinate in the domain of a graph. -/
def supportFormula : setLanguage.BoundedFormula (Fin 0) 2 :=
  (ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 1)
    (ZFCForcingHL.SetFormula.bvar 2) (ZFCForcingHL.SetFormula.bvar 0)).ex

/-- A relation pairing `x` with every graph defined at `x`. -/
noncomputable def supportRelation (C D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x p => ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ p) C D

@[simp] theorem pair_mem_supportRelation {C D x p : ZFSet.{u}} :
    ZFSet.pair x p ∈ supportRelation C D ↔ x ∈ C ∧ p ∈ D ∧
      ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ p := by
  rw [supportRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, p', hp, heq, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hx, hp, h⟩
  · rintro ⟨hx, hp, h⟩
    exact ⟨x, hx, p, hp, rfl, h⟩

theorem supportRelation_mem {C D : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) : supportRelation C D ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula hC hD
    (fun x p => ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ p) supportFormula ![]
  intro x p
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, supportFormula,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, hb.2⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (mem_carrier_of_pair_mem p.2 hb).2, hb⟩

/-- A relation pairing a Boolean value with graphs having that value at `x`. -/
noncomputable def valueRelation (x C D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun b p => ZFSet.pair x b ∈ p) C D

@[simp] theorem pair_mem_valueRelation {x C D b p : ZFSet.{u}} :
    ZFSet.pair b p ∈ valueRelation x C D ↔ b ∈ C ∧ p ∈ D ∧ ZFSet.pair x b ∈ p := by
  rw [valueRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨b', hb, p', hp, heq, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hb, hp, h⟩
  · rintro ⟨hb, hp, h⟩
    exact ⟨b, hb, p, hp, rfl, h⟩

theorem valueRelation_mem {x C D : ZFSet.{u}}
    (hx : x ∈ M.carrier) (hC : C ∈ M.carrier) (hD : D ∈ M.carrier) :
    valueRelation x C D ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula hC hD
    (fun b p => ZFSet.pair x b ∈ p)
    (ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.param 0)
      (ZFCForcingHL.SetFormula.bvar 1) (ZFCForcingHL.SetFormula.bvar 0)) ![⟨x, hx⟩]
  intro b p
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]

/-- Finite graph domains are internally countable. -/
theorem internalInj_graphDomain_of_finite {a q : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hq : q ∈ M.carrier)
    (hfin : {z : ZFSet.{u} | z ∈ q}.Finite) :
    InternalInj M (CohenLevy.graphDomain M hq ha) ZFSet.omega := by
  apply internalInj_of_finite M (CohenLevy.graphDomain_mem M hq ha)
  apply (graphDomain_finite hfin).subset
  intro x hx
  exact ((CohenLevy.mem_graphDomain M hq ha).mp hx).2

/-- `cohenTwo` is internally countable. -/
theorem internalInj_cohenTwo : InternalInj M cohenTwo ZFSet.omega := by
  apply internalInj_of_finite M (cohenTwo_mem M)
  change {z : ZFSet.{u} | z ∈ natZ 2}.Finite
  exact finite_mem_natZ 2

/-- The graph-to-coordinate support relation. -/
noncomputable def domainRelation (B a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun q x => ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ q) B a

@[simp] theorem pair_mem_domainRelation {B a q x : ZFSet.{u}} :
    ZFSet.pair q x ∈ domainRelation B a ↔ q ∈ B ∧ x ∈ a ∧
      ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ q := by
  rw [domainRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨q', hq, x', hx, heq, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hq, hx, h⟩
  · rintro ⟨hq, hx, h⟩
    exact ⟨q, hq, x, hx, rfl, h⟩

theorem domainRelation_mem {B a : ZFSet.{u}}
    (hB : B ∈ M.carrier) (ha : a ∈ M.carrier) : domainRelation B a ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula hB ha
    (fun q x => ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ q)
    ((ZFCForcingHL.Architecture.pairMem (ZFCForcingHL.SetFormula.bvar 0)
      (ZFCForcingHL.SetFormula.bvar 2) (ZFCForcingHL.SetFormula.bvar 1)).ex) ![]
  intro q x
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, hb.2⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (mem_carrier_of_pair_mem q.2 hb).2, hb⟩

/-- All coordinates used by an internal family of graphs. -/
noncomputable def coordinateUnion {B a : ZFSet.{u}}
    (hB : B ∈ M.carrier) (ha : a ∈ M.carrier) : ZFSet.{u} :=
  CohenLevy.graphRange M (domainRelation_mem M hB ha) ha

theorem coordinateUnion_mem {B a : ZFSet.{u}}
    (hB : B ∈ M.carrier) (ha : a ∈ M.carrier) : coordinateUnion M hB ha ∈ M.carrier :=
  CohenLevy.graphRange_mem M (domainRelation_mem M hB ha) ha

@[simp] theorem mem_coordinateUnion {B a x : ZFSet.{u}}
    (hB : B ∈ M.carrier) (ha : a ∈ M.carrier) :
    x ∈ coordinateUnion M hB ha ↔ x ∈ a ∧ ∃ q : ZFSet.{u}, q ∈ B ∧
      ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ q := by
  rw [coordinateUnion, CohenLevy.mem_graphRange]
  constructor
  · rintro ⟨hxa, q, hq⟩
    obtain ⟨hqB, _hxa, hb⟩ := pair_mem_domainRelation.mp hq
    exact ⟨hxa, q, hqB, hb⟩
  · rintro ⟨hxa, q, hqB, hb⟩
    exact ⟨hxa, q, pair_mem_domainRelation.mpr ⟨hqB, hxa, hb⟩⟩

/-- A countable family of finite graphs has countable coordinate union. -/
theorem internalInj_coordinateUnion_of_finite {B a : ZFSet.{u}}
    (hB : B ∈ M.carrier) (ha : a ∈ M.carrier)
    (hBcount : InternalInj M B ZFSet.omega)
    (hfin : ∀ q ∈ B, {z : ZFSet.{u} | z ∈ q}.Finite) :
    InternalInj M (coordinateUnion M hB ha) ZFSet.omega := by
  let E := domainRelation B a
  let U := coordinateUnion M hB ha
  have hE : E ∈ M.carrier := domainRelation_mem M hB ha
  have hU : U ∈ M.carrier := coordinateUnion_mem M hB ha
  apply internalInj_of_countable_fiber_cover M hB hU hE hBcount
  · intro x hx
    obtain ⟨q, hq⟩ := ((CohenLevy.mem_graphRange M hE ha).mp hx).2
    exact ⟨q, (pair_mem_domainRelation.mp hq).1, hq⟩
  · intro q hqB
    have hqM : q ∈ M.carrier := M.transitive hB hqB
    have heq : countableSection E U q = CohenLevy.graphDomain M hqM ha := by
      apply ZFSet.ext
      intro x
      rw [mem_countableSection, CohenLevy.mem_graphDomain]
      constructor
      · rintro ⟨hxU, hqrel⟩
        exact ⟨(pair_mem_domainRelation.mp hqrel).2.1,
          (pair_mem_domainRelation.mp hqrel).2.2⟩
      · rintro ⟨hxa, hb⟩
        have hxU : x ∈ U := (mem_coordinateUnion M hB ha).mpr ⟨hxa, q, hqB, hb⟩
        exact ⟨hxU, pair_mem_domainRelation.mpr ⟨hqB, hxa, hb⟩⟩
    rw [heq]
    exact internalInj_graphDomain_of_finite M ha hqM (hfin q hqB)

/-- Conditions defined at a prescribed coordinate. -/
noncomputable def supportFiber (U D x : ZFSet.{u}) : ZFSet.{u} :=
  countableSection (supportRelation U D) D x

@[simp] theorem mem_supportFiber {U D x p : ZFSet.{u}} :
    p ∈ supportFiber U D x ↔ p ∈ D ∧ ZFSet.pair x p ∈ supportRelation U D :=
  mem_countableSection

theorem supportFiber_mem {U D x : ZFSet.{u}}
    (hU : U ∈ M.carrier) (hD : D ∈ M.carrier) (hx : x ∈ U) :
    supportFiber U D x ∈ M.carrier :=
  countableSection_mem M (supportRelation_mem M hU hD) hD (M.transitive hU hx)

/-- Conditions having the prescribed Boolean value at a prescribed coordinate. -/
noncomputable def valueFiber (U D x : ZFSet.{u}) (b : Bool) : ZFSet.{u} :=
  countableSection (valueRelation x cohenTwo (supportFiber U D x))
    (supportFiber U D x) (boolZ b)

@[simp] theorem mem_valueFiber {U D x p : ZFSet.{u}} {b : Bool} :
    p ∈ valueFiber U D x b ↔ p ∈ supportFiber U D x ∧
      ZFSet.pair (boolZ b) p ∈ valueRelation x cohenTwo (supportFiber U D x) :=
  mem_countableSection

theorem valueFiber_mem {U D x : ZFSet.{u}}
    (hU : U ∈ M.carrier) (hD : D ∈ M.carrier) (hx : x ∈ U) (b : Bool) :
    valueFiber U D x b ∈ M.carrier := by
  have hxM : x ∈ M.carrier := M.transitive hU hx
  have hs : supportFiber U D x ∈ M.carrier := supportFiber_mem M hU hD hx
  exact countableSection_mem M (valueRelation_mem M hxM (cohenTwo_mem M) hs) hs
    (CohenLevy.boolZ_mem_carrier M b)

/-- A noncountable support fibre has a noncountable Boolean value fibre. -/
theorem exists_valueFiber_not_internalInj {a U D x : ZFSet.{u}}
    (hU : U ∈ M.carrier) (hD : D ∈ M.carrier) (hx : x ∈ U)
    (hsub : ∀ p ∈ D, p ⊆ ZFSet.prod a cohenTwo)
    (hnot : ¬ InternalInj M (supportFiber U D x) ZFSet.omega) :
    ∃ b : Bool, ¬ InternalInj M (valueFiber U D x b) ZFSet.omega := by
  have hxM : x ∈ M.carrier := M.transitive hU hx
  have hsM : supportFiber U D x ∈ M.carrier := supportFiber_mem M hU hD hx
  by_contra h
  push Not at h
  apply hnot
  let E := valueRelation x cohenTwo (supportFiber U D x)
  have hE : E ∈ M.carrier := valueRelation_mem M hxM (cohenTwo_mem M) hsM
  apply internalInj_of_countable_fiber_cover M (cohenTwo_mem M) hsM hE
    (internalInj_cohenTwo M)
  · intro p hp
    obtain ⟨hpD, hxp⟩ := mem_supportFiber.mp hp
    obtain ⟨_hxU, _hpD, y, hy⟩ := pair_mem_supportRelation.mp hxp
    have hytwo : y ∈ cohenTwo := by
      have hz := hsub p hpD hy
      exact (ZFSet.pair_mem_prod.mp hz).2
    exact ⟨y, hytwo, pair_mem_valueRelation.mpr ⟨hytwo, hp, hy⟩⟩
  · intro y hy
    obtain ⟨b, rfl⟩ := mem_cohenTwo_iff.mp hy
    exact h b

/-- Remove the distinguished Boolean entry from a graph. -/
noncomputable def eraseGraph (p x : ZFSet.{u}) (b : Bool) : ZFSet.{u} :=
  p \ ({ZFSet.pair x (boolZ b)} : ZFSet.{u})

/-- Exact specification of `eraseGraph`. -/
def eraseGraphDef (_x : ZFSet.{u}) (_b : Bool) : setLanguage.BoundedFormula (Fin 2) 2 :=
  ((ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar 2)
    (ZFCForcingHL.SetFormula.bvar 1)).iff
    (ZFCForcingHL.SetFormula.mem (ZFCForcingHL.SetFormula.bvar 2)
      (ZFCForcingHL.SetFormula.bvar 0) ⊓
      (ZFCForcingHL.SetFormula.isKPair (ZFCForcingHL.SetFormula.bvar 2)
        (ZFCForcingHL.SetFormula.param 0) (ZFCForcingHL.SetFormula.param 1)).not)).all

theorem binaryRealize_eraseGraphDef {x : ZFSet.{u}} (b : Bool)
    (hx : x ∈ M.carrier) (p r : M.carrier) :
    BinaryRealize M.carrier (eraseGraphDef x b)
      ![⟨x, hx⟩, ⟨boolZ b, CohenLevy.boolZ_mem_carrier M b⟩] p r ↔
      ∀ z : M.carrier, z.1 ∈ r.1 ↔ z.1 ∈ p.1 ∧ z.1 ≠ ZFSet.pair x (boolZ b) := by
  let _ := carrierStructure M.carrier
  change ((eraseGraphDef x b).Realize
    ![⟨x, hx⟩, ⟨boolZ b, CohenLevy.boolZ_mem_carrier M b⟩] ![p, r] ↔ _)
  simp [eraseGraphDef,
    ZFCForcingHL.SetFormula.realize_isKPair_carrier _ _ _ M.transitive M.pair_mem]

theorem eraseGraph_def {x : ZFSet.{u}} (b : Bool)
    (hx : x ∈ M.carrier)
    {p r : ZFSet.{u}} (hp : p ∈ M.carrier) (hr : r ∈ M.carrier) :
    BinaryRealize M.carrier (eraseGraphDef x b)
      ![⟨x, hx⟩, ⟨boolZ b, CohenLevy.boolZ_mem_carrier M b⟩] ⟨p, hp⟩ ⟨r, hr⟩ ↔
      r = eraseGraph p x b := by
  rw [binaryRealize_eraseGraphDef M b hx]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzr := (h ⟨z, M.transitive hr hz⟩).mp hz
      exact ZFSet.mem_sdiff.mpr ⟨hzr.1, by
        intro hs
        exact hzr.2 (ZFSet.mem_singleton.mp hs)⟩
    · intro hz
      obtain ⟨hzp, hzne⟩ := ZFSet.mem_sdiff.mp hz
      have hzne' : z ≠ ZFSet.pair x (boolZ b) := by
        intro heq
        exact hzne (ZFSet.mem_singleton.mpr heq)
      exact (h ⟨z, M.transitive hp hzp⟩).mpr ⟨hzp, hzne'⟩
  · intro heq z
    subst r
    constructor
    · intro hz
      obtain ⟨hzp, hzne⟩ := ZFSet.mem_sdiff.mp hz
      exact ⟨hzp, fun heq => hzne (ZFSet.mem_singleton.mpr heq)⟩
    · intro hz
      exact ZFSet.mem_sdiff.mpr ⟨hz.1, by
        intro hs
        exact hz.2 (ZFSet.mem_singleton.mp hs)⟩

/-- Internal graph of the erasure map on `V`. -/
noncomputable def eraseMap {a V x : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier) : ZFSet.{u} :=
  CohenLevy.binaryGraph M (eraseGraphDef x b)
    ![⟨x, hx⟩, ⟨boolZ b, CohenLevy.boolZ_mem_carrier M b⟩] hV
    (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M))

theorem eraseMap_mem {a V x : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier) :
    eraseMap M b ha hV hx ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M (eraseGraphDef x b) _ hV
    (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M))

theorem eraseMap_spec {a V x p r : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier)
    (hpr : ZFSet.pair p r ∈ eraseMap M b ha hV hx) : r = eraseGraph p x b := by
  have hp : p ∈ M.carrier := (mem_carrier_of_pair_mem (eraseMap_mem M b ha hV hx) hpr).1
  have hr : r ∈ M.carrier := (mem_carrier_of_pair_mem (eraseMap_mem M b ha hV hx) hpr).2
  have hrel := (CohenLevy.pair_mem_binaryGraph M (eraseGraphDef x b) _ hV
    (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M)) ⟨p, hp⟩ ⟨r, hr⟩).mp hpr
  exact (eraseGraph_def M b hx hp hr).mp hrel.2.2

/-- Range of the erasure map. -/
noncomputable def eraseRange {a V x : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier) : ZFSet.{u} :=
  CohenLevy.graphRange M (eraseMap_mem M b ha hV hx)
    (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M))

theorem eraseRange_mem {a V x : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier) :
    eraseRange M b ha hV hx ∈ M.carrier :=
  CohenLevy.graphRange_mem M (eraseMap_mem M b ha hV hx)
    (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M))

@[simp] theorem mem_eraseRange {a V x r : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier)
    (hsub : ∀ p ∈ V, p ⊆ ZFSet.prod a cohenTwo) :
    r ∈ eraseRange M b ha hV hx ↔ ∃ p : ZFSet.{u}, p ∈ V ∧ r = eraseGraph p x b := by
  rw [eraseRange, CohenLevy.mem_graphRange]
  constructor
  · rintro ⟨_hrB, p, hpr⟩
    have hpM : p ∈ M.carrier := (mem_carrier_of_pair_mem (eraseMap_mem M b ha hV hx) hpr).1
    have hrM : r ∈ M.carrier := (mem_carrier_of_pair_mem (eraseMap_mem M b ha hV hx) hpr).2
    have hrel := (CohenLevy.pair_mem_binaryGraph M (eraseGraphDef x b) _ hV
      (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M)) ⟨p, hpM⟩ ⟨r, hrM⟩).mp hpr
    exact ⟨p, hrel.1, eraseMap_spec M b ha hV hx hpr⟩
  · rintro ⟨p, hpV, rfl⟩
    have hpM : p ∈ M.carrier := M.transitive hV hpV
    have heM : eraseGraph p x b ∈ M.carrier := by
      apply internalSdiff_mem M hpM
      exact singleton_mem M (kuratowskiPair_mem M hx (CohenLevy.boolZ_mem_carrier M b))
    have heB : eraseGraph p x b ∈ CohenLevy.graphPowerBound M ha (cohenTwo_mem M) := by
      apply (CohenLevy.mem_graphPowerBound M ha (cohenTwo_mem M)).mpr
      refine ⟨heM, ?_⟩
      intro z hz
      exact hsub p hpV ((ZFSet.mem_sdiff.mp hz).1)
    refine ⟨heB, p, ?_⟩
    exact (CohenLevy.pair_mem_binaryGraph M (eraseGraphDef x b) _ hV
      (CohenLevy.graphPowerBound_mem M ha (cohenTwo_mem M))
      ⟨p, hpM⟩ ⟨eraseGraph p x b, heM⟩).mpr
      ⟨hpV, heB, (eraseGraph_def M b hx hpM heM).mpr rfl⟩

/-- The erasure map is functional and internal. -/
theorem isInternalMap_eraseMap {a V x : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier)
    (hsub : ∀ p ∈ V, p ⊆ ZFSet.prod a cohenTwo) :
    IsInternalMap M (eraseMap M b ha hV hx) V
      (CohenLevy.graphPowerBound M ha (cohenTwo_mem M)) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro p r hp hrel
    have heq : r.1 = eraseGraph p.1 x b := (eraseGraph_def M b hx p.2 r.2).mp hrel
    rw [heq]
    apply (CohenLevy.mem_graphPowerBound M ha (cohenTwo_mem M)).mpr
    refine ⟨?_, ?_⟩
    · apply internalSdiff_mem M p.2
      exact singleton_mem M (kuratowskiPair_mem M hx (CohenLevy.boolZ_mem_carrier M b))
    · intro z hz
      exact hsub p.1 hp ((ZFSet.mem_sdiff.mp hz).1)
  · intro p hpV
    have heM : eraseGraph p.1 x b ∈ M.carrier := by
      apply internalSdiff_mem M p.2
      exact singleton_mem M (kuratowskiPair_mem M hx (CohenLevy.boolZ_mem_carrier M b))
    let r : M.carrier := ⟨eraseGraph p.1 x b, heM⟩
    refine ⟨r, ?_, ?_⟩
    · exact (eraseGraph_def M b hx p.2 r.2).mpr rfl
    · intro z hrel
      apply Subtype.ext
      exact (eraseGraph_def M b hx p.2 z.2).mp hrel

/-- Erasure is injective when the removed entry is common to all inputs. -/
theorem isInternalInj_eraseMap {a V x : ZFSet.{u}} (b : Bool)
    (ha : a ∈ M.carrier) (hV : V ∈ M.carrier) (hx : x ∈ M.carrier)
    (hsub : ∀ p ∈ V, p ⊆ ZFSet.prod a cohenTwo)
    (hshared : ∀ p ∈ V, ZFSet.pair x (boolZ b) ∈ p) :
    IsInternalInj M (eraseMap M b ha hV hx) V (eraseRange M b ha hV hx) := by
  have hmap := isInternalMap_eraseMap M b ha hV hx hsub
  have hfunc : ZFSet.IsFunc V (eraseRange M b ha hV hx) (eraseMap M b ha hV hx) := by
    constructor
    · intro z hz
      obtain ⟨p, hp, r, hr, rfl⟩ := ZFSet.mem_prod.mp (hmap.2.1 hz)
      apply ZFSet.pair_mem_prod.mpr
      refine ⟨hp, (mem_eraseRange M b ha hV hx hsub).mpr ⟨p, hp, ?_⟩⟩
      exact eraseMap_spec M b ha hV hx hz
    · intro p hp
      obtain ⟨r, hpr, huniq⟩ := hmap.2.2 p hp
      exact ⟨r, hpr, huniq⟩
  refine ⟨⟨eraseMap_mem M b ha hV hx, hfunc⟩, ?_⟩
  intro p₁ hp₁ p₂ hp₂ r h₁ h₂
  have he₁ : r = eraseGraph p₁ x b := eraseMap_spec M b ha hV hx h₁
  have he₂ : r = eraseGraph p₂ x b := eraseMap_spec M b ha hV hx h₂
  apply ZFSet.ext
  intro z
  by_cases hz : z = ZFSet.pair x (boolZ b)
  · subst z
    exact iff_of_true (hshared p₁ hp₁) (hshared p₂ hp₂)
  · have hz₁ : z ∈ eraseGraph p₁ x b ↔ z ∈ p₁ := by
      constructor
      · exact fun h => (ZFSet.mem_sdiff.mp h).1
      · intro h
        exact ZFSet.mem_sdiff.mpr ⟨h, by
          intro hs
          exact hz (ZFSet.mem_singleton.mp hs)⟩
    have hz₂ : z ∈ eraseGraph p₂ x b ↔ z ∈ p₂ := by
      constructor
      · exact fun h => (ZFSet.mem_sdiff.mp h).1
      · intro h
        exact ZFSet.mem_sdiff.mpr ⟨h, by
          intro hs
          exact hz (ZFSet.mem_singleton.mp hs)⟩
    rw [← hz₁, ← hz₂, ← he₁, ← he₂]

/-- Greedy recursion on `ω`: either it produces two disjoint members of `D`,
or its countable range meets the graph of every nonempty member of `D`. -/
theorem greedy_disjoint_selection {a D : ZFSet.{u}} (hD : D ∈ M.carrier)
    (hsub : ∀ p ∈ D, p ⊆ ZFSet.prod a cohenTwo) :
    (∃ p q : ZFSet.{u}, p ∈ D ∧ q ∈ D ∧ p ≠ q ∧ GraphDisjoint p q) ∨
    ∃ F : M.carrier,
      ZFSet.IsFunc ZFSet.omega (insert ∅ D) F.1 ∧
      InternalInj M (CohenLevy.graphRange M F.2 (show insert ∅ D ∈ M.carrier from by
        rw [ZFSet.insert_eq]
        exact union_pair_mem M (singleton_mem M (empty_mem M)) hD)) ZFSet.omega ∧
      ∀ p : ZFSet.{u}, p ∈ D → (∃ z : ZFSet.{u}, z ∈ p) →
        ∃ q : ZFSet.{u}, q ∈ CohenLevy.graphRange M F.2
          (show insert ∅ D ∈ M.carrier from by
            rw [ZFSet.insert_eq]
            exact union_pair_mem M (singleton_mem M (empty_mem M)) hD) ∧
          ∃ x b c : ZFSet.{u}, ZFSet.pair x b ∈ p ∧ ZFSet.pair x c ∈ q := by
  let Dc : M.carrier := ⟨D, hD⟩
  obtain ⟨s, hs⟩ := M.choice hD
  let Sc : M.carrier := ⟨s, hs.relation_mem⟩
  let W : M.carrier := ⟨ZFSet.omega, M.omega_mem⟩
  let R : M.carrier := ⟨ChoiceCheck.CheckRecursion.membershipRelation ZFSet.omega,
    ChoiceCheck.CheckRecursion.membershipRelation_mem M W⟩
  let C : M.carrier := ⟨insert ∅ D, by
    rw [ZFSet.insert_eq]
    exact union_pair_mem M (singleton_mem M (empty_mem M)) hD⟩
  have hRwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1) := by
    apply ZFSet.mem_wf.mono
    intro x y hxy
    change ZFSet.pair x y ∈ ChoiceCheck.CheckRecursion.membershipRelation ZFSet.omega at hxy
    exact (ChoiceCheck.CheckRecursion.mem_membershipRelation.mp hxy).2.2
  have hRsub : R.1 ⊆ ZFSet.prod W.1 W.1 := by
    intro z hz
    change z ∈ ChoiceCheck.CheckRecursion.membershipRelation ZFSet.omega at hz
    rw [ChoiceCheck.CheckRecursion.membershipRelation, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  obtain ⟨F, hFfunc, hFrec⟩ := InternalRecursion.internal_recursion_exists M
    DisjointSelection.SetFormula.disjointSelectionStep ![Dc, Sc, R] W C R hRwf
    (disjointSelectionStep_extensional M Dc Sc R)
    (disjointSelectionStep_unique M Dc Sc R C hs)
    (disjointSelectionStep_total_with_default M Dc Sc R hs) hRsub
  let num : ℕ → M.carrier := fun n => ⟨natZ n, M.transitive M.omega_mem (natZ_mem_omega n)⟩
  by_cases hstop : ∃ n : ℕ, NoDisjointFresh M.carrier D R.1 (num n).1 F.1
  · obtain ⟨n, hn⟩ := hstop
    refine Or.inr ⟨F, hFfunc, internalInj_graphRange_omega M F.2 C.2 hFfunc, ?_⟩
    intro p hpD hpne
    have hpM : p ∈ M.carrier := M.transitive hD hpD
    let pc : M.carrier := ⟨p, hpM⟩
    have hnf := hn pc
    by_cases hused : ∃ u : M.carrier,
        ZFSet.pair u.1 (num n).1 ∈ R.1 ∧ ZFSet.pair u.1 p ∈ F.1
    · obtain ⟨u, huR, hup⟩ := hused
      obtain ⟨z, hz⟩ := hpne
      obtain ⟨x, hx, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hsub p hpD hz)
      refine ⟨p, (CohenLevy.mem_graphRange M F.2 C.2).mpr ⟨?_, u.1, hup⟩,
        x, b, b, hz, hz⟩
      exact ZFSet.mem_insert_of_mem _ hpD
    · have hnfresh : ∃ u v : M.carrier,
          ZFSet.pair u.1 (num n).1 ∈ R.1 ∧ ZFSet.pair u.1 v.1 ∈ F.1 ∧
          ¬ GraphDisjoint p v.1 := by
        by_contra h
        apply hnf
        refine ⟨hpD, ?_, ?_⟩
        · intro u huR hup
          exact hused ⟨u, huR, hup⟩
        · intro u v huR huv
          by_contra hdisj
          exact h ⟨u, v, huR, huv, hdisj⟩
      obtain ⟨u, v, huR, huv, hdisj⟩ := hnfresh
      have hinter : ∃ x b c : ZFSet.{u},
          ZFSet.pair x b ∈ p ∧ ZFSet.pair x c ∈ v.1 := by
        by_contra h
        apply hdisj
        intro x b c hp hv
        exact h ⟨x, b, c, hp, hv⟩
      obtain ⟨x, b, c, hp, hv⟩ := hinter
      refine ⟨v.1, (CohenLevy.mem_graphRange M F.2 C.2).mpr ⟨?_, u.1, huv⟩,
        x, b, c, hp, hv⟩
      exact (ZFSet.pair_mem_prod.mp (hFfunc.1 huv)).2
  · left
    have hfresh : ∀ (n : ℕ) (p : M.carrier), ZFSet.pair (num n).1 p.1 ∈ F.1 →
        DisjointFresh M.carrier D R.1 (num n).1 F.1 p.1 := by
      intro n p hnp
      have hstep := (stepRealize_disjointSelectionStep M ![Dc, Sc, R]
        (num n) F p).mp (hFrec (num n) p hnp)
      rcases hstep with hleast | hdefault
      · exact hleast.1
      · exact False.elim (hstop ⟨n, hdefault.1⟩)
    obtain ⟨p, hp0, _⟩ := hFfunc.2 (natZ 0) (natZ_mem_omega 0)
    obtain ⟨q, hq1, _⟩ := hFfunc.2 (natZ 1) (natZ_mem_omega 1)
    have hpM : p ∈ M.carrier := (mem_carrier_of_pair_mem F.2 hp0).2
    have hqM : q ∈ M.carrier := (mem_carrier_of_pair_mem F.2 hq1).2
    have hp := hfresh 0 ⟨p, hpM⟩ hp0
    have hq := hfresh 1 ⟨q, hqM⟩ hq1
    have h01 : ZFSet.pair (natZ 0) (natZ 1) ∈ R.1 :=
      ChoiceCheck.CheckRecursion.mem_membershipRelation.mpr
        ⟨natZ_mem_omega 0, natZ_mem_omega 1, natZ_mem_natZ_iff.mpr Nat.zero_lt_one⟩
    refine ⟨p, q, hp.1, hq.1, ?_, graphDisjoint_symm (hq.2.2 ⟨natZ 0, M.transitive M.omega_mem (natZ_mem_omega 0)⟩
      ⟨p, hpM⟩ h01 hp0)⟩
    intro heq
    apply hq.2.1 ⟨natZ 0, M.transitive M.omega_mem (natZ_mem_omega 0)⟩ h01
    simpa [heq] using hp0

/-- A graph internally bijective with a positive numeral is nonempty. -/
lemma exists_mem_of_internalBij_natZ_succ {p : ZFSet.{u}} (n : ℕ)
    (h : InternalBij M (natZ (n + 1)) p) : ∃ z : ZFSet.{u}, z ∈ p := by
  obtain ⟨g, hg⟩ := h
  have hzero : (∅ : ZFSet.{u}) ∈ natZ (n + 1) := by
    have hz := natZ_mem_natZ_iff (m := 0) (n := n + 1) |>.mpr (Nat.zero_lt_succ n)
    simpa [natZ_zero] using hz
  obtain ⟨y, hy, _⟩ := hg.isInternalMap.2.2 ∅ hzero
  exact ⟨y, hg.isInternalMap.mem_cod hy⟩

/-- Internal Δ-system induction at a fixed finite cardinality. -/
theorem internalInj_or_graphAgree_of_card (M : ZFCTransModel.{u}) {a D : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hD : D ∈ M.carrier)
    (hcond : ∀ p ∈ D, IsFinitePartialGraph a p) (n : ℕ)
    (hcard : ∀ p ∈ D, InternalBij M (natZ n) p) :
    InternalInj M D ZFSet.omega ∨
      ∃ p q : ZFSet.{u}, p ∈ D ∧ q ∈ D ∧ p ≠ q ∧ GraphAgree p q := by
  induction n generalizing D with
  | zero => exact Or.inl (internalInj_of_card_zero M hD hcard)
  | succ n ih =>
      have hsub : ∀ p ∈ D, p ⊆ ZFSet.prod a cohenTwo :=
        fun p hp => (hcond p hp).subset_prod
      rcases greedy_disjoint_selection M hD hsub with hpair | ⟨F, hFfunc, hBcount, hcover⟩
      · obtain ⟨p, q, hp, hq, hpq, hdisj⟩ := hpair
        exact Or.inr ⟨p, q, hp, hq, hpq, graphAgree_of_disjoint hdisj⟩
      · let C : M.carrier := ⟨insert ∅ D, by
          rw [ZFSet.insert_eq]
          exact union_pair_mem M (singleton_mem M (empty_mem M)) hD⟩
        let B := CohenLevy.graphRange M F.2 C.2
        have hB : B ∈ M.carrier := CohenLevy.graphRange_mem M F.2 C.2
        have hBcount' : InternalInj M B ZFSet.omega := hBcount
        have hBfin : ∀ q ∈ B, {z : ZFSet.{u} | z ∈ q}.Finite := by
          intro q hq
          have hqC : q ∈ insert ∅ D := ((CohenLevy.mem_graphRange M F.2 C.2).mp hq).1
          rcases ZFSet.mem_insert_iff.mp hqC with rfl | hqD
          · simp
          · exact finite_of_internallyFinite_omega M ⟨⟨natZ (n + 1),
              M.transitive M.omega_mem (natZ_mem_omega (n + 1))⟩,
              natZ_mem_omega (n + 1), hcard q hqD⟩
        let U := coordinateUnion M hB ha
        have hUM : U ∈ M.carrier := coordinateUnion_mem M hB ha
        have hUcount : InternalInj M U ZFSet.omega :=
          internalInj_coordinateUnion_of_finite M hB ha hBcount' hBfin
        let E := supportRelation U D
        have hE : E ∈ M.carrier := supportRelation_mem M hUM hD
        by_cases hfib : ∀ x ∈ U, InternalInj M (supportFiber U D x) ZFSet.omega
        · apply Or.inl
          apply internalInj_of_countable_fiber_cover M hUM hD hE hUcount
          · intro p hpD
            obtain ⟨z, hz⟩ := exists_mem_of_internalBij_natZ_succ M n (hcard p hpD)
            obtain ⟨q, hqB, x, b, c, hpx, hqx⟩ := hcover p hpD ⟨z, hz⟩
            have hxa : x ∈ a := (ZFSet.pair_mem_prod.mp ((hcond p hpD).subset_prod hpx)).1
            have hxU : x ∈ U := (mem_coordinateUnion M hB ha).mpr ⟨hxa, q, hqB, c, hqx⟩
            exact ⟨x, hxU, pair_mem_supportRelation.mpr ⟨hxU, hpD, b, hpx⟩⟩
          · intro x hx
            exact hfib x hx
        · push Not at hfib
          obtain ⟨x, hxU, hxnot⟩ := hfib
          obtain ⟨b, hbnot⟩ := exists_valueFiber_not_internalInj M hUM hD hxU hsub hxnot
          let V := valueFiber U D x b
          have hxM : x ∈ M.carrier := M.transitive hUM hxU
          have hV : V ∈ M.carrier := valueFiber_mem M hUM hD hxU b
          have hVsub : ∀ p ∈ V, p ⊆ ZFSet.prod a cohenTwo := by
            intro p hp
            exact hsub p ((mem_supportFiber.mp (mem_valueFiber.mp hp).1).1)
          have hVcond : ∀ p ∈ V, IsFinitePartialGraph a p := by
            intro p hp
            exact hcond p ((mem_supportFiber.mp (mem_valueFiber.mp hp).1).1)
          have hVcard : ∀ p ∈ V, InternalBij M (natZ (n + 1)) p := by
            intro p hp
            exact hcard p ((mem_supportFiber.mp (mem_valueFiber.mp hp).1).1)
          have hVshared : ∀ p ∈ V, ZFSet.pair x (boolZ b) ∈ p := by
            intro p hp
            exact (pair_mem_valueRelation.mp (mem_valueFiber.mp hp).2).2.2
          let R := eraseRange M b ha hV hxM
          have hR : R ∈ M.carrier := eraseRange_mem M b ha hV hxM
          have hRcond : ∀ r ∈ R, IsFinitePartialGraph a r := by
            intro r hr
            obtain ⟨p, hpV, rfl⟩ := (mem_eraseRange M b ha hV hxM hVsub).mp hr
            exact (hVcond p hpV).of_subset (fun z hz => (ZFSet.mem_sdiff.mp hz).1)
          have hRcard : ∀ r ∈ R, InternalBij M (natZ n) r := by
            intro r hr
            obtain ⟨p, hpV, rfl⟩ := (mem_eraseRange M b ha hV hxM hVsub).mp hr
            have hpM : p ∈ M.carrier := M.transitive hV hpV
            have heM : ZFSet.pair x (boolZ b) ∈ M.carrier :=
              kuratowskiPair_mem M hxM (CohenLevy.boolZ_mem_carrier M b)
            exact internalBij_natZ_erase_of_succ M n hpM heM (hVshared p hpV) (hVcard p hpV)
          rcases ih hR hRcond hRcard with hRcount | hRcomp
          · exfalso
            apply hbnot
            exact InternalInj.trans hV M.omega_mem
              ⟨eraseMap M b ha hV hxM,
                isInternalInj_eraseMap M b ha hV hxM hVsub hVshared⟩ hRcount
          · obtain ⟨r₁, r₂, hr₁, hr₂, hrne, hagree⟩ := hRcomp
            obtain ⟨p₁, hp₁, rfl⟩ := (mem_eraseRange M b ha hV hxM hVsub).mp hr₁
            obtain ⟨p₂, hp₂, rfl⟩ := (mem_eraseRange M b ha hV hxM hVsub).mp hr₂
            apply Or.inr
            refine ⟨p₁, p₂, (mem_supportFiber.mp (mem_valueFiber.mp hp₁).1).1,
              (mem_supportFiber.mp (mem_valueFiber.mp hp₂).1).1, ?_, ?_⟩
            · intro heq
              exact hrne (congrArg (fun p => eraseGraph p x b) heq)
            · exact graphAgree_erase_shared (hVcond p₁ hp₁).functional (hVcond p₂ hp₂).functional
                (hVshared p₁ hp₁) (hVshared p₂ hp₂) hagree

/-- The internal relation between a numeral and a graph of that cardinality. -/
noncomputable def cardinalRelation (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun d p => InternalBij M d p) ZFSet.omega A

@[simp] theorem pair_mem_cardinalRelation {A d p : ZFSet.{u}} :
    ZFSet.pair d p ∈ cardinalRelation M A ↔ d ∈ ZFSet.omega ∧ p ∈ A ∧ InternalBij M d p := by
  rw [cardinalRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨d', hd, p', hp, heq, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hd, hp, h⟩
  · rintro ⟨hd, hp, h⟩
    exact ⟨d, hd, p, hp, rfl, h⟩

theorem cardinalRelation_mem {A : ZFSet.{u}} (hA : A ∈ M.carrier) :
    cardinalRelation M A ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula M.omega_mem hA
    (fun d p => InternalBij M d p)
    ((CohenLevy.SetFormula.graphBij (ZFCForcingHL.SetFormula.bvar 1)
      (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.bvar 2)).ex) ![]
  intro p d
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, CohenLevy.realize_graphBij_internal M]
  constructor
  · rintro ⟨g, hgM, hbij⟩
    exact ⟨g, hbij⟩
  · rintro ⟨g, hbij⟩
    exact ⟨g, hbij.isInternalMap.1, hbij⟩

/-- Fibre of all graphs having a prescribed finite cardinal. -/
noncomputable def cardinalFiber (A d : ZFSet.{u}) : ZFSet.{u} :=
  countableSection (cardinalRelation M A) A d

@[simp] theorem mem_cardinalFiber {A d p : ZFSet.{u}} :
    p ∈ cardinalFiber M A d ↔ p ∈ A ∧ ZFSet.pair d p ∈ cardinalRelation M A :=
  mem_countableSection

theorem cardinalFiber_mem {A d : ZFSet.{u}}
    (hA : A ∈ M.carrier) (hd : d ∈ ZFSet.omega) : cardinalFiber M A d ∈ M.carrier :=
  countableSection_mem M (cardinalRelation_mem M hA) hA (M.transitive M.omega_mem hd)

/-- Every internal family of finite graphs is countable or contains two
 distinct pointwise-compatible members. -/
theorem internalInj_or_graphAgree (M : ZFCTransModel.{u}) {a A : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hA : A ∈ M.carrier)
    (hcond : ∀ p ∈ A, IsFinitePartialGraph a p) :
    InternalInj M A ZFSet.omega ∨
      ∃ p q : ZFSet.{u}, p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ GraphAgree p q := by
  let E := cardinalRelation M A
  have hE : E ∈ M.carrier := cardinalRelation_mem M hA
  have homega : InternalInj M ZFSet.omega ZFSet.omega :=
    ⟨internalInclusion M M.omega_mem M.omega_mem,
      isInternalInj_internalInclusion M M.omega_mem M.omega_mem (fun _ h => h)⟩
  by_cases hsec : ∀ d : M.carrier, d.1 ∈ ZFSet.omega →
      InternalInj M (cardinalFiber M A d.1) ZFSet.omega
  · apply Or.inl
    apply internalInj_of_countable_fiber_cover M M.omega_mem hA hE homega
    · intro p hp
      have hpM : p ∈ M.carrier := M.transitive hA hp
      obtain ⟨d, hdω, hbij⟩ := (internallyFinite_omega_iff M hpM).mpr (hcond p hp).finite
      exact ⟨d.1, hdω, (pair_mem_cardinalRelation M).mpr ⟨hdω, hp, hbij⟩⟩
    · intro d hd
      exact hsec ⟨d, M.transitive M.omega_mem hd⟩ hd
  · push Not at hsec
    obtain ⟨d, hdω, hnot⟩ := hsec
    obtain ⟨n, hn⟩ := mem_omega_iff.mp hdω
    have hnot' : ¬ InternalInj M (cardinalFiber M A (natZ n)) ZFSet.omega := by
      rwa [← hn]
    have hD : cardinalFiber M A (natZ n) ∈ M.carrier := cardinalFiber_mem M hA (natZ_mem_omega n)
    have hcondD : ∀ p ∈ cardinalFiber M A (natZ n), IsFinitePartialGraph a p := by
      intro p hp
      exact hcond p ((mem_cardinalFiber M).mp hp).1
    have hcardD : ∀ p ∈ cardinalFiber M A (natZ n), InternalBij M (natZ n) p := by
      intro p hp
      exact ((pair_mem_cardinalRelation M).mp ((mem_cardinalFiber M).mp hp).2).2.2
    rcases internalInj_or_graphAgree_of_card M ha hD hcondD n hcardD with hcount | hcomp
    · exact False.elim (hnot' hcount)
    · obtain ⟨p, q, hp, hq, hpq, hagree⟩ := hcomp
      exact Or.inr ⟨p, q, ((mem_cardinalFiber M).mp hp).1, ((mem_cardinalFiber M).mp hq).1,
        hpq, hagree⟩

/-- Concrete set-theoretic internal CCC for `Add(a,1)`. -/
theorem cohenAddSetCountableChainCondition (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : SetCountableChainCondition (cohenAddForcingPoset M ha) := by
  intro A hA hAnti
  have hcond : ∀ p ∈ A, IsFinitePartialGraph a p := by
    intro p hp
    exact mem_cohenAddCondSet.mp (hAnti.1 hp)
  rcases internalInj_or_graphAgree M ha hA hcond with hcount | hcomp
  · exact hcount
  · obtain ⟨p, q, hp, hq, hpq, hagree⟩ := hcomp
    have hGC : GraphCompatible a p q :=
      graphCompatible_of_graphAgree (hcond p hp) (hcond q hq) hagree
    have hPC : PosetCompatible (cohenAddForcingPoset M ha) p q := by
      unfold cohenAddForcingPoset
      exact graphCompatible_iff_posetCompatible.mp hGC
    obtain ⟨r, hrP, hrp, hrq⟩ := hPC
    exact False.elim (hAnti.2 p hp q hq hpq r hrP ⟨hrp, hrq⟩)

/-- Concrete set-theoretic internal CCC for `Add(ω,ω₂^M)`. -/
theorem cohenOmegaTwoSetCountableChainCondition (M : ZFCTransModel.{u}) {w₂ : ZFSet.{u}}
    (hw₂ : w₂ ∈ M.carrier) :
    SetCountableChainCondition (cohenOmegaTwoForcingPoset M hw₂) := by
  unfold cohenOmegaTwoForcingPoset
  exact cohenAddSetCountableChainCondition M (CohenAdd.prod_mem M M.omega_mem hw₂)

#print axioms ZFCCohenLevy.InternalCohen.cohenAddSetCountableChainCondition
#print axioms ZFCCohenLevy.InternalCohen.cohenOmegaTwoSetCountableChainCondition

end ZFCCohenLevy.InternalCohen

namespace ZFCCohenLevy.Packaging

open ZFCForcingHL
open ZFCForcingHL.CohenAdd

/-- Complete concrete Cohen extension: internal ccc and cardinal preservation
are both discharged, and the coordinate-large injection is already proved. -/
theorem exists_cohenOmegaTwo_forcingExtends_not_CH_complete {M : ZFCTransModel.{u}}
    {w₁ w₂ : ZFSet.{u}} (hM : M.carrier.Countable) (h₂ : IsInternalOmega2 M w₁ w₂) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧
      IsInternalOmega2 N w₁ w₂ ∧ ¬ CH_internal N := by
  let hN := UnboundedRecursion.nameClosed M (cohenOmegaTwoForcingPoset M h₂.ordinal.1)
  apply exists_cohenOmegaTwo_forcingExtends_not_CH hM h₂ hN
  intro G hG
  exact CoverArithmetic.cohenOmegaTwo_preservation_of_setCCC hM h₂
    (InternalCohen.cohenOmegaTwoSetCountableChainCondition M h₂.ordinal.1) hG

#print axioms ZFCCohenLevy.Packaging.exists_cohenOmegaTwo_forcingExtends_not_CH_complete

end ZFCCohenLevy.Packaging


/-! ## Lévy no-new-reals, preservation and completed CH extension -/


set_option warningAsError true
set_option maxHeartbeats 800000

namespace ZFCCohenLevy.LevyNoNewReals

open FirstOrder
open ZFCForcingHL

/-- Positive decision of a ground coordinate, with all quantifiers relativized
 to a transitive carrier. -/
def PosOn (C : Set ZFSet.{u}) (F K L p x q : ZFSet.{u}) : Prop :=
  ∃ c : C, ZFSet.pair x c.1 ∈ F ∧ ZFSet.pair c.1 q ∈ K ∧
    ZFSet.pair q p ∈ L

/-- Some predecessor value in the graph is a condition. -/
def PrevSomeOn (C : Set ZFSet.{u}) (R P f x : ZFSet.{u}) : Prop :=
  ∃ m p : C, ZFSet.pair m.1 x ∈ R ∧ ZFSet.pair m.1 p.1 ∈ f ∧ p.1 ∈ P

/-- The previous condition, with a default for degenerate graphs. -/
def BaseOn (C : Set ZFSet.{u}) (R P p₀ f x p : ZFSet.{u}) : Prop :=
  p ∈ P ∧ ((∃ m : C, ZFSet.pair m.1 x ∈ R ∧ ZFSet.pair m.1 p ∈ f) ∨
    (¬ PrevSomeOn C R P f x ∧ p = p₀))

/-- A positive decision below the previous condition, or the previous
 condition itself when no positive decision exists. -/
def GoodOn (C : Set ZFSet.{u}) (F K L p x q : ZFSet.{u}) : Prop :=
  PosOn C F K L p x q ∨ (q = p ∧ ∀ q' : C, ¬ PosOn C F K L p x q'.1)

/-- An output allowed at one recursion step. -/
def CandidateOn (C : Set ZFSet.{u}) (R P p₀ F K L f x q : ZFSet.{u}) : Prop :=
  ∃ p : C, BaseOn C R P p₀ f x p.1 ∧ GoodOn C F K L p.1 x q

/-- The internally least allowed output. -/
def StepOn (C : Set ZFSet.{u}) (R P p₀ F K L r f x y : ZFSet.{u}) : Prop :=
  CandidateOn C R P p₀ F K L f x y ∧
    ∀ z : C, CandidateOn C R P p₀ F K L f x z.1 → ZFSet.pair y z.1 ∈ r

/-- A condition which positively or negatively decides every coordinate. -/
def DecisiveOn (C : Set ZFSet.{u}) (F K L O p : ZFSet.{u}) : Prop :=
  ∀ x : C, x.1 ∈ O →
    PosOn C F K L p x.1 p ∨ ∀ q : C, ¬ PosOn C F K L p x.1 q.1

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Positive decision with an existentially quantified check name. -/
def posAt {α : Type} {n : ℕ} (F K L p x q : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((pairMem (lift x) (newVar n) (lift F) ⊓
    pairMem (newVar n) (lift q) (lift K)) ⊓
    pairMem (lift q) (lift p) (lift L)).ex

/-- No positive decision at the given coordinate below the given condition. -/
def noPosAt {α : Type} {n : ℕ} (F K L p x : Term α n) :
    setLanguage.BoundedFormula α n :=
  (posAt (lift F) (lift K) (lift L) (lift p) (lift x) (newVar n)).not.all

/-- A predecessor carrying the value `p`. -/
def prevRawAt {α : Type} {n : ℕ} (R f x p : Term α n) :
    setLanguage.BoundedFormula α n :=
  (pairMem (newVar n) (lift x) (lift R) ⊓
    pairMem (newVar n) (lift p) (lift f)).ex

/-- Some predecessor value is a condition. -/
def prevSomeAt {α : Type} {n : ℕ} (R P f x : Term α n) :
    setLanguage.BoundedFormula α n :=
  (prevRawAt (lift R) (lift f) (lift x) (newVar n) ⊓
    mem (newVar n) (lift P)).ex

/-- The previous condition, or the default when there is none. -/
def baseAt {α : Type} {n : ℕ} (R P p₀ f x p : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem p P ⊓ (prevRawAt R f x p ⊔
    ((prevSomeAt R P f x).not ⊓ eq p p₀))

/-- A positive decision or a negative default. -/
def goodAt {α : Type} {n : ℕ} (F K L p x q : Term α n) :
    setLanguage.BoundedFormula α n :=
  posAt F K L p x q ⊔ (eq q p ⊓ noPosAt F K L p x)

/-- An output allowed at one step. -/
def candidateAt {α : Type} {n : ℕ}
    (R P p₀ F K L f x q : Term α n) : setLanguage.BoundedFormula α n :=
  (baseAt (lift R) (lift P) (lift p₀) (lift f) (lift x) (newVar n) ⊓
    goodAt (lift F) (lift K) (lift L) (newVar n) (lift x) (lift q)).ex

/-- The `r`-least allowed output. -/
def leastStepAt {α : Type} {n : ℕ}
    (R P p₀ F K L r f x y : Term α n) : setLanguage.BoundedFormula α n :=
  candidateAt R P p₀ F K L f x y ⊓
    ((candidateAt (lift R) (lift P) (lift p₀) (lift F) (lift K) (lift L)
        (lift f) (lift x) (newVar n)).imp
      (pairMem (lift y) (newVar n) (lift r))).all

/-- Every coordinate is decided, positively at `p` or negatively below `p`. -/
def decisiveAt {α : Type} {n : ℕ} (F K L O p : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift O)).imp
    (posAt (lift F) (lift K) (lift L) (lift p) (newVar n) (lift p) ⊔
      noPosAt (lift F) (lift K) (lift L) (lift p) (newVar n))).all

/-- Static parameters: `P,F,K,L,r,R,p₀`. -/
def decisionStepFormula : setLanguage.BoundedFormula (Fin 7 ⊕ Fin 3) 0 :=
  leastStepAt
    (param (Sum.inl 5)) (param (Sum.inl 0)) (param (Sum.inl 6))
    (param (Sum.inl 1)) (param (Sum.inl 2)) (param (Sum.inl 3))
    (param (Sum.inl 4)) (param (Sum.inr 1)) (param (Sum.inr 0))
    (param (Sum.inr 2))

/-- Parameters `P,F,K,L,r,R,p₀,x,f`; the distinguished variable is the output. -/
def candidatePredicate : setLanguage.BoundedFormula (Fin 9) 1 :=
  candidateAt (param 5) (param 0) (param 6) (param 1) (param 2) (param 3)
    (param 8) (param 7) (bvar 0)

/-- Parameters `P,F,K,L,O`; the distinguished variable is the condition. -/
def decisivePredicate : setLanguage.BoundedFormula (Fin 5) 1 :=
  decisiveAt (param 1) (param 2) (param 3) (param 4) (bvar 0)

/-- Parameters `F,K,L,p`; the distinguished variable is a coordinate. -/
def positiveCoordinatePredicate : setLanguage.BoundedFormula (Fin 4) 1 :=
  posAt (param 0) (param 1) (param 2) (param 3) (bvar 0) (param 3)

end SetFormula

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

 theorem realize_posAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (F K L p x q : Term α n) :
    (SetFormula.posAt F K L p x q).Realize v xs ↔
      PosOn C (F.realize (Sum.elim v xs)).1 (K.realize (Sum.elim v xs)).1
        (L.realize (Sum.elim v xs)).1 (p.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (q.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.posAt, PosOn, ZFCForcingHL.Architecture.realize_pairMem htrans hpair]; aesop

 theorem realize_noPosAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (F K L p x : Term α n) :
    (SetFormula.noPosAt F K L p x).Realize v xs ↔
      ∀ q : C, ¬ PosOn C (F.realize (Sum.elim v xs)).1
        (K.realize (Sum.elim v xs)).1 (L.realize (Sum.elim v xs)).1
        (p.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1 q.1 := by
  simp [SetFormula.noPosAt, realize_posAt htrans hpair]

 theorem realize_prevRawAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R f x p : Term α n) :
    (SetFormula.prevRawAt R f x p).Realize v xs ↔
      ∃ m : C, ZFSet.pair m.1 (x.realize (Sum.elim v xs)).1 ∈
          (R.realize (Sum.elim v xs)).1 ∧
        ZFSet.pair m.1 (p.realize (Sum.elim v xs)).1 ∈
          (f.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.prevRawAt, ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

 theorem realize_prevSomeAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R P f x : Term α n) :
    (SetFormula.prevSomeAt R P f x).Realize v xs ↔
      PrevSomeOn C (R.realize (Sum.elim v xs)).1 (P.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.prevSomeAt, PrevSomeOn, realize_prevRawAt htrans hpair]
  constructor
  · rintro ⟨p, ⟨m, hmx, hmC, hmp⟩, hpC, hpP⟩
    exact ⟨m, hmx, hmC, p, hmp, hpC, hpP⟩
  · rintro ⟨m, hmx, hmC, p, hmp, hpC, hpP⟩
    exact ⟨p, ⟨m, hmx, hmC, hmp⟩, hpC, hpP⟩

 theorem realize_baseAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R P p₀ f x p : Term α n) :
    (SetFormula.baseAt R P p₀ f x p).Realize v xs ↔
      BaseOn C (R.realize (Sum.elim v xs)).1 (P.realize (Sum.elim v xs)).1
        (p₀.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (p.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.baseAt, BaseOn, realize_prevRawAt htrans hpair,
    realize_prevSomeAt htrans hpair]; aesop

 theorem realize_goodAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (F K L p x q : Term α n) :
    (SetFormula.goodAt F K L p x q).Realize v xs ↔
      GoodOn C (F.realize (Sum.elim v xs)).1 (K.realize (Sum.elim v xs)).1
        (L.realize (Sum.elim v xs)).1 (p.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (q.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.goodAt, GoodOn, realize_posAt htrans hpair,
    realize_noPosAt htrans hpair]; aesop

 theorem realize_candidateAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R P p₀ F K L f x q : Term α n) :
    (SetFormula.candidateAt R P p₀ F K L f x q).Realize v xs ↔
      CandidateOn C (R.realize (Sum.elim v xs)).1 (P.realize (Sum.elim v xs)).1
        (p₀.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (K.realize (Sum.elim v xs)).1 (L.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (q.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.candidateAt, CandidateOn, realize_baseAt htrans hpair,
    realize_goodAt htrans hpair]

 theorem realize_leastStepAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R P p₀ F K L r f x y : Term α n) :
    (SetFormula.leastStepAt R P p₀ F K L r f x y).Realize v xs ↔
      StepOn C (R.realize (Sum.elim v xs)).1 (P.realize (Sum.elim v xs)).1
        (p₀.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (K.realize (Sum.elim v xs)).1 (L.realize (Sum.elim v xs)).1
        (r.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.leastStepAt, StepOn, realize_candidateAt htrans hpair,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

 theorem realize_decisiveAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (F K L O p : Term α n) :
    (SetFormula.decisiveAt F K L O p).Realize v xs ↔
      DecisiveOn C (F.realize (Sum.elim v xs)).1 (K.realize (Sum.elim v xs)).1
        (L.realize (Sum.elim v xs)).1 (O.realize (Sum.elim v xs)).1
        (p.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.decisiveAt, DecisiveOn, realize_posAt htrans hpair,
    realize_noPosAt htrans hpair]

end Semantics

/-- Immediate-predecessor relation on the standard finite ordinals. -/
noncomputable def omegaPredRelation : ZFSet.{u} :=
  ZFSet.pairSep (fun m x => x = insert m m) ZFSet.omega ZFSet.omega

@[simp] theorem pair_mem_omegaPredRelation {m x : ZFSet.{u}} :
    ZFSet.pair m x ∈ omegaPredRelation ↔
      m ∈ ZFSet.omega ∧ x ∈ ZFSet.omega ∧ x = insert m m := by
  rw [omegaPredRelation, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨m', hm, x', hx, he, hs⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hm, hx, hs⟩
  · rintro ⟨hm, hx, hs⟩
    exact ⟨m, hm, x, hx, rfl, hs⟩

theorem omegaPredRelation_mem (M : ZFCTransModel.{u}) :
    omegaPredRelation.{u} ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    M.omega_mem M.omega_mem (fun m x => x = insert m m)
    (ZFCCohenLevy.SetFormula.isVNSucc
      (ZFCForcingHL.SetFormula.bvar (n := 2) 0)
      (ZFCForcingHL.SetFormula.bvar 1)) (fun i => Fin.elim0 i)
  intro m x
  exact ZFCCohenLevy.realize_isVNSucc M.transitive _ _

theorem omegaPredRelation_subset :
    omegaPredRelation.{u} ⊆ ZFSet.prod ZFSet.omega ZFSet.omega := by
  intro z hz
  rw [omegaPredRelation, ZFSet.mem_pairSep] at hz
  obtain ⟨m, hm, x, hx, rfl, _⟩ := hz
  exact ZFSet.pair_mem_prod.mpr ⟨hm, hx⟩

theorem wellFounded_omegaPredRelation :
    WellFounded (fun m x : ZFSet.{u} => ZFSet.pair m x ∈ omegaPredRelation) := by
  apply ZFSet.mem_wf.mono
  intro m x hmx
  have heq := (pair_mem_omegaPredRelation.mp hmx).2.2
  rw [heq]
  exact ZFSet.mem_insert _ _

@[simp] theorem pair_mem_omegaPredRelation_iff {m x : ZFSet.{u}} :
    ZFSet.pair m x ∈ omegaPredRelation ↔
      ∃ n : ℕ, m = ZFCForcingHL.natZ n ∧ x = ZFCForcingHL.natZ (n + 1) := by
  constructor
  · intro h
    obtain ⟨hm, hx, heq⟩ := pair_mem_omegaPredRelation.mp h
    obtain ⟨a, rfl⟩ := ZFCForcingHL.mem_omega_iff.mp hm
    obtain ⟨b, rfl⟩ := ZFCForcingHL.mem_omega_iff.mp hx
    have hba : b = a + 1 := ZFCForcingHL.natZ_injective
      (heq.trans (ZFCForcingHL.natZ_succ a).symm)
    exact ⟨a, rfl, congrArg ZFCForcingHL.natZ hba⟩
  · rintro ⟨n, rfl, rfl⟩
    exact pair_mem_omegaPredRelation.mpr ⟨ZFCForcingHL.natZ_mem_omega n,
      ZFCForcingHL.natZ_mem_omega (n + 1), (ZFCForcingHL.natZ_succ n).symm⟩

theorem stepRealize_decisionStepFormula (M : ZFCTransModel.{u})
    (π : Fin 7 → M.carrier) (x f y : M.carrier) :
    InternalRecursion.StepRealize M.carrier SetFormula.decisionStepFormula π x f y ↔
      StepOn M.carrier (π 5).1 (π 0).1 (π 6).1 (π 1).1 (π 2).1 (π 3).1
        (π 4).1 f.1 x.1 y.1 := by
  let _ := carrierStructure M.carrier
  simp [InternalRecursion.StepRealize, SetFormula.decisionStepFormula,
    realize_leastStepAt M.transitive M.pair_mem]

/-- Candidate sets depend only on values at actual predecessors. -/
theorem candidateOn_congr {C : Set ZFSet.{u}}
    {R P p₀ F K L f g x q : ZFSet.{u}}
    (hfg : ∀ w v : C, ZFSet.pair w.1 x ∈ R →
      (ZFSet.pair w.1 v.1 ∈ f ↔ ZFSet.pair w.1 v.1 ∈ g)) :
    CandidateOn C R P p₀ F K L f x q ↔ CandidateOn C R P p₀ F K L g x q := by
  have hraw (p : C) :
      (∃ m : C, ZFSet.pair m.1 x ∈ R ∧ ZFSet.pair m.1 p.1 ∈ f) ↔
        ∃ m : C, ZFSet.pair m.1 x ∈ R ∧ ZFSet.pair m.1 p.1 ∈ g := by
    constructor
    · rintro ⟨m, hmx, hmp⟩
      exact ⟨m, hmx, (hfg m p hmx).mp hmp⟩
    · rintro ⟨m, hmx, hmp⟩
      exact ⟨m, hmx, (hfg m p hmx).mpr hmp⟩
  have hsome : PrevSomeOn C R P f x ↔ PrevSomeOn C R P g x := by
    constructor
    · rintro ⟨m, p, hmx, hmp, hpP⟩
      exact ⟨m, p, hmx, (hfg m p hmx).mp hmp, hpP⟩
    · rintro ⟨m, p, hmx, hmp, hpP⟩
      exact ⟨m, p, hmx, (hfg m p hmx).mpr hmp, hpP⟩
  simp only [CandidateOn, BaseOn]
  constructor <;> rintro ⟨p, ⟨hpP, hb⟩, hg⟩
  · refine ⟨p, ⟨hpP, ?_⟩, hg⟩
    rcases hb with hb | ⟨hn, hp⟩
    · exact Or.inl ((hraw p).mp hb)
    · exact Or.inr ⟨fun h => hn (hsome.mpr h), hp⟩
  · refine ⟨p, ⟨hpP, ?_⟩, hg⟩
    rcases hb with hb | ⟨hn, hp⟩
    · exact Or.inl ((hraw p).mpr hb)
    · exact Or.inr ⟨fun h => hn (hsome.mp h), hp⟩

theorem stepOn_congr {C : Set ZFSet.{u}}
    {R P p₀ F K L r f g x y : ZFSet.{u}}
    (hfg : ∀ w v : C, ZFSet.pair w.1 x ∈ R →
      (ZFSet.pair w.1 v.1 ∈ f ↔ ZFSet.pair w.1 v.1 ∈ g)) :
    StepOn C R P p₀ F K L r f x y ↔ StepOn C R P p₀ F K L r g x y := by
  unfold StepOn
  apply and_congr (candidateOn_congr hfg)
  apply forall_congr'
  intro z
  exact imp_congr (candidateOn_congr hfg) Iff.rfl

theorem candidate_mem_P {C : Set ZFSet.{u}} {R P p₀ F K L f x q : ZFSet.{u}}
    (hleft : ∀ {q p : ZFSet.{u}}, ZFSet.pair q p ∈ L → q ∈ P)
    (h : CandidateOn C R P p₀ F K L f x q) : q ∈ P := by
  obtain ⟨p, hb, hg⟩ := h
  rcases hg with hg | ⟨rfl, _⟩
  · obtain ⟨c, _, _, hqp⟩ := hg
    exact hleft hqp
  · exact hb.1

/-- Internal set of allowed outputs at one step. -/
noncomputable def candidateSet (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (F K R p₀ x f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => CandidateOn M.carrier R ℙ.P p₀ F K ℙ.leGraph f x q) ℙ.P

@[simp] theorem mem_candidateSet {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F K R p₀ x f q : ZFSet.{u}} :
    q ∈ candidateSet M ℙ F K R p₀ x f ↔ q ∈ ℙ.P ∧
      CandidateOn M.carrier R ℙ.P p₀ F K ℙ.leGraph f x q := ZFSet.mem_sep

theorem candidateSet_mem (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    {F K r R p₀ x f : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hr : r ∈ M.carrier) (hR : R ∈ M.carrier) (hp₀ : p₀ ∈ M.carrier)
    (hx : x ∈ M.carrier) (hf : f ∈ M.carrier) :
    candidateSet M ℙ F K R p₀ x f ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    SetFormula.candidatePredicate
    ![⟨ℙ.P, ℙ.P_mem⟩, ⟨F, hF⟩, ⟨K, hK⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨r, hr⟩, ⟨R, hR⟩, ⟨p₀, hp₀⟩, ⟨x, hx⟩, ⟨f, hf⟩]
  intro q _hq
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.candidatePredicate,
    realize_candidateAt M.transitive M.pair_mem]

section RecursionStep

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
variable (P F K L r R p₀ : M.carrier)

theorem decisionStep_extensional :
    InternalRecursion.StepExtensional M SetFormula.decisionStepFormula
      ![P, F, K, L, r, R, p₀] R := by
  intro x f g y hfg
  rw [stepRealize_decisionStepFormula, stepRealize_decisionStepFormula]
  exact stepOn_congr hfg

theorem decisionStep_unique
    (hP : P.1 = ℙ.P) (hL : L.1 = ℙ.leGraph)
    (hs : IsInternalWellOrder M.carrier P.1 r.1) :
    InternalRecursion.StepUnique M SetFormula.decisionStepFormula
      ![P, F, K, L, r, R, p₀] P := by
  intro x f y z _hyP _hzP hy hz
  rw [stepRealize_decisionStepFormula] at hy hz
  apply Subtype.ext
  apply hs.antisymm
  · apply candidate_mem_P (q := y.1) (L := L.1) _ hy.1
    intro q p hqp
    rw [hL] at hqp
    change q ∈ P.1
    rw [hP]
    exact (ℙ.leGraph_spec hqp).1
  · apply candidate_mem_P (q := z.1) (L := L.1) _ hz.1
    intro q p hqp
    rw [hL] at hqp
    change q ∈ P.1
    rw [hP]
    exact (ℙ.leGraph_spec hqp).1
  · exact hy.2 z hz.1
  · exact hz.2 y hy.1

theorem decisionStep_total
    (hP : P.1 = ℙ.P) (hL : L.1 = ℙ.leGraph) (hp₀ : p₀.1 ∈ P.1)
    (hs : IsInternalWellOrder M.carrier P.1 r.1) :
    InternalRecursion.StepTotal M SetFormula.decisionStepFormula
      ![P, F, K, L, r, R, p₀] P := by
  intro x f
  have hleft : ∀ {q p : ZFSet.{u}}, ZFSet.pair q p ∈ L.1 → q ∈ P.1 := by
    intro q p hqp
    rw [hL] at hqp
    rw [hP]
    exact (ℙ.leGraph_spec hqp).1
  have hcand : ∀ p : M.carrier,
      BaseOn M.carrier R.1 P.1 p₀.1 f.1 x.1 p.1 →
      ∃ q : M.carrier, CandidateOn M.carrier R.1 P.1 p₀.1 F.1 K.1 L.1 f.1 x.1 q.1 := by
    intro p hb
    by_cases hpos : ∃ q : M.carrier, PosOn M.carrier F.1 K.1 L.1 p.1 x.1 q.1
    · obtain ⟨q, hq⟩ := hpos
      exact ⟨q, p, hb, Or.inl hq⟩
    · exact ⟨p, p, hb, Or.inr ⟨rfl, fun q hq => hpos ⟨q, hq⟩⟩⟩
  have hex : ∃ q : M.carrier,
      CandidateOn M.carrier R.1 P.1 p₀.1 F.1 K.1 L.1 f.1 x.1 q.1 := by
    by_cases hprev : PrevSomeOn M.carrier R.1 P.1 f.1 x.1
    · obtain ⟨m, p, hmx, hmp, hpP⟩ := hprev
      exact hcand p ⟨hpP, Or.inl ⟨m, hmx, hmp⟩⟩
    · exact hcand p₀ ⟨hp₀, Or.inr ⟨hprev, rfl⟩⟩
  let b : ZFSet.{u} := candidateSet M ℙ F.1 K.1 R.1 p₀.1 x.1 f.1
  have hbM : b ∈ M.carrier := candidateSet_mem M ℙ F.2 K.2 r.2 R.2 p₀.2 x.2 f.2
  have hbsub : b ⊆ P.1 := by
    intro q hq
    rw [hP]
    exact (mem_candidateSet.mp hq).1
  have hbne : b ≠ ∅ := by
    obtain ⟨q, hq⟩ := hex
    have hqP : q.1 ∈ ℙ.P := by
      have h := candidate_mem_P (C := M.carrier) (P := P.1) hleft hq
      rw [hP] at h
      exact h
    have hq' : CandidateOn M.carrier R.1 ℙ.P p₀.1 F.1 K.1 ℙ.leGraph f.1 x.1 q.1 := by
      simpa only [hP, hL] using hq
    intro he
    have hqb : q.1 ∈ b := mem_candidateSet.mpr ⟨hqP, hq'⟩
    rw [he] at hqb
    exact ZFSet.notMem_empty q.1 hqb
  obtain ⟨q, hqb, hmin⟩ := hs.least b hbM hbsub hbne
  have hqP' : q ∈ ℙ.P := (mem_candidateSet.mp hqb).1
  have hqP : q ∈ P.1 := by rwa [hP]
  have hqM : q ∈ M.carrier := M.transitive hbM hqb
  let qc : M.carrier := ⟨q, hqM⟩
  have hcand : CandidateOn M.carrier R.1 P.1 p₀.1 F.1 K.1 L.1 f.1 x.1 q := by
    simpa only [hP, hL] using (mem_candidateSet.mp hqb).2
  refine ⟨qc, hqP, (stepRealize_decisionStepFormula M _ x f qc).mpr ?_⟩
  change StepOn M.carrier R.1 P.1 p₀.1 F.1 K.1 L.1 r.1 f.1 x.1 q
  refine ⟨hcand, ?_⟩
  intro z hz
  apply hmin z.1
  have hzP : z.1 ∈ ℙ.P := by
    have h := candidate_mem_P (C := M.carrier) (P := P.1) hleft hz
    rwa [hP] at h
  refine mem_candidateSet.mpr ⟨hzP, ?_⟩
  simpa only [hP, hL] using hz

end RecursionStep

section DecisionChain

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}

/-- At zero the only possible base is the default. -/
theorem base_zero_unique {P p₀ f p : ZFSet.{u}}
    (hb : BaseOn M.carrier omegaPredRelation P p₀ f (ZFCForcingHL.natZ 0) p) :
    p = p₀ := by
  rcases hb.2 with ⟨m, hm, _⟩ | ⟨_, hp⟩
  · obtain ⟨n, _, hx⟩ := pair_mem_omegaPredRelation_iff.mp hm
    have hbad : 0 = n + 1 := ZFCForcingHL.natZ_injective hx
    omega
  · exact hp

/-- At a successor the only base is the recursively assigned previous value. -/
theorem base_succ_unique {P p₀ f p : ZFSet.{u}}
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc ZFSet.omega P f)
    (hb : BaseOn M.carrier omegaPredRelation P p₀ f
      (ZFCForcingHL.natZ (n + 1)) p) :
    p = ZFCForcingHL.funcVal f (ZFCForcingHL.natZ n) := by
  let m : M.carrier := ⟨ZFCForcingHL.natZ n,
    M.transitive M.omega_mem (ZFCForcingHL.natZ_mem_omega n)⟩
  have hv : ZFCForcingHL.funcVal f (ZFCForcingHL.natZ n) ∈ P :=
    ZFCForcingHL.CHGraphs.pair_mem_right hf (pair_natZ_funcVal hf n)
  let v : M.carrier := ⟨ZFCForcingHL.funcVal f (ZFCForcingHL.natZ n),
    (mem_carrier_of_pair_mem hfM (pair_natZ_funcVal hf n)).2⟩
  have hprev : PrevSomeOn M.carrier omegaPredRelation P f
      (ZFCForcingHL.natZ (n + 1)) := by
    refine ⟨m, v, ?_, pair_natZ_funcVal hf n, hv⟩
    exact pair_mem_omegaPredRelation_iff.mpr ⟨n, rfl, rfl⟩
  rcases hb.2 with ⟨w, hw, hwp⟩ | ⟨hn, _⟩
  · obtain ⟨k, hwk, hx⟩ := pair_mem_omegaPredRelation_iff.mp hw
    have hnk : n = k := Nat.succ.inj (ZFCForcingHL.natZ_injective hx)
    subst k
    rw [hwk] at hwp
    exact isFunc_value_unique hf hwp (pair_natZ_funcVal hf n)
  · exact False.elim (hn hprev)

/-- Internal recursion gives a genuine ground-model chain deciding each
 coordinate, starting below an arbitrary condition. -/
theorem exists_decision_chain (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    {F K p₀ : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hp₀ : p₀ ∈ ℙ.P) :
    ∃ s : ZFSet.{u}, s ∈ M.carrier ∧ ZFSet.IsFunc ZFSet.omega ℙ.P s ∧
      GoodOn M.carrier F K ℙ.leGraph p₀ (ZFCForcingHL.natZ 0)
        (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ 0)) ∧
      ∀ n : ℕ, GoodOn M.carrier F K ℙ.leGraph
        (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n))
        (ZFCForcingHL.natZ (n + 1))
        (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ (n + 1))) := by
  let P : M.carrier := ⟨ℙ.P, ℙ.P_mem⟩
  let Fc : M.carrier := ⟨F, hF⟩
  let Kc : M.carrier := ⟨K, hK⟩
  let L : M.carrier := ⟨ℙ.leGraph, ℙ.leGraph_mem⟩
  let p₀c : M.carrier := ⟨p₀, ℙ.mem_carrier hp₀⟩
  let R : M.carrier := ⟨omegaPredRelation, omegaPredRelation_mem M⟩
  let A : M.carrier := ⟨ZFSet.omega, M.omega_mem⟩
  obtain ⟨r, hs⟩ := M.choice P.2
  let rc : M.carrier := ⟨r, hs.relation_mem⟩
  obtain ⟨s, hsf, hsr⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.decisionStepFormula ![P, Fc, Kc, L, rc, R, p₀c] A P R
    wellFounded_omegaPredRelation
    (decisionStep_extensional P Fc Kc L rc R p₀c)
    (decisionStep_unique P Fc Kc L rc R p₀c rfl rfl hs)
    (decisionStep_total P Fc Kc L rc R p₀c rfl rfl hp₀ hs)
    omegaPredRelation_subset
  have hstep (n : ℕ) :
      StepOn M.carrier omegaPredRelation ℙ.P p₀ F K ℙ.leGraph r s.1
        (ZFCForcingHL.natZ n) (ZFCForcingHL.funcVal s.1 (ZFCForcingHL.natZ n)) := by
    let x : M.carrier := ⟨ZFCForcingHL.natZ n,
      M.transitive M.omega_mem (ZFCForcingHL.natZ_mem_omega n)⟩
    have hyP : ZFCForcingHL.funcVal s.1 (ZFCForcingHL.natZ n) ∈ ℙ.P :=
      ZFCForcingHL.CHGraphs.pair_mem_right hsf (pair_natZ_funcVal hsf n)
    let y : M.carrier := ⟨ZFCForcingHL.funcVal s.1 (ZFCForcingHL.natZ n),
      ℙ.mem_carrier hyP⟩
    have h := hsr x y (pair_natZ_funcVal hsf n)
    rw [stepRealize_decisionStepFormula] at h
    exact h
  refine ⟨s.1, s.2, hsf, ?_, ?_⟩
  · obtain ⟨p, hb, hg⟩ := (hstep 0).1
    have hp : p.1 = p₀ := base_zero_unique hb
    rwa [hp] at hg
  · intro n
    obtain ⟨p, hb, hg⟩ := (hstep (n + 1)).1
    have hp : p.1 = ZFCForcingHL.funcVal s.1 (ZFCForcingHL.natZ n) :=
      base_succ_unique s.2 hsf hb
    rwa [hp] at hg

end DecisionChain

section DenseDecisions

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}

theorem good_le {F K p x q : ZFSet.{u}} (hp : p ∈ ℙ.P)
    (hg : GoodOn M.carrier F K ℙ.leGraph p x q) : ℙ.le q p := by
  rcases hg with ⟨c, _, _, hqp⟩ | ⟨rfl, _⟩
  · exact hqp
  · exact ℙ.le_refl' hp

theorem chain_value_mem {s : ZFSet.{u}} (hs : ZFSet.IsFunc ZFSet.omega ℙ.P s)
    (n : ℕ) : ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n) ∈ ℙ.P :=
  ZFCForcingHL.CHGraphs.pair_mem_right hs (pair_natZ_funcVal hs n)

theorem chain_le_of_le {s : ZFSet.{u}} (hs : ZFSet.IsFunc ZFSet.omega ℙ.P s)
    (hstep : ∀ n : ℕ, ℙ.le (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ (n + 1)))
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n)))
    {m n : ℕ} (hmn : m ≤ n) :
    ℙ.le (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n))
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ m)) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst m
      exact ℙ.le_refl' (chain_value_mem hs 0)
  | succ n ih =>
      rcases Nat.lt_or_eq_of_le hmn with hlt | heq
      · exact ℙ.le_trans' (chain_value_mem hs (n + 1)) (chain_value_mem hs n)
          (chain_value_mem hs m) (hstep n) (ih (Nat.le_of_lt_succ hlt))
      · subst m
        exact ℙ.le_refl' (chain_value_mem hs (n + 1))

/-- A lower bound of a decision chain decides every coordinate. -/
theorem lowerBound_decisive {F K s p p₀ : ZFSet.{u}}
    (hs : ZFSet.IsFunc ZFSet.omega ℙ.P s)
    (h0 : GoodOn M.carrier F K ℙ.leGraph p₀ (ZFCForcingHL.natZ 0)
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ 0)))
    (hnext : ∀ n : ℕ, GoodOn M.carrier F K ℙ.leGraph
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n))
      (ZFCForcingHL.natZ (n + 1))
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ (n + 1))))
    (hKmono : ∀ {c q p : ZFSet.{u}}, ZFSet.pair c q ∈ K → ℙ.le p q →
      ZFSet.pair c p ∈ K)
    (hp₀ : p₀ ∈ ℙ.P) (hp : p ∈ ℙ.P)
    (hlower : ∀ n : ℕ, ℙ.le p (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n))) :
    DecisiveOn M.carrier F K ℙ.leGraph ZFSet.omega p := by
  have key (n : ℕ) (prev : ZFSet.{u}) (hprev : prev ∈ ℙ.P)
      (hg : GoodOn M.carrier F K ℙ.leGraph prev (ZFCForcingHL.natZ n)
        (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n))) :
      PosOn M.carrier F K ℙ.leGraph p (ZFCForcingHL.natZ n) p ∨
        ∀ q : M.carrier, ¬ PosOn M.carrier F K ℙ.leGraph p (ZFCForcingHL.natZ n) q.1 := by
    have haP := chain_value_mem hs n
    have ha : ℙ.le (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n)) prev :=
      good_le hprev hg
    rcases hg with ⟨c, hxc, hca, _⟩ | ⟨_, hno⟩
    · exact Or.inl ⟨c, hxc, hKmono hca (hlower n), ℙ.le_refl' hp⟩
    · refine Or.inr ?_
      intro q hq
      obtain ⟨c, hxc, hcq, hqp⟩ := hq
      have hqP : q.1 ∈ ℙ.P := ℙ.le_left hqp
      have hqprev : ℙ.le q.1 prev := by
        apply ℙ.le_trans' hqP hp hprev hqp
        exact ℙ.le_trans' hp haP hprev (hlower n) ha
      exact hno q ⟨c, hxc, hcq, hqprev⟩
  intro x hx
  obtain ⟨n, hxn⟩ := ZFCForcingHL.mem_omega_iff.mp hx
  rw [hxn]
  cases n with
  | zero => exact key 0 p₀ ‹p₀ ∈ ℙ.P› h0
  | succ n => exact key (n + 1) _ (chain_value_mem hs n) (hnext n)

/-- Conditions deciding every standard natural coordinate. -/
noncomputable def decisiveSet (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (F K : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => DecisiveOn M.carrier F K ℙ.leGraph ZFSet.omega p) ℙ.P

@[simp] theorem mem_decisiveSet {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {F K p : ZFSet.{u}} : p ∈ decisiveSet M ℙ F K ↔ p ∈ ℙ.P ∧
      DecisiveOn M.carrier F K ℙ.leGraph ZFSet.omega p := ZFSet.mem_sep

theorem decisiveSet_mem (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    {F K : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier) :
    decisiveSet M ℙ F K ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ℙ.P_mem _
    SetFormula.decisivePredicate
    ![⟨ℙ.P, ℙ.P_mem⟩, ⟨F, hF⟩, ⟨K, hK⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩,
      ⟨ZFSet.omega, M.omega_mem⟩]
  intro p _hp
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.decisivePredicate,
    realize_decisiveAt M.transitive M.pair_mem]

/-- The ground membership-forcing graph is monotone in its condition. -/
theorem groundMemForcingGraph_mono {B τ : ZFSet.{u}}
    {c p q : ZFSet.{u}}
    (h : ZFSet.pair c q ∈ ChoiceDirect.groundMemForcingGraph ℙ B τ)
    (hpq : ℙ.le p q) :
    ZFSet.pair c p ∈ ChoiceDirect.groundMemForcingGraph ℙ B τ := by
  obtain ⟨hcB, hqP, hf⟩ := ChoiceDirect.pair_mem_groundMemForcingGraph.mp h
  exact ChoiceDirect.pair_mem_groundMemForcingGraph.mpr
    ⟨hcB, ℙ.le_left hpq, forcesMem_mono ℙ hqP hf (ℙ.le_left hpq) hpq⟩

/-- Sigma-closure makes the internal set of fully decisive conditions dense. -/
theorem decisiveSet_dense_levy {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    {F K : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hKmono : ∀ {c q p : ZFSet.{u}}, ZFSet.pair c q ∈ K →
      (levyForcingPoset M hw).le p q → ZFSet.pair c p ∈ K) :
    IsDenseIn (levyForcingPoset M hw) (decisiveSet M (levyForcingPoset M hw) F K) := by
  intro p₀ hp₀
  obtain ⟨s, hsM, hs, h0, hnext⟩ := exists_decision_chain M
    (levyForcingPoset M hw) hF hK hp₀
  have hstep : ∀ n : ℕ, (levyForcingPoset M hw).le
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ (n + 1)))
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n)) := by
    intro n
    exact good_le (chain_value_mem hs n) (hnext n)
  have hdec : LevyDecreasing M hw (s := s) := by
    intro m n hmn
    exact chain_le_of_le hs hstep hmn
  obtain ⟨p, hp, hlower⟩ := levySigmaClosed M hw s hsM hs hdec
  have hl : ∀ n : ℕ, (levyForcingPoset M hw).le p
      (ZFCForcingHL.funcVal s (ZFCForcingHL.natZ n)) := by
    intro n
    exact hlower (pair_natZ_funcVal hs n)
  have hp0 : (levyForcingPoset M hw).le p p₀ := by
    exact (levyForcingPoset M hw).le_trans' hp (chain_value_mem hs 0) hp₀
      (hl 0) (good_le hp₀ h0)
  refine ⟨p, hp, mem_decisiveSet.mpr ⟨hp, lowerBound_decisive hs h0 hnext hKmono hp₀ hp hl⟩,
    hp0⟩

end DenseDecisions

section NoNewReals

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- Coordinates forced positively into a name by a fixed condition. -/
noncomputable def positiveCoordinates (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    (F K p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun n => PosOn M.carrier F K ℙ.leGraph p n p) ZFSet.omega

@[simp] theorem mem_positiveCoordinates {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {F K p n : ZFSet.{u}} :
    n ∈ positiveCoordinates M ℙ F K p ↔ n ∈ ZFSet.omega ∧
      PosOn M.carrier F K ℙ.leGraph p n p := ZFSet.mem_sep

theorem positiveCoordinates_mem (M : ZFCTransModel.{u}) (ℙ : ForcingPoset M)
    {F K p : ZFSet.{u}} (hF : F ∈ M.carrier) (hK : K ∈ M.carrier)
    (hp : p ∈ ℙ.P) : positiveCoordinates M ℙ F K p ∈ M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize M.omega_mem _
    SetFormula.positiveCoordinatePredicate
    ![⟨F, hF⟩, ⟨K, hK⟩, ⟨ℙ.leGraph, ℙ.leGraph_mem⟩, ⟨p, ℙ.mem_carrier hp⟩]
  intro n _hn
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.positiveCoordinatePredicate,
    realize_posAt M.transitive M.pair_mem]

theorem posOn_iff_decisionRel {F K L p x q : ZFSet.{u}}
    (hF : F ∈ M.carrier) : PosOn M.carrier F K L p x q ↔ DecisionRel F K L p x q := by
  constructor
  · rintro ⟨c, hxc, hcq, hqp⟩
    exact ⟨c.1, hxc, hcq, hqp⟩
  · rintro ⟨c, hxc, hcq, hqp⟩
    have hcM : c ∈ M.carrier := (mem_carrier_of_pair_mem hF hxc).2
    exact ⟨⟨c, hcM⟩, hxc, hcq, hqp⟩

/-- The bounded positive-decision predicate is exactly membership forcing. -/
theorem posOn_iff_forcesMem {F B K τ p n q : ZFSet.{u}}
    (hF : F ∈ M.carrier) (hn : n ∈ ZFSet.omega)
    (hfun : ZFSet.IsFunc ZFSet.omega B F)
    (hcheck : ∀ x ∈ ZFSet.omega, ZFSet.pair x (checkName ℙ x) ∈ F)
    (hK : K = ChoiceDirect.groundMemForcingGraph ℙ B τ) :
    PosOn M.carrier F K ℙ.leGraph p n q ↔ q ∈ ℙ.P ∧ ℙ.le q p ∧
      forcesMem ℙ q (checkName ℙ n) τ := by
  rw [posOn_iff_decisionRel hF]
  exact decisionRel_iff hn hfun hcheck hK

/-- A decisive condition in the generic reconstructs the name's real by
 internal Separation in the ground model. -/
theorem valG_eq_positiveCoordinates (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G)
    {τ F B K p : ZFSet.{u}} (hτM : τ ∈ M.carrier) (hτN : IsPName ℙ τ)
    (hsub : valG G τ ⊆ ZFSet.omega)
    (hF : F ∈ M.carrier) (hfun : ZFSet.IsFunc ZFSet.omega B F)
    (hcheck : ∀ x ∈ ZFSet.omega, ZFSet.pair x (checkName ℙ x) ∈ F)
    (hK : K = ChoiceDirect.groundMemForcingGraph ℙ B τ)
    (hpG : p ∈ G) (hpdec : DecisiveOn M.carrier F K ℙ.leGraph ZFSet.omega p) :
    valG G τ = positiveCoordinates M ℙ F K p := by
  apply ZFSet.ext
  intro n
  constructor
  · intro hn
    have hnω : n ∈ ZFSet.omega := hsub hn
    have hnM : n ∈ M.carrier := M.transitive M.omega_mem hnω
    rcases hpdec ⟨n, hnM⟩ hnω with hpos | hneg
    · exact mem_positiveCoordinates.mpr ⟨hnω, hpos⟩
    · exfalso
      obtain ⟨q, hqG, hqf⟩ :=
        (ChoiceDirect.forcesMem_checkName_iff
          (ZFCForcingIntegration.forcingTheoremHolds ℙ) hG hN hτM hτN hnM).mpr hn
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.compatible hpG hqG
      have hqP : q ∈ ℙ.P := hG.subset hqG
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hrf : forcesMem ℙ r (checkName ℙ n) τ :=
        forcesMem_mono ℙ hqP hqf hrP hrq
      have hposr : PosOn M.carrier F K ℙ.leGraph p n r :=
        (posOn_iff_forcesMem hF hnω hfun hcheck hK).mpr ⟨hrP, hrp, hrf⟩
      exact hneg ⟨r, ℙ.mem_carrier hrP⟩ hposr
  · intro hn
    obtain ⟨hnω, hpos⟩ := mem_positiveCoordinates.mp hn
    have hf := (posOn_iff_forcesMem hF hnω hfun hcheck hK).mp hpos
    have hnM : n ∈ M.carrier := M.transitive M.omega_mem hnω
    exact (ChoiceDirect.forcesMem_checkName_iff
      (ZFCForcingIntegration.forcingTheoremHolds ℙ) hG hN hτM hτN hnM).mp
      ⟨p, hpG, hf.2.2⟩

/-- Every ground name for a real evaluates to a ground real in a Lévy generic. -/
theorem valG_mem_ground_levy {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hN : NameClosed (levyForcingPoset M hw)) (hG : IsMGenericFilter (levyForcingPoset M hw) G)
    {τ : ZFSet.{u}} (hτM : τ ∈ M.carrier) (hτN : IsPName (levyForcingPoset M hw) τ)
    (hsub : valG G τ ⊆ ZFSet.omega) : valG G τ ∈ M.carrier := by
  let ℙ := levyForcingPoset M hw
  obtain ⟨F, B, hF, hB, hfun, hcheck⟩ :=
    ChoiceAssembly.checkNameGraphs ℙ hN ZFSet.omega M.omega_mem
  let K := ChoiceDirect.groundMemForcingGraph ℙ B τ
  have hK : K ∈ M.carrier := ChoiceDirect.groundMemForcingGraph_mem
    (ZFCForcingIntegration.canonicalUniformRepresentation ℙ) hB hτM hτN
  have hdense : IsDenseIn ℙ (decisiveSet M ℙ F K) := by
    apply decisiveSet_dense_levy hw hF hK
    intro c q p hc hpq
    exact groundMemForcingGraph_mono hc hpq
  obtain ⟨p, hpD, hpG⟩ := hG.dense (decisiveSet M ℙ F K)
    (decisiveSet_mem M ℙ hF hK) hdense
  have hpP : p ∈ ℙ.P := hG.subset hpG
  have hval : valG G τ = positiveCoordinates M ℙ F K p :=
    valG_eq_positiveCoordinates hN hG hτM hτN hsub hF hfun hcheck rfl hpG
      (mem_decisiveSet.mp hpD).2
  rw [hval]
  exact positiveCoordinates_mem M ℙ hF hK hpP

/-- The concrete Lévy collapse adds no real. -/
theorem not_addsReal_levyGenericExtension {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    ¬ AddsReal M E.toZFCTransModel := by
  rw [addsReal_iff]
  rintro ⟨r, hr, hrsub, hrnew⟩
  change r ∈ mgCarrier (levyForcingPoset M hw) G at hr
  obtain ⟨τ, hτM, hτN, hval⟩ := hr
  have hv : valG G τ ∈ M.carrier := valG_mem_ground_levy hw E.names E.generic
    hτM hτN (by rwa [hval])
  exact hrnew (hval ▸ hv)

#print axioms ZFCCohenLevy.LevyNoNewReals.exists_decision_chain
#print axioms ZFCCohenLevy.LevyNoNewReals.decisiveSet_dense_levy
#print axioms ZFCCohenLevy.LevyNoNewReals.valG_mem_ground_levy
#print axioms ZFCCohenLevy.LevyNoNewReals.not_addsReal_levyGenericExtension

end NoNewReals

section Preservation

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Parameters `e,S`; the distinguished variable is a natural. -/
def codedImagePredicate : setLanguage.BoundedFormula (Fin 2) 1 :=
  (SetFormula.mem (bvar 1) (param 1) ⊓
    pairMem (bvar 1) (bvar 0) (param 0)).ex

/-- Parameters `e,r,O`; the distinguished variable belongs to the domain. -/
def codedPreimagePredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  (SetFormula.mem (bvar 1) (param 2) ⊓
    (pairMem (bvar 0) (bvar 1) (param 0) ⊓
      SetFormula.mem (bvar 1) (param 1))).ex

/-- A value `b` coding one real in a sequence, with an existential index. -/
def codeWitnessAt {α : Type} {n : ℕ} (s e i j b : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((pairMem (lift i) (newVar n) (lift s) ⊓
    pairMem (newVar n) (lift b) (lift e)) ⊓ mem (lift j) (lift b)).ex

/-- Membership in the subset of `omega × omega` coding a sequence of reals. -/
def sequenceCodeAt {α : Type} {n : ℕ} (s e i j : Term α n) :
    setLanguage.BoundedFormula α n :=
  (codeWitnessAt (lift s) (lift e) (lift i) (lift j) (newVar n)).ex

/-- Agreement between a real `b` and the `i`-th column of a code. -/
def codeAgreementAt {α : Type} {n : ℕ} (T O i b : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift O)).imp
    ((mem (newVar n) (lift b)).iff
      (pairMem (lift i) (newVar n) (lift T)))).all

/-- A sequence entry whose image under `e` agrees with the code. -/
def sequenceValueAt {α : Type} {n : ℕ} (e T O i a : Term α n) :
    setLanguage.BoundedFormula α n :=
  (pairMem (lift a) (newVar n) (lift e) ⊓
    codeAgreementAt (lift T) (lift O) (lift i) (newVar n)).ex

/-- Parameters `s,e`; the two distinguished variables are coordinates. -/
def sequenceCodeFormula : setLanguage.BoundedFormula (Fin 2) 2 :=
  sequenceCodeAt (param 0) (param 1) (bvar 1) (bvar 0)

/-- Parameters `e,T,O`; the two variables are the sequence index and value. -/
def sequenceFromCodeFormula : setLanguage.BoundedFormula (Fin 3) 2 :=
  sequenceValueAt (param 0) (param 1) (param 2) (bvar 1) (bvar 0)

end SetFormula

/-- Image of a set under an injection into `omega`. -/
noncomputable def codedImage (e S : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun n => ∃ x : ZFSet.{u}, x ∈ S ∧ ZFSet.pair x n ∈ e) ZFSet.omega

@[simp] theorem mem_codedImage {e S n : ZFSet.{u}} :
    n ∈ codedImage e S ↔ n ∈ ZFSet.omega ∧
      ∃ x : ZFSet.{u}, x ∈ S ∧ ZFSet.pair x n ∈ e := ZFSet.mem_sep

/-- Pull back a real along an injection into `omega`. -/
noncomputable def codedPreimage (a e r : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ n : ZFSet.{u}, n ∈ ZFSet.omega ∧
    ZFSet.pair x n ∈ e ∧ n ∈ r) a

@[simp] theorem mem_codedPreimage {a e r x : ZFSet.{u}} :
    x ∈ codedPreimage a e r ↔ x ∈ a ∧ ∃ n : ZFSet.{u}, n ∈ ZFSet.omega ∧
      ZFSet.pair x n ∈ e ∧ n ∈ r := ZFSet.mem_sep

/-- Subset of `omega × omega` coding the images of a sequence's values. -/
noncomputable def sequenceCode (s e : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun n m => ∃ a b : ZFSet.{u},
    ZFSet.pair n a ∈ s ∧ ZFSet.pair a b ∈ e ∧ m ∈ b) ZFSet.omega ZFSet.omega

@[simp] theorem mem_sequenceCode {s e n m : ZFSet.{u}} :
    ZFSet.pair n m ∈ sequenceCode s e ↔ n ∈ ZFSet.omega ∧ m ∈ ZFSet.omega ∧
      ∃ a b : ZFSet.{u}, ZFSet.pair n a ∈ s ∧ ZFSet.pair a b ∈ e ∧ m ∈ b := by
  rw [sequenceCode, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨n', hn, m', hm, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hn, hm, h⟩
  · rintro ⟨hn, hm, h⟩
    exact ⟨n, hn, m, hm, rfl, h⟩

/-- Recover a sequence from its code and the ground injection into reals. -/
noncomputable def sequenceFromCode (w e T : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun n a => ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ e ∧
    ∀ m : ZFSet.{u}, m ∈ ZFSet.omega →
      (m ∈ b ↔ ZFSet.pair n m ∈ T)) ZFSet.omega w

@[simp] theorem mem_sequenceFromCode {w e T n a : ZFSet.{u}} :
    ZFSet.pair n a ∈ sequenceFromCode w e T ↔ n ∈ ZFSet.omega ∧ a ∈ w ∧
      ∃ b : ZFSet.{u}, ZFSet.pair a b ∈ e ∧
        ∀ m : ZFSet.{u}, m ∈ ZFSet.omega →
          (m ∈ b ↔ ZFSet.pair n m ∈ T) := by
  rw [sequenceFromCode, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨n', hn, a', ha, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hn, ha, h⟩
  · rintro ⟨hn, ha, h⟩
    exact ⟨n, hn, a, ha, rfl, h⟩

theorem codedImage_mem (N : ZFCTransModel.{u}) {e S : ZFSet.{u}}
    (he : e ∈ N.carrier) (hS : S ∈ N.carrier) : codedImage e S ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize N.omega_mem _
    SetFormula.codedImagePredicate ![⟨e, he⟩, ⟨S, hS⟩]
  intro n _hn
  let _ := carrierStructure N.carrier
  simp only [UnaryRealize, SetFormula.codedImagePredicate,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingHL.SetFormula.realize_mem, ZFCForcingHL.SetFormula.realize_param,
    ZFCForcingHL.SetFormula.realize_bvar,
    ZFCForcingHL.Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨x, hxS, hxe⟩
    exact ⟨x.1, hxS, hxe⟩
  · rintro ⟨x, hxS, hxe⟩
    exact ⟨⟨x, N.transitive hS hxS⟩, hxS, hxe⟩

theorem codedPreimage_mem (N : ZFCTransModel.{u}) {a e r : ZFSet.{u}}
    (ha : a ∈ N.carrier) (he : e ∈ N.carrier) (hr : r ∈ N.carrier) :
    codedPreimage a e r ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize ha _
    SetFormula.codedPreimagePredicate
    ![⟨e, he⟩, ⟨r, hr⟩, ⟨ZFSet.omega, N.omega_mem⟩]
  intro x _hx
  let _ := carrierStructure N.carrier
  simp only [UnaryRealize, SetFormula.codedPreimagePredicate,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    ZFCForcingHL.SetFormula.realize_mem, ZFCForcingHL.SetFormula.realize_param,
    ZFCForcingHL.SetFormula.realize_bvar,
    ZFCForcingHL.Architecture.realize_pairMem N.transitive N.pair_mem]
  constructor
  · rintro ⟨n, hnω, hxe, hnr⟩
    exact ⟨n.1, hnω, hxe, hnr⟩
  · rintro ⟨n, hnω, hxe, hnr⟩
    exact ⟨⟨n, N.transitive N.omega_mem hnω⟩, hnω, hxe, hnr⟩

section SequenceCodingSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

 theorem realize_codeWitnessAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (s e i j b : Term α n) :
    (SetFormula.codeWitnessAt s e i j b).Realize v xs ↔
      ∃ a : C, ZFSet.pair (i.realize (Sum.elim v xs)).1 a.1 ∈
          (s.realize (Sum.elim v xs)).1 ∧
        ZFSet.pair a.1 (b.realize (Sum.elim v xs)).1 ∈
          (e.realize (Sum.elim v xs)).1 ∧
        (j.realize (Sum.elim v xs)).1 ∈ (b.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.codeWitnessAt, ZFCForcingHL.Architecture.realize_pairMem htrans hpair]; aesop

 theorem realize_sequenceCodeAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (s e i j : Term α n) :
    (SetFormula.sequenceCodeAt s e i j).Realize v xs ↔
      ∃ b a : C, ZFSet.pair (i.realize (Sum.elim v xs)).1 a.1 ∈
          (s.realize (Sum.elim v xs)).1 ∧
        ZFSet.pair a.1 b.1 ∈ (e.realize (Sum.elim v xs)).1 ∧
        (j.realize (Sum.elim v xs)).1 ∈ b.1 := by
  simp [SetFormula.sequenceCodeAt, realize_codeWitnessAt htrans hpair]

 theorem realize_codeAgreementAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (T O i b : Term α n) :
    (SetFormula.codeAgreementAt T O i b).Realize v xs ↔
      ∀ m : C, m.1 ∈ (O.realize (Sum.elim v xs)).1 →
        (m.1 ∈ (b.realize (Sum.elim v xs)).1 ↔
          ZFSet.pair (i.realize (Sum.elim v xs)).1 m.1 ∈
            (T.realize (Sum.elim v xs)).1) := by
  simp [SetFormula.codeAgreementAt, ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

 theorem realize_sequenceValueAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (e T O i a : Term α n) :
    (SetFormula.sequenceValueAt e T O i a).Realize v xs ↔
      ∃ b : C, ZFSet.pair (a.realize (Sum.elim v xs)).1 b.1 ∈
          (e.realize (Sum.elim v xs)).1 ∧
        ∀ m : C, m.1 ∈ (O.realize (Sum.elim v xs)).1 →
          (m.1 ∈ b.1 ↔ ZFSet.pair (i.realize (Sum.elim v xs)).1 m.1 ∈
            (T.realize (Sum.elim v xs)).1) := by
  simp [SetFormula.sequenceValueAt, realize_codeAgreementAt htrans hpair,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

end SequenceCodingSemantics

theorem binaryRealize_sequenceCodeFormula (N : ZFCTransModel.{u})
    {s e : ZFSet.{u}} (hs : s ∈ N.carrier) (he : e ∈ N.carrier)
    (n m : N.carrier) :
    BinaryRealize N.carrier SetFormula.sequenceCodeFormula ![⟨s, hs⟩, ⟨e, he⟩] m n ↔
      ∃ a b : ZFSet.{u}, ZFSet.pair n.1 a ∈ s ∧ ZFSet.pair a b ∈ e ∧ m.1 ∈ b := by
  let _ := carrierStructure N.carrier
  change (SetFormula.sequenceCodeAt _ _ _ _).Realize _ _ ↔ _
  rw [realize_sequenceCodeAt N.transitive N.pair_mem]
  constructor
  · rintro ⟨b, a, hna, hab, hm⟩
    exact ⟨a.1, b.1, hna, hab, hm⟩
  · rintro ⟨a, b, hna, hab, hm⟩
    have haM : a ∈ N.carrier := (mem_carrier_of_pair_mem hs hna).2
    have hbM : b ∈ N.carrier := (mem_carrier_of_pair_mem he hab).2
    exact ⟨⟨b, hbM⟩, ⟨a, haM⟩, hna, hab, hm⟩

theorem binaryRealize_sequenceFromCodeFormula (N : ZFCTransModel.{u})
    {e T : ZFSet.{u}} (he : e ∈ N.carrier) (hT : T ∈ N.carrier)
    (n a : N.carrier) :
    BinaryRealize N.carrier SetFormula.sequenceFromCodeFormula
      ![⟨e, he⟩, ⟨T, hT⟩, ⟨ZFSet.omega, N.omega_mem⟩] a n ↔
      ∃ b : ZFSet.{u}, ZFSet.pair a.1 b ∈ e ∧
        ∀ m : ZFSet.{u}, m ∈ ZFSet.omega →
          (m ∈ b ↔ ZFSet.pair n.1 m ∈ T) := by
  let _ := carrierStructure N.carrier
  change (SetFormula.sequenceValueAt _ _ _ _ _).Realize _ _ ↔ _
  rw [realize_sequenceValueAt N.transitive N.pair_mem]
  constructor
  · rintro ⟨b, hab, h⟩
    refine ⟨b.1, hab, ?_⟩
    intro m hm
    exact h ⟨m, N.transitive N.omega_mem hm⟩ hm
  · rintro ⟨b, hab, h⟩
    have hbM : b ∈ N.carrier := (mem_carrier_of_pair_mem he hab).2
    refine ⟨⟨b, hbM⟩, hab, ?_⟩
    intro m hm
    exact h m.1 hm

theorem sequenceCode_mem (N : ZFCTransModel.{u}) {s e : ZFSet.{u}}
    (hs : s ∈ N.carrier) (he : e ∈ N.carrier) : sequenceCode s e ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    N.omega_mem N.omega_mem _ SetFormula.sequenceCodeFormula ![⟨s, hs⟩, ⟨e, he⟩]
  intro n m
  exact binaryRealize_sequenceCodeFormula N hs he n m

theorem sequenceFromCode_mem (N : ZFCTransModel.{u}) {w e T : ZFSet.{u}}
    (hw : w ∈ N.carrier) (he : e ∈ N.carrier) (hT : T ∈ N.carrier) :
    sequenceFromCode w e T ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    N.omega_mem hw _ SetFormula.sequenceFromCodeFormula
    ![⟨e, he⟩, ⟨T, hT⟩, ⟨ZFSet.omega, N.omega_mem⟩]
  intro n a
  exact binaryRealize_sequenceFromCodeFormula N he hT n a

/-- Injectivity makes image followed by preimage exact. -/
theorem codedPreimage_codedImage {a e S : ZFSet.{u}} {M : ZFCTransModel.{u}}
    (hS : S ⊆ a) (he : IsInternalInj M e a ZFSet.omega) :
    codedPreimage a e (codedImage e S) = S := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxa, n, hnω, hxe, hnr⟩ := mem_codedPreimage.mp hx
    obtain ⟨-, y, hyS, hye⟩ := mem_codedImage.mp hnr
    have hya : y ∈ a := hS hyS
    have hyx : y = x := he.2 y hya x hxa n hye hxe
    rwa [← hyx]
  · intro hx
    have hxa : x ∈ a := hS hx
    obtain ⟨n, hxe, _⟩ := he.isInternalMap.2.2 x hxa
    have hnω : n ∈ ZFSet.omega := ZFCForcingHL.CHGraphs.pair_mem_right
      he.isInternalMap.2 hxe
    exact mem_codedPreimage.mpr ⟨hxa, n, hnω, hxe,
      mem_codedImage.mpr ⟨hnω, x, hx, hxe⟩⟩

/-- The code of a sequence determines the sequence, using only functionality
 and the ground injection into the reals. -/
theorem sequenceFromCode_sequenceCode {M : ZFCTransModel.{u}} {w s e : ZFSet.{u}}
    (hs : ZFSet.IsFunc ZFSet.omega w s)
    (he : IsInternalInj M e w (powersetOmegaObj M)) :
    sequenceFromCode w e (sequenceCode s e) = s := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    rw [sequenceFromCode, ZFSet.mem_pairSep] at hz
    obtain ⟨n, hn, a, ha, rfl, b, hab, hagree⟩ := hz
    obtain ⟨a', hna', _⟩ := hs.2 n hn
    have ha' : a' ∈ w := ZFCForcingHL.CHGraphs.pair_mem_right hs hna'
    obtain ⟨b', ha'b', _⟩ := he.isInternalMap.2.2 a' ha'
    have hbP : b ∈ powersetOmegaObj M :=
      ZFCForcingHL.CHGraphs.pair_mem_right he.isInternalMap.2 hab
    have hb'P : b' ∈ powersetOmegaObj M :=
      ZFCForcingHL.CHGraphs.pair_mem_right he.isInternalMap.2 ha'b'
    have hbω : b ⊆ ZFSet.omega := (mem_powersetOmegaObj.mp hbP).2
    have hb'ω : b' ⊆ ZFSet.omega := (mem_powersetOmegaObj.mp hb'P).2
    have hactual : ∀ m : ZFSet.{u}, m ∈ ZFSet.omega →
        (m ∈ b' ↔ ZFSet.pair n m ∈ sequenceCode s e) := by
      intro m hm
      constructor
      · intro hmb'
        exact mem_sequenceCode.mpr ⟨hn, hm, a', b', hna', ha'b', hmb'⟩
      · intro hT
        obtain ⟨-, -, a'', b'', hna'', ha''b'', hmb''⟩ := mem_sequenceCode.mp hT
        have haa : a'' = a' := isFunc_value_unique hs hna'' hna'
        subst a''
        have hbb : b'' = b' := isFunc_value_unique he.isInternalMap.2 ha''b'' ha'b'
        rwa [← hbb]
    have hbb : b = b' := by
      apply ZFSet.ext
      intro m
      constructor
      · intro hm
        have hmω : m ∈ ZFSet.omega := hbω hm
        exact (hactual m hmω).mpr ((hagree m hmω).mp hm)
      · intro hm
        have hmω : m ∈ ZFSet.omega := hb'ω hm
        exact (hagree m hmω).mpr ((hactual m hmω).mp hm)
    have ha'b : ZFSet.pair a' b ∈ e := by rwa [hbb]
    have haa : a = a' := he.2 a ha a' ha' b hab ha'b
    rwa [haa]
  · intro hz
    have hzprod := hs.1 hz
    obtain ⟨n, hn, a, ha, rfl⟩ := ZFSet.mem_prod.mp hzprod
    obtain ⟨b, hab, _⟩ := he.isInternalMap.2.2 a ha
    apply mem_sequenceFromCode.mpr
    refine ⟨hn, ha, b, hab, ?_⟩
    intro m hm
    constructor
    · intro hmb
      exact mem_sequenceCode.mpr ⟨hn, hm, a, b, hz, hab, hmb⟩
    · intro hT
      obtain ⟨-, -, a', b', hna', ha'b', hmb'⟩ := mem_sequenceCode.mp hT
      have haa : a' = a := isFunc_value_unique hs hna' hz
      subst a'
      have hbb : b' = b := isFunc_value_unique he.isInternalMap.2 ha'b' hab
      rwa [← hbb]

/-- No-new-reals implies no new subsets of any ground set with a ground
 injection into `omega`. -/
theorem ground_subset_of_noAddsReal {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N)
    {a e S : ZFSet.{u}} (haM : a ∈ M.carrier) (he : IsInternalInj M e a ZFSet.omega)
    (hSN : S ∈ N.carrier) (hSa : S ⊆ a) : S ∈ M.carrier := by
  have heN : e ∈ N.carrier := hsub he.isInternalMap.1
  have hrealN : codedImage e S ∈ N.carrier := codedImage_mem N heN hSN
  have hrealM : codedImage e S ∈ M.carrier := by
    by_contra hr
    apply hno
    rw [addsReal_iff]
    exact ⟨codedImage e S, hrealN, fun n hn => (mem_codedImage.mp hn).1, hr⟩
  have hpre : codedPreimage a e (codedImage e S) ∈ M.carrier :=
    codedPreimage_mem M haM he.isInternalMap.1 hrealM
  rwa [codedPreimage_codedImage hSa he] at hpre

/-- No-new-reals also prevents new `omega`-sequences of values in a ground
 set injected into the ground reals. -/
theorem ground_sequence_of_noAddsReal {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N)
    {w s e : ZFSet.{u}} (hwM : w ∈ M.carrier) (hsN : s ∈ N.carrier)
    (hs : ZFSet.IsFunc ZFSet.omega w s)
    (he : IsInternalInj M e w (powersetOmegaObj M)) : s ∈ M.carrier := by
  have heN : e ∈ N.carrier := hsub he.isInternalMap.1
  have hTN : sequenceCode s e ∈ N.carrier := sequenceCode_mem N hsN heN
  have hTsub : sequenceCode s e ⊆ ZFSet.prod ZFSet.omega ZFSet.omega := by
    intro z hz
    rw [sequenceCode, ZFSet.mem_pairSep] at hz
    obtain ⟨n, hn, m, hm, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hn, hm⟩
  have hprod : internalProd M M.omega_mem M.omega_mem =
      ZFSet.prod ZFSet.omega ZFSet.omega :=
    ZFSet.ext fun z => mem_internalProd M M.omega_mem M.omega_mem
  have hprodM : ZFSet.prod ZFSet.omega ZFSet.omega ∈ M.carrier := by
    rw [← hprod]
    exact internalProd_mem M M.omega_mem M.omega_mem
  obtain ⟨cp, hcp⟩ := OmegaPairing.internalInj_omegaProd M
  have hTM : sequenceCode s e ∈ M.carrier :=
    ground_subset_of_noAddsReal hsub hno hprodM hcp hTN hTsub
  have hrec : sequenceFromCode w e (sequenceCode s e) ∈ M.carrier :=
    sequenceFromCode_mem M hwM he.isInternalMap.1 hTM
  rwa [sequenceFromCode_sequenceCode hs he] at hrec

/-- Lévy forcing cannot collapse the designated ground `omega_1`. -/
theorem not_internalInj_omega_levyGenericExtension {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    ¬ InternalInj E.toZFCTransModel w ZFSet.omega := by
  intro hinj
  have hno : ¬ AddsReal M E.toZFCTransModel := not_addsReal_levyGenericExtension hw E
  have hsub : M.carrier ⊆ E.toZFCTransModel.carrier := E.ext_toModel
  obtain ⟨s, hsN, hs, hsurj⟩ := internalSurj_of_internalInj
    (M := E.toZFCTransModel) (a := w) (b := ZFSet.omega) (a₀ := ZFSet.omega)
    (hsub hw.ordinal.1) E.toZFCTransModel.omega_mem hw.omega_mem hinj
  obtain ⟨e, he⟩ := internalInj_omega1_to_powersetOmega M hw
  have hsM : s ∈ M.carrier := ground_sequence_of_noAddsReal hsub hno
    hw.ordinal.1 hsN hs he
  apply hw.uncountable
  exact ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
    ⟨hsM, hs⟩ hsurj hw.ordinal.1

/-- The designated `omega_1` is preserved in every concrete Lévy extension. -/
theorem isInternalOmega1_levyGenericExtension {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    IsInternalOmega1 E.toZFCTransModel w :=
  isInternalOmega1_mono E.ext_toModel hw (not_internalInj_omega_levyGenericExtension hw E)

/-- CH holds in every concrete Lévy collapse extension, with no residual
 no-new-reals or preservation premise. -/
theorem CH_levyGenericExtension {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    CH_internal E.toZFCTransModel :=
  CH_internal_of_levyGenericExtension hw E (not_addsReal_levyGenericExtension hw E)
    (isInternalOmega1_levyGenericExtension hw E)

/-- Existential packaging of the completed concrete Lévy theorem. -/
theorem exists_forcingExtends_CH_levyGenericExtension {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧ CH_internal N :=
  exists_forcingExtends_CH_of_levyGenericExtension hw E
    (not_addsReal_levyGenericExtension hw E) (isInternalOmega1_levyGenericExtension hw E)

/-- Canonical packaging using the unconditional general name recursion. -/
theorem CH_canonicalLevyGenericExtension {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (levyForcingPoset M hw) G) :
    CH_internal (ChoiceAssembly.pNameGenericExtension
      (UnboundedRecursion.nameClosed M (levyForcingPoset M hw)) hG).toZFCTransModel :=
  CH_levyGenericExtension hw (ChoiceAssembly.pNameGenericExtension
    (UnboundedRecursion.nameClosed M (levyForcingPoset M hw)) hG)

/-- A generic filter alone suffices for an existential CH forcing extension. -/
theorem exists_forcingExtends_CH_canonicalLevy {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hG : IsMGenericFilter (levyForcingPoset M hw) G) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧ CH_internal N :=
  exists_forcingExtends_CH_levyGenericExtension hw
    (ChoiceAssembly.pNameGenericExtension
      (UnboundedRecursion.nameClosed M (levyForcingPoset M hw)) hG)

/-- Countable transitive models have a concrete Lévy extension satisfying CH. -/
theorem exists_forcingExtends_CH_levy_of_countable {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧ CH_internal N := by
  obtain ⟨G, hG⟩ := exists_mGenericFilter_of_countable_carrier hM (levyForcingPoset M hw)
  exact exists_forcingExtends_CH_canonicalLevy hw hG

#print axioms ZFCCohenLevy.LevyNoNewReals.ground_sequence_of_noAddsReal
#print axioms ZFCCohenLevy.LevyNoNewReals.not_internalInj_omega_levyGenericExtension
#print axioms ZFCCohenLevy.LevyNoNewReals.isInternalOmega1_levyGenericExtension
#print axioms ZFCCohenLevy.LevyNoNewReals.CH_levyGenericExtension
#print axioms ZFCCohenLevy.LevyNoNewReals.exists_forcingExtends_CH_levyGenericExtension
#print axioms ZFCCohenLevy.LevyNoNewReals.CH_canonicalLevyGenericExtension
#print axioms ZFCCohenLevy.LevyNoNewReals.exists_forcingExtends_CH_canonicalLevy
#print axioms ZFCCohenLevy.LevyNoNewReals.exists_forcingExtends_CH_levy_of_countable

end Preservation

end ZFCCohenLevy.LevyNoNewReals

namespace ZFCCohenLevy.LevyNoNewReals

open ZFCForcingHL

/-- The completed Lévy CH theorem using the explicit internal
Cantor--Bernstein bridge. -/
theorem CH_levyGenericExtension_cantorBernstein {M : ZFCTransModel.{u}}
    {G : Set ZFSet.{u}} {w : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (E : PNameGenericExtension (levyForcingPoset M hw) G) :
    CH_internal E.toZFCTransModel := by
  have hext : ForcingExtends M E.toZFCTransModel := ⟨levyForcingPoset M hw, G, E, rfl⟩
  exact CH_internal_of_levy_surjection_cantorBernstein_ext hext
    (not_addsReal_levyGenericExtension hw E)
    (isInternalOmega1_levyGenericExtension hw E)
    (levyGenericGraph_mem_model hw E) (isFunc_levyGenericGraph hw E.generic)
    (graphSurjective_levyGenericGraph hw E.generic)

#print axioms ZFCCohenLevy.LevyNoNewReals.CH_levyGenericExtension_cantorBernstein

end ZFCCohenLevy.LevyNoNewReals


/-! ## Adversarial certificate: ExternalCCCAudit -/


set_option warningAsError true

/-!
# Ambient CCC is vacuous over a countable ground model

This certificate does not refute internal CCC.  It shows why the ambient CCC
theorem cannot be used as a shortcut towards it: external countability of all
sets of conditions is already automatic from countability of the ground
carrier, before any antichain or compatibility argument is used.
-/

namespace ZFCCohenLevy.CCCAudit

open ZFCForcingHL
open ZFCForcingHL.CohenAdd


/-- Every forcing poset over an externally countable ground model has the
ambiently stated `ExternalCCC`; the antichain premise is not needed. -/
theorem externalCCC_of_countable_ground {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (ℙ : ForcingPoset M) : ExternalCCC ℙ := by
  intro A hsub _hanti
  apply Set.Countable.mono _ hM
  intro p hp
  exact M.transitive ℙ.P_mem (hsub hp)

/-- In particular, the concrete ambient Cohen CCC theorem can be obtained
without its Δ-system argument whenever the ground carrier is countable.  This
is not an internal CCC proof. -/
theorem cohenOmegaTwoExternalCCC_vacuous {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {w₂ : ZFSet.{u}} (hw₂ : w₂ ∈ M.carrier) :
    ExternalCCC (cohenOmegaTwoForcingPoset M hw₂) :=
  externalCCC_of_countable_ground hM _

#print axioms ZFCCohenLevy.CCCAudit.externalCCC_of_countable_ground
#print axioms ZFCCohenLevy.CCCAudit.cohenOmegaTwoExternalCCC_vacuous

end ZFCCohenLevy.CCCAudit


namespace ZFCCohenLevy.CCCAudit

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.CohenAdd


/-- Conditions are the ordinals below `w`, together with a top element `w`
which, by foundation, is not one of them. -/
def discreteWithTopConditionSet (w : ZFSet.{u}) : ZFSet.{u} := insert w w

/-- A discrete order below the top: `r ≤ p` iff `r=p` or `p=w`. -/
noncomputable def discreteWithTopLeGraph (w : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun r p => r = p ∨ p = w)
    (discreteWithTopConditionSet w) (discreteWithTopConditionSet w)

/-- First-order form of the discrete-with-top order; the parameter is `w`. -/
def discreteWithTopLeFormula : setLanguage.BoundedFormula (Fin 1) 2 :=
  (SetFormula.eq (SetFormula.bvar 1) (SetFormula.bvar 0)) ⊔
    (SetFormula.eq (SetFormula.bvar 0) (SetFormula.param 0))

theorem binaryRealize_discreteWithTopLeFormula (M : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : w ∈ M.carrier) (r p : M.carrier) :
    BinaryRealize M.carrier discreteWithTopLeFormula ![⟨w, hw⟩] r p ↔
      p.1 = r.1 ∨ r.1 = w := by
  let _ := carrierStructure M.carrier
  simp [BinaryRealize, discreteWithTopLeFormula, Subtype.ext_iff]

theorem discreteWithTopConditionSet_mem (M : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : w ∈ M.carrier) :
    discreteWithTopConditionSet w ∈ M.carrier := by
  have hu : (({w} : ZFSet.{u}) ∪ w) ∈ M.carrier :=
    union_mem' M (singleton_mem M hw) hw
  have heq : discreteWithTopConditionSet w = ({w} : ZFSet.{u}) ∪ w := by
    apply ZFSet.ext
    intro z
    simp [discreteWithTopConditionSet, ZFSet.mem_insert_iff, ZFSet.mem_union]
  rw [heq]
  exact hu

@[simp] theorem mem_discreteWithTopLeGraph {w r p : ZFSet.{u}} :
    ZFSet.pair r p ∈ discreteWithTopLeGraph w ↔
      (r ∈ discreteWithTopConditionSet w ∧ p ∈ discreteWithTopConditionSet w) ∧
        (r = p ∨ p = w) := by
  rw [discreteWithTopLeGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨r', hr, p', hp, he, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨⟨hr, hp⟩, hrel⟩
  · rintro ⟨⟨hr, hp⟩, hrel⟩
    exact ⟨r, hr, p, hp, rfl, hrel⟩

theorem discreteWithTopLeGraph_mem (M : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : w ∈ M.carrier) :
    discreteWithTopLeGraph w ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (discreteWithTopConditionSet_mem M hw) (discreteWithTopConditionSet_mem M hw)
    _ discreteWithTopLeFormula ![⟨w, hw⟩]
  intro p r
  exact binaryRealize_discreteWithTopLeFormula M hw r p

/-- The discrete poset on `w` with an adjoined top condition. -/
noncomputable def discreteWithTopPoset (M : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : w ∈ M.carrier) : ForcingPoset M where
  P := discreteWithTopConditionSet w
  P_mem := discreteWithTopConditionSet_mem M hw
  leGraph := discreteWithTopLeGraph w
  leGraph_mem := discreteWithTopLeGraph_mem M hw
  leGraph_spec := by
    intro r p h
    exact (mem_discreteWithTopLeGraph.mp h).1
  one := w
  one_mem := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  le_refl := by
    intro p hp
    exact mem_discreteWithTopLeGraph.mpr ⟨⟨hp, hp⟩, Or.inl rfl⟩
  le_trans := by
    intro p q r hp hq hr hpq hqr
    have hpq' := (mem_discreteWithTopLeGraph.mp hpq).2
    have hqr' := (mem_discreteWithTopLeGraph.mp hqr).2
    apply mem_discreteWithTopLeGraph.mpr
    refine ⟨⟨hp, hr⟩, ?_⟩
    rcases hpq' with rfl | hqw
    · exact hqr'
    · rcases hqr' with hqr | hrw
      · exact Or.inr (hqr.symm.trans hqw)
      · exact Or.inr hrw
  one_le := by
    intro p hp
    exact mem_discreteWithTopLeGraph.mpr
      ⟨⟨hp, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩, Or.inr rfl⟩

/-- The whole set `w` is an internal antichain in the discrete-with-top poset. -/
theorem isSetAntichain_discreteWithTop (M : ZFCTransModel.{u})
    {w : ZFSet.{u}} (hw : w ∈ M.carrier) :
    IsSetAntichain (discreteWithTopPoset M hw) w := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact ZFSet.mem_insert_iff.mpr (Or.inr hp)
  · intro p hp q hq hpq r hrP hrle
    have hpw : p ≠ w := by
      intro he
      subst p
      exact ZFSet.mem_irrefl w hp
    have hqw : q ≠ w := by
      intro he
      subst q
      exact ZFSet.mem_irrefl w hq
    have hrp : r = p := ((mem_discreteWithTopLeGraph.mp hrle.1).2).resolve_right hpw
    have hrq : r = q := ((mem_discreteWithTopLeGraph.mp hrle.2).2).resolve_right hqw
    exact hpq (hrp.symm.trans hrq)

/-- Consequently this poset does not have internal set-CCC when `w=ω₁^M`. -/
theorem not_setCCC_discreteWithTop {M : ZFCTransModel.{u}}
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ¬ SetCountableChainCondition (discreteWithTopPoset M hw.ordinal.1) := by
  intro hccc
  exact hw.uncountable
    (hccc w hw.ordinal.1 (isSetAntichain_discreteWithTop M hw.ordinal.1))

/-- A genuine counterexample to the implication from ambient CCC to internal
set-CCC, over every countable ground model with an internal `ω₁`. -/
theorem externalCCC_and_not_setCCC {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ExternalCCC (discreteWithTopPoset M hw.ordinal.1) ∧
      ¬ SetCountableChainCondition (discreteWithTopPoset M hw.ordinal.1) :=
  ⟨externalCCC_of_countable_ground hM _, not_setCCC_discreteWithTop hw⟩

#print axioms ZFCCohenLevy.CCCAudit.discreteWithTopPoset
#print axioms ZFCCohenLevy.CCCAudit.isSetAntichain_discreteWithTop
#print axioms ZFCCohenLevy.CCCAudit.not_setCCC_discreteWithTop
#print axioms ZFCCohenLevy.CCCAudit.externalCCC_and_not_setCCC

end ZFCCohenLevy.CCCAudit


/-! ## Adversarial certificate: CardinalFibres -/


set_option warningAsError true

/-! Repaired finite-cardinality-fibre reduction, without historical duplicate namespaces. -/

namespace ZFCCohenLevy.InternalCohen

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy


/-- Conditions having an internal bijection from the prescribed finite ordinal. -/
def cardinalSubset (M : ZFCTransModel.{u}) (D d : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => InternalBij M d p) D

@[simp] theorem mem_cardinalSubset {M : ZFCTransModel.{u}} {D d p : ZFSet.{u}} :
    p ∈ cardinalSubset M D d ↔ p ∈ D ∧ InternalBij M d p := ZFSet.mem_sep

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- The section `d ↦ {p∈D | ∃h, IsInternalBij M h d p}`. -/
def cardinalSectionDef : setLanguage.BoundedFormula (Fin 2) 2 :=
  ((mem (bvar 2) (bvar 1)).iff
    ((mem (bvar 2) (param 0)) ⊓
      (CohenLevy.SetFormula.graphBij (bvar 0) (bvar 2) (bvar 3)).ex)).all

end SetFormula

variable (M : ZFCTransModel.{u})

local instance : setLanguage.Structure M.carrier := carrierStructure M.carrier

theorem binaryRealize_cardinalSectionDef {D : ZFSet.{u}} (hD : D ∈ M.carrier)
    (x A : M.carrier) :
    BinaryRealize M.carrier SetFormula.cardinalSectionDef
      ![⟨D, hD⟩, ⟨ZFSet.omega, M.omega_mem⟩] x A ↔
      ∀ z : M.carrier, z.1 ∈ A.1 ↔ z.1 ∈ D ∧ InternalBij M x.1 z.1 := by
  let _ := carrierStructure M.carrier
  have bij_iff (d z : ZFSet.{u}) :
      (∃ g ∈ M.carrier, IsInternalBij M g d z) ↔ InternalBij M d z := by
    constructor
    · rintro ⟨g, _hgM, hbij⟩
      exact ⟨g, hbij⟩
    · rintro ⟨g, hbij⟩
      exact ⟨g, hbij.isInternalMap.1, hbij⟩
  change (SetFormula.cardinalSectionDef.Realize
    ![⟨D, hD⟩, ⟨ZFSet.omega, M.omega_mem⟩] ![x, A] ↔ _)
  simp [SetFormula.cardinalSectionDef,
    CohenLevy.realize_graphBij_internal M, bij_iff]

theorem cardinalSubset_mem {D d : ZFSet.{u}} (hD : D ∈ M.carrier)
    (hd : d ∈ M.carrier) : cardinalSubset M D d ∈ M.carrier := by
  let ψ : setLanguage.BoundedFormula (Fin 1) 1 :=
    (CohenLevy.SetFormula.graphBij (ZFCForcingHL.SetFormula.param 0) (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.bvar 1)).ex
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hD _ ψ ![⟨d, hd⟩]
  intro z _hz
  change ((CohenLevy.SetFormula.graphBij (ZFCForcingHL.SetFormula.param 0) (ZFCForcingHL.SetFormula.bvar 0) (ZFCForcingHL.SetFormula.bvar 1)).ex.Realize
    ![⟨d, hd⟩] ![z] ↔ _)
  simp [CohenLevy.realize_graphBij_internal M]
  constructor
  · rintro ⟨g, hgM, hbij⟩
    exact ⟨g, hbij⟩
  · rintro ⟨g, hbij⟩
    exact ⟨g, hbij.isInternalMap.1, hbij⟩

/-- The internal graph of all finite-cardinality sections of `D`. -/
noncomputable def cardinalSectionGraph {D : ZFSet.{u}} (hD : D ∈ M.carrier) : ZFSet.{u} :=
  CohenLevy.binaryGraph M SetFormula.cardinalSectionDef
    ![⟨D, hD⟩, ⟨ZFSet.omega, M.omega_mem⟩] M.omega_mem
    (internalPowerset_mem M hD)

theorem cardinalSectionGraph_mem {D : ZFSet.{u}} (hD : D ∈ M.carrier) :
    cardinalSectionGraph M hD ∈ M.carrier :=
  CohenLevy.binaryGraph_mem M _ _ M.omega_mem (internalPowerset_mem M hD)

theorem isInternalMap_cardinalSectionGraph {D : ZFSet.{u}} (hD : D ∈ M.carrier) :
    IsInternalMap M (cardinalSectionGraph M hD) ZFSet.omega
      (internalPowerset M D hD) := by
  apply CohenLevy.isInternalMap_binaryGraph
  · intro x A hx hrel
    have hspec := (binaryRealize_cardinalSectionDef M hD x A).mp hrel
    have heq : A.1 = cardinalSubset M D x.1 := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        have hzM := M.transitive A.2 hz
        exact (mem_cardinalSubset).mpr ((hspec ⟨z, hzM⟩).mp hz)
      · intro hz
        have hzD := (mem_cardinalSubset.mp hz).1
        have hzM := M.transitive hD hzD
        exact (hspec ⟨z, hzM⟩).mpr (mem_cardinalSubset.mp hz)
    rw [heq]
    apply (mem_internalPowerset M hD).mpr
    exact ⟨cardinalSubset_mem M hD x.2, fun z hz => (mem_cardinalSubset.mp hz).1⟩
  · intro x hx
    let A : M.carrier := ⟨cardinalSubset M D x.1, cardinalSubset_mem M hD x.2⟩
    refine ⟨A, ?_, ?_⟩
    · apply (binaryRealize_cardinalSectionDef M hD x A).mpr
      intro z
      exact mem_cardinalSubset
    · intro B hrel
      apply Subtype.ext
      have hspec := (binaryRealize_cardinalSectionDef M hD x B).mp hrel
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        have hzM := M.transitive B.2 hz
        exact (mem_cardinalSubset).mpr ((hspec ⟨z, hzM⟩).mp hz)
      · intro hz
        have hzD := (mem_cardinalSubset.mp hz).1
        have hzM := M.transitive hD hzD
        exact (hspec ⟨z, hzM⟩).mpr (mem_cardinalSubset.mp hz)

theorem cardinalSection_spec {D : ZFSet.{u}} (hD : D ∈ M.carrier)
    {d A : M.carrier} (hdA : ZFSet.pair d.1 A.1 ∈ cardinalSectionGraph M hD) :
    ∀ z : M.carrier, z.1 ∈ A.1 ↔ z.1 ∈ D ∧ InternalBij M d.1 z.1 := by
  rw [cardinalSectionGraph, CohenLevy.mem_binaryGraph M SetFormula.cardinalSectionDef
    ![⟨D, hD⟩, ⟨ZFSet.omega, M.omega_mem⟩] M.omega_mem (internalPowerset_mem M hD)] at hdA
  obtain ⟨x, A', hx, hA', heq, hrel⟩ := hdA
  obtain ⟨hdx, hAA⟩ := ZFSet.pair_inj.mp heq
  have hdxs : d = x := Subtype.ext hdx
  have hAAs : A = A' := Subtype.ext hAA
  subst x
  subst A'
  exact (binaryRealize_cardinalSectionDef M hD d A).mp hrel

/-- If every finite-cardinality fibre is internally countable, so is `D`. -/
theorem internalInj_of_countable_cardinal_fibers {D : ZFSet.{u}} (hD : D ∈ M.carrier)
    (hfin : ∀ p ∈ D, {z | z ∈ p}.Finite)
    (hfib : ∀ d : M.carrier, d.1 ∈ ZFSet.omega →
      InternalInj M (cardinalSubset M D d.1) ZFSet.omega) :
    InternalInj M D ZFSet.omega := by
  let dseq := cardinalSectionGraph M hD
  have hdM : dseq ∈ M.carrier := cardinalSectionGraph_mem M hD
  have hd : ZFSet.IsFunc ZFSet.omega
      (internalPowerset M D hD) dseq :=
    (isInternalMap_cardinalSectionGraph M hD).2
  let S := graphRange M M.omega_mem hdM hd
  have hSM : S ∈ M.carrier := graphRange_mem M M.omega_mem hdM hd
  have hcover : ∀ A ∈ S, ∃ g : ZFSet.{u}, g ∈ M.carrier ∧
      ZFSet.IsFunc A ZFSet.omega g ∧ CHGraphs.GraphInjective g A ∧
      g ⊆ ZFSet.prod D ZFSet.omega := by
    intro A hA
    have hAM : A ∈ M.carrier := M.transitive hSM hA
    obtain ⟨d, hdω, hdA⟩ := (mem_graphRange M M.omega_mem hdM hd ⟨A, hAM⟩).mp hA
    have hspec := cardinalSection_spec M hD hdA
    have heq : A = cardinalSubset M D d.1 := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        exact (mem_cardinalSubset).mpr ((hspec ⟨z, M.transitive hAM hz⟩).mp hz)
      · intro hz
        exact (hspec ⟨z, M.transitive hD (mem_cardinalSubset.mp hz).1⟩).mpr (mem_cardinalSubset.mp hz)
    obtain ⟨g, hg⟩ := hfib d hdω
    rw [← heq] at hg
    have hsub : g ⊆ ZFSet.prod D ZFSet.omega := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hg.isInternalMap.2.1 hz)
      apply ZFSet.pair_mem_prod.mpr
      refine ⟨?_, hy⟩
      rw [heq] at hx
      exact (mem_cardinalSubset.mp hx).1
    exact ⟨g, hg.isInternalMap.1, hg.isInternalMap.2, hg.2, hsub⟩
  obtain ⟨F, hFM, hF, hFi⟩ := CoverArithmetic.exists_uniformCoverInjectionGraph M hSM hD hcover
  let gseq := compGraph dseq F ZFSet.omega (CoverArithmetic.coverInjectionBound M hD)
  have hgseqM : gseq ∈ M.carrier :=
    compGraph_mem M hdM hFM M.omega_mem (CoverArithmetic.coverInjectionBound_mem M hD)
  have hdS : ZFSet.IsFunc ZFSet.omega S dseq := by
    constructor
    · intro z hz
      obtain ⟨n, hn, A, hA, rfl⟩ := ZFSet.mem_prod.mp (hd.1 hz)
      have hAM : A ∈ M.carrier := (mem_internalPowerset M hD).mp hA |>.1
      have hAS : A ∈ S := (mem_graphRange M M.omega_mem hdM hd ⟨A, hAM⟩).mpr
        ⟨⟨n, M.transitive M.omega_mem hn⟩, hn, hz⟩
      exact ZFSet.pair_mem_prod.mpr ⟨hn, hAS⟩
    · intro n hn
      obtain ⟨A, hnA, huniq⟩ := hd.2 n hn
      exact ⟨A, hnA, huniq⟩
  have hgseq : ZFSet.IsFunc ZFSet.omega (CoverArithmetic.coverInjectionBound M hD) gseq :=
    CHGraphs.isFunc_compGraph hdS hF
  have hlink : ∀ {n g : ZFSet.{u}}, ZFSet.pair n g ∈ gseq →
      ∃ A : ZFSet.{u}, ZFSet.pair n A ∈ dseq ∧ ZFSet.pair A g ∈ F := by
    intro n g hng
    obtain ⟨_hn, _hgB, A, hnA, hAg⟩ := mem_compGraph.mp hng
    exact ⟨A, hnA, hAg⟩
  have hunion := CoverArithmetic.internalInj_familyUnion_omegaProd
    M.omega_mem hdM hd hgseqM hgseq hlink hFi
  have heq : CoverArithmetic.familyUnion M M.omega_mem dseq hdM hd = D := by
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      obtain ⟨n, A, hn, hnA, hpA⟩ := (CoverArithmetic.mem_familyUnion M M.omega_mem hdM hd).mp hp
      have hnM : n ∈ M.carrier := M.transitive M.omega_mem hn
      have hAM : A ∈ M.carrier := (mem_carrier_of_pair_mem hdM hnA).2
      have hspec := cardinalSection_spec M hD
        (d := ⟨n, hnM⟩) (A := ⟨A, hAM⟩) hnA
      have hpM := M.transitive hAM hpA
      exact ((hspec ⟨p, hpM⟩).mp hpA).1
    · intro hpD
      have hpM := M.transitive hD hpD
      obtain ⟨d, hdω, h, hbij⟩ :=
        (CohenAdd.internallyFinite_omega_iff M hpM).mpr (by
          -- The premise supplies ambient finiteness; the bridge internalizes it.
          exact hfin p hpD)
      obtain ⟨A, hdA, huniq⟩ := hd.2 d.1 hdω
      have hAM : A ∈ M.carrier := (mem_carrier_of_pair_mem hdM hdA).2
      have hspec := cardinalSection_spec M hD (d := d) (A := ⟨A, hAM⟩) hdA
      have hpA : p ∈ A := by
        apply (hspec ⟨p, hpM⟩).mpr
        exact ⟨hpD, h, hbij⟩
      exact (CoverArithmetic.mem_familyUnion M M.omega_mem hdM hd).mpr ⟨d.1, A, hdω, hdA, hpA⟩
  rw [heq] at hunion
  exact InternalInj.trans hD M.omega_mem hunion (OmegaPairing.internalInj_omegaProd M)

#print axioms ZFCCohenLevy.InternalCohen.binaryRealize_cardinalSectionDef
#print axioms ZFCCohenLevy.InternalCohen.cardinalSection_spec
#print axioms ZFCCohenLevy.InternalCohen.internalInj_of_countable_cardinal_fibers

end ZFCCohenLevy.InternalCohen

/-! ## Hartogs and CH switch: Hartogs -/


set_option warningAsError true

namespace ZFCCohenLevy.Hartogs

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.CHGraphs


/-- The non-strict order code of an injective graph `f : α → ω`.
The diagonal records exactly the range of `f`; the remaining entries record
the order induced by the von Neumann ordinal `α`. -/
noncomputable def orderCode (a f α : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun m n => ∃ x y : ZFSet.{u},
    x ∈ α ∧ y ∈ α ∧ (x ∈ y ∨ x = y) ∧
      ZFSet.pair x m ∈ f ∧ ZFSet.pair y n ∈ f) a a

@[simp] theorem pair_mem_orderCode {a f α m n : ZFSet.{u}} :
    ZFSet.pair m n ∈ orderCode a f α ↔ m ∈ a ∧ n ∈ a ∧
      ∃ x y : ZFSet.{u}, x ∈ α ∧ y ∈ α ∧ (x ∈ y ∨ x = y) ∧
        ZFSet.pair x m ∈ f ∧ ZFSet.pair y n ∈ f := by
  rw [orderCode, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨m', hm, n', hn, hp, x, y, hx, hy, hxy, hxm, hyn⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hm, hn, x, y, hx, hy, hxy, hxm, hyn⟩
  · rintro ⟨hm, hn, x, y, hx, hy, hxy, hxm, hyn⟩
    exact ⟨m, hm, n, hn, rfl, x, y, hx, hy, hxy, hxm, hyn⟩

/-- The distinguished value of a total functional graph at a point of its
domain belongs to the graph. -/
theorem pair_funcVal {f a b x : ZFSet.{u}} (hf : ZFSet.IsFunc a b f)
    (hx : x ∈ a) : ZFSet.pair x (funcVal f x) ∈ f := by
  obtain ⟨y, hy, _⟩ := hf.2 x hx
  rw [isFunc_funcVal_eq hf hy]
  exact hy

/-- A code and an ordinal carrying that code.  Internality of the graph is
part of the relation, so Replacement never selects an external graph. -/
def CodedOrdinal (M : ZFCTransModel.{u}) (a r α : ZFSet.{u}) : Prop :=
  ∃ f : M.carrier, ZFSet.IsFunc α a f.1 ∧
    GraphInjective f.1 α ∧ r = orderCode a f.1 α

/-- Equality of order codes induces an isomorphism between the membership
orders on the two ordinal domains. -/
noncomputable def relIsoOfOrderCodeEq {a f g α β : ZFSet.{u}}
    (hf : ZFSet.IsFunc α a f) (hg : ZFSet.IsFunc β a g)
    (hfinj : GraphInjective f α) (hginj : GraphInjective g β)
    (hcode : orderCode a f α = orderCode a g β) :
    (Subrel (· ∈ ·) (· ∈ α)) ≃r (Subrel (· ∈ ·) (· ∈ β)) := by
  have hFex : ∀ x : ↥α, ∃ y : ZFSet.{u}, y ∈ β ∧
      ZFSet.pair y (funcVal f x.1) ∈ g := by
    intro x
    have hdiag : ZFSet.pair (funcVal f x.1) (funcVal f x.1) ∈ orderCode a g β := by
      rw [← hcode]
      exact pair_mem_orderCode.mpr
        ⟨isFunc_funcVal_mem hf x.2, isFunc_funcVal_mem hf x.2,
          x.1, x.1, x.2, x.2, Or.inr rfl, pair_funcVal hf x.2, pair_funcVal hf x.2⟩
    obtain ⟨_, _, y, z, hy, hz, _, hyf, _⟩ := pair_mem_orderCode.mp hdiag
    exact ⟨y, hy, hyf⟩
  choose F hFβ hF using hFex
  have hGex : ∀ y : ↥β, ∃ x : ZFSet.{u}, x ∈ α ∧
      ZFSet.pair x (funcVal g y.1) ∈ f := by
    intro y
    have hdiag : ZFSet.pair (funcVal g y.1) (funcVal g y.1) ∈ orderCode a f α := by
      rw [hcode]
      exact pair_mem_orderCode.mpr
        ⟨isFunc_funcVal_mem hg y.2, isFunc_funcVal_mem hg y.2,
          y.1, y.1, y.2, y.2, Or.inr rfl, pair_funcVal hg y.2, pair_funcVal hg y.2⟩
    obtain ⟨_, _, x, z, hx, hz, _, hxg, _⟩ := pair_mem_orderCode.mp hdiag
    exact ⟨x, hx, hxg⟩
  choose G hGα hG using hGex
  let e : ↥α ≃ ↥β := {
    toFun := fun x => ⟨F x, hFβ x⟩
    invFun := fun y => ⟨G y, hGα y⟩
    left_inv x := by
      apply Subtype.ext
      have hgv : funcVal g (F x) = funcVal f x.1 :=
        isFunc_value_unique hg (pair_funcVal hg (hFβ x)) (hF x)
      have hback := hG ⟨F x, hFβ x⟩
      rw [hgv] at hback
      exact hfinj (G ⟨F x, hFβ x⟩) (hGα ⟨F x, hFβ x⟩) x.1 x.2
        (funcVal f x.1) hback (pair_funcVal hf x.2)
    right_inv y := by
      apply Subtype.ext
      have hfv : funcVal f (G y) = funcVal g y.1 :=
        isFunc_value_unique hf (pair_funcVal hf (hGα y)) (hG y)
      have hback := hF ⟨G y, hGα y⟩
      rw [hfv] at hback
      exact hginj (F ⟨G y, hGα y⟩) (hFβ ⟨G y, hGα y⟩) y.1 y.2
        (funcVal g y.1) hback (pair_funcVal hg y.2) }
  have hgv (x : ↥α) : funcVal g (F x) = funcVal f x.1 :=
    isFunc_value_unique hg (pair_funcVal hg (hFβ x)) (hF x)
  have hfv (y : ↥β) : funcVal f (G y) = funcVal g y.1 :=
    isFunc_value_unique hf (pair_funcVal hf (hGα y)) (hG y)
  refine ⟨e, ?_⟩
  intro x y
  change (F x) ∈ (F y) ↔ x.1 ∈ y.1
  constructor
  · intro hxy
    have hc : ZFSet.pair (funcVal f x.1) (funcVal f y.1) ∈ orderCode a f α := by
      rw [hcode]
      rw [← hgv x, ← hgv y]
      exact pair_mem_orderCode.mpr
        ⟨isFunc_funcVal_mem hg (hFβ x), isFunc_funcVal_mem hg (hFβ y),
          F x, F y, hFβ x, hFβ y, Or.inl hxy,
          pair_funcVal hg (hFβ x), pair_funcVal hg (hFβ y)⟩
    obtain ⟨_, _, x', y', hx', hy', hxy', hx'f, hy'f⟩ := pair_mem_orderCode.mp hc
    have hxx : x' = x.1 := hfinj x' hx' x.1 x.2 (funcVal f x.1) hx'f (pair_funcVal hf x.2)
    have hyy : y' = y.1 := hfinj y' hy' y.1 y.2 (funcVal f y.1) hy'f (pair_funcVal hf y.2)
    rcases hxy' with h | h
    · simpa [hxx, hyy] using h
    · have heq : x = y := Subtype.ext (hxx.symm.trans (h.trans hyy))
      subst y
      exact False.elim (ZFSet.mem_irrefl _ hxy)
  · intro hxy
    have hc : ZFSet.pair (funcVal f x.1) (funcVal f y.1) ∈ orderCode a g β := by
      rw [← hcode]
      exact pair_mem_orderCode.mpr
        ⟨isFunc_funcVal_mem hf x.2, isFunc_funcVal_mem hf y.2,
          x.1, y.1, x.2, y.2, Or.inl hxy, pair_funcVal hf x.2, pair_funcVal hf y.2⟩
    obtain ⟨_, _, x', y', hx', hy', hxy', hx'g, hy'g⟩ := pair_mem_orderCode.mp hc
    have hxx : x' = F x := hginj x' hx' (F x) (hFβ x) (funcVal f x.1) hx'g (hF x)
    have hyy : y' = F y := hginj y' hy' (F y) (hFβ y) (funcVal f y.1) hy'g (hF y)
    rcases hxy' with h | h
    · simpa [hxx, hyy] using h
    · have heq : F x = F y := hxx.symm.trans (h.trans hyy)
      have hxyeq : x = y := e.injective (Subtype.ext heq)
      subst y
      exact False.elim (ZFSet.mem_irrefl _ hxy)

/-- A membership-order isomorphism between two von Neumann ordinals is
pointwise the identity. -/
theorem eq_of_relIso_ordinals {α β : ZFSet.{u}}
    (hα : ZFSet.IsOrdinal α) (hβ : ZFSet.IsOrdinal β)
    (e : (Subrel (· ∈ ·) (· ∈ α)) ≃r (Subrel (· ∈ ·) (· ∈ β))) : α = β := by
  have hpoint : ∀ x : ZFSet.{u}, ∀ hx : x ∈ α, x = (e ⟨x, hx⟩).1 := by
    intro x
    induction x using wf_rankLt.induction with
    | h x ih =>
      intro hx
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        have hzα : z ∈ α := hα.mem_trans hz hx
        have hrel : (e ⟨z, hzα⟩).1 ∈ (e ⟨x, hx⟩).1 := e.map_rel_iff.mpr hz
        have hid := ih z (ZFSet.rank_lt_of_mem hz) hzα
        rw [hid]
        exact hrel
      · intro hz
        have hzβ : z ∈ β := hβ.mem_trans hz (e ⟨x, hx⟩).2
        let zc : ↥β := ⟨z, hzβ⟩
        have hrel : (e.symm zc).1 ∈ x := by
          have hzz : Subrel (· ∈ ·) (· ∈ β) zc (e ⟨x, hx⟩) := hz
          have h := e.symm.map_rel_iff.mpr hzz
          simpa [zc] using h
        have hwα : (e.symm zc).1 ∈ α := (e.symm zc).2
        have hid := ih (e.symm zc).1 (ZFSet.rank_lt_of_mem hrel) hwα
        have heq : (e ⟨(e.symm zc).1, hwα⟩).1 = z := by
          have h := congrArg Subtype.val (e.apply_symm_apply zc)
          exact h
        rw [← heq, ← hid]
        exact hrel
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    rw [hpoint x hx]
    exact (e ⟨x, hx⟩).2
  · intro hx
    let xc : ↥β := ⟨x, hx⟩
    have hmem := (e.symm xc).2
    have hid := hpoint (e.symm xc).1 hmem
    have heq : (e ⟨(e.symm xc).1, hmem⟩).1 = x := by
      exact congrArg Subtype.val (e.apply_symm_apply xc)
    rw [heq] at hid
    rw [← hid]
    exact hmem

/-- An order code has at most one von Neumann ordinal domain. -/
theorem codedOrdinal_unique {M : ZFCTransModel.{u}} {a r α β : ZFSet.{u}}
    (hα : ZFSet.IsOrdinal α) (hβ : ZFSet.IsOrdinal β)
    (hαc : CodedOrdinal M a r α) (hβc : CodedOrdinal M a r β) : α = β := by
  obtain ⟨f, hf, hfinj, rfl⟩ := hαc
  obtain ⟨g, hg, hginj, hcode⟩ := hβc
  exact eq_of_relIso_ordinals hα hβ
    (relIsoOfOrderCodeEq hf hg hfinj hginj hcode)

/-- The raw entry predicate used by `orderCode`. -/
def OrderEntry (f α m n : ZFSet.{u}) : Prop :=
  ∃ x y : ZFSet.{u}, x ∈ α ∧ y ∈ α ∧ (x ∈ y ∨ x = y) ∧
    ZFSet.pair x m ∈ f ∧ ZFSet.pair y n ∈ f

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Free arguments are `f, α, m, n`; the two existential witnesses are `x,y`. -/
def orderEntry : setLanguage.BoundedFormula (Fin 0) 4 :=
  ((mem (bvar 4) (bvar 1) ⊓ mem (bvar 5) (bvar 1)) ⊓
    (((mem (bvar 4) (bvar 5)) ⊔ eq (bvar 4) (bvar 5)) ⊓
      (pairMem (bvar 4) (bvar 2) (bvar 0) ⊓
        pairMem (bvar 5) (bvar 3) (bvar 0)))).ex.ex

end SetFormula

universe v

/-- The six-entry vector projection missing from the short standard simp set. -/
theorem vec_val_five {α : Type v} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

/-- A reusable first-order representation of `OrderEntry`. -/
def orderEntryRep (M : ZFCTransModel.{u}) : ZFCForcingTruth.FreeRep M 4
    (fun args => OrderEntry (args 0).1 (args 1).1 (args 2).1 (args 3).1) :=
  ZFCForcingTruth.freeRepOfBounded SetFormula.orderEntry (fun i => Fin.elim0 i) (by
    intro args
    have ha : args = ![args 0, args 1, args 2, args 3] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    simp only [SetFormula.orderEntry,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_sup,
      ZFCForcingTruth.snoc_quad, ZFCForcingTruth.snoc_quint,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, vec_val_five,
      ZFCForcingHL.SetFormula.realize_bvar, ZFCForcingHL.SetFormula.realize_mem,
      ZFCForcingHL.SetFormula.realize_eq,
      ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, ⟨hxy, hxm, hyn⟩⟩
      refine ⟨x.1, y.1, hx, hy, ?_, hxm, hyn⟩
      rcases hxy with h | h
      · exact Or.inl h
      · exact Or.inr (congrArg Subtype.val h)
    · rintro ⟨x, y, hx, hy, hxy, hxm, hyn⟩
      have hxM : x ∈ M.carrier := M.transitive (args 1).2 hx
      have hyM : y ∈ M.carrier := M.transitive (args 1).2 hy
      refine ⟨⟨x, hxM⟩, ⟨y, hyM⟩, ⟨hx, hy⟩, ⟨?_, hxm, hyn⟩⟩
      rcases hxy with h | h
      · exact Or.inl h
      · exact Or.inr (Subtype.ext h))

/-- Instantiate the entry representation in the variable order required by
`pairSep_mem_of_binaryFormula`: bounded `0` is `n`, bounded `1` is `m`. -/
def orderCodeVars : Fin 0 ⊕ Fin 4 → Fin 2 ⊕ Fin 2
  | .inl i => Fin.elim0 i
  | .inr i => ![Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] i

/-- Binary formula for an entry of an order code. -/
def orderCodePairFormula (M : ZFCTransModel.{u}) :
    setLanguage.BoundedFormula (Fin 2) 2 :=
  ZFCForcingTruth.compile 2 (orderEntryRep M).formula orderCodeVars

/-- Every internal graph on an internal ordinal has its order code in the
model.  This is genuine Separation on `ω × ω`, not external power-set closure. -/
theorem orderCode_mem (M : ZFCTransModel.{u}) {f α : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hf : f ∈ M.carrier) (hα : α ∈ M.carrier) :
    orderCode a f α ∈ M.carrier := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  let fc : M.carrier := ⟨f, hf⟩
  let αc : M.carrier := ⟨α, hα⟩
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    ha ha (fun m n => OrderEntry f α m n)
    (orderCodePairFormula M) ![fc, αc]
  intro m n
  change (ZFCForcingTruth.compile 2 (orderEntryRep M).formula orderCodeVars).Realize
    ![fc, αc] ![n, m] ↔ OrderEntry f α m.1 n.1
  refine ZFCForcingTruth.UniformRepresentation.realize_compile_rep
    (orderEntryRep M) orderCodeVars ![fc, αc] ![n, m] ![fc, αc, m, n] ?_
  funext a
  cases a with
  | inl i => exact Fin.elim0 i
  | inr i => fin_cases i <;> rfl

/-- Pointwise agreement with an order code.  On subsets of `ω × ω` this is
equivalent to literal equality with the code. -/
def WeakCodedOrdinal (M : ZFCTransModel.{u}) (a r α : ZFSet.{u}) : Prop :=
  ∃ f : M.carrier, ZFSet.IsFunc α a f.1 ∧ GraphInjective f.1 α ∧
    ∀ m n : ZFSet.{u}, ZFSet.pair m n ∈ r ↔ ZFSet.pair m n ∈ orderCode a f.1 α

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture
open ZFCForcingHL.CohenLevy.SetFormula (graphInj)

/-- Instantiate `OrderEntry` after the existential graph and two universal
coordinates. -/
def weakEntryVars : Fin 0 ⊕ Fin 4 → Fin 1 ⊕ Fin 5
  | .inl i => Fin.elim0 i
  | .inr i => ![Sum.inr 2, Sum.inr 1, Sum.inr 3, Sum.inr 4] i

/-- Agreement on every ordered pair, in the context `r, α, f`. -/
def weakCodeAgreementOf (M : ZFCTransModel.{u}) :
    setLanguage.BoundedFormula (Fin 1) 3 :=
  ((pairMem (bvar 3) (bvar 4) (bvar 0)).iff
    ((mem (bvar 3) (param 0) ⊓ mem (bvar 4) (param 0)) ⊓
      ZFCForcingTruth.compile 5 (orderEntryRep M).formula weakEntryVars)).all.all

/-- Bounded inputs are `r, α`, and the sole static parameter is `ω`. -/
def weakCodedOrdinalFormula (M : ZFCTransModel.{u}) :
    setLanguage.BoundedFormula (Fin 1) 2 :=
  (graphInj (bvar 1) (param 0) (bvar 2) ⊓ weakCodeAgreementOf M).ex

end SetFormula

/-- Semantics of the entry subformula in its quantified context. -/
theorem realize_weakEntry (M : ZFCTransModel.{u})
    (v : Fin 1 → M.carrier) (xs : Fin 5 → M.carrier) :
    let _ := carrierStructure M.carrier
    (ZFCForcingTruth.compile 5 (orderEntryRep M).formula
      SetFormula.weakEntryVars).Realize v xs ↔
        OrderEntry (xs 2).1 (xs 1).1 (xs 3).1 (xs 4).1 := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  refine ZFCForcingTruth.UniformRepresentation.realize_compile_rep
    (orderEntryRep M) SetFormula.weakEntryVars v xs
      ![xs 2, xs 1, xs 3, xs 4] ?_
  funext a
  cases a with
  | inl i => exact Fin.elim0 i
  | inr i => fin_cases i <;> rfl

/-- Exact semantics of the bounded coded-ordinal formula. -/
theorem binaryRealize_weakCodedOrdinalFormula (M : ZFCTransModel.{u})
    (a r α : M.carrier) :
    BinaryRealize M.carrier (SetFormula.weakCodedOrdinalFormula M)
      ![a] r α ↔ WeakCodedOrdinal M a.1 r.1 α.1 := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  simp only [SetFormula.weakCodedOrdinalFormula, SetFormula.weakCodeAgreementOf,
    BinaryRealize, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    ZFCForcingTruth.snoc_double, ZFCForcingTruth.snoc_triple,
    ZFCForcingTruth.snoc_quad, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    ZFCForcingHL.CohenLevy.realize_graphInj_internal,
    ZFCForcingHL.Architecture.realize_pairMem M.transitive M.pair_mem,
    ZFCForcingHL.SetFormula.realize_bvar, ZFCForcingHL.SetFormula.realize_param,
    ZFCForcingHL.SetFormula.realize_mem, realize_weakEntry]
  constructor
  · rintro ⟨f, hf, hcode⟩
    refine ⟨f, hf.isInternalMap.2, hf.2, ?_⟩
    intro m n
    constructor
    · intro hmr
      have hmM : m ∈ M.carrier := (mem_carrier_of_pair_mem r.2 hmr).1
      have hnM : n ∈ M.carrier := (mem_carrier_of_pair_mem r.2 hmr).2
      obtain ⟨⟨hm, hn⟩, hentry⟩ := (hcode ⟨m, hmM⟩ ⟨n, hnM⟩).mp hmr
      exact pair_mem_orderCode.mpr ⟨hm, hn, hentry⟩
    · intro hmc
      have hcM : orderCode a.1 f.1 α.1 ∈ M.carrier := orderCode_mem M a.2 f.2 α.2
      have hmM : m ∈ M.carrier := (mem_carrier_of_pair_mem hcM hmc).1
      have hnM : n ∈ M.carrier := (mem_carrier_of_pair_mem hcM hmc).2
      obtain ⟨hm, hn, hentry⟩ := pair_mem_orderCode.mp hmc
      exact (hcode ⟨m, hmM⟩ ⟨n, hnM⟩).mpr ⟨⟨hm, hn⟩, hentry⟩
  · rintro ⟨f, hf, hfinj, hcode⟩
    refine ⟨f, ⟨⟨f.2, hf⟩, hfinj⟩, ?_⟩
    intro m n
    constructor
    · intro hmr
      obtain ⟨hm, hn, hentry⟩ := pair_mem_orderCode.mp ((hcode m.1 n.1).mp hmr)
      exact ⟨⟨hm, hn⟩, hentry⟩
    · rintro ⟨⟨hm, hn⟩, hentry⟩
      exact (hcode m.1 n.1).mpr (pair_mem_orderCode.mpr ⟨hm, hn, hentry⟩)

/-- On a set of ordered pairs, pointwise code agreement is literal equality. -/
theorem WeakCodedOrdinal.codedOrdinal {M : ZFCTransModel.{u}} {a r α : ZFSet.{u}}
    (hr : r ⊆ ZFSet.prod a a)
    (h : WeakCodedOrdinal M a r α) : CodedOrdinal M a r α := by
  obtain ⟨f, hf, hfinj, hcode⟩ := h
  refine ⟨f, hf, hfinj, ?_⟩
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨m, hm, n, hn, rfl⟩ := ZFSet.mem_prod.mp (hr hz)
    exact (hcode m n).mp hz
  · intro hz
    rw [orderCode, ZFSet.mem_pairSep] at hz
    obtain ⟨m, hm, n, hn, rfl, hentry⟩ := hz
    apply (hcode m n).mpr
    exact pair_mem_orderCode.mpr ⟨hm, hn, hentry⟩

/-- Uniqueness also holds for the weak pointwise formulation on `ω × ω`. -/
theorem weakCodedOrdinal_unique {M : ZFCTransModel.{u}} {a r α β : ZFSet.{u}}
    (hr : r ⊆ ZFSet.prod a a)
    (hα : ZFSet.IsOrdinal α) (hβ : ZFSet.IsOrdinal β)
    (hαc : WeakCodedOrdinal M a r α) (hβc : WeakCodedOrdinal M a r β) : α = β :=
  codedOrdinal_unique hα hβ (hαc.codedOrdinal hr) (hβc.codedOrdinal hr)

/-- Functional Replacement relation: the coded ordinal, or zero exactly when
no ordinal has the given code. -/
def CodedReplacement (M : ZFCTransModel.{u}) (a r α : ZFSet.{u}) : Prop :=
  (ZFSet.IsOrdinal α ∧ WeakCodedOrdinal M a r α) ∨
    (α = ∅ ∧ ¬ ∃ β : M.carrier,
      ZFSet.IsOrdinal β.1 ∧ WeakCodedOrdinal M a r β.1)

/-- The weak coded-ordinal formula as a reusable free representation. -/
def weakCodedOrdinalRep (M : ZFCTransModel.{u}) (a : M.carrier) :
    ZFCForcingTruth.FreeRep M 2
      (fun args => WeakCodedOrdinal M a.1 (args 0).1 (args 1).1) :=
  ZFCForcingTruth.freeRepOfBounded (SetFormula.weakCodedOrdinalFormula M) ![a] (by
    intro args
    have ha : args = ![args 0, args 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    exact binaryRealize_weakCodedOrdinalFormula M a (args 0) (args 1))

namespace SetFormula

open ZFCForcingHL.SetFormula
open RankHierarchy.SetFormula (isOrdinalAt isEmptyAt)

/-- The positive coded-ordinal branch. -/
def goodCodedFormula (M : ZFCTransModel.{u}) :
    setLanguage.BoundedFormula (Fin 1) 2 :=
  isOrdinalAt (bvar 1) ⊓ weakCodedOrdinalFormula M

/-- Instantiate the weak representation at `r` and the new candidate `β`. -/
def noGoodVars : Fin 1 ⊕ Fin 2 → Fin 1 ⊕ Fin 3
  | .inl i => Sum.inl i
  | .inr i => ![Sum.inr 0, Sum.inr 2] i

/-- There is no positive coded ordinal. -/
def noGoodCodedFormula (M : ZFCTransModel.{u}) (a : M.carrier) :
    setLanguage.BoundedFormula (Fin 1) 2 :=
  (((isOrdinalAt (newVar 2)) ⊓
    ZFCForcingTruth.compile 3 (weakCodedOrdinalRep M a).formula noGoodVars).not).all

/-- Positive branch, or empty output with the negative existence clause. -/
def codedReplacementFormula (M : ZFCTransModel.{u}) (a : M.carrier) :
    setLanguage.BoundedFormula (Fin 1) 2 :=
  goodCodedFormula M ⊔ (isEmptyAt (bvar 1) ⊓ noGoodCodedFormula M a)

end SetFormula

/-- Semantics of the positive branch. -/
theorem binaryRealize_goodCodedFormula (M : ZFCTransModel.{u})
    (a r α : M.carrier) :
    BinaryRealize M.carrier (SetFormula.goodCodedFormula M) ![a] r α ↔
      ZFSet.IsOrdinal α.1 ∧ WeakCodedOrdinal M a.1 r.1 α.1 := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  simp only [SetFormula.goodCodedFormula, BinaryRealize,
    FirstOrder.Language.BoundedFormula.realize_inf]
  exact and_congr (RankHierarchy.realize_isOrdinalAt M ![r, α]
      (SetFormula.bvar (α := Fin 1) (n := 2) 1))
    (binaryRealize_weakCodedOrdinalFormula M a r α)

/-- Semantics of the negative existential branch. -/
theorem realize_noGoodCodedFormula (M : ZFCTransModel.{u})
    (a : M.carrier) (xs : Fin 2 → M.carrier) :
    let _ := carrierStructure M.carrier
    (SetFormula.noGoodCodedFormula M a).Realize ![a] xs ↔
      ¬ ∃ β : M.carrier,
        ZFSet.IsOrdinal β.1 ∧ WeakCodedOrdinal M a.1 (xs 0).1 β.1 := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  have hcomp (β : M.carrier) :
      (ZFCForcingTruth.compile 3 (weakCodedOrdinalRep M a).formula
        SetFormula.noGoodVars).Realize ![a] (Fin.snoc xs β) ↔
          WeakCodedOrdinal M a.1 (xs 0).1 β.1 := by
    refine ZFCForcingTruth.UniformRepresentation.realize_compile_rep
      (weakCodedOrdinalRep M a) SetFormula.noGoodVars ![a] (Fin.snoc xs β)
        ![xs 0, β] ?_
    funext i
    cases i with
    | inl j => fin_cases j; rfl
    | inr j => fin_cases j <;> rfl
  simp only [SetFormula.noGoodCodedFormula,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_inf,
    RankHierarchy.realize_isOrdinalAt, ZFCForcingHL.SetFormula.realize_newVar,
    hcomp, not_exists]

/-- Exact semantics of the Replacement relation. -/
theorem binaryRealize_codedReplacementFormula (M : ZFCTransModel.{u})
    (a r α : M.carrier) :
    BinaryRealize M.carrier (SetFormula.codedReplacementFormula M a) ![a] r α ↔
      CodedReplacement M a.1 r.1 α.1 := by
  let _ : setLanguage.Structure M.carrier := carrierStructure M.carrier
  simp only [SetFormula.codedReplacementFormula, BinaryRealize,
    FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf]
  exact or_congr (binaryRealize_goodCodedFormula M a r α)
    (and_congr (RankHierarchy.realize_isEmptyAt M
      (SetFormula.bvar (α := Fin 1) (n := 2) 1))
      (realize_noGoodCodedFormula M a ![r, α]))

/-- On `a × a`, the default-equipped relation is functional. -/
theorem existsUnique_codedReplacement (M : ZFCTransModel.{u})
    (a r : M.carrier) (hr : r.1 ⊆ ZFSet.prod a.1 a.1) :
    ∃! α : M.carrier, CodedReplacement M a.1 r.1 α.1 := by
  classical
  by_cases hex : ∃ α : M.carrier,
      ZFSet.IsOrdinal α.1 ∧ WeakCodedOrdinal M a.1 r.1 α.1
  · obtain ⟨α, hαord, hαc⟩ := hex
    refine ⟨α, Or.inl ⟨hαord, hαc⟩, ?_⟩
    intro β hβ
    rcases hβ with hβgood | hβdefault
    · exact Subtype.ext (weakCodedOrdinal_unique hr hβgood.1 hαord hβgood.2 hαc)
    · exact False.elim (hβdefault.2 ⟨α, hαord, hαc⟩)
  · let z : M.carrier := ⟨∅, empty_mem M⟩
    refine ⟨z, Or.inr ⟨rfl, hex⟩, ?_⟩
    intro β hβ
    rcases hβ with hβgood | hβdefault
    · exact False.elim (hex ⟨β, hβgood⟩)
    · exact Subtype.ext hβdefault.1

/-- The internal power set of `a × a`, containing every possible order code. -/
noncomputable def orderCodeBound (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : ZFSet.{u} :=
  internalPowerset M (ZFSet.prod a a) (CohenAdd.prod_mem M ha ha)

theorem orderCodeBound_mem (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : orderCodeBound M ha ∈ M.carrier :=
  internalPowerset_mem M (CohenAdd.prod_mem M ha ha)

@[simp] theorem mem_orderCodeBound (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) {r : ZFSet.{u}} :
    r ∈ orderCodeBound M ha ↔ r ∈ M.carrier ∧ r ⊆ ZFSet.prod a a :=
  mem_internalPowerset M (CohenAdd.prod_mem M ha ha)

/-- Existence of the Replacement range, with its exact membership rule. -/
theorem exists_codedOrdinalRange (M : ZFCTransModel.{u}) (a : M.carrier) :
    ∃ D : ZFSet.{u}, D ∈ M.carrier ∧ ∀ α : M.carrier,
      α.1 ∈ D ↔ ∃ r : M.carrier, r.1 ∈ orderCodeBound M a.2 ∧
        CodedReplacement M a.1 r.1 α.1 := by
  have hfun : ∀ r : M.carrier, r.1 ∈ orderCodeBound M a.2 →
      ∃! α : M.carrier, BinaryRealize M.carrier
        (SetFormula.codedReplacementFormula M a) ![a] r α := by
    intro r hr
    have hrsub : r.1 ⊆ ZFSet.prod a.1 a.1 := (mem_orderCodeBound M a.2).mp hr |>.2
    obtain ⟨α, hα, huniq⟩ := existsUnique_codedReplacement M a r hrsub
    refine ⟨α, (binaryRealize_codedReplacementFormula M a r α).mpr hα, ?_⟩
    intro β hβ
    exact huniq β ((binaryRealize_codedReplacementFormula M a r β).mp hβ)
  obtain ⟨D, hDM, hDspec⟩ := M.replacement
    (SetFormula.codedReplacementFormula M a) ![a] (orderCodeBound_mem M a.2) hfun
  refine ⟨D, hDM, fun α => (hDspec α).trans ?_⟩
  exact exists_congr fun r => and_congr_right fun _ =>
    binaryRealize_codedReplacementFormula M a r α

/-- The set of all coded ordinals, with zero as the default for invalid codes. -/
noncomputable def codedOrdinalRange (M : ZFCTransModel.{u}) (a : M.carrier) : ZFSet.{u} :=
  Classical.choose (exists_codedOrdinalRange M a)

theorem codedOrdinalRange_mem (M : ZFCTransModel.{u}) (a : M.carrier) :
    codedOrdinalRange M a ∈ M.carrier :=
  (Classical.choose_spec (exists_codedOrdinalRange M a)).1

@[simp] theorem mem_codedOrdinalRange (M : ZFCTransModel.{u})
    (a α : M.carrier) :
    α.1 ∈ codedOrdinalRange M a ↔ ∃ r : M.carrier,
      r.1 ∈ orderCodeBound M a.2 ∧ CodedReplacement M a.1 r.1 α.1 :=
  (Classical.choose_spec (exists_codedOrdinalRange M a)).2 α

/-- Every member of the Replacement range is an ordinal. -/
theorem isOrdinal_of_mem_codedOrdinalRange (M : ZFCTransModel.{u})
    (a : M.carrier) {α : ZFSet.{u}} (hα : α ∈ codedOrdinalRange M a) :
    ZFSet.IsOrdinal α := by
  have hαM : α ∈ M.carrier := M.transitive (codedOrdinalRange_mem M a) hα
  obtain ⟨r, _hr, hrel⟩ := (mem_codedOrdinalRange M a ⟨α, hαM⟩).mp hα
  rcases hrel with hgood | hdefault
  · exact hgood.1
  · have heq : α = ∅ := hdefault.1
    rw [heq]
    exact ZFSet.isOrdinal_empty

/-- Every member of the range injects into the Hartogs base set. -/
theorem internalInj_of_mem_codedOrdinalRange (M : ZFCTransModel.{u})
    (a : M.carrier) {α : ZFSet.{u}} (hα : α ∈ codedOrdinalRange M a) :
    InternalInj M α a.1 := by
  have hαM : α ∈ M.carrier := M.transitive (codedOrdinalRange_mem M a) hα
  obtain ⟨r, _hr, hrel⟩ := (mem_codedOrdinalRange M a ⟨α, hαM⟩).mp hα
  rcases hrel with hgood | hdefault
  · obtain ⟨f, hf, hfinj, _⟩ := hgood.2
    exact ⟨f, ⟨⟨f.2, hf⟩, hfinj⟩⟩
  · have heq : α = ∅ := hdefault.1
    rw [heq]
    exact CohenLevy.internallyCountable_empty M a.1

/-- A valid coded ordinal occurs in the Replacement range. -/
theorem mem_codedOrdinalRange_of_good (M : ZFCTransModel.{u})
    (a r α : M.carrier) (hr : r.1 ∈ orderCodeBound M a.2)
    (hαord : ZFSet.IsOrdinal α.1) (hαc : WeakCodedOrdinal M a.1 r.1 α.1) :
    α.1 ∈ codedOrdinalRange M a := by
  have hrsub : r.1 ⊆ ZFSet.prod a.1 a.1 := (mem_orderCodeBound M a.2).mp hr |>.2
  obtain ⟨β, hβ, huniq⟩ := existsUnique_codedReplacement M a r hrsub
  have hβmem : β.1 ∈ codedOrdinalRange M a :=
    (mem_codedOrdinalRange M a β).mpr ⟨r, hr, hβ⟩
  have hαβ : α = β := huniq α (Or.inl ⟨hαord, hαc⟩)
  rwa [hαβ]

/-- Every ordinal admitting an internal injection into `a` is represented by
its order code in the Replacement range. -/
theorem mem_codedOrdinalRange_of_internalInj (M : ZFCTransModel.{u})
    (a α : M.carrier) (hαord : ZFSet.IsOrdinal α.1)
    (hcount : InternalInj M α.1 a.1) : α.1 ∈ codedOrdinalRange M a := by
  obtain ⟨f, hf⟩ := hcount
  let r : M.carrier := ⟨orderCode a.1 f α.1,
    orderCode_mem M a.2 hf.isInternalMap.1 α.2⟩
  have hrsub : r.1 ⊆ ZFSet.prod a.1 a.1 := by
    intro z hz
    change z ∈ orderCode a.1 f α.1 at hz
    rw [orderCode, ZFSet.mem_pairSep] at hz
    obtain ⟨m, hm, n, hn, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hm, hn⟩
  have hr : r.1 ∈ orderCodeBound M a.2 :=
    (mem_orderCodeBound M a.2).mpr ⟨r.2, hrsub⟩
  have hweak : WeakCodedOrdinal M a.1 r.1 α.1 :=
    ⟨⟨f, hf.isInternalMap.1⟩, hf.isInternalMap.2, hf.2, fun _ _ => Iff.rfl⟩
  exact mem_codedOrdinalRange_of_good M a r α hr hαord hweak

/-- The Hartogs ordinal of an internal set `a`: the union of all internal
ordinals admitting an internal injection into `a`. -/
noncomputable def hartogsOrdinal (M : ZFCTransModel.{u}) (a : M.carrier) : ZFSet.{u} :=
  (codedOrdinalRange M a).sUnion

theorem hartogsOrdinal_mem (M : ZFCTransModel.{u}) (a : M.carrier) :
    hartogsOrdinal M a ∈ M.carrier :=
  M.union_mem (codedOrdinalRange_mem M a)

/-- The union is an ordinal. -/
theorem isOrdinal_hartogsOrdinal (M : ZFCTransModel.{u}) (a : M.carrier) :
    ZFSet.IsOrdinal (hartogsOrdinal M a) := by
  apply RankHierarchy.isOrdinal_sUnion
  intro α hα
  exact isOrdinal_of_mem_codedOrdinalRange M a hα

/-- Every ordinal injectable into `a` is contained in the Hartogs ordinal. -/
theorem subset_hartogsOrdinal_of_internalInj (M : ZFCTransModel.{u})
    (a α : M.carrier) (hαord : ZFSet.IsOrdinal α.1)
    (hcount : InternalInj M α.1 a.1) : α.1 ⊆ hartogsOrdinal M a := by
  have hαD := mem_codedOrdinalRange_of_internalInj M a α hαord hcount
  intro x hx
  exact ZFSet.mem_sUnion_of_mem hx hαD

/-- Three-branch graph injecting the successor of an infinite ordinal into
itself: the new top maps to zero, naturals shift by one, and infinite ordinals
remain fixed. -/
def InfiniteOrdinalSuccPred (H x y : ZFSet.{u}) : Prop :=
  (x = H ∧ y = ∅) ∨ (x ∈ ZFSet.omega ∧ y = insert x x) ∨
    (x ∈ H ∧ x ∉ ZFSet.omega ∧ y = x)

noncomputable def infiniteOrdinalSuccGraph (H : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (InfiniteOrdinalSuccPred H) (insert H H) H

namespace SetFormula

open ZFCForcingHL.SetFormula
open RankHierarchy.SetFormula (isEmptyAt)

/-- Parameters are `H, ω`; in the `pairSep` convention bounded `0` is `y`
and bounded `1` is `x`. -/
def infiniteOrdinalSuccPredFormula :
    setLanguage.BoundedFormula (Fin 2) 2 :=
  (eq (bvar 1) (param 0) ⊓ isEmptyAt (bvar 0)) ⊔
    ((mem (bvar 1) (param 1) ⊓ ZFCCohenLevy.SetFormula.isVNSucc (bvar 0) (bvar 1)) ⊔
      ((mem (bvar 1) (param 0) ⊓ (mem (bvar 1) (param 1)).not) ⊓
        eq (bvar 0) (bvar 1)))

end SetFormula

/-- The shift graph is internal as soon as `H` is. -/
theorem infiniteOrdinalSuccGraph_mem (M : ZFCTransModel.{u})
    {H : ZFSet.{u}} (hH : H ∈ M.carrier) : infiniteOrdinalSuccGraph H ∈ M.carrier := by
  let Hc : M.carrier := ⟨H, hH⟩
  let ωc : M.carrier := ⟨ZFSet.omega, M.omega_mem⟩
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (RankHierarchy.succCarrier M Hc).2 hH (InfiniteOrdinalSuccPred H)
    SetFormula.infiniteOrdinalSuccPredFormula ![Hc, ωc]
  intro x y
  simp only [SetFormula.infiniteOrdinalSuccPredFormula, BinaryRealize,
    InfiniteOrdinalSuccPred, FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not,
    ZFCForcingHL.SetFormula.realize_bvar, ZFCForcingHL.SetFormula.realize_param,
    ZFCForcingHL.SetFormula.realize_mem, ZFCForcingHL.SetFormula.realize_eq,
    RankHierarchy.realize_isEmptyAt, ZFCCohenLevy.realize_isVNSucc M.transitive,
    Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
  aesop

@[simp] theorem pair_mem_infiniteOrdinalSuccGraph {H x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ infiniteOrdinalSuccGraph H ↔
      x ∈ insert H H ∧ y ∈ H ∧ InfiniteOrdinalSuccPred H x y := by
  rw [infiniteOrdinalSuccGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, y', hy, hp, hpred⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hx, hy, hpred⟩
  · rintro ⟨hx, hy, hpred⟩
    exact ⟨x, hx, y, hy, rfl, hpred⟩

/-- Successor is injective on the actual natural numbers. -/
theorem vnSucc_injective {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega)
    (h : insert x x = insert y y) : x = y := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hx
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp hy
  have hs : natZ (n + 1) = natZ (m + 1) := by
    simpa only [natZ_succ] using h
  have hnm : n + 1 = m + 1 := natZ_injective hs
  exact congrArg natZ (Nat.succ.inj hnm)

/-- The three-branch successor shift is an internal injection whenever
`ω ⊆ H`. -/
theorem isInternalInj_infiniteOrdinalSuccGraph (M : ZFCTransModel.{u})
    {H : ZFSet.{u}} (hH : H ∈ M.carrier) (hω : ZFSet.omega ⊆ H) :
    IsInternalInj M (infiniteOrdinalSuccGraph H) (insert H H) H := by
  refine ⟨⟨infiniteOrdinalSuccGraph_mem M hH, ?_⟩, ?_⟩
  · constructor
    · intro z hz
      rw [infiniteOrdinalSuccGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
      exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
    · intro x hx
      by_cases hxH : x = H
      · subst x
        have hzero : (∅ : ZFSet.{u}) ∈ H := hω ZFSet.omega_zero
        refine ⟨∅, pair_mem_infiniteOrdinalSuccGraph.mpr
          ⟨ZFSet.mem_insert _ _, hzero, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        intro y hy
        have hyH := (pair_mem_infiniteOrdinalSuccGraph.mp hy).2.1
        have hp := (pair_mem_infiniteOrdinalSuccGraph.mp hy).2.2
        rcases hp with hp | hp | hp
        · exact hp.2
        · exact False.elim (ZFSet.mem_irrefl H (hω hp.1))
        · rw [hp.2.2] at hyH
          exact False.elim (ZFSet.mem_irrefl H hyH)
      · have hxmem : x ∈ H := by
          rcases ZFSet.mem_insert_iff.mp hx with heq | hmem
          · exact False.elim (hxH heq)
          · exact hmem
        by_cases hxω : x ∈ ZFSet.omega
        · refine ⟨insert x x, pair_mem_infiniteOrdinalSuccGraph.mpr
            ⟨hx, hω (ZFSet.omega_succ hxω), Or.inr (Or.inl ⟨hxω, rfl⟩)⟩, ?_⟩
          intro y hy
          have hp := (pair_mem_infiniteOrdinalSuccGraph.mp hy).2.2
          rcases hp with hp | hp | hp
          · exact False.elim (hxH hp.1)
          · exact hp.2
          · exact False.elim (hp.2.1 hxω)
        · refine ⟨x, pair_mem_infiniteOrdinalSuccGraph.mpr
            ⟨hx, hxmem, Or.inr (Or.inr ⟨hxmem, hxω, rfl⟩)⟩, ?_⟩
          intro y hy
          have hp := (pair_mem_infiniteOrdinalSuccGraph.mp hy).2.2
          rcases hp with hp | hp | hp
          · exact False.elim (hxH hp.1)
          · exact False.elim (hxω hp.1)
          · exact hp.2.2
  · intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    have hp₁ := (pair_mem_infiniteOrdinalSuccGraph.mp h₁).2.2
    have hp₂ := (pair_mem_infiniteOrdinalSuccGraph.mp h₂).2.2
    rcases hp₁ with h₁t | h₁n | h₁i <;> rcases hp₂ with h₂t | h₂n | h₂i
    · exact h₁t.1.trans h₂t.1.symm
    · exfalso
      have hs : insert x₂ x₂ = ∅ := h₂n.2.symm.trans h₁t.2
      have hm : x₂ ∈ insert x₂ x₂ := ZFSet.mem_insert _ _
      rw [hs] at hm
      exact ZFSet.notMem_empty _ hm
    · exfalso
      have hx₂ : x₂ = ∅ := h₂i.2.2.symm.trans h₁t.2
      apply h₂i.2.1
      rw [hx₂]
      exact ZFSet.omega_zero
    · exfalso
      have hs : insert x₁ x₁ = ∅ := h₁n.2.symm.trans h₂t.2
      have hm : x₁ ∈ insert x₁ x₁ := ZFSet.mem_insert _ _
      rw [hs] at hm
      exact ZFSet.notMem_empty _ hm
    · exact vnSucc_injective h₁n.1 h₂n.1 (h₁n.2.symm.trans h₂n.2)
    · exfalso
      have hx₂ : x₂ = insert x₁ x₁ := h₂i.2.2.symm.trans h₁n.2
      apply h₂i.2.1
      rw [hx₂]
      exact ZFSet.omega_succ h₁n.1
    · exfalso
      have hx₁ : x₁ = ∅ := h₁i.2.2.symm.trans h₂t.2
      apply h₁i.2.1
      rw [hx₁]
      exact ZFSet.omega_zero
    · exfalso
      have hx₁ : x₁ = insert x₂ x₂ := h₁i.2.2.symm.trans h₂n.2
      apply h₁i.2.1
      rw [hx₁]
      exact ZFSet.omega_succ h₂n.1
    · exact h₁i.2.2.symm.trans h₂i.2.2

/-- Packaged injection `H + 1 ↪ H` for an ordinal containing `ω`. -/
theorem internalInj_succ_self_of_omega_subset (M : ZFCTransModel.{u})
    {H : ZFSet.{u}} (hH : H ∈ M.carrier) (hω : ZFSet.omega ⊆ H) :
    InternalInj M (insert H H) H :=
  ⟨infiniteOrdinalSuccGraph H, isInternalInj_infiniteOrdinalSuccGraph M hH hω⟩

/-- The inclusion graph on `A ⊆ B`. -/
noncomputable def inclusionGraph (A B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => x = y) A B

@[simp] theorem pair_mem_inclusionGraph {A B x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ inclusionGraph A B ↔ x ∈ A ∧ y ∈ B ∧ x = y := by
  rw [inclusionGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, y', hy, hp, he⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hx, hy, he⟩
  · rintro ⟨hx, hy, he⟩
    exact ⟨x, hx, y, hy, rfl, he⟩

namespace SetFormula

open ZFCForcingHL.SetFormula

/-- Inclusion in the `pairSep` variable convention. -/
def inclusionFormula : setLanguage.BoundedFormula (Fin 0) 2 := eq (bvar 1) (bvar 0)

end SetFormula

theorem inclusionGraph_mem (M : ZFCTransModel.{u}) {A B : ZFSet.{u}}
    (hA : A ∈ M.carrier) (hB : B ∈ M.carrier) : inclusionGraph A B ∈ M.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    hA hB (fun x y => x = y) SetFormula.inclusionFormula ![]
  intro x y
  simp [SetFormula.inclusionFormula, BinaryRealize, Subtype.ext_iff]

/-- Inclusion gives an internal injection from any internal subset. -/
theorem isInternalInj_inclusionGraph (M : ZFCTransModel.{u}) {A B : ZFSet.{u}}
    (hA : A ∈ M.carrier) (hB : B ∈ M.carrier) (hsub : A ⊆ B) :
    IsInternalInj M (inclusionGraph A B) A B := by
  refine ⟨⟨inclusionGraph_mem M hA hB, ?_⟩, ?_⟩
  · constructor
    · intro z hz
      rw [inclusionGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
      exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
    · intro x hx
      refine ⟨x, pair_mem_inclusionGraph.mpr ⟨hx, hsub hx, rfl⟩, ?_⟩
      intro y hy
      exact (pair_mem_inclusionGraph.mp hy).2.2.symm
  · intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    exact (pair_mem_inclusionGraph.mp h₁).2.2.trans
      (pair_mem_inclusionGraph.mp h₂).2.2.symm

/-- The Hartogs base injects `ω`, hence so does its Hartogs ordinal. -/
theorem omega_subset_hartogsOrdinal (M : ZFCTransModel.{u}) (a : M.carrier)
    (hωa : InternalInj M ZFSet.omega a.1) : ZFSet.omega ⊆ hartogsOrdinal M a :=
  subset_hartogsOrdinal_of_internalInj M a ⟨ZFSet.omega, M.omega_mem⟩
    isOrdinal_omega hωa

theorem internalInj_omega_hartogsOrdinal (M : ZFCTransModel.{u})
    (a : M.carrier) (hωa : InternalInj M ZFSet.omega a.1) :
    InternalInj M ZFSet.omega (hartogsOrdinal M a) :=
  ⟨inclusionGraph ZFSet.omega (hartogsOrdinal M a),
    isInternalInj_inclusionGraph M M.omega_mem (hartogsOrdinal_mem M a)
      (omega_subset_hartogsOrdinal M a hωa)⟩

/-- Hartogs' key non-injectivity conclusion. -/
theorem not_internalInj_hartogsOrdinal (M : ZFCTransModel.{u})
    (a : M.carrier) (hωa : InternalInj M ZFSet.omega a.1) :
    ¬ InternalInj M (hartogsOrdinal M a) a.1 := by
  intro hcount
  have hωH := omega_subset_hartogsOrdinal M a hωa
  have hsuccSelf : InternalInj M (insert (hartogsOrdinal M a) (hartogsOrdinal M a))
      (hartogsOrdinal M a) :=
    internalInj_succ_self_of_omega_subset M (hartogsOrdinal_mem M a) hωH
  have hsucc : InternalInj M (insert (hartogsOrdinal M a) (hartogsOrdinal M a)) a.1 :=
    InternalInj.trans (RankHierarchy.succCarrier M
      ⟨hartogsOrdinal M a, hartogsOrdinal_mem M a⟩).2 a.2 hsuccSelf hcount
  have hsub := subset_hartogsOrdinal_of_internalInj M a
    ⟨insert (hartogsOrdinal M a) (hartogsOrdinal M a),
      (RankHierarchy.succCarrier M ⟨hartogsOrdinal M a, hartogsOrdinal_mem M a⟩).2⟩
    (ZFSet.isOrdinal_succ (isOrdinal_hartogsOrdinal M a)) hsucc
  have hself : hartogsOrdinal M a ∈ hartogsOrdinal M a :=
    hsub (ZFSet.mem_insert _ _)
  exact ZFSet.mem_irrefl _ hself

/-- Every ordinal predecessor of the Hartogs ordinal admits an internal
injection into the base, by restriction of the injection of a range element. -/
theorem internalInj_of_mem_hartogsOrdinal (M : ZFCTransModel.{u})
    (a : M.carrier) {y : ZFSet.{u}} (hy : IsInternalOrdinal M y)
    (hyH : y ∈ hartogsOrdinal M a) : InternalInj M y a.1 := by
  obtain ⟨α, hαD, hyα⟩ := ZFSet.mem_sUnion.mp hyH
  have hαord : ZFSet.IsOrdinal α := isOrdinal_of_mem_codedOrdinalRange M a hαD
  have hαcount : InternalInj M α a.1 := internalInj_of_mem_codedOrdinalRange M a hαD
  obtain ⟨f, hf⟩ := hαcount
  have hysub : y ⊆ α := hαord.subset_of_mem hyα
  refine ⟨CohenLevy.restrictGraph M hf.isInternalMap.1 hy.1,
    CohenLevy.isInternalMap_restrictGraph M hf.isInternalMap hy.1 hysub, ?_⟩
  intro x₁ hx₁ x₂ hx₂ z h₁ h₂
  exact hf.2 x₁ (hysub hx₁) x₂ (hysub hx₂) z
    ((CohenLevy.pair_mem_restrictGraph M hf.isInternalMap.1 hy.1).mp h₁).1
    ((CohenLevy.pair_mem_restrictGraph M hf.isInternalMap.1 hy.1).mp h₂).1

/-- The identity injection of `ω` into itself. -/
theorem internalInj_omega_self (M : ZFCTransModel.{u}) :
    InternalInj M ZFSet.omega ZFSet.omega :=
  ⟨inclusionGraph ZFSet.omega ZFSet.omega,
    isInternalInj_inclusionGraph M M.omega_mem M.omega_mem (fun _ h => h)⟩

/-- The Hartogs ordinal of `ω` is an internal `ω₁`. -/
theorem isInternalOmega1_hartogsOmega (M : ZFCTransModel.{u}) :
    IsInternalOmega1 M (hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩) where
  ordinal := ⟨hartogsOrdinal_mem M _, isOrdinal_hartogsOrdinal M _⟩
  uncountable := not_internalInj_hartogsOrdinal M _ (internalInj_omega_self M)
  injection := internalInj_omega_hartogsOrdinal M _ (internalInj_omega_self M)
  omega_subset := omega_subset_hartogsOrdinal M _ (internalInj_omega_self M)
  predecessors_countable := by
    intro y hy hyH
    exact internalInj_of_mem_hartogsOrdinal M _ hy hyH

/-- Every model has an internal first uncountable ordinal. -/
theorem exists_internalOmega1 (M : ZFCTransModel.{u}) :
    ∃ w : ZFSet.{u}, IsInternalOmega1 M w :=
  ⟨hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩, isInternalOmega1_hartogsOmega M⟩

/-- Iterating Hartogs over the newly constructed `ω₁` gives `ω₂`. -/
theorem isInternalOmega2_hartogs (M : ZFCTransModel.{u}) :
    IsInternalOmega2 M (hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩)
      (hartogsOrdinal M
        ⟨hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩, hartogsOrdinal_mem M _⟩) := by
  let w₁ : M.carrier := ⟨hartogsOrdinal M ⟨ZFSet.omega, M.omega_mem⟩,
    hartogsOrdinal_mem M _⟩
  let w₂ : M.carrier := ⟨hartogsOrdinal M w₁, hartogsOrdinal_mem M w₁⟩
  have h₁ : IsInternalOmega1 M w₁.1 := isInternalOmega1_hartogsOmega M
  refine ⟨h₁, ⟨w₂.2, isOrdinal_hartogsOrdinal M w₁⟩, ?_, ?_, ?_⟩
  · have hsucc : InternalInj M (insert w₁.1 w₁.1) w₁.1 :=
      internalInj_succ_self_of_omega_subset M w₁.2 h₁.omega_subset
    have hsub := subset_hartogsOrdinal_of_internalInj M w₁
      ⟨insert w₁.1 w₁.1, (RankHierarchy.succCarrier M w₁).2⟩
      (ZFSet.isOrdinal_succ h₁.ordinal.2) hsucc
    exact hsub (ZFSet.mem_insert _ _)
  · exact not_internalInj_hartogsOrdinal M w₁ h₁.injection
  · intro y hy hyH
    exact internalInj_of_mem_hartogsOrdinal M w₁ hy hyH

/-- Every model has the two successive internal uncountable cardinals needed
by the Cohen and Lévy certificates. -/
theorem exists_internalOmega2 (M : ZFCTransModel.{u}) :
    ∃ w₁ w₂ : ZFSet.{u}, IsInternalOmega2 M w₁ w₂ :=
  ⟨_, _, isInternalOmega2_hartogs M⟩

#print axioms ZFCCohenLevy.Hartogs.codedOrdinal_unique
#print axioms ZFCCohenLevy.Hartogs.exists_codedOrdinalRange
#print axioms ZFCCohenLevy.Hartogs.isInternalInj_infiniteOrdinalSuccGraph
#print axioms ZFCCohenLevy.Hartogs.not_internalInj_hartogsOrdinal
#print axioms ZFCCohenLevy.Hartogs.isInternalOmega1_hartogsOmega
#print axioms ZFCCohenLevy.Hartogs.isInternalOmega2_hartogs
#print axioms ZFCCohenLevy.Hartogs.exists_internalOmega2

end ZFCCohenLevy.Hartogs


/-! ## Hartogs and CH switch: CHSwitch -/


set_option warningAsError true

namespace ZFCCohenLevy.CHSwitch

open ZFCForcingHL


/-- Countability propagates through an actual name extension: every value is
in the image of the countable ground carrier under `valG`. -/
theorem forcingExtends_countable {M N : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hMN : ForcingExtends M N) : N.carrier.Countable := by
  obtain ⟨ℙ, G, E, rfl⟩ := hMN
  have himage : (valG G '' M.carrier).Countable := hM.image (valG G)
  apply Set.Countable.mono _ himage
  rintro x ⟨τ, hτM, _hτN, rfl⟩
  exact ⟨τ, hτM, rfl⟩

/-- CH is a switch on countable transitive ZFC models, in the strong forcing
sense: from *every* accessible extension there are further extensions with CH
and with its negation.  No transitivity of `ForcingExtends` is used. -/
theorem CH_is_switch {M : ZFCTransModel.{u}} (hM : M.carrier.Countable) :
    (∀ N : ZFCTransModel.{u}, ForcingExtends M N →
      ∃ K : ZFCTransModel.{u}, ForcingExtends N K ∧ CH_internal K) ∧
    (∀ N : ZFCTransModel.{u}, ForcingExtends M N →
      ∃ K : ZFCTransModel.{u}, ForcingExtends N K ∧ ¬ CH_internal K) := by
  constructor
  · intro N hMN
    have hN : N.carrier.Countable := forcingExtends_countable hM hMN
    obtain ⟨w, hw⟩ := Hartogs.exists_internalOmega1 N
    exact ZFCCohenLevy.LevyNoNewReals.exists_forcingExtends_CH_levy_of_countable hN hw
  · intro N hMN
    have hN : N.carrier.Countable := forcingExtends_countable hM hMN
    obtain ⟨w₁, w₂, h₂⟩ := Hartogs.exists_internalOmega2 N
    obtain ⟨K, hNK, _h₂K, hnot⟩ :=
      ZFCCohenLevy.Packaging.exists_cohenOmegaTwo_forcingExtends_not_CH_complete hN h₂
    exact ⟨K, hNK, hnot⟩

#print axioms ZFCCohenLevy.CHSwitch.forcingExtends_countable
#print axioms ZFCCohenLevy.CHSwitch.CH_is_switch

end ZFCCohenLevy.CHSwitch

/-! ## Independent Lévy/Hartogs audit certificates -/



/-! ## Included independent audit certificate -/

set_option warningAsError true

namespace ZFCCohenLevy.LevyAudit

open ZFCForcingHL


/-- The empty graph is functional on the empty domain, for any codomain. -/
theorem isFunc_empty_any {A : ZFSet.{u}} :
    ZFSet.IsFunc (∅ : ZFSet.{u}) A (∅ : ZFSet.{u}) := by
  constructor
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  · intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)

/-- Padding the empty condition from the empty domain is just the constant
empty-real graph on the target domain. -/
theorem levyPadGraph_empty_empty (D : ZFSet.{u}) :
    levyPadGraph (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) D =
      ZFSet.prod D ({∅} : ZFSet.{u}) := by
  apply ZFSet.ext
  intro z
  simp [levyPadGraph, ZFSet.mem_sdiff]

/-- The union of two predecessors of an internal `ω₁` is again a predecessor.
For ordinals, union is the larger of the two operands. -/
theorem union_mem_of_mem_internalOmega1 {M : ZFCTransModel.{u}} {w a b : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) (ha : a ∈ w) (hb : b ∈ w) : a ∪ b ∈ w := by
  have haord : ZFSet.IsOrdinal a := hw.ordinal.2.mem ha
  have hbord : ZFSet.IsOrdinal b := hw.ordinal.2.mem hb
  rcases haord.subset_total hbord with hab | hba
  · have heq : a ∪ b = b := by
      apply ZFSet.ext
      intro x
      simp only [ZFSet.mem_union]
      constructor
      · rintro (hx | hx)
        · exact hab hx
        · exact hx
      · exact Or.inr
    rwa [heq]
  · have heq : a ∪ b = a := by
      apply ZFSet.ext
      intro x
      simp only [ZFSet.mem_union]
      constructor
      · rintro (hx | hx)
        · exact hx
        · exact hba hx
      · exact Or.inl
    rwa [heq]

/-- On a countable ground model, the faithful internal sigma-closure theorem
cannot be strengthened to all metatheoretic sequences of conditions.  An
external enumeration of `w = ω₁^M` gives an increasing sequence of constant
conditions whose domains are cofinal in `w`; no condition bounds them all.

The sequence produced here cannot have its graph in `M`: if it did,
`levySigmaClosed` would contradict the final no-lower-bound conclusion. -/
theorem exists_external_levyChain_withoutLowerBound
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ∃ q : ℕ → ZFSet.{u},
      (∀ n, q n ∈ levyCondSet M hw.ordinal) ∧
      (∀ {m n : ℕ}, m ≤ n →
        (levyForcingPoset M hw).le (q n) (q m)) ∧
      ¬ ∃ p : ZFSet.{u}, p ∈ levyCondSet M hw.ordinal ∧
        ∀ n : ℕ, (levyForcingPoset M hw).le p (q n) := by
  have hsub : {x : ZFSet.{u} | x ∈ w} ⊆ M.carrier := by
    intro x hx
    exact M.transitive hw.ordinal.1 hx
  have hwcount : {x : ZFSet.{u} | x ∈ w}.Countable := Set.Countable.mono hsub hM
  have hwnonempty : {x : ZFSet.{u} | x ∈ w}.Nonempty := by
    exact ⟨∅, hw.omega_subset ZFSet.omega_zero⟩
  obtain ⟨e, he⟩ := hwcount.exists_eq_range hwnonempty
  have hew (n : ℕ) : e n ∈ w := by
    have h : e n ∈ Set.range e := ⟨n, rfl⟩
    rw [← he] at h
    exact h
  let S : ℕ → ZFSet.{u} := fun n => insert (e n) (e n)
  have hSw (n : ℕ) : S n ∈ w := by
    exact IsInternalOmega1.succ_mem M hw (hew n)
  let D : ℕ → ZFSet.{u} := fun n =>
    Nat.rec (S 0) (fun k ih => ih ∪ S (k + 1)) n
  have hDzero : D 0 = S 0 := rfl
  have hDsucc (n : ℕ) : D (n + 1) = D n ∪ S (n + 1) := rfl
  have hDw : ∀ n : ℕ, D n ∈ w := by
    intro n
    induction n with
    | zero =>
        rw [hDzero]
        exact hSw 0
    | succ n ih =>
        rw [show n + 1 = Nat.succ n from rfl, hDsucc]
        exact union_mem_of_mem_internalOmega1 hw ih (hSw (n + 1))
  have hDord (n : ℕ) : ZFSet.IsOrdinal (D n) := hw.ordinal.2.mem (hDw n)
  have hDstep (n : ℕ) : D n ⊆ D (n + 1) := by
    rw [hDsucc]
    intro x hx
    exact ZFSet.mem_union.mpr (Or.inl hx)
  have hDmono {m n : ℕ} (hmn : m ≤ n) : D m ⊆ D n := by
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ hx => hx
    | succ n hmn ih => exact fun _ hx => hDstep n (ih hx)
  have hSD (n : ℕ) : S n ⊆ D n := by
    cases n with
    | zero => rw [hDzero]
    | succ n =>
        rw [hDsucc]
        intro x hx
        exact ZFSet.mem_union.mpr (Or.inr hx)
  have heD (n : ℕ) : e n ∈ D n := by
    apply hSD n
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  let q : ℕ → ZFSet.{u} := fun n => levyPadGraph ∅ ∅ (D n)
  have hqeq (n : ℕ) : q n = ZFSet.prod (D n) ({∅} : ZFSet.{u}) := by
    exact levyPadGraph_empty_empty (D n)
  have hemptyP : (∅ : ZFSet.{u}) ∈ powersetOmegaObj M := by
    apply mem_powersetOmegaObj.mpr
    exact ⟨empty_mem M, fun _ hx => False.elim (ZFSet.notMem_empty _ hx)⟩
  have hqP (n : ℕ) : q n ∈ levyCondSet M hw.ordinal := by
    apply (mem_levyCondSet_iff M hw.ordinal).mpr
    refine ⟨?_, D n, hDw n, ?_⟩
    · exact levyPadGraph_mem M (empty_mem M) (empty_mem M)
        (M.transitive hw.ordinal.1 (hDw n))
    · exact isFunc_levyPadGraph (fun _ hx => False.elim (ZFSet.notMem_empty _ hx))
        isFunc_empty_any hemptyP
  have hqmono {m n : ℕ} (hmn : m ≤ n) : q m ⊆ q n := by
    rw [hqeq, hqeq]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hDmono hmn hx, hy⟩
  refine ⟨q, hqP, ?_, ?_⟩
  · intro m n hmn
    exact levyLe_of_subset (hqP n) (hqP m) (hqmono hmn)
  · rintro ⟨p, hp, hbound⟩
    obtain ⟨hpM, δ, hδw, hpfunc⟩ := (mem_levyCondSet_iff M hw.ordinal).mp hp
    have hδrange : δ ∈ Set.range e := by
      rw [← he]
      exact hδw
    obtain ⟨n, rfl⟩ := hδrange
    have hpairq : ZFSet.pair (e n) ∅ ∈ q n := by
      rw [hqeq]
      exact ZFSet.pair_mem_prod.mpr ⟨heD n, ZFSet.mem_singleton.mpr rfl⟩
    have hpairp : ZFSet.pair (e n) ∅ ∈ p := subset_of_levyLe (hbound n) hpairq
    have hself : e n ∈ e n := (ZFSet.pair_mem_prod.mp (hpfunc.1 hpairp)).1
    exact ZFSet.mem_irrefl (e n) hself

/-- Consequently, the graph of an externally cofinal chain is not an internal
sequence.  Thus `levySigmaClosed` gives no lower bound for it. -/
theorem exists_external_levyChain_graph_not_mem
    {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    {w : ZFSet.{u}} (hw : IsInternalOmega1 M w) :
    ∃ q : ℕ → ZFSet.{u},
      (∀ n, q n ∈ levyCondSet M hw.ordinal) ∧
      (∀ {m n : ℕ}, m ≤ n →
        (levyForcingPoset M hw).le (q n) (q m)) ∧
      ∀ s : ZFSet.{u}, s ∈ M.carrier →
        ZFSet.IsFunc ZFSet.omega (levyCondSet M hw.ordinal) s →
        (∀ n : ℕ, ZFSet.pair (natZ n) (q n) ∈ s) → False := by
  obtain ⟨q, hqP, hqdec, hno⟩ := exists_external_levyChain_withoutLowerBound hM hw
  refine ⟨q, hqP, hqdec, ?_⟩
  intro s hsM hs hsn
  have hval (n : ℕ) : funcVal s (natZ n) = q n := isFunc_funcVal_eq hs (hsn n)
  have hdec : LevyDecreasing M hw (s := s) := by
    intro m n hmn
    rw [hval n, hval m]
    exact hqdec hmn
  obtain ⟨p, hp, hbound⟩ := levySigmaClosed M hw s hsM hs hdec
  apply hno
  exact ⟨p, hp, fun n => hbound (hsn n)⟩

#print axioms exists_external_levyChain_withoutLowerBound
#print axioms exists_external_levyChain_graph_not_mem

end ZFCCohenLevy.LevyAudit


/-! ## Included independent audit certificate -/

set_option warningAsError true

namespace ZFCCohenLevy.LevyAudit

open ZFCForcingHL


/-- No new reals implies no new binary relations on `ω`, given an internal
pairing injection.  The proof takes the range of the pairing graph restricted
to the relation, then recovers the relation as the range of the inverse graph
restricted to that real code. -/
theorem mem_ground_of_noAddsReal_subset_omegaProd
    {M N : ZFCTransModel.{u}} (hsub : M.carrier ⊆ N.carrier)
    (hno : ¬ AddsReal M N) (F : ZFSet.{u})
    (hF : IsInternalInj M F (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega)
    {r : ZFSet.{u}} (hrN : r ∈ N.carrier)
    (hr : r ⊆ ZFSet.prod ZFSet.omega ZFSet.omega) : r ∈ M.carrier := by
  have hFN : IsInternalInj N F (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega :=
    ⟨⟨hsub hF.isInternalMap.1, hF.isInternalMap.2⟩, hF.2⟩
  let Fr : ZFSet.{u} := CohenLevy.restrictGraph N hFN.isInternalMap.1 hrN
  have hFrM : Fr ∈ N.carrier := CohenLevy.restrictGraph_mem N hFN.isInternalMap.1 hrN
  let code : ZFSet.{u} := CohenLevy.graphRange N hFrM N.omega_mem
  have hcodeN : code ∈ N.carrier := CohenLevy.graphRange_mem N hFrM N.omega_mem
  have pair_mem_Fr {x y : ZFSet.{u}} :
      ZFSet.pair x y ∈ Fr ↔ ZFSet.pair x y ∈ F ∧ x ∈ r := by
    exact CohenLevy.pair_mem_restrictGraph N hFN.isInternalMap.1 hrN
  have mem_code {y : ZFSet.{u}} :
      y ∈ code ↔ y ∈ ZFSet.omega ∧ ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ Fr := by
    exact CohenLevy.mem_graphRange N hFrM N.omega_mem
  have hcodeSub : code ⊆ ZFSet.omega := by
    intro y hy
    exact (mem_code.mp hy).1
  have hcodeM : code ∈ M.carrier := by
    by_contra hnew
    exact hno (addsReal_iff.mpr ⟨code, hcodeN, hcodeSub, hnew⟩)
  have hA : ZFSet.prod ZFSet.omega ZFSet.omega ∈ M.carrier :=
    CohenAdd.prod_mem M M.omega_mem M.omega_mem
  let inv : ZFSet.{u} := CHGraphs.inverseGraph F
    (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega
  have hinvM : inv ∈ M.carrier := by
    exact inverseGraph_mem M hF.isInternalMap.1 hA M.omega_mem
  let invRest : ZFSet.{u} := CohenLevy.restrictGraph M hinvM hcodeM
  have hinvRestM : invRest ∈ M.carrier := CohenLevy.restrictGraph_mem M hinvM hcodeM
  let recovered : ZFSet.{u} := CohenLevy.graphRange M hinvRestM hA
  have pair_mem_inv {y z : ZFSet.{u}} :
      ZFSet.pair y z ∈ inv ↔ y ∈ ZFSet.omega ∧
        z ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧ ZFSet.pair z y ∈ F := by
    exact CHGraphs.mem_inverseGraph
  have pair_mem_invRest {y z : ZFSet.{u}} :
      ZFSet.pair y z ∈ invRest ↔ ZFSet.pair y z ∈ inv ∧ y ∈ code := by
    exact CohenLevy.pair_mem_restrictGraph M hinvM hcodeM
  have mem_recovered {z : ZFSet.{u}} :
      z ∈ recovered ↔ z ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧
        ∃ y : ZFSet.{u}, ZFSet.pair y z ∈ invRest := by
    exact CohenLevy.mem_graphRange M hinvRestM hA
  have heq : recovered = r := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨hzA, y, hy⟩ := mem_recovered.mp hz
      obtain ⟨hyinv, hycode⟩ := pair_mem_invRest.mp hy
      obtain ⟨hyω, _hzA, hzF⟩ := pair_mem_inv.mp hyinv
      obtain ⟨_hyω, x, hxFr⟩ := mem_code.mp hycode
      obtain ⟨hxF, hxr⟩ := pair_mem_Fr.mp hxFr
      have hxA : x ∈ ZFSet.prod ZFSet.omega ZFSet.omega := hr hxr
      have hxz : x = z := hF.2 x hxA z hzA y hxF hzF
      simpa [hxz] using hxr
    · intro hzr
      have hzA : z ∈ ZFSet.prod ZFSet.omega ZFSet.omega := hr hzr
      obtain ⟨y, hzF, _⟩ := hF.isInternalMap.2.2 z hzA
      have hyω : y ∈ ZFSet.omega :=
        (ZFSet.pair_mem_prod.mp (hF.isInternalMap.2.1 hzF)).2
      have hyFr : ZFSet.pair z y ∈ Fr := pair_mem_Fr.mpr ⟨hzF, hzr⟩
      have hycode : y ∈ code := mem_code.mpr ⟨hyω, z, hyFr⟩
      have hyinv : ZFSet.pair y z ∈ inv := pair_mem_inv.mpr ⟨hyω, hzA, hzF⟩
      exact mem_recovered.mpr ⟨hzA, y, pair_mem_invRest.mpr ⟨hyinv, hycode⟩⟩
  have hrecM : recovered ∈ M.carrier := CohenLevy.graphRange_mem M hinvRestM hA
  rwa [heq] at hrecM

/-- The accepted internal max-lexicographic pairing specializes the preceding
coding theorem to the canonical `ω × ω ↪ ω`. -/
theorem mem_ground_of_noAddsReal_subset_omegaProd_canonical
    {M N : ZFCTransModel.{u}} (hsub : M.carrier ⊆ N.carrier)
    (hno : ¬ AddsReal M N) {r : ZFSet.{u}} (hrN : r ∈ N.carrier)
    (hr : r ⊆ ZFSet.prod ZFSet.omega ZFSet.omega) : r ∈ M.carrier := by
  obtain ⟨F, hF⟩ := OmegaPairing.internalInj_omegaProd M
  exact mem_ground_of_noAddsReal_subset_omegaProd hsub hno F hF hrN hr

#print axioms mem_ground_of_noAddsReal_subset_omegaProd
#print axioms mem_ground_of_noAddsReal_subset_omegaProd_canonical

end ZFCCohenLevy.LevyAudit


/-! ## Included independent audit certificate -/

set_option warningAsError true

namespace ZFCCohenLevy.CHSwitchAudit

open ZFCForcingHL


/-- Any genuine forcing extension of the full ambient model is definitionally
the same model, up to proof irrelevance of the ZFC closure fields. -/
theorem forcingExtends_full_eq {N : ZFCTransModel.{u}}
    (h : ForcingExtends fullZFCTransModel N) : N = fullZFCTransModel := by
  have hsub : fullZFCTransModel.carrier ⊆ N.carrier := h.carrier_subset
  have hc : N.carrier = fullZFCTransModel.carrier := by
    apply Set.Subset.antisymm
    · intro x _hx
      exact mem_fullZFCTransModel x
    · exact hsub
  cases N
  cases hc
  rfl

/-- Having both a CH and a non-CH forcing extension, at every model without a
countability restriction, is impossible.  The full model is the obstruction. -/
theorem not_global_CH_and_notCH_extensions :
    ¬ ∀ M : ZFCTransModel.{u},
      (∃ N : ZFCTransModel.{u}, ForcingExtends M N ∧ CH_internal N) ∧
      (∃ K : ZFCTransModel.{u}, ForcingExtends M K ∧ ¬ CH_internal K) := by
  intro h
  obtain ⟨⟨N, hN, hCH⟩, ⟨K, hK, hnotCH⟩⟩ := h fullZFCTransModel
  have hNe : N = fullZFCTransModel := forcingExtends_full_eq hN
  have hKe : K = fullZFCTransModel := forcingExtends_full_eq hK
  subst N
  subst K
  exact hnotCH hCH

#print axioms forcingExtends_full_eq
#print axioms not_global_CH_and_notCH_extensions

end ZFCCohenLevy.CHSwitchAudit


/-! ## Included independent audit certificate -/

set_option warningAsError true

namespace ZFCCohenLevy.CHSwitchAudit

open ZFCForcingHL


/-- A name extension of a countable ground model is countable: its carrier is
contained in the image of the ground carrier under name evaluation. -/
theorem mgCarrier_countable {M : ZFCTransModel.{u}} (hM : M.carrier.Countable)
    (ℙ : ForcingPoset M) (G : Set ZFSet.{u}) : (mgCarrier ℙ G).Countable := by
  have himage : (valG G '' M.carrier).Countable := hM.image (valG G)
  have hsub : mgCarrier ℙ G ⊆ valG G '' M.carrier := by
    rintro x ⟨τ, hτM, _hτN, rfl⟩
    exact ⟨τ, hτM, rfl⟩
  exact Set.Countable.mono hsub himage

/-- Countability propagates along the genuine forcing-extension relation.
This is the closure needed to formulate CH switchhood on countable CTMs as a
requirement at every accessible extension, not only at the initial model. -/
theorem forcingExtends_countable {M N : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (h : ForcingExtends M N) : N.carrier.Countable := by
  obtain ⟨ℙ, G, E, rfl⟩ := h
  exact mgCarrier_countable hM ℙ G

#print axioms mgCarrier_countable
#print axioms forcingExtends_countable

end ZFCCohenLevy.CHSwitchAudit


/-! ## Ordinal preservation under name evaluation and forcing extension -/


set_option warningAsError true

namespace ZFCCohenLevy.OrdinalPreservation

open ZFCForcingHL


/-- Name evaluation never increases von Neumann rank.  Neither genericity nor
being a hereditary name is needed for this ambient estimate. -/
theorem rank_valG_le (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :
    ZFSet.rank (valG G τ) ≤ ZFSet.rank τ := by
  induction τ using wf_rankLt.induction with
  | h τ ih =>
    apply ZFSet.rank_le_iff.mpr
    intro x hx
    obtain ⟨σ, _, hστ, _, rfl⟩ := mem_valG.mp hx
    exact (ih σ (rank_lt_of_pair_mem hστ)).trans_lt (rank_lt_of_pair_mem hστ)

/-- Every ordinal value of an internal name already belongs to the ground
carrier.  The internal cumulative hierarchy supplies an ordinal bound for the
rank of the name; the preceding estimate turns it into a bound for the value. -/
theorem ordinal_mem_ground {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} {x : ZFSet.{u}} (hx : x ∈ mgCarrier ℙ G)
    (hxord : ZFSet.IsOrdinal x) : x ∈ M.carrier := by
  obtain ⟨τ, hτM, _hτN, rfl⟩ := hx
  obtain ⟨δ, hδord, hlevel⟩ := RankHierarchy.exists_memLevel M ⟨τ, hτM⟩
  obtain ⟨f, hf, hτlevel⟩ := hlevel
  change τ ∈ RankHierarchy.levelValue M δ f at hτlevel
  have hτrank : ZFSet.rank τ < ZFSet.rank δ.1 :=
    ((RankHierarchy.mem_levelValue_rank_of_approx M hδord hf δ.1 δ.2 hδord
      (fun _ h => h) τ).mp hτlevel).2
  apply M.transitive δ.2
  exact (ZFSet.IsOrdinal.rank_lt_iff_mem hxord hδord).mp
    ((rank_valG_le G τ).trans_lt hτrank)

/-- A genuine forcing extension has exactly the ground model's ambient von
Neumann ordinals. -/
theorem forcingExtends_ordinal_mem_iff {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) {x : ZFSet.{u}} (hxord : ZFSet.IsOrdinal x) :
    x ∈ M.carrier ↔ x ∈ N.carrier := by
  obtain ⟨ℙ, G, E, rfl⟩ := h
  constructor
  · intro hx
    exact E.ext_toModel hx
  · intro hx
    exact ordinal_mem_ground hx hxord

/-- Packaged form of ordinal invariance, useful when translating the external
phrase “an extension with the same ordinals”. -/
def SameOrdinals (M N : ZFCTransModel.{u}) : Prop :=
  ∀ x : ZFSet.{u}, ZFSet.IsOrdinal x → (x ∈ M.carrier ↔ x ∈ N.carrier)

theorem forcingExtends_sameOrdinals {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) : SameOrdinals M N := by
  intro x hxord
  exact forcingExtends_ordinal_mem_iff h hxord

#print axioms rank_valG_le
#print axioms ordinal_mem_ground
#print axioms forcingExtends_ordinal_mem_iff
#print axioms forcingExtends_sameOrdinals

end ZFCCohenLevy.OrdinalPreservation



/-!
# The alternating Woodin recursion on binary finite strings

This file formalizes the combinatorial part of Theorem 4 of
arXiv:1511.01074. It does not assert non-amalgamation. The final theorems
expose all padding and marker equations needed by the decoding pass.
-/

set_option warningAsError true

namespace Woodin

abbrev Condition := List Bool

/-- Density for extension of finite binary strings. -/
def Dense (D : Set Condition) : Prop :=
  ∀ p : Condition, ∃ q : Condition, q ∈ D ∧ p <+: q

noncomputable def denseExt (D : Set Condition) (hD : Dense D) (p : Condition) : Condition :=
  Classical.choose (hD p)

theorem denseExt_mem (D : Set Condition) (hD : Dense D) (p : Condition) :
    denseExt D hD p ∈ D :=
  (Classical.choose_spec (hD p)).1

theorem prefix_denseExt (D : Set Condition) (hD : Dense D) (p : Condition) :
    p <+: denseExt D hD p :=
  (Classical.choose_spec (hD p)).2

theorem length_le_denseExt (D : Set Condition) (hD : Dense D) (p : Condition) :
    p.length ≤ (denseExt D hD p).length :=
  (prefix_denseExt D hD p).length_le

/-- Pad on the right with zeroes to length `n`; the intended hypothesis is
`p.length ≤ n`. -/
def pad (n : ℕ) (p : Condition) : Condition :=
  p ++ List.replicate (n - p.length) false

/-- After padding `p` to the length of `other`, write a one-marker and one bit. -/
def mark (other p : Condition) (b : Bool) : Condition :=
  pad other.length p ++ [true, b]

theorem length_pad {n : ℕ} {p : Condition} (hp : p.length ≤ n) :
    (pad n p).length = n := by
  simp [pad, hp]

theorem prefix_pad (n : ℕ) (p : Condition) : p <+: pad n p := by
  exact List.prefix_append _ _

theorem prefix_mark (other p : Condition) (b : Bool) : p <+: mark other p b := by
  exact (prefix_pad other.length p).trans (List.prefix_append _ _)

theorem length_mark {other p : Condition} {b : Bool} (hp : p.length ≤ other.length) :
    (mark other p b).length = other.length + 2 := by
  simp [mark, length_pad hp]

/-- Bit lookup with default zero outside the finite string. -/
def bitAt (p : Condition) (n : ℕ) : Bool := p[n]?.getD false

theorem bitAt_eq_of_prefix {p q : Condition} (h : p <+: q) {n : ℕ}
    (hn : n < p.length) : bitAt p n = bitAt q n := by
  unfold bitAt
  rw [List.getElem?_eq_getElem hn,
    List.getElem?_eq_getElem (lt_of_lt_of_le hn h.length_le), h.getElem hn]

theorem bitAt_mark_marker {other p : Condition} {b : Bool}
    (hp : p.length ≤ other.length) : bitAt (mark other p b) other.length = true := by
  simp [bitAt, mark, pad, List.getElem?_append, Nat.not_lt.mpr hp]

theorem bitAt_mark_bit {other p : Condition} {b : Bool}
    (hp : p.length ≤ other.length) : bitAt (mark other p b) (other.length + 1) = b := by
  have h₁ : ¬ other.length + 1 < p.length := by omega
  have h₂ : ¬ other.length + 1 - p.length < other.length - p.length := by omega
  have heq : other.length + 1 - p.length - (other.length - p.length) = 1 := by omega
  simp [bitAt, mark, pad, List.getElem?_append, h₁, h₂, heq]

theorem bitAt_mark_padding {other p : Condition} {b : Bool}
    (_hp : p.length ≤ other.length) {n : ℕ} (hpn : p.length ≤ n)
    (hn : n < other.length) : bitAt (mark other p b) n = false := by
  have hsub : n - p.length < other.length - p.length := Nat.sub_lt_sub_right hpn hn
  simp [bitAt, mark, pad, List.getElem?_append, Nat.not_lt.mpr hpn, hsub]

theorem bitAt_initialMark_zero {other : Condition} {b : Bool} {n : ℕ}
    (hn : n < other.length) : bitAt (mark other [] b) n = false := by
  exact bitAt_mark_padding (Nat.zero_le _) (Nat.zero_le _) hn

/-- The two finite conditions at each stage. -/
noncomputable def initialC (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n)) : Condition :=
  denseExt (D 0) (hD 0) []

noncomputable def initialD (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : Condition :=
  denseExt (D 0) (hD 0) (mark (initialC D hD) [] (z 0))

noncomputable def next (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) (s : Condition × Condition) : Condition × Condition :=
  let c := denseExt (D (n + 1)) (hD (n + 1))
    (mark s.2 s.1 (z (2 * n + 1)))
  let d := denseExt (D (n + 1)) (hD (n + 1))
    (mark c s.2 (z (2 * n + 2)))
  (c, d)

noncomputable def stages (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : ℕ → Condition × Condition
  | 0 => (initialC D hD, initialD D hD z)
  | n + 1 => next D hD z n (stages D hD z n)

noncomputable def C (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : Condition := (stages D hD z n).1

noncomputable def Dc (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : Condition := (stages D hD z n).2

@[simp] theorem stages_zero (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : stages D hD z 0 = (initialC D hD, initialD D hD z) := rfl

@[simp] theorem stages_succ (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) :
    stages D hD z (n + 1) = next D hD z n (stages D hD z n) := rfl

@[simp] theorem C_zero (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : C D hD z 0 = initialC D hD := rfl

@[simp] theorem Dc_zero (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : Dc D hD z 0 = initialD D hD z := rfl

@[simp] theorem C_succ (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) :
    C D hD z (n + 1) = denseExt (D (n + 1)) (hD (n + 1))
      (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1))) := rfl

@[simp] theorem Dc_succ (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) :
    Dc D hD z (n + 1) = denseExt (D (n + 1)) (hD (n + 1))
      (mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2))) := rfl

theorem C_mem (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : C D hD z n ∈ D n := by
  cases n <;> simp only [C_zero, C_succ, initialC, denseExt_mem]

theorem Dc_mem (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : Dc D hD z n ∈ D n := by
  cases n <;> simp only [Dc_zero, Dc_succ, initialD, denseExt_mem]

theorem C_prefix_succ (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : C D hD z n <+: C D hD z (n + 1) := by
  rw [C_succ]
  exact (prefix_mark _ _ _).trans (prefix_denseExt _ _ _)

theorem Dc_prefix_succ (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : Dc D hD z n <+: Dc D hD z (n + 1) := by
  rw [Dc_succ]
  exact (prefix_mark _ _ _).trans (prefix_denseExt _ _ _)

theorem prefix_of_le {s : ℕ → Condition} (hs : ∀ n, s n <+: s (n + 1))
    {a b : ℕ} (hab : a ≤ b) : s a <+: s b := by
  induction b generalizing a with
  | zero =>
      have ha : a = 0 := Nat.le_zero.mp hab
      subst a
      exact List.prefix_rfl
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with heq | hlt
      · subst a
        exact List.prefix_rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans (hs b)

theorem C_prefix_of_le (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) : C D hD z a <+: C D hD z b :=
  prefix_of_le (C_prefix_succ D hD z) hab

theorem Dc_prefix_of_le (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) : Dc D hD z a <+: Dc D hD z b :=
  prefix_of_le (Dc_prefix_succ D hD z) hab

theorem length_C_le_length_Dc (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : (C D hD z n).length ≤ (Dc D hD z n).length := by
  induction n with
  | zero =>
      have hmark : (mark (C D hD z 0) [] (z 0)).length = (C D hD z 0).length + 2 :=
        length_mark (Nat.zero_le _)
      have hle := length_le_denseExt (D 0) (hD 0) (mark (C D hD z 0) [] (z 0))
      change (C D hD z 0).length ≤ (denseExt (D 0) (hD 0)
        (mark (C D hD z 0) [] (z 0))).length
      omega
  | succ n ih =>
      have hcold : (C D hD z n).length ≤ (C D hD z (n + 1)).length :=
        (C_prefix_succ D hD z n).length_le
      have hdle : (Dc D hD z n).length ≤ (C D hD z (n + 1)).length := by
        have hmark := length_mark (other := Dc D hD z n) (p := C D hD z n)
          (b := z (2 * n + 1)) ih
        have hle := length_le_denseExt (D (n + 1)) (hD (n + 1))
          (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1)))
        rw [C_succ]
        omega
      have hmark := length_mark (other := C D hD z (n + 1)) (p := Dc D hD z n)
        (b := z (2 * n + 2)) hdle
      have hle := length_le_denseExt (D (n + 1)) (hD (n + 1))
        (mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2)))
      rw [Dc_succ]
      omega

theorem length_Dc_le_length_C_succ (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : (Dc D hD z n).length ≤ (C D hD z (n + 1)).length := by
  have hmark := length_mark (other := Dc D hD z n) (p := C D hD z n)
    (b := z (2 * n + 1)) (length_C_le_length_Dc D hD z n)
  have hle := length_le_denseExt (D (n + 1)) (hD (n + 1))
    (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1)))
  rw [C_succ]
  omega

theorem two_mul_le_length_C (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : 2 * n ≤ (C D hD z n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hd : 2 * n ≤ (Dc D hD z n).length :=
        ih.trans (length_C_le_length_Dc D hD z n)
      have hmark := length_mark (other := Dc D hD z n) (p := C D hD z n)
        (b := z (2 * n + 1)) (length_C_le_length_Dc D hD z n)
      have hle := length_le_denseExt (D (n + 1)) (hD (n + 1))
        (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1)))
      rw [C_succ]
      omega

theorem two_mul_le_length_Dc (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : 2 * n ≤ (Dc D hD z n).length :=
  (two_mul_le_length_C D hD z n).trans (length_C_le_length_Dc D hD z n)

/-- The union reals are read at stage `n+1`; the growth and prefix lemmas make
the choice of that stage irrelevant. -/
noncomputable def realC (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : Bool := bitAt (C D hD z (n + 1)) n

noncomputable def realD (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : Bool := bitAt (Dc D hD z (n + 1)) n

theorem realC_eq_bitAt (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (s n : ℕ) (hn : n < (C D hD z s).length) :
    realC D hD z n = bitAt (C D hD z s) n := by
  unfold realC
  rcases le_total s (n + 1) with h | h
  · exact (bitAt_eq_of_prefix (C_prefix_of_le D hD z h) hn).symm
  · have hn' : n < (C D hD z (n + 1)).length := by
      have hg := two_mul_le_length_C D hD z (n + 1)
      omega
    exact bitAt_eq_of_prefix (C_prefix_of_le D hD z h) hn'

theorem realD_eq_bitAt (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (s n : ℕ) (hn : n < (Dc D hD z s).length) :
    realD D hD z n = bitAt (Dc D hD z s) n := by
  unfold realD
  rcases le_total s (n + 1) with h | h
  · exact (bitAt_eq_of_prefix (Dc_prefix_of_le D hD z h) hn).symm
  · have hn' : n < (Dc D hD z (n + 1)).length := by
      have hg := two_mul_le_length_Dc D hD z (n + 1)
      omega
    exact bitAt_eq_of_prefix (Dc_prefix_of_le D hD z h) hn'

/-- At stage zero the first real records the length of `C 0` and bit `z 0`. -/
theorem realD_initial_marker (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : realD D hD z (C D hD z 0).length = true := by
  have hpre : mark (C D hD z 0) [] (z 0) <+: Dc D hD z 0 := prefix_denseExt _ _ _
  have hlen : (mark (C D hD z 0) [] (z 0)).length = (C D hD z 0).length + 2 :=
    length_mark (Nat.zero_le _)
  have hk : (C D hD z 0).length < (mark (C D hD z 0) [] (z 0)).length := by omega
  rw [realD_eq_bitAt D hD z 0 _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_marker (Nat.zero_le _)]

theorem realD_initial_bit (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : realD D hD z ((C D hD z 0).length + 1) = z 0 := by
  have hpre : mark (C D hD z 0) [] (z 0) <+: Dc D hD z 0 := prefix_denseExt _ _ _
  have hlen : (mark (C D hD z 0) [] (z 0)).length = (C D hD z 0).length + 2 :=
    length_mark (Nat.zero_le _)
  have hk : (C D hD z 0).length + 1 < (mark (C D hD z 0) [] (z 0)).length := by omega
  rw [realD_eq_bitAt D hD z 0 _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_bit (Nat.zero_le _)]

theorem realD_initial_padding (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) {n : ℕ} (hn : n < (C D hD z 0).length) :
    realD D hD z n = false := by
  have hpre : mark (C D hD z 0) [] (z 0) <+: Dc D hD z 0 := prefix_denseExt _ _ _
  have hlen : (mark (C D hD z 0) [] (z 0)).length = (C D hD z 0).length + 2 :=
    length_mark (Nat.zero_le _)
  have hk : n < (mark (C D hD z 0) [] (z 0)).length := by omega
  rw [realD_eq_bitAt D hD z 0 _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_initialMark_zero hn]

/-- At every successor stage, the marker and payload in `C` are visible in the
union real. -/
theorem realC_succ_marker (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : realC D hD z (Dc D hD z n).length = true := by
  have hp := length_C_le_length_Dc D hD z n
  have hpre : mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1)) <+: C D hD z (n + 1) :=
    prefix_denseExt _ _ _
  have hlen := length_mark (other := Dc D hD z n) (p := C D hD z n)
    (b := z (2 * n + 1)) hp
  have hk : (Dc D hD z n).length <
      (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1))).length := by omega
  rw [realC_eq_bitAt D hD z (n + 1) _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_marker hp]

theorem realC_succ_bit (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : realC D hD z ((Dc D hD z n).length + 1) = z (2 * n + 1) := by
  have hp := length_C_le_length_Dc D hD z n
  have hpre : mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1)) <+: C D hD z (n + 1) :=
    prefix_denseExt _ _ _
  have hlen := length_mark (other := Dc D hD z n) (p := C D hD z n)
    (b := z (2 * n + 1)) hp
  have hk : (Dc D hD z n).length + 1 <
      (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1))).length := by omega
  rw [realC_eq_bitAt D hD z (n + 1) _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_bit hp]

theorem realC_succ_padding (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) {k : ℕ} (hck : (C D hD z n).length ≤ k)
    (hkd : k < (Dc D hD z n).length) : realC D hD z k = false := by
  have hp := length_C_le_length_Dc D hD z n
  have hpre : mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1)) <+: C D hD z (n + 1) :=
    prefix_denseExt _ _ _
  have hlen := length_mark (other := Dc D hD z n) (p := C D hD z n)
    (b := z (2 * n + 1)) hp
  have hk : k < (mark (Dc D hD z n) (C D hD z n) (z (2 * n + 1))).length := by omega
  rw [realC_eq_bitAt D hD z (n + 1) _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_padding hp hck hkd]

/-- The corresponding marker, payload and padding equations in `D`. -/
theorem realD_succ_marker (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : realD D hD z (C D hD z (n + 1)).length = true := by
  have hp := length_Dc_le_length_C_succ D hD z n
  have hpre : mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2)) <+: Dc D hD z (n + 1) :=
    prefix_denseExt _ _ _
  have hlen := length_mark (other := C D hD z (n + 1)) (p := Dc D hD z n)
    (b := z (2 * n + 2)) hp
  have hk : (C D hD z (n + 1)).length <
      (mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2))).length := by omega
  rw [realD_eq_bitAt D hD z (n + 1) _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_marker hp]

theorem realD_succ_bit (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : realD D hD z ((C D hD z (n + 1)).length + 1) = z (2 * n + 2) := by
  have hp := length_Dc_le_length_C_succ D hD z n
  have hpre : mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2)) <+: Dc D hD z (n + 1) :=
    prefix_denseExt _ _ _
  have hlen := length_mark (other := C D hD z (n + 1)) (p := Dc D hD z n)
    (b := z (2 * n + 2)) hp
  have hk : (C D hD z (n + 1)).length + 1 <
      (mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2))).length := by omega
  rw [realD_eq_bitAt D hD z (n + 1) _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_bit hp]

theorem realD_succ_padding (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) {k : ℕ} (hdk : (Dc D hD z n).length ≤ k)
    (hkc : k < (C D hD z (n + 1)).length) : realD D hD z k = false := by
  have hp := length_Dc_le_length_C_succ D hD z n
  have hpre : mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2)) <+: Dc D hD z (n + 1) :=
    prefix_denseExt _ _ _
  have hlen := length_mark (other := C D hD z (n + 1)) (p := Dc D hD z n)
    (b := z (2 * n + 2)) hp
  have hk : k < (mark (C D hD z (n + 1)) (Dc D hD z n) (z (2 * n + 2))).length := by omega
  rw [realD_eq_bitAt D hD z (n + 1) _ (lt_of_lt_of_le hk hpre.length_le),
    ← bitAt_eq_of_prefix hpre hk, bitAt_mark_padding hp hdk hkc]

/-! ## Decoding by the first one after the current offset -/

/-- The first position at or after `start` where `x` is one; the default zero
is used only when no such position exists. -/
noncomputable def firstOne (x : ℕ → Bool) (start : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, start ≤ k ∧ x k = true then Nat.find h else 0

theorem firstOne_eq {x : ℕ → Bool} {start m : ℕ}
    (hex : ∃ k, start ≤ k ∧ x k = true) (hstart : start ≤ m) (hxm : x m = true)
    (hzero : ∀ k, start ≤ k → k < m → x k = false) : firstOne x start = m := by
  unfold firstOne
  rw [dif_pos hex]
  apply (Nat.find_eq_iff hex).mpr
  refine ⟨⟨hstart, hxm⟩, ?_⟩
  intro k hk hpk
  have hf := hzero k hpk.1 hk
  rw [hpk.2] at hf
  contradiction

/-- The alternating sequence of marker positions reconstructed from two reals.
The first component is the next length on the `C` side, the second on the `D`
side. -/
noncomputable def decodeLengths (c d : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (firstOne d 0, firstOne c (firstOne d 0))
  | n + 1 =>
      let prev := decodeLengths c d n
      let lc := firstOne d prev.2
      (lc, firstOne c lc)

noncomputable def decodeC (c d : ℕ → Bool) (n : ℕ) : ℕ := (decodeLengths c d n).1
noncomputable def decodeD (c d : ℕ → Bool) (n : ℕ) : ℕ := (decodeLengths c d n).2

@[simp] theorem decodeC_zero (c d : ℕ → Bool) : decodeC c d 0 = firstOne d 0 := rfl
@[simp] theorem decodeD_zero (c d : ℕ → Bool) :
    decodeD c d 0 = firstOne c (firstOne d 0) := rfl
@[simp] theorem decodeC_succ (c d : ℕ → Bool) (n : ℕ) :
    decodeC c d (n + 1) = firstOne d (decodeD c d n) := rfl
@[simp] theorem decodeD_succ (c d : ℕ → Bool) (n : ℕ) :
    decodeD c d (n + 1) = firstOne c (decodeC c d (n + 1)) := rfl

/-- The decoded marker positions are exactly the lengths in the construction. -/
theorem decodeLengths_eq (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) :
    decodeC (realC D hD z) (realD D hD z) n = (C D hD z n).length ∧
      decodeD (realC D hD z) (realD D hD z) n = (Dc D hD z n).length := by
  induction n with
  | zero =>
      have hC : decodeC (realC D hD z) (realD D hD z) 0 = (C D hD z 0).length := by
        rw [decodeC_zero]
        apply firstOne_eq (m := (C D hD z 0).length)
        · exact ⟨(C D hD z 0).length, Nat.zero_le _, realD_initial_marker D hD z⟩
        · exact Nat.zero_le _
        · exact realD_initial_marker D hD z
        · intro k _hk0 hk
          exact realD_initial_padding D hD z hk
      refine ⟨hC, ?_⟩
      rw [decodeD_zero, ← decodeC_zero (realC D hD z) (realD D hD z), hC]
      apply firstOne_eq (m := (Dc D hD z 0).length)
      · exact ⟨(Dc D hD z 0).length, length_C_le_length_Dc D hD z 0,
          realC_succ_marker D hD z 0⟩
      · exact length_C_le_length_Dc D hD z 0
      · exact realC_succ_marker D hD z 0
      · intro k hck hk
        exact realC_succ_padding D hD z 0 hck hk
  | succ n ih =>
      have hC : decodeC (realC D hD z) (realD D hD z) (n + 1) =
          (C D hD z (n + 1)).length := by
        rw [decodeC_succ, ih.2]
        apply firstOne_eq (m := (C D hD z (n + 1)).length)
        · exact ⟨(C D hD z (n + 1)).length, length_Dc_le_length_C_succ D hD z n,
            realD_succ_marker D hD z n⟩
        · exact length_Dc_le_length_C_succ D hD z n
        · exact realD_succ_marker D hD z n
        · intro k hdk hk
          exact realD_succ_padding D hD z n hdk hk
      refine ⟨hC, ?_⟩
      rw [decodeD_succ, hC]
      apply firstOne_eq (m := (Dc D hD z (n + 1)).length)
      · exact ⟨(Dc D hD z (n + 1)).length, length_C_le_length_Dc D hD z (n + 1),
          realC_succ_marker D hD z (n + 1)⟩
      · exact length_C_le_length_Dc D hD z (n + 1)
      · exact realC_succ_marker D hD z (n + 1)
      · intro k hck hk
        exact realC_succ_padding D hD z (n + 1) hck hk

theorem decodeC_length (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) :
    decodeC (realC D hD z) (realD D hD z) n = (C D hD z n).length :=
  (decodeLengths_eq D hD z n).1

theorem decodeD_length (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) :
    decodeD (realC D hD z) (realD D hD z) n = (Dc D hD z n).length :=
  (decodeLengths_eq D hD z n).2

noncomputable def decodedZero (c d : ℕ → Bool) : Bool := d (decodeC c d 0 + 1)
noncomputable def decodedOdd (c d : ℕ → Bool) (n : ℕ) : Bool := c (decodeD c d n + 1)
noncomputable def decodedEven (c d : ℕ → Bool) (n : ℕ) : Bool := d (decodeC c d (n + 1) + 1)

/-- The three cases cover every input bit: `0`, `2n+1`, and `2n+2`. -/
theorem decodedZero_eq (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : decodedZero (realC D hD z) (realD D hD z) = z 0 := by
  unfold decodedZero
  rw [decodeC_length D hD z 0]
  exact realD_initial_bit D hD z

theorem decodedOdd_eq (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : decodedOdd (realC D hD z) (realD D hD z) n = z (2 * n + 1) := by
  unfold decodedOdd
  rw [decodeD_length D hD z n]
  exact realC_succ_bit D hD z n

theorem decodedEven_eq (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) (n : ℕ) : decodedEven (realC D hD z) (realD D hD z) n = z (2 * n + 2) := by
  unfold decodedEven
  rw [decodeC_length D hD z (n + 1)]
  exact realD_succ_bit D hD z n

#print axioms Woodin.C_mem
#print axioms Woodin.Dc_mem
#print axioms Woodin.decodeC_length
#print axioms Woodin.decodeD_length
#print axioms Woodin.decodedZero_eq
#print axioms Woodin.decodedOdd_eq
#print axioms Woodin.decodedEven_eq

end Woodin


namespace Woodin.Cohen

open ZFCForcingHL
open ZFCForcingHL.CohenAdd


/-- A binary string as a total finite graph on an initial segment of `ω`. -/
noncomputable def condition (l : Condition) : ZFSet.{u} :=
  ZFSet.range (fun i : Fin l.length =>
    ZFSet.pair (natZ i.1) (boolZ (l.get i)))

theorem mem_condition {l : Condition} {z : ZFSet.{u}} :
    z ∈ condition l ↔ ∃ i : Fin l.length,
      ZFSet.pair (natZ i.1) (boolZ (l.get i)) = z := by
  exact ZFSet.mem_range

theorem entry_mem_condition (l : Condition) (i : Fin l.length) :
    ZFSet.pair (natZ i.1) (boolZ (l.get i)) ∈ condition l :=
  mem_condition.mpr ⟨i, rfl⟩

theorem condition_isFunc (l : Condition) :
    ZFSet.IsFunc (natZ l.length) cohenTwo (condition l) := by
  constructor
  · intro z hz
    obtain ⟨i, rfl⟩ := mem_condition.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_natZ_iff.mpr i.2, boolZ_mem_cohenTwo _⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_natZ_iff.mp hx
    let i : Fin l.length := ⟨k, hk⟩
    refine ⟨boolZ (l.get i), entry_mem_condition l i, ?_⟩
    intro y hy
    obtain ⟨j, hj⟩ := mem_condition.mp hy
    have hpair := ZFSet.pair_inj.mp hj
    have hjk : j.1 = k := natZ_injective hpair.1
    have hji : j = i := Fin.ext hjk
    subst j
    exact hpair.2.symm

theorem condition_finiteGraph (l : Condition) :
    IsFinitePartialGraph ZFSet.omega (condition.{u} l) where
  subset_prod z hz := by
    have hz' := (condition_isFunc l).1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz'
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_subset_omega l.length hx, hy⟩
  finite := by
    let f : Fin l.length → ZFSet.{u} := fun i =>
      ZFSet.pair (natZ i.1) (boolZ (l.get i))
    have heq : {z | z ∈ condition l} = Set.range f := by
      ext z
      exact mem_condition
    have hf := Set.finite_range f
    rw [← heq] at hf
    exact hf
  functional _ _ _ h₁ h₂ := isFunc_value_unique (condition_isFunc l) h₁ h₂

theorem condition_mem (l : Condition) : condition.{u} l ∈ cohenAddCondSet ZFSet.omega :=
  mem_cohenAddCondSet.mpr (condition_finiteGraph l)

theorem condition_subset_of_prefix {p q : Condition} (h : p <+: q) :
    condition.{u} p ⊆ condition q := by
  intro z hz
  obtain ⟨i, rfl⟩ := mem_condition.mp hz
  let j : Fin q.length := ⟨i.1, lt_of_lt_of_le i.2 h.length_le⟩
  apply mem_condition.mpr
  refine ⟨j, ?_⟩
  have hget : p.get i = q.get j := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact h.getElem i.2
  simp only [j, hget]

theorem prefix_of_condition_subset {p q : Condition}
    (h : condition.{u} p ⊆ condition q) : p <+: q := by
  rw [List.prefix_iff_getElem]
  have hlen : p.length ≤ q.length := by
    by_contra hn
    have hq : q.length < p.length := Nat.lt_of_not_ge hn
    let i : Fin p.length := ⟨q.length, hq⟩
    have he := h (entry_mem_condition p i)
    obtain ⟨j, hj⟩ := mem_condition.mp he
    have hfirst := (ZFSet.pair_inj.mp hj).1
    have hji : j.1 = q.length := natZ_injective hfirst
    have hjlt := j.2
    omega
  refine ⟨hlen, ?_⟩
  intro i hi
  let ip : Fin p.length := ⟨i, hi⟩
  have he := h (entry_mem_condition p ip)
  obtain ⟨j, hj⟩ := mem_condition.mp he
  have hp := ZFSet.pair_inj.mp hj
  have hji : j.1 = i := natZ_injective hp.1
  have hb : q.get j = p.get ip := boolZ_injective hp.2
  have hb' : q[j.1] = p[i] := by simpa only [List.get_eq_getElem, ip] using hb
  change p[i] = q[i]
  subst i
  exact hb'.symm

/-- Every finite partial graph on `ω × 2` is contained in a condition whose
 domain is an initial segment. -/
theorem exists_condition_superset {q : ZFSet.{u}}
    (hq : IsFinitePartialGraph ZFSet.omega q) : ∃ l : Condition, q ⊆ condition.{u} l := by
  classical
  let support : Set ℕ := {n | ∃ b : Bool, ZFSet.pair (natZ n) (boolZ b) ∈ q}
  have hfin : support.Finite := by
    have hpre : (natZ ⁻¹' GraphDomain q).Finite :=
      (graphDomain_finite hq.finite).preimage natZ_injective.injOn
    apply hpre.subset
    intro n hn
    obtain ⟨b, hb⟩ := hn
    exact ⟨boolZ b, hb⟩
  obtain ⟨m, hm⟩ := hfin.exists_le
  let l : Condition := List.ofFn (fun i : Fin (m + 1) => graphValue q (natZ i.1))
  refine ⟨l, ?_⟩
  intro z hz
  have hzprod := hq.subset_prod hz
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hzprod
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hx
  obtain ⟨b, rfl⟩ := mem_cohenTwo_iff.mp hy
  have hns : n ∈ support := ⟨b, hz⟩
  have hn : n < m + 1 := by have hle := hm n hns; omega
  let i : Fin l.length := ⟨n, by simp only [l, List.length_ofFn]; exact hn⟩
  apply mem_condition.mpr
  refine ⟨i, ?_⟩
  have hv : graphValue q (natZ n) = b := graphValue_eq hq hz
  simp only [i, l, List.get_eq_getElem, List.getElem_ofFn, hv]

#print axioms Woodin.Cohen.condition_isFunc
#print axioms Woodin.Cohen.condition_finiteGraph
#print axioms Woodin.Cohen.condition_subset_of_prefix
#print axioms Woodin.Cohen.prefix_of_condition_subset
#print axioms Woodin.Cohen.exists_condition_superset

end Woodin.Cohen


namespace Woodin.Cohen

open ZFCForcingHL
open ZFCForcingHL.CohenAdd


variable {M : ZFCTransModel.{u}}

/-- The fully internal concrete poset `Add(ω,1)` already available in the
canonical module. -/
noncomputable abbrev omegaPoset (M : ZFCTransModel.{u}) : ForcingPoset M :=
  cohenAddForcingPoset M M.omega_mem

/-- An internal dense subset of the concrete poset. -/
def DenseSet (M : ZFCTransModel.{u}) : Type (u + 1) :=
  {A : ZFSet.{u} // A ∈ M.carrier ∧ IsDenseIn (omegaPoset M) A}

/-- On list conditions, meet the upward closure of the `n`-th dense set. -/
def listDense (A : ℕ → DenseSet M) (n : ℕ) : Set Condition :=
  {l | ∃ q : ZFSet.{u}, q ∈ (A n).1 ∧ q ⊆ condition l}

theorem listDense_dense (A : ℕ → DenseSet M) (n : ℕ) : Dense (listDense A n) := by
  intro p
  have hp : condition.{u} p ∈ (omegaPoset M).P := condition_mem p
  obtain ⟨q, hqP, hqA, hle⟩ := (A n).2.2 (condition.{u} p) hp
  have hpq : condition.{u} p ⊆ q := subset_of_cohenAddLe hle
  obtain ⟨l, hql⟩ := exists_condition_superset (mem_cohenAddCondSet.mp hqP)
  refine ⟨l, ⟨q, hqA, hql⟩, ?_⟩
  exact prefix_of_condition_subset (hpq.trans hql)

/-- The upward filter generated by the `C` chain. -/
def filterC (A : ℕ → DenseSet M) (z : ℕ → Bool) : Set ZFSet.{u} :=
  {q | q ∈ cohenAddCondSet ZFSet.omega ∧ ∃ n : ℕ,
    q ⊆ condition.{u} (Woodin.C (listDense A) (listDense_dense A) z n)}

/-- The upward filter generated by the `D` chain. -/
def filterD (A : ℕ → DenseSet M) (z : ℕ → Bool) : Set ZFSet.{u} :=
  {q | q ∈ cohenAddCondSet ZFSet.omega ∧ ∃ n : ℕ,
    q ⊆ condition.{u} (Woodin.Dc (listDense A) (listDense_dense A) z n)}

theorem filterC_isFilter (A : ℕ → DenseSet M) (z : ℕ → Bool) :
    IsFilter (omegaPoset M) (filterC A z) where
  one_mem := by
    refine ⟨(omegaPoset M).one_mem, 0, ?_⟩
    exact ZFSet.empty_subset _
  subset _ hq := hq.1
  upward := by
    intro p q hp hq hpq
    obtain ⟨hpP, n, hn⟩ := hp
    exact ⟨hq, n, (subset_of_cohenAddLe hpq).trans hn⟩
  compatible := by
    intro p q hp hq
    obtain ⟨hpP, n, hn⟩ := hp
    obtain ⟨hqP, m, hm⟩ := hq
    let k := max n m
    let r := condition.{u} (Woodin.C (listDense A) (listDense_dense A) z k)
    have hrP : r ∈ cohenAddCondSet ZFSet.omega := condition_mem _
    have hnk : condition.{u} (Woodin.C (listDense A) (listDense_dense A) z n) ⊆ r := by
      apply condition_subset_of_prefix
      exact Woodin.C_prefix_of_le _ _ _ (Nat.le_max_left n m)
    have hmk : condition.{u} (Woodin.C (listDense A) (listDense_dense A) z m) ⊆ r := by
      apply condition_subset_of_prefix
      exact Woodin.C_prefix_of_le _ _ _ (Nat.le_max_right n m)
    refine ⟨r, ⟨hrP, k, Set.Subset.rfl⟩, ?_, ?_⟩
    · exact cohenAddLe_of_subset hrP hpP (hn.trans hnk)
    · exact cohenAddLe_of_subset hrP hqP (hm.trans hmk)

theorem filterD_isFilter (A : ℕ → DenseSet M) (z : ℕ → Bool) :
    IsFilter (omegaPoset M) (filterD A z) where
  one_mem := by
    refine ⟨(omegaPoset M).one_mem, 0, ?_⟩
    exact ZFSet.empty_subset _
  subset _ hq := hq.1
  upward := by
    intro p q hp hq hpq
    obtain ⟨hpP, n, hn⟩ := hp
    exact ⟨hq, n, (subset_of_cohenAddLe hpq).trans hn⟩
  compatible := by
    intro p q hp hq
    obtain ⟨hpP, n, hn⟩ := hp
    obtain ⟨hqP, m, hm⟩ := hq
    let k := max n m
    let r := condition.{u} (Woodin.Dc (listDense A) (listDense_dense A) z k)
    have hrP : r ∈ cohenAddCondSet ZFSet.omega := condition_mem _
    have hnk : condition.{u} (Woodin.Dc (listDense A) (listDense_dense A) z n) ⊆ r := by
      apply condition_subset_of_prefix
      exact Woodin.Dc_prefix_of_le _ _ _ (Nat.le_max_left n m)
    have hmk : condition.{u} (Woodin.Dc (listDense A) (listDense_dense A) z m) ⊆ r := by
      apply condition_subset_of_prefix
      exact Woodin.Dc_prefix_of_le _ _ _ (Nat.le_max_right n m)
    refine ⟨r, ⟨hrP, k, Set.Subset.rfl⟩, ?_, ?_⟩
    · exact cohenAddLe_of_subset hrP hpP (hn.trans hnk)
    · exact cohenAddLe_of_subset hrP hqP (hm.trans hmk)

theorem conditionC_mem_filterC (A : ℕ → DenseSet M) (z : ℕ → Bool) (n : ℕ) :
    condition.{u} (Woodin.C (listDense A) (listDense_dense A) z n) ∈ filterC A z :=
  ⟨condition_mem _, n, Set.Subset.rfl⟩

theorem conditionD_mem_filterD (A : ℕ → DenseSet M) (z : ℕ → Bool) (n : ℕ) :
    condition.{u} (Woodin.Dc (listDense A) (listDense_dense A) z n) ∈ filterD A z :=
  ⟨condition_mem _, n, Set.Subset.rfl⟩

theorem filterC_generic (A : ℕ → DenseSet M) (hA : Function.Surjective A)
    (z : ℕ → Bool) : IsMGenericFilter (omegaPoset M) (filterC A z) := by
  let F := filterC_isFilter A z
  refine ⟨F.one_mem, F.subset, F.upward, F.compatible, ?_⟩
  intro B hBM hB
  obtain ⟨n, hn⟩ := hA ⟨B, hBM, hB⟩
  obtain ⟨q, hqA, hqsub⟩ := Woodin.C_mem (listDense A) (listDense_dense A) z n
  have hBA : (A n).1 = B := congrArg Subtype.val hn
  have hqB : q ∈ B := by rwa [← hBA]
  have hqP : q ∈ cohenAddCondSet ZFSet.omega := by
    apply mem_cohenAddCondSet.mpr
    exact (condition_finiteGraph _).of_subset hqsub
  exact ⟨q, hqB, hqP, n, hqsub⟩

theorem filterD_generic (A : ℕ → DenseSet M) (hA : Function.Surjective A)
    (z : ℕ → Bool) : IsMGenericFilter (omegaPoset M) (filterD A z) := by
  let F := filterD_isFilter A z
  refine ⟨F.one_mem, F.subset, F.upward, F.compatible, ?_⟩
  intro B hBM hB
  obtain ⟨n, hn⟩ := hA ⟨B, hBM, hB⟩
  obtain ⟨q, hqA, hqsub⟩ := Woodin.Dc_mem (listDense A) (listDense_dense A) z n
  have hBA : (A n).1 = B := congrArg Subtype.val hn
  have hqB : q ∈ B := by rwa [← hBA]
  have hqP : q ∈ cohenAddCondSet ZFSet.omega := by
    apply mem_cohenAddCondSet.mpr
    exact (condition_finiteGraph _).of_subset hqsub
  exact ⟨q, hqB, hqP, n, hqsub⟩

/-- Direct Cohen bits are fixed by any condition in the filter. -/
theorem cohenReal_eq_of_mem_add {G : Set ZFSet.{u}}
    (hG : IsFilter (omegaPoset M) G) {p : ZFSet.{u}} (hp : p ∈ G)
    {n : ℕ} {b : Bool} (h : ZFSet.pair (natZ n) (boolZ b) ∈ p) :
    cohenReal.{u} G n = b := by
  classical
  cases b with
  | false =>
      have hnot : ¬ ∃ q : ZFSet.{u}, q ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ q := by
        rintro ⟨q, hqG, hq⟩
        obtain ⟨r, hrG, hlep, hleq⟩ := hG.compatible hp hqG
        have h₁ : ZFSet.pair (natZ n) (boolZ false) ∈ r :=
          (subset_of_cohenAddLe hlep) h
        have h₂ : ZFSet.pair (natZ n) (boolZ true) ∈ r :=
          (subset_of_cohenAddLe hleq) hq
        have hr : IsFinitePartialGraph ZFSet.omega r :=
          mem_cohenAddCondSet.mp (hG.subset hrG)
        have heq := hr.functional _ _ _ h₁ h₂
        have : false = true := boolZ_injective heq
        exact Bool.noConfusion this
      unfold cohenReal
      rw [if_neg hnot]
  | true =>
      unfold cohenReal
      rw [if_pos ⟨p, hp, h⟩]

theorem bitAt_entry_mem_condition (l : Condition) {n : ℕ} (hn : n < l.length) :
    ZFSet.pair (natZ n) (boolZ (bitAt l n)) ∈ condition.{u} l := by
  let i : Fin l.length := ⟨n, hn⟩
  have he := entry_mem_condition l i
  have hb : bitAt l n = l.get i := by
    simp [bitAt, List.getElem?_eq_getElem hn, List.get_eq_getElem, i]
  rwa [hb]

theorem cohenReal_filterC (A : ℕ → DenseSet M) (z : ℕ → Bool) :
    cohenReal.{u} (filterC A z) = Woodin.realC (listDense A) (listDense_dense A) z := by
  funext n
  have hn : n < (Woodin.C (listDense A) (listDense_dense A) z (n + 1)).length := by
    have hg := Woodin.two_mul_le_length_C (listDense A) (listDense_dense A) z (n + 1)
    omega
  exact cohenReal_eq_of_mem_add (filterC_isFilter A z)
    (conditionC_mem_filterC A z (n + 1)) (bitAt_entry_mem_condition _ hn)

theorem cohenReal_filterD (A : ℕ → DenseSet M) (z : ℕ → Bool) :
    cohenReal.{u} (filterD A z) = Woodin.realD (listDense A) (listDense_dense A) z := by
  funext n
  have hn : n < (Woodin.Dc (listDense A) (listDense_dense A) z (n + 1)).length := by
    have hg := Woodin.two_mul_le_length_Dc (listDense A) (listDense_dense A) z (n + 1)
    omega
  exact cohenReal_eq_of_mem_add (filterD_isFilter A z)
    (conditionD_mem_filterD A z (n + 1)) (bitAt_entry_mem_condition _ hn)

/-- Effective Woodin pair over every countable transitive ZFC carrier.  The
returned dense enumeration makes all coding and decoding theorems of
`WoodinCore` directly applicable to the two generic filters. -/
theorem exists_woodin_cohen_generic_pair {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (z : ℕ → Bool) :
    ∃ (A : ℕ → DenseSet M) (G H : Set ZFSet.{u}),
      IsMGenericFilter (omegaPoset M) G ∧ IsMGenericFilter (omegaPoset M) H ∧
      cohenReal.{u} G = Woodin.realC (listDense A) (listDense_dense A) z ∧
      cohenReal.{u} H = Woodin.realD (listDense A) (listDense_dense A) z := by
  let _ : Countable M.carrier := hM.to_subtype
  let _ : Countable (DenseSet M) := Function.Injective.countable
    (f := fun D : DenseSet M => (⟨D.1, D.2.1⟩ : M.carrier))
    (fun x y h => Subtype.ext (congrArg (fun z : M.carrier => z.1) h))
  let D0 : DenseSet M := ⟨cohenAddCondSet ZFSet.omega,
    (omegaPoset M).P_mem, fun q hq => ⟨q, hq, hq, (omegaPoset M).le_refl hq⟩⟩
  let _ : Nonempty (DenseSet M) := ⟨D0⟩
  obtain ⟨A, hA⟩ := exists_surjective_nat (DenseSet M)
  exact ⟨A, filterC A z, filterD A z, filterC_generic A hA z,
    filterD_generic A hA z, cohenReal_filterC A z, cohenReal_filterD A z⟩

#print axioms Woodin.Cohen.listDense_dense
#print axioms Woodin.Cohen.filterC_isFilter
#print axioms Woodin.Cohen.filterD_isFilter
#print axioms Woodin.Cohen.filterC_generic
#print axioms Woodin.Cohen.filterD_generic
#print axioms Woodin.Cohen.cohenReal_filterC
#print axioms Woodin.Cohen.cohenReal_filterD
#print axioms Woodin.Cohen.exists_woodin_cohen_generic_pair

end Woodin.Cohen


namespace Woodin.Cohen

open FirstOrder
open ZFCForcingHL
open ZFCForcingHL.CohenAdd
open ZFCCohenLevy.Coordinates


variable {M : ZFCTransModel.{u}}

/-- The real read directly from an internal filter object. -/
noncomputable def directRealSet (g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun n => ∃ p : ZFSet.{u}, p ∈ g ∧
    ZFSet.pair n (boolZ true) ∈ p) ZFSet.omega

@[simp] theorem mem_directRealSet {g n : ZFSet.{u}} :
    n ∈ directRealSet g ↔ n ∈ ZFSet.omega ∧ ∃ p : ZFSet.{u}, p ∈ g ∧
      ZFSet.pair n (boolZ true) ∈ p := ZFSet.mem_sep

/-- Parameters are the filter object and the Boolean value `true`; the bounded
variables are a natural `n` and a condition `p`. -/
def directRealMemberBody : setLanguage.BoundedFormula (Fin 2) 2 :=
  SetFormula.mem (SetFormula.bvar 1) (SetFormula.param 0) ⊓
    Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 1) (SetFormula.bvar 1)

def directRealMemberFormula : setLanguage.BoundedFormula (Fin 2) 1 :=
  directRealMemberBody.ex

theorem unaryRealize_directRealMemberFormula {C : Set ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 2 → C) (n : C) :
    UnaryRealize C directRealMemberFormula params n ↔
      ∃ p : C, p.1 ∈ (params 0).1 ∧
        ZFSet.pair n.1 (params 1).1 ∈ p.1 := by
  let _ := carrierStructure C
  change (directRealMemberFormula.Realize params ![n] ↔ _)
  simp [directRealMemberFormula, directRealMemberBody,
    FirstOrder.Language.BoundedFormula.realize_ex,
    Architecture.realize_pairMem htrans hpair]

/-- Membership of the direct Cohen real needs only the filter object. -/
theorem directRealSet_mem {N : ZFCTransModel.{u}} {g : ZFSet.{u}}
    (hg : g ∈ N.carrier) : directRealSet g ∈ N.carrier := by
  have htrue : boolZ.{u} true ∈ N.carrier :=
    N.transitive N.omega_mem (natZ_mem_omega 1)
  let params : Fin 2 → N.carrier := ![⟨g, hg⟩, ⟨boolZ true, htrue⟩]
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize N.omega_mem _
    directRealMemberFormula params
  intro n _hn
  rw [unaryRealize_directRealMemberFormula N.transitive N.pair_mem]
  constructor
  · rintro ⟨p, hpg, hbit⟩
    exact ⟨p.1, by simpa [params] using hpg, by simpa [params] using hbit⟩
  · rintro ⟨p, hpg, hbit⟩
    have hp : p ∈ N.carrier := N.transitive hg hpg
    exact ⟨⟨p, hp⟩, by simpa [params] using hpg, by simpa [params] using hbit⟩

/-- The internal direct real agrees with the external Boolean real. -/
theorem directRealSet_filterObject_eq {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter (omegaPoset M) G) :
    directRealSet (filterObject (omegaPoset M) G) = boolReal.{u} (cohenReal G) := by
  classical
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hzω, p, hpg, hpbit⟩ := mem_directRealSet.mp hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hzω
    apply (natZ_mem_boolReal _ _).mpr
    unfold cohenReal
    rw [if_pos]
    exact ⟨p, (mem_filterObject_iff _ hG.one_mem).mp hpg |>.2, hpbit⟩
  · intro hz
    obtain ⟨n, hn, rfl⟩ := mem_realSet.mp hz
    have hc : cohenReal.{u} G n = true := hn
    have hex : ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p := by
      by_contra h
      rw [cohenReal, if_neg h] at hc
      exact Bool.noConfusion hc
    obtain ⟨p, hpG, hpbit⟩ := hex
    apply mem_directRealSet.mpr
    refine ⟨natZ_mem_omega n, p, ?_, hpbit⟩
    exact (mem_filterObject_iff _ hG.one_mem).mpr ⟨hG.subset hpG, hpG⟩

/-- Each Cohen real belongs to its packaged name extension. -/
theorem boolReal_cohenReal_mem_extension {G : Set ZFSet.{u}}
    (E : PNameGenericExtension (omegaPoset M) G) :
    boolReal.{u} (cohenReal G) ∈ E.toZFCTransModel.carrier := by
  rw [← directRealSet_filterObject_eq E.generic]
  exact directRealSet_mem E.gName_mem_model

/-- The decoded zero bit for the actual generic filters. -/
theorem decodedZero_filters (A : ℕ → DenseSet M) (z : ℕ → Bool) :
    decodedZero (cohenReal.{u} (filterC A z)) (cohenReal (filterD A z)) = z 0 := by
  rw [cohenReal_filterC, cohenReal_filterD]
  exact decodedZero_eq (listDense A) (listDense_dense A) z

/-- The decoded odd bits for the actual generic filters. -/
theorem decodedOdd_filters (A : ℕ → DenseSet M) (z : ℕ → Bool) (n : ℕ) :
    decodedOdd (cohenReal.{u} (filterC A z)) (cohenReal (filterD A z)) n = z (2 * n + 1) := by
  rw [cohenReal_filterC, cohenReal_filterD]
  exact decodedOdd_eq (listDense A) (listDense_dense A) z n

/-- The decoded even nonzero bits for the actual generic filters. -/
theorem decodedEven_filters (A : ℕ → DenseSet M) (z : ℕ → Bool) (n : ℕ) :
    decodedEven (cohenReal.{u} (filterC A z)) (cohenReal (filterD A z)) n = z (2 * n + 2) := by
  rw [cohenReal_filterC, cohenReal_filterD]
  exact decodedEven_eq (listDense A) (listDense_dense A) z n

/-- Two genuine forcing extensions carrying the two coded Cohen generics. -/
theorem exists_woodin_cohen_extensions {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (z : ℕ → Bool) :
    ∃ (A : ℕ → DenseSet M) (G H : Set ZFSet.{u}) (N K : ZFCTransModel.{u}),
      IsMGenericFilter (omegaPoset M) G ∧ IsMGenericFilter (omegaPoset M) H ∧
      cohenReal.{u} G = Woodin.realC (listDense A) (listDense_dense A) z ∧
      cohenReal.{u} H = Woodin.realD (listDense A) (listDense_dense A) z ∧
      ForcingExtends M N ∧ ForcingExtends M K ∧
      boolReal.{u} (cohenReal G) ∈ N.carrier ∧ boolReal.{u} (cohenReal H) ∈ K.carrier := by
  obtain ⟨A, G, H, hG, hH, hc, hd⟩ := exists_woodin_cohen_generic_pair hM z
  let EC := ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M (omegaPoset M)) hG
  let ED := ChoiceAssembly.pNameGenericExtension
    (ZFCCohenLevy.UnboundedRecursion.nameClosed M (omegaPoset M)) hH
  exact ⟨A, G, H, EC.toZFCTransModel, ED.toZFCTransModel, hG, hH, hc, hd,
    ⟨omegaPoset M, G, EC, rfl⟩, ⟨omegaPoset M, H, ED, rfl⟩,
    boolReal_cohenReal_mem_extension EC, boolReal_cohenReal_mem_extension ED⟩

#print axioms Woodin.Cohen.directRealSet_mem
#print axioms Woodin.Cohen.directRealSet_filterObject_eq
#print axioms Woodin.Cohen.boolReal_cohenReal_mem_extension
#print axioms Woodin.Cohen.decodedZero_filters
#print axioms Woodin.Cohen.decodedOdd_filters
#print axioms Woodin.Cohen.decodedEven_filters
#print axioms Woodin.Cohen.exists_woodin_cohen_extensions

end Woodin.Cohen


namespace Woodin

/-- A single Boolean stream assembled from the zero, odd, and positive even
cases of the decoder. -/
noncomputable def decodedReal (c d : ℕ → Bool) (n : ℕ) : Bool :=
  if n = 0 then decodedZero c d
  else if n % 2 = 1 then decodedOdd c d (n / 2)
  else decodedEven c d (n / 2 - 1)

@[simp] theorem decodedReal_zero (c d : ℕ → Bool) : decodedReal c d 0 = decodedZero c d := by
  simp [decodedReal]

theorem decodedReal_odd (c d : ℕ → Bool) (n : ℕ) :
    decodedReal c d (2 * n + 1) = decodedOdd c d n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [decodedReal, hmod, hdiv]

theorem decodedReal_even (c d : ℕ → Bool) (n : ℕ) :
    decodedReal c d (2 * n + 2) = decodedEven c d n := by
  have hmod : (2 * n + 2) % 2 = 0 := by omega
  have hdiv : (2 * n + 2) / 2 = n + 1 := by omega
  simp [decodedReal, hmod, hdiv]

/-- The decoder recovers the complete forbidden stream, pointwise. -/
theorem decodedReal_eq (D : ℕ → Set Condition) (hD : ∀ n, Dense (D n))
    (z : ℕ → Bool) : decodedReal (realC D hD z) (realD D hD z) = z := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · cases k with
    | zero => simp [decodedReal_zero, decodedZero_eq D hD z]
    | succ k =>
        have heq : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [heq, decodedReal_even]
        exact decodedEven_eq D hD z k
  · rw [decodedReal_odd]
    exact decodedOdd_eq D hD z k

#print axioms Woodin.decodedReal_eq

end Woodin

namespace Woodin.Cohen

open ZFCForcingHL


variable {M : ZFCTransModel.{u}}

/-- The full stream recovered from the two actual Cohen-generic filters. -/
theorem decodedReal_filters (A : ℕ → DenseSet M) (z : ℕ → Bool) :
    decodedReal (cohenReal.{u} (filterC A z)) (cohenReal (filterD A z)) = z := by
  rw [cohenReal_filterC, cohenReal_filterD]
  exact decodedReal_eq (listDense A) (listDense_dense A) z

#print axioms Woodin.Cohen.decodedReal_filters

end Woodin.Cohen


/-! ## Internal decoding of the two Cohen reals -/

namespace Woodin.Internal

set_option maxHeartbeats 800000

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy


/-- `y` is the first member of the real `r` at or after `s`, or the empty
set when no such position exists.  The order disjunction is ordinal `≤`. -/
def FirstOneOn (C : Set ZFSet.{u}) (r s y : ZFSet.{u}) : Prop :=
  (y ∈ r ∧ (s = y ∨ s ∈ y) ∧
      ∀ k : C, k.1 ∈ y → (s = k.1 ∨ s ∈ k.1) → k.1 ∉ r) ∨
    (EmptyOn C y ∧ ∀ k : C, k.1 ∈ r → ¬ (s = k.1 ∨ s ∈ k.1))

/-- A previous value carried by an immediate predecessor in the graph. -/
def PrevValueOn (C : Set ZFSet.{u}) (R f x p : ZFSet.{u}) : Prop :=
  ∃ m : C, ZFSet.pair m.1 x ∈ R ∧ ZFSet.pair m.1 p ∈ f

/-- The uniquely determined previous value, if there is one. -/
def UniquePrevOn (C : Set ZFSet.{u}) (R B f x p : ZFSet.{u}) : Prop :=
  p ∈ B ∧ PrevValueOn C R f x p ∧
    ∀ q : C, q.1 ∈ B → PrevValueOn C R f x q.1 → q.1 = p

/-- Use the unique previous value, and the zero pair when there is no unique
previous value.  This remains total and single-valued on arbitrary graphs. -/
def DecodeBaseOn (C : Set ZFSet.{u}) (R B p₀ f x p : ZFSet.{u}) : Prop :=
  p ∈ B ∧ (UniquePrevOn C R B f x p ∨
    ((¬ ∃ q : C, UniquePrevOn C R B f x q.1) ∧ p = p₀))

/-- Compute the next pair of marker positions from a pair of earlier ones. -/
def DecodeGoodOn (C : Set ZFSet.{u}) (c d p y : ZFSet.{u}) : Prop :=
  ∃ pc pd lc ld : C, p = ZFSet.pair pc.1 pd.1 ∧
    FirstOneOn C d pd.1 lc.1 ∧ FirstOneOn C c lc.1 ld.1 ∧
    y = ZFSet.pair lc.1 ld.1

/-- One step of the internal decoder recursion. -/
def DecodeStepOn (C : Set ZFSet.{u}) (R B p₀ c d f x y : ZFSet.{u}) : Prop :=
  ∃ p : C, DecodeBaseOn C R B p₀ f x p.1 ∧ DecodeGoodOn C c d p.1 y

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Bounded form of `FirstOneOn`. -/
def firstOneAt {α : Type} {n : ℕ} (r s y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (mem y r ⊓ (eq s y ⊔ mem s y) ⊓
      (((mem (newVar n) (lift y) ⊓
          (eq (lift s) (newVar n) ⊔ mem (lift s) (newVar n))).imp
        (mem (newVar n) (lift r)).not)).all) ⊔
    (ZFCCohenLevy.SetFormula.emptyAt y ⊓
      (((mem (newVar n) (lift r) ⊓
          (eq (lift s) (newVar n) ⊔ mem (lift s) (newVar n))).imp ⊥)).all)

/-- A uniquely determined previous value. -/
def uniquePrevAt {α : Type} {n : ℕ} (R B f x p : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem p B ⊓ ZFCCohenLevy.LevyNoNewReals.SetFormula.prevRawAt R f x p ⊓
    (((mem (newVar n) (lift B) ⊓
        ZFCCohenLevy.LevyNoNewReals.SetFormula.prevRawAt
          (lift R) (lift f) (lift x) (newVar n)).imp
      (eq (newVar n) (lift p))).all)

/-- Unique-previous-value step with a zero-pair default. -/
def decodeBaseAt {α : Type} {n : ℕ} (R B p₀ f x p : Term α n) :
    setLanguage.BoundedFormula α n :=
  mem p B ⊓ (uniquePrevAt R B f x p ⊔
    (((uniquePrevAt (lift R) (lift B) (lift f) (lift x) (newVar n)).ex).not ⊓
      eq p p₀))

/-- Two, three and four successive bounded-variable lifts. -/
def lift2 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 2) := lift (lift t)
def lift3 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 3) := lift (lift2 t)
def lift4 {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 4) := lift (lift3 t)

/-- The two alternating first-one calculations and the output pair. -/
def decodeGoodAt {α : Type} {n : ℕ} (c d p y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (isKPair (lift4 p) (lift3 (newVar n)) (lift2 (newVar (n + 1))) ⊓
    firstOneAt (lift4 d) (lift2 (newVar (n + 1))) (lift (newVar (n + 2))) ⊓
    firstOneAt (lift4 c) (lift (newVar (n + 2))) (newVar (n + 3)) ⊓
    isKPair (lift4 y) (lift (newVar (n + 2))) (newVar (n + 3))).ex.ex.ex.ex

/-- Existential previous pair followed by the decoder calculation. -/
def decodeCandidateAt {α : Type} {n : ℕ}
    (R B p₀ c d f x y : Term α n) : setLanguage.BoundedFormula α n :=
  (decodeBaseAt (lift R) (lift B) (lift p₀) (lift f) (lift x) (newVar n) ⊓
    decodeGoodAt (lift c) (lift d) (newVar n) (lift y)).ex

/-- Static parameters are `c,d,B,p₀,R`; distinguished variables are `x,f,y`. -/
def decodeStepFormula : setLanguage.BoundedFormula (Fin 5 ⊕ Fin 3) 0 :=
  decodeCandidateAt
    (param (Sum.inl 4)) (param (Sum.inl 2)) (param (Sum.inl 3))
    (param (Sum.inl 0)) (param (Sum.inl 1))
    (param (Sum.inr 1)) (param (Sum.inr 0)) (param (Sum.inr 2))

end SetFormula

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

 theorem realize_firstOneAt
    (_htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (r s y : Term α n) :
    (SetFormula.firstOneAt r s y).Realize v xs ↔
      FirstOneOn C (r.realize (Sum.elim v xs)).1
        (s.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.firstOneAt, FirstOneOn,
    ZFCCohenLevy.realize_emptyAt, Subtype.ext_iff]
  aesop

 theorem realize_uniquePrevAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R B f x p : Term α n) :
    (SetFormula.uniquePrevAt R B f x p).Realize v xs ↔
      UniquePrevOn C (R.realize (Sum.elim v xs)).1
        (B.realize (Sum.elim v xs)).1 (f.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (p.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.uniquePrevAt, UniquePrevOn, PrevValueOn,
    ZFCCohenLevy.LevyNoNewReals.realize_prevRawAt htrans hpair,
    Subtype.ext_iff]
  aesop

 theorem realize_decodeBaseAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R B p₀ f x p : Term α n) :
    (SetFormula.decodeBaseAt R B p₀ f x p).Realize v xs ↔
      DecodeBaseOn C (R.realize (Sum.elim v xs)).1
        (B.realize (Sum.elim v xs)).1 (p₀.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (p.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.decodeBaseAt, DecodeBaseOn,
    realize_uniquePrevAt htrans hpair, Subtype.ext_iff]

 theorem realize_decodeGoodAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (c d p y : Term α n) :
    (SetFormula.decodeGoodAt c d p y).Realize v xs ↔
      DecodeGoodOn C (c.realize (Sum.elim v xs)).1
        (d.realize (Sum.elim v xs)).1 (p.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.decodeGoodAt, DecodeGoodOn, SetFormula.lift2,
    SetFormula.lift3, SetFormula.lift4, realize_firstOneAt htrans,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair]
  aesop

 theorem realize_decodeCandidateAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R B p₀ c d f x y : Term α n) :
    (SetFormula.decodeCandidateAt R B p₀ c d f x y).Realize v xs ↔
      DecodeStepOn C (R.realize (Sum.elim v xs)).1
        (B.realize (Sum.elim v xs)).1 (p₀.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (d.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.decodeCandidateAt, DecodeStepOn,
    realize_decodeBaseAt htrans hpair, realize_decodeGoodAt htrans hpair]

end Semantics

 theorem stepRealize_decodeStepFormula (M : ZFCTransModel.{u})
    (π : Fin 5 → M.carrier) (x f y : M.carrier) :
    InternalRecursion.StepRealize M.carrier SetFormula.decodeStepFormula π x f y ↔
      DecodeStepOn M.carrier (π 4).1 (π 2).1 (π 3).1 (π 0).1 (π 1).1
        f.1 x.1 y.1 := by
  let _ := carrierStructure M.carrier
  simp [InternalRecursion.StepRealize, SetFormula.decodeStepFormula,
    realize_decodeCandidateAt M.transitive M.pair_mem]

/-- Non-strict order on standard finite ordinals. -/
theorem natZ_eq_or_mem_iff_le {a b : ℕ} :
    (natZ.{u} a = natZ b ∨ natZ a ∈ natZ b) ↔ a ≤ b := by
  constructor
  · rintro (h | h)
    · exact Nat.le_of_eq (natZ_injective h)
    · exact Nat.le_of_lt (natZ_mem_natZ_iff.mp h)
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (natZ_mem_natZ_iff.mpr h)

/-- The bounded internal predicate computes exactly the external decoder's
first-one function, including its zero default. -/
theorem firstOneOn_boolReal_iff (M : ZFCTransModel.{u})
    (x : ℕ → Bool) (start : ℕ) (y : M.carrier) :
    FirstOneOn M.carrier (boolReal.{u} x) (natZ start) y.1 ↔
      ∃ m : ℕ, y.1 = natZ m ∧ Woodin.firstOne x start = m := by
  classical
  constructor
  · intro h
    rcases h with ⟨hyreal, hstart, hmin⟩ | ⟨hyempty, hnone⟩
    · obtain ⟨m, hxm, hym⟩ := mem_realSet.mp hyreal
      rw [hym] at hstart hmin
      refine ⟨m, hym, ?_⟩
      apply Woodin.firstOne_eq (x := x) (start := start) (m := m)
      · exact ⟨m, natZ_eq_or_mem_iff_le.mp hstart, hxm⟩
      · exact natZ_eq_or_mem_iff_le.mp hstart
      · exact hxm
      · intro k hsk hkm
        cases hxk : x k with
        | false => rfl
        | true =>
            exfalso
            let kc : M.carrier := ⟨natZ k, CohenLevy.natZ_mem_carrier M k⟩
            exact hmin kc (natZ_mem_natZ_iff.mpr hkm)
              (natZ_eq_or_mem_iff_le.mpr hsk)
              ((natZ_mem_boolReal x k).mpr hxk)
    · have hy0 : y.1 = (∅ : ZFSet.{u}) := by
        apply ZFSet.ext
        intro z
        constructor
        · intro hz
          exact False.elim (hyempty ⟨z, M.transitive y.2 hz⟩ hz)
        · intro hz
          exact False.elim (ZFSet.notMem_empty z hz)
      refine ⟨0, by simpa [natZ_zero] using hy0, ?_⟩
      have hno : ¬ ∃ k, start ≤ k ∧ x k = true := by
        rintro ⟨k, hsk, hxk⟩
        let kc : M.carrier := ⟨natZ k, CohenLevy.natZ_mem_carrier M k⟩
        exact hnone kc ((natZ_mem_boolReal x k).mpr hxk)
          (natZ_eq_or_mem_iff_le.mpr hsk)
      unfold Woodin.firstOne
      rw [dif_neg hno]
  · rintro ⟨m, hym, hm⟩
    rw [hym]
    by_cases hex : ∃ k, start ≤ k ∧ x k = true
    · have hm' : Nat.find hex = m := by
        unfold Woodin.firstOne at hm
        rw [dif_pos hex] at hm
        exact hm
      rw [← hm']
      left
      refine ⟨(natZ_mem_boolReal x _).mpr (Nat.find_spec hex).2,
        natZ_eq_or_mem_iff_le.mpr (Nat.find_spec hex).1, ?_⟩
      intro k hkN hsk hkreal
      obtain ⟨j, hj, hkj⟩ := mem_natZ_iff.mp hkN
      apply Nat.find_min hex hj
      constructor
      · apply natZ_eq_or_mem_iff_le.mp
        simpa [hkj] using hsk
      · apply (natZ_mem_boolReal x j).mp
        simpa [hkj] using hkreal
    · have hm0 : m = 0 := by
        unfold Woodin.firstOne at hm
        rw [dif_neg hex] at hm
        exact hm.symm
      rw [hm0]
      right
      constructor
      · intro z hz
        have hz0 : z.1 ∈ (∅ : ZFSet.{u}) := by
          rw [← natZ_zero]
          exact hz
        exact ZFSet.notMem_empty z.1 hz0
      · intro k hkreal horder
        obtain ⟨j, hxj, hkj⟩ := mem_realSet.mp hkreal
        apply hex
        refine ⟨j, ?_, hxj⟩
        apply natZ_eq_or_mem_iff_le.mp
        simpa [hkj] using horder

#print axioms Woodin.Internal.firstOneOn_boolReal_iff

/-- The decoder calculation on a standard pair is exactly the external
alternating `firstOne` recursion step. -/
theorem decodeGoodOn_boolReal_iff (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) (a b : ℕ) (y : M.carrier) :
    DecodeGoodOn M.carrier (boolReal.{u} c) (boolReal d)
      (ZFSet.pair (natZ a) (natZ b)) y.1 ↔
      y.1 = ZFSet.pair (natZ (Woodin.firstOne d b))
        (natZ (Woodin.firstOne c (Woodin.firstOne d b))) := by
  constructor
  · rintro ⟨pc, pd, lc, ld, hp, hdc, hcd, hy⟩
    obtain ⟨ha, hb⟩ := ZFSet.pair_inj.mp hp
    have hb' : pd.1 = natZ b := hb.symm
    rw [hb'] at hdc
    obtain ⟨m, hlcm, hdm⟩ := (firstOneOn_boolReal_iff M d b lc).mp hdc
    rw [hlcm, ← hdm] at hcd
    obtain ⟨n, hldn, hcn⟩ :=
      (firstOneOn_boolReal_iff M c (Woodin.firstOne d b) ld).mp hcd
    rw [hlcm, hldn, ← hdm, ← hcn] at hy
    exact hy
  · intro hy
    let lc : M.carrier := ⟨natZ (Woodin.firstOne d b),
      CohenLevy.natZ_mem_carrier M _⟩
    let ld : M.carrier := ⟨natZ (Woodin.firstOne c (Woodin.firstOne d b)),
      CohenLevy.natZ_mem_carrier M _⟩
    refine ⟨⟨natZ a, CohenLevy.natZ_mem_carrier M a⟩,
      ⟨natZ b, CohenLevy.natZ_mem_carrier M b⟩, lc, ld, rfl, ?_, ?_, ?_⟩
    · exact (firstOneOn_boolReal_iff M d b lc).mpr
        ⟨Woodin.firstOne d b, rfl, rfl⟩
    · exact (firstOneOn_boolReal_iff M c (Woodin.firstOne d b) ld).mpr
        ⟨Woodin.firstOne c (Woodin.firstOne d b), rfl, rfl⟩
    · exact hy

/-- The unique-previous/default base is unique on every graph. -/
theorem decodeBaseOn_unique {C : Set ZFSet.{u}}
    {R B p₀ f x : ZFSet.{u}} {p q : C}
    (hp : DecodeBaseOn C R B p₀ f x p.1)
    (hq : DecodeBaseOn C R B p₀ f x q.1) : p.1 = q.1 := by
  rcases hp.2 with hu | ⟨hn, hp₀⟩ <;>
    rcases hq.2 with hv | ⟨hn', hq₀⟩
  · exact (hu.2.2 q hv.1 hv.2.1).symm
  · exact False.elim (hn' ⟨p, hu⟩)
  · exact False.elim (hn ⟨q, hv⟩)
  · exact hp₀.trans hq₀.symm

/-- Previous values depend only on the graph at actual predecessors. -/
theorem uniquePrevOn_congr {C : Set ZFSet.{u}}
    {R B f g x p : ZFSet.{u}}
    (hBC : ∀ {z : ZFSet.{u}}, z ∈ B → z ∈ C)
    (hfg : ∀ w v : C, ZFSet.pair w.1 x ∈ R →
      (ZFSet.pair w.1 v.1 ∈ f ↔ ZFSet.pair w.1 v.1 ∈ g)) :
    UniquePrevOn C R B f x p ↔ UniquePrevOn C R B g x p := by
  have hprev (q : C) : PrevValueOn C R f x q.1 ↔ PrevValueOn C R g x q.1 := by
    constructor <;> rintro ⟨m, hm, hmq⟩
    · exact ⟨m, hm, (hfg m q hm).mp hmq⟩
    · exact ⟨m, hm, (hfg m q hm).mpr hmq⟩
  constructor
  · rintro ⟨hpB, hp, hmin⟩
    have hpC : p ∈ C := hBC hpB
    have hp' : PrevValueOn C R g x p := by
      obtain ⟨m, hm, hmp⟩ := hp
      exact ⟨m, hm, (hfg m ⟨p, hpC⟩ hm).mp hmp⟩
    refine ⟨hpB, hp', ?_⟩
    intro q hqB hq
    exact hmin q hqB ((hprev q).mpr hq)
  · rintro ⟨hpB, hp, hmin⟩
    have hpC : p ∈ C := hBC hpB
    have hp' : PrevValueOn C R f x p := by
      obtain ⟨m, hm, hmp⟩ := hp
      exact ⟨m, hm, (hfg m ⟨p, hpC⟩ hm).mpr hmp⟩
    refine ⟨hpB, hp', ?_⟩
    intro q hqB hq
    exact hmin q hqB ((hprev q).mp hq)

 theorem decodeBaseOn_congr {C : Set ZFSet.{u}}
    {R B p₀ f g x p : ZFSet.{u}}
    (hBC : ∀ {z : ZFSet.{u}}, z ∈ B → z ∈ C)
    (hfg : ∀ w v : C, ZFSet.pair w.1 x ∈ R →
      (ZFSet.pair w.1 v.1 ∈ f ↔ ZFSet.pair w.1 v.1 ∈ g)) :
    DecodeBaseOn C R B p₀ f x p ↔ DecodeBaseOn C R B p₀ g x p := by
  simp only [DecodeBaseOn, uniquePrevOn_congr hBC hfg]

 theorem decodeStepOn_congr {C : Set ZFSet.{u}}
    {R B p₀ c d f g x y : ZFSet.{u}}
    (hBC : ∀ {z : ZFSet.{u}}, z ∈ B → z ∈ C)
    (hfg : ∀ w v : C, ZFSet.pair w.1 x ∈ R →
      (ZFSet.pair w.1 v.1 ∈ f ↔ ZFSet.pair w.1 v.1 ∈ g)) :
    DecodeStepOn C R B p₀ c d f x y ↔ DecodeStepOn C R B p₀ c d g x y := by
  constructor <;> rintro ⟨p, hb, hg⟩
  · exact ⟨p, (decodeBaseOn_congr hBC hfg).mp hb, hg⟩
  · exact ⟨p, (decodeBaseOn_congr hBC hfg).mpr hb, hg⟩

 theorem decodeStep_extensional (M : ZFCTransModel.{u})
    (c d B p₀ R : M.carrier) :
    InternalRecursion.StepExtensional M SetFormula.decodeStepFormula
      ![c, d, B, p₀, R] R := by
  intro x f g y hfg
  rw [stepRealize_decodeStepFormula, stepRealize_decodeStepFormula]
  exact decodeStepOn_congr (fun hz => M.transitive B.2 hz) hfg

 theorem decodeStep_unique (M : ZFCTransModel.{u}) (c d : ℕ → Bool)
    (hcM : boolReal.{u} c ∈ M.carrier) (hdM : boolReal d ∈ M.carrier)
    (B p₀ R : M.carrier)
    (hB : B.1 = internalProd M M.omega_mem M.omega_mem) :
    InternalRecursion.StepUnique M SetFormula.decodeStepFormula
      ![⟨boolReal c, hcM⟩, ⟨boolReal d, hdM⟩, B, p₀, R] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_decodeStepFormula] at hy hz
  change DecodeStepOn M.carrier R.1 B.1 p₀.1 (boolReal c) (boolReal d)
    f.1 x.1 y.1 at hy
  change DecodeStepOn M.carrier R.1 B.1 p₀.1 (boolReal c) (boolReal d)
    f.1 x.1 z.1 at hz
  obtain ⟨p, hpb, hpy⟩ := hy
  obtain ⟨q, hqb, hqz⟩ := hz
  have hpq : p = q := Subtype.ext (decodeBaseOn_unique hpb hqb)
  subst q
  have hpProd : p.1 ∈ ZFSet.prod ZFSet.omega ZFSet.omega := by
    apply (mem_internalProd M M.omega_mem M.omega_mem).mp
    rw [← hB]
    exact hpb.1
  obtain ⟨a, ha, b, hb, hp⟩ := ZFSet.mem_prod.mp hpProd
  obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha
  obtain ⟨b, rfl⟩ := mem_omega_iff.mp hb
  rw [hp] at hpy hqz
  apply Subtype.ext
  have hy' := (decodeGoodOn_boolReal_iff M c d a b y).mp hpy
  have hz' := (decodeGoodOn_boolReal_iff M c d a b z).mp hqz
  exact hy'.trans hz'.symm

 theorem decodeStep_total (M : ZFCTransModel.{u}) (c d : ℕ → Bool)
    (hcM : boolReal.{u} c ∈ M.carrier) (hdM : boolReal d ∈ M.carrier)
    (B p₀ R : M.carrier)
    (hB : B.1 = internalProd M M.omega_mem M.omega_mem)
    (hp₀ : p₀.1 = ZFSet.pair (natZ 0) (natZ 0)) :
    InternalRecursion.StepTotal M SetFormula.decodeStepFormula
      ![⟨boolReal c, hcM⟩, ⟨boolReal d, hdM⟩, B, p₀, R] B := by
  intro x f
  have hp₀B : p₀.1 ∈ B.1 := by
    rw [hB, hp₀, mem_internalProd M M.omega_mem M.omega_mem]
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_omega 0, natZ_mem_omega 0⟩
  obtain ⟨p, hbase⟩ : ∃ p : M.carrier,
      DecodeBaseOn M.carrier R.1 B.1 p₀.1 f.1 x.1 p.1 := by
    by_cases hu : ∃ q : M.carrier,
        UniquePrevOn M.carrier R.1 B.1 f.1 x.1 q.1
    · obtain ⟨p, hp⟩ := hu
      exact ⟨p, hp.1, Or.inl hp⟩
    · exact ⟨p₀, hp₀B, Or.inr ⟨hu, rfl⟩⟩
  have hpB : p.1 ∈ B.1 := hbase.1
  have hpProd : p.1 ∈ ZFSet.prod ZFSet.omega ZFSet.omega := by
    apply (mem_internalProd M M.omega_mem M.omega_mem).mp
    rwa [← hB]
  obtain ⟨a, ha, b, hb, hp⟩ := ZFSet.mem_prod.mp hpProd
  obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha
  obtain ⟨b, rfl⟩ := mem_omega_iff.mp hb
  let y : M.carrier := ⟨ZFSet.pair (natZ (Woodin.firstOne d b))
      (natZ (Woodin.firstOne c (Woodin.firstOne d b))),
    pair_mem_pair M (CohenLevy.natZ_mem_carrier M _)
      (CohenLevy.natZ_mem_carrier M _)⟩
  have hyB : y.1 ∈ B.1 := by
    rw [hB, mem_internalProd M M.omega_mem M.omega_mem]
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_omega _, natZ_mem_omega _⟩
  refine ⟨y, hyB, (stepRealize_decodeStepFormula M _ x f y).mpr ?_⟩
  change DecodeStepOn M.carrier R.1 B.1 p₀.1 (boolReal c) (boolReal d)
    f.1 x.1 y.1
  refine ⟨p, hbase, ?_⟩
  rw [hp]
  exact (decodeGoodOn_boolReal_iff M c d a b y).mpr rfl

#print axioms Woodin.Internal.decodeStep_extensional
#print axioms Woodin.Internal.decodeStep_unique
#print axioms Woodin.Internal.decodeStep_total

/-- At zero there is no immediate predecessor, so the decoder base is the
zero-pair default. -/
theorem decodeBase_zero_unique {C : Set ZFSet.{u}}
    {B p₀ f : ZFSet.{u}} {p : C}
    (hp : DecodeBaseOn C LevyNoNewReals.omegaPredRelation B p₀ f (natZ 0) p.1) :
    p.1 = p₀ := by
  rcases hp.2 with hu | ⟨_hn, hp₀⟩
  · obtain ⟨m, hm, _hmp⟩ := hu.2.1
    obtain ⟨n, _hm, hx⟩ := LevyNoNewReals.pair_mem_omegaPredRelation_iff.mp hm
    have hbad : 0 = n + 1 := natZ_injective hx
    omega
  · exact hp₀

/-- At a successor, a functional graph has exactly one predecessor value. -/
theorem decodeBase_succ_unique (M : ZFCTransModel.{u})
    {B p₀ f : ZFSet.{u}} {p : M.carrier}
    (hfM : f ∈ M.carrier) (hf : ZFSet.IsFunc ZFSet.omega B f)
    (hp : DecodeBaseOn M.carrier LevyNoNewReals.omegaPredRelation B p₀ f
      (natZ (n + 1)) p.1) :
    p.1 = funcVal f (natZ n) := by
  let m : M.carrier := ⟨natZ n, CohenLevy.natZ_mem_carrier M n⟩
  let v : M.carrier := ⟨funcVal f (natZ n),
    (mem_carrier_of_pair_mem hfM (ZFCCohenLevy.pair_natZ_funcVal hf n)).2⟩
  have hvB : v.1 ∈ B :=
    CHGraphs.pair_mem_right hf (ZFCCohenLevy.pair_natZ_funcVal hf n)
  have hprev : PrevValueOn M.carrier LevyNoNewReals.omegaPredRelation f
      (natZ (n + 1)) v.1 := by
    refine ⟨m, ?_, ZFCCohenLevy.pair_natZ_funcVal hf n⟩
    exact LevyNoNewReals.pair_mem_omegaPredRelation_iff.mpr ⟨n, rfl, rfl⟩
  have huniq : UniquePrevOn M.carrier LevyNoNewReals.omegaPredRelation B f
      (natZ (n + 1)) v.1 := by
    refine ⟨hvB, hprev, ?_⟩
    intro q hqB hq
    obtain ⟨w, hwR, hwq⟩ := hq
    obtain ⟨k, hwk, hx⟩ := LevyNoNewReals.pair_mem_omegaPredRelation_iff.mp hwR
    have hnk : n = k := Nat.succ.inj (natZ_injective hx)
    subst k
    rw [hwk] at hwq
    exact isFunc_value_unique hf hwq (ZFCCohenLevy.pair_natZ_funcVal hf n)
  rcases hp.2 with hu | ⟨hn, _hp₀⟩
  · exact (hu.2.2 v hvB hprev).symm
  · exact False.elim (hn ⟨v, huniq⟩)

/-- Internal recursion constructs the full sequence of marker-position pairs,
and its values agree with the external `decodeLengths` recursion. -/
theorem exists_decodeLengths_graph (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) (hcM : boolReal.{u} c ∈ M.carrier)
    (hdM : boolReal d ∈ M.carrier) :
    ∃ F : ZFSet.{u}, F ∈ M.carrier ∧
      ZFSet.IsFunc ZFSet.omega (internalProd M M.omega_mem M.omega_mem) F ∧
      ∀ n : ℕ, funcVal F (natZ n) =
        ZFSet.pair (natZ (Woodin.decodeC c d n)) (natZ (Woodin.decodeD c d n)) := by
  let cc : M.carrier := ⟨boolReal c, hcM⟩
  let dc : M.carrier := ⟨boolReal d, hdM⟩
  let B : M.carrier := ⟨internalProd M M.omega_mem M.omega_mem,
    internalProd_mem M M.omega_mem M.omega_mem⟩
  let p₀ : M.carrier := ⟨ZFSet.pair (natZ 0) (natZ 0),
    pair_mem_pair M (CohenLevy.natZ_mem_carrier M 0)
      (CohenLevy.natZ_mem_carrier M 0)⟩
  let R : M.carrier := ⟨LevyNoNewReals.omegaPredRelation,
    LevyNoNewReals.omegaPredRelation_mem M⟩
  let A : M.carrier := ⟨ZFSet.omega, M.omega_mem⟩
  obtain ⟨F, hF, hrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.decodeStepFormula ![cc, dc, B, p₀, R] A B R
    LevyNoNewReals.wellFounded_omegaPredRelation
    (decodeStep_extensional M cc dc B p₀ R)
    (decodeStep_unique M c d hcM hdM B p₀ R rfl)
    (decodeStep_total M c d hcM hdM B p₀ R rfl rfl)
    LevyNoNewReals.omegaPredRelation_subset
  change ZFSet.IsFunc ZFSet.omega B.1 F.1 at hF
  have hstep (n : ℕ) : DecodeStepOn M.carrier R.1 B.1 p₀.1
      (boolReal c) (boolReal d) F.1 (natZ n) (funcVal F.1 (natZ n)) := by
    let x : M.carrier := ⟨natZ n, CohenLevy.natZ_mem_carrier M n⟩
    let y : M.carrier := ⟨funcVal F.1 (natZ n),
      (mem_carrier_of_pair_mem F.2 (ZFCCohenLevy.pair_natZ_funcVal hF n)).2⟩
    have h := hrec x y (ZFCCohenLevy.pair_natZ_funcVal hF n)
    rw [stepRealize_decodeStepFormula] at h
    exact h
  have hval (n : ℕ) : funcVal F.1 (natZ n) =
      ZFSet.pair (natZ (Woodin.decodeC c d n)) (natZ (Woodin.decodeD c d n)) := by
    induction n with
    | zero =>
        obtain ⟨p, hbase, hgood⟩ := hstep 0
        have hp : p.1 = p₀.1 := decodeBase_zero_unique hbase
        have hp' : p.1 = ZFSet.pair (natZ 0) (natZ 0) := by simpa [p₀] using hp
        rw [hp'] at hgood
        let y : M.carrier := ⟨funcVal F.1 (natZ 0),
          (mem_carrier_of_pair_mem F.2 (ZFCCohenLevy.pair_natZ_funcVal hF 0)).2⟩
        exact (decodeGoodOn_boolReal_iff M c d 0 0 y).mp hgood
    | succ n ih =>
        obtain ⟨p, hbase, hgood⟩ := hstep (n + 1)
        have hp : p.1 = funcVal F.1 (natZ n) :=
          decodeBase_succ_unique M F.2 hF hbase
        rw [hp, ih] at hgood
        let y : M.carrier := ⟨funcVal F.1 (natZ (n + 1)),
          (mem_carrier_of_pair_mem F.2 (ZFCCohenLevy.pair_natZ_funcVal hF (n + 1))).2⟩
        exact (decodeGoodOn_boolReal_iff M c d
          (Woodin.decodeC c d n) (Woodin.decodeD c d n) y).mp hgood
  exact ⟨F.1, F.2, hF, hval⟩

#print axioms Woodin.Internal.decodeBase_zero_unique
#print axioms Woodin.Internal.decodeBase_succ_unique
#print axioms Woodin.Internal.exists_decodeLengths_graph

/-- Two successor steps from a previous value. -/
def DoubleGoodOn (C : Set ZFSet.{u}) (p y : ZFSet.{u}) : Prop :=
  ∃ w : C, w.1 = insert p p ∧ y = insert w.1 w.1

/-- The doubling recursion: zero at the base, and `previous + 2` at a
unique-predecessor step. -/
def DoubleStepOn (C : Set ZFSet.{u}) (R B p₀ f x y : ZFSet.{u}) : Prop :=
  (∃ p : C, UniquePrevOn C R B f x p.1 ∧ DoubleGoodOn C p.1 y) ∨
    ((¬ ∃ q : C, UniquePrevOn C R B f x q.1) ∧ y = p₀)

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Two successor calculations. -/
def doubleGoodAt {α : Type} {n : ℕ} (p y : Term α n) :
    setLanguage.BoundedFormula α n :=
  (ZFCCohenLevy.SetFormula.isVNSucc (newVar n) (lift p) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (lift y) (newVar n)).ex

/-- Static parameters are `R,B,p₀`; distinguished variables are `x,f,y`. -/
def doubleStepFormula : setLanguage.BoundedFormula (Fin 3 ⊕ Fin 3) 0 :=
  ((uniquePrevAt (lift (param (Sum.inl 0))) (lift (param (Sum.inl 1)))
      (lift (param (Sum.inr 1))) (lift (param (Sum.inr 0))) (newVar 0) ⊓
    doubleGoodAt (newVar 0) (lift (param (Sum.inr 2)))).ex) ⊔
    (((uniquePrevAt (lift (param (Sum.inl 0))) (lift (param (Sum.inl 1)))
      (lift (param (Sum.inr 1))) (lift (param (Sum.inr 0))) (newVar 0)).ex).not ⊓
      eq (param (Sum.inr 2)) (param (Sum.inl 2)))

end SetFormula

section DoubleSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

 theorem realize_doubleGoodAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (p y : Term α n) :
    (SetFormula.doubleGoodAt p y).Realize v xs ↔
      DoubleGoodOn C (p.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.doubleGoodAt, DoubleGoodOn,
    ZFCCohenLevy.realize_isVNSucc htrans]

end DoubleSemantics

 theorem stepRealize_doubleStepFormula (M : ZFCTransModel.{u})
    (π : Fin 3 → M.carrier) (x f y : M.carrier) :
    InternalRecursion.StepRealize M.carrier SetFormula.doubleStepFormula π x f y ↔
      DoubleStepOn M.carrier (π 0).1 (π 1).1 (π 2).1 f.1 x.1 y.1 := by
  let _ := carrierStructure M.carrier
  simp [InternalRecursion.StepRealize, SetFormula.doubleStepFormula, DoubleStepOn,
    realize_uniquePrevAt M.transitive M.pair_mem,
    realize_doubleGoodAt M.transitive, SetFormula.lift, SetFormula.newVar,
    SetFormula.param, SetFormula.bvar, Subtype.ext_iff]

 theorem doubleStepOn_congr {C : Set ZFSet.{u}}
    {R B p₀ f g x y : ZFSet.{u}}
    (hBC : ∀ {z : ZFSet.{u}}, z ∈ B → z ∈ C)
    (hfg : ∀ w v : C, ZFSet.pair w.1 x ∈ R →
      (ZFSet.pair w.1 v.1 ∈ f ↔ ZFSet.pair w.1 v.1 ∈ g)) :
    DoubleStepOn C R B p₀ f x y ↔ DoubleStepOn C R B p₀ g x y := by
  simp only [DoubleStepOn, uniquePrevOn_congr hBC hfg]

 theorem doubleStep_extensional (M : ZFCTransModel.{u}) (R B p₀ : M.carrier) :
    InternalRecursion.StepExtensional M SetFormula.doubleStepFormula ![R, B, p₀] R := by
  intro x f g y hfg
  rw [stepRealize_doubleStepFormula, stepRealize_doubleStepFormula]
  exact doubleStepOn_congr (fun hz => M.transitive B.2 hz) hfg

 theorem doubleStep_unique (M : ZFCTransModel.{u}) (R B p₀ : M.carrier) :
    InternalRecursion.StepUnique M SetFormula.doubleStepFormula ![R, B, p₀] B := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_doubleStepFormula] at hy hz
  rcases hy with ⟨p, hp, hpy⟩ | ⟨hn, hy₀⟩ <;>
    rcases hz with ⟨q, hq, hqz⟩ | ⟨hn', hz₀⟩
  · have hpq : p = q := Subtype.ext (hp.2.2 q hq.1 hq.2.1).symm
    subst q
    obtain ⟨w, hw, hyw⟩ := hpy
    obtain ⟨v, hv, hzv⟩ := hqz
    have hwv : w.1 = v.1 := hw.trans hv.symm
    apply Subtype.ext
    rw [hyw, hzv, hwv]
  · exact False.elim (hn' ⟨p, hp⟩)
  · exact False.elim (hn ⟨q, hq⟩)
  · exact Subtype.ext (hy₀.trans hz₀.symm)

 theorem doubleStep_total (M : ZFCTransModel.{u}) (R B p₀ : M.carrier)
    (hB : B.1 = ZFSet.omega) (hp₀ : p₀.1 = natZ 0) :
    InternalRecursion.StepTotal M SetFormula.doubleStepFormula ![R, B, p₀] B := by
  intro x f
  by_cases hu : ∃ p : M.carrier, UniquePrevOn M.carrier R.1 B.1 f.1 x.1 p.1
  · obtain ⟨p, hp⟩ := hu
    have hpω : p.1 ∈ ZFSet.omega := by
      rw [← hB]
      exact hp.1
    let w : M.carrier := ⟨insert p.1 p.1,
      M.transitive M.omega_mem (ZFSet.omega_succ hpω)⟩
    let y : M.carrier := ⟨insert w.1 w.1,
      M.transitive M.omega_mem (ZFSet.omega_succ (ZFSet.omega_succ hpω))⟩
    have hyB : y.1 ∈ B.1 := by
      rw [hB]
      exact ZFSet.omega_succ (ZFSet.omega_succ hpω)
    refine ⟨y, hyB, (stepRealize_doubleStepFormula M _ x f y).mpr ?_⟩
    change DoubleStepOn M.carrier R.1 B.1 p₀.1 f.1 x.1 y.1
    exact Or.inl ⟨p, hp, w, rfl, rfl⟩
  · have hp₀B : p₀.1 ∈ B.1 := by
      rw [hB, hp₀]
      exact natZ_mem_omega 0
    refine ⟨p₀, hp₀B, (stepRealize_doubleStepFormula M _ x f p₀).mpr ?_⟩
    change DoubleStepOn M.carrier R.1 B.1 p₀.1 f.1 x.1 p₀.1
    exact Or.inr ⟨hu, rfl⟩

/-- There is no unique immediate-predecessor value at zero. -/
theorem no_uniquePrev_zero {C : Set ZFSet.{u}} {B f : ZFSet.{u}} {p : C}
    (hp : UniquePrevOn C LevyNoNewReals.omegaPredRelation B f (natZ 0) p.1) : False := by
  obtain ⟨m, hm, _hmp⟩ := hp.2.1
  obtain ⟨n, _hm, hx⟩ := LevyNoNewReals.pair_mem_omegaPredRelation_iff.mp hm
  have hbad : 0 = n + 1 := natZ_injective hx
  omega

/-- The internal doubling graph on `ω`. -/
theorem exists_double_graph (M : ZFCTransModel.{u}) :
    ∃ D : ZFSet.{u}, D ∈ M.carrier ∧ ZFSet.IsFunc ZFSet.omega ZFSet.omega D ∧
      ∀ n : ℕ, funcVal D (natZ n) = natZ (2 * n) := by
  let R : M.carrier := ⟨LevyNoNewReals.omegaPredRelation,
    LevyNoNewReals.omegaPredRelation_mem M⟩
  let B : M.carrier := ⟨ZFSet.omega, M.omega_mem⟩
  let p₀ : M.carrier := ⟨natZ 0, CohenLevy.natZ_mem_carrier M 0⟩
  obtain ⟨D, hD, hrec⟩ := InternalRecursion.internal_recursion_exists M
    SetFormula.doubleStepFormula ![R, B, p₀] B B R
    LevyNoNewReals.wellFounded_omegaPredRelation
    (doubleStep_extensional M R B p₀) (doubleStep_unique M R B p₀)
    (doubleStep_total M R B p₀ rfl rfl) LevyNoNewReals.omegaPredRelation_subset
  change ZFSet.IsFunc ZFSet.omega ZFSet.omega D.1 at hD
  have hstep (n : ℕ) : DoubleStepOn M.carrier R.1 B.1 p₀.1 D.1
      (natZ n) (funcVal D.1 (natZ n)) := by
    let x : M.carrier := ⟨natZ n, CohenLevy.natZ_mem_carrier M n⟩
    let y : M.carrier := ⟨funcVal D.1 (natZ n),
      (mem_carrier_of_pair_mem D.2 (ZFCCohenLevy.pair_natZ_funcVal hD n)).2⟩
    have h := hrec x y (ZFCCohenLevy.pair_natZ_funcVal hD n)
    rw [stepRealize_doubleStepFormula] at h
    exact h
  have hval (n : ℕ) : funcVal D.1 (natZ n) = natZ (2 * n) := by
    induction n with
    | zero =>
        rcases hstep 0 with ⟨p, hp, _hgood⟩ | ⟨_hn, hy⟩
        · exact False.elim (no_uniquePrev_zero hp)
        · simpa [p₀] using hy
    | succ n ih =>
        rcases hstep (n + 1) with ⟨p, hp, w, hw, hy⟩ | ⟨hn, _hy⟩
        · have hp' : p.1 = funcVal D.1 (natZ n) :=
            decodeBase_succ_unique M (p₀ := p₀.1) D.2 hD ⟨hp.1, Or.inl hp⟩
          have hw' : w.1 = natZ (2 * n + 1) := by
            rw [hw, hp', ih, natZ_succ]
          calc
            funcVal D.1 (natZ (n + 1)) = insert w.1 w.1 := hy
            _ = natZ ((2 * n + 1) + 1) := by simp only [hw', natZ_succ]
            _ = natZ (2 * (n + 1)) := by congr 1
        · exfalso
          apply hn
          let v : M.carrier := ⟨funcVal D.1 (natZ n),
            (mem_carrier_of_pair_mem D.2 (ZFCCohenLevy.pair_natZ_funcVal hD n)).2⟩
          have hvB : v.1 ∈ B.1 :=
            CHGraphs.pair_mem_right hD (ZFCCohenLevy.pair_natZ_funcVal hD n)
          have hprev : PrevValueOn M.carrier LevyNoNewReals.omegaPredRelation D.1
              (natZ (n + 1)) v.1 := by
            let m : M.carrier := ⟨natZ n, CohenLevy.natZ_mem_carrier M n⟩
            exact ⟨m, LevyNoNewReals.pair_mem_omegaPredRelation_iff.mpr ⟨n, rfl, rfl⟩,
              ZFCCohenLevy.pair_natZ_funcVal hD n⟩
          refine ⟨v, hvB, hprev, ?_⟩
          intro q hqB hq
          obtain ⟨m, hmR, hmq⟩ := hq
          obtain ⟨k, hmk, hx⟩ := LevyNoNewReals.pair_mem_omegaPredRelation_iff.mp hmR
          have hnk : n = k := Nat.succ.inj (natZ_injective hx)
          subst k
          rw [hmk] at hmq
          exact isFunc_value_unique hD hmq (ZFCCohenLevy.pair_natZ_funcVal hD n)
  exact ⟨D.1, D.2, hD, hval⟩

#print axioms Woodin.Internal.doubleStep_extensional
#print axioms Woodin.Internal.doubleStep_unique
#print axioms Woodin.Internal.doubleStep_total
#print axioms Woodin.Internal.exists_double_graph

/-- Read the real `r` immediately after the first coordinate of the `idx`-th
marker-position pair. -/
def ReadFirstOn (C : Set ZFSet.{u}) (r F idx : ZFSet.{u}) : Prop :=
  ∃ p a b t : C, ZFSet.pair idx p.1 ∈ F ∧ p.1 = ZFSet.pair a.1 b.1 ∧
    t.1 = insert a.1 a.1 ∧ t.1 ∈ r

/-- Read immediately after the second coordinate of the pair. -/
def ReadSecondOn (C : Set ZFSet.{u}) (r F idx : ZFSet.{u}) : Prop :=
  ∃ p a b t : C, ZFSet.pair idx p.1 ∈ F ∧ p.1 = ZFSet.pair a.1 b.1 ∧
    t.1 = insert b.1 b.1 ∧ t.1 ∈ r

/-- The odd-index case of the decoded real. -/
def OddDecodedOn (C : Set ZFSet.{u}) (D F c n : ZFSet.{u}) : Prop :=
  ∃ k q : C, ZFSet.pair k.1 q.1 ∈ D ∧ n = insert q.1 q.1 ∧
    ReadSecondOn C c F k.1

/-- The positive even-index case of the decoded real. -/
def EvenDecodedOn (C : Set ZFSet.{u}) (D F d n : ZFSet.{u}) : Prop :=
  ∃ k q sk t : C, ZFSet.pair k.1 q.1 ∈ D ∧ sk.1 = insert k.1 k.1 ∧
    t.1 = insert q.1 q.1 ∧ n = insert t.1 t.1 ∧ ReadFirstOn C d F sk.1

/-- Membership in the decoded real, with `z` denoting zero. -/
def DecodedMemberOn (C : Set ZFSet.{u}) (z D F c d n : ZFSet.{u}) : Prop :=
  (n = z ∧ ReadFirstOn C d F z) ∨ OddDecodedOn C D F c n ∨
    EvenDecodedOn C D F d n

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Bounded form of `ReadFirstOn`. -/
def readFirstAt {α : Type} {n : ℕ} (r F idx : Term α n) :
    setLanguage.BoundedFormula α n :=
  (pairMem (lift4 idx) (lift3 (newVar n)) (lift4 F) ⊓
    isKPair (lift3 (newVar n)) (lift2 (newVar (n + 1))) (lift (newVar (n + 2))) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (newVar (n + 3)) (lift2 (newVar (n + 1))) ⊓
    mem (newVar (n + 3)) (lift4 r)).ex.ex.ex.ex

/-- Bounded form of `ReadSecondOn`. -/
def readSecondAt {α : Type} {n : ℕ} (r F idx : Term α n) :
    setLanguage.BoundedFormula α n :=
  (pairMem (lift4 idx) (lift3 (newVar n)) (lift4 F) ⊓
    isKPair (lift3 (newVar n)) (lift2 (newVar (n + 1))) (lift (newVar (n + 2))) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (newVar (n + 3)) (lift (newVar (n + 2))) ⊓
    mem (newVar (n + 3)) (lift4 r)).ex.ex.ex.ex

/-- Bounded form of the odd-index case. -/
def oddDecodedAt {α : Type} {n : ℕ} (D F c e : Term α n) :
    setLanguage.BoundedFormula α n :=
  (pairMem (lift (newVar n)) (newVar (n + 1)) (lift2 D) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (lift2 e) (newVar (n + 1)) ⊓
    readSecondAt (lift2 c) (lift2 F) (lift (newVar n))).ex.ex

/-- Bounded form of the positive even-index case. -/
def evenDecodedAt {α : Type} {n : ℕ} (D F d e : Term α n) :
    setLanguage.BoundedFormula α n :=
  (pairMem (lift3 (newVar n)) (lift2 (newVar (n + 1))) (lift4 D) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (lift (newVar (n + 2))) (lift3 (newVar n)) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (newVar (n + 3)) (lift2 (newVar (n + 1))) ⊓
    ZFCCohenLevy.SetFormula.isVNSucc (lift4 e) (newVar (n + 3)) ⊓
    readFirstAt (lift4 d) (lift4 F) (lift (newVar (n + 2)))).ex.ex.ex.ex

/-- Bounded form of decoded membership. -/
def decodedMemberAt {α : Type} {n : ℕ} (z D F c d e : Term α n) :
    setLanguage.BoundedFormula α n :=
  (eq e z ⊓ readFirstAt d F z) ⊔
    (oddDecodedAt D F c e ⊔ evenDecodedAt D F d e)

/-- Parameters are `z,D,F,c,d`; the distinguished variable is a natural. -/
def decodedMemberPredicate : setLanguage.BoundedFormula (Fin 5) 1 :=
  decodedMemberAt (param 0) (param 1) (param 2) (param 3) (param 4) (bvar 0)

end SetFormula

section ReadSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

 theorem realize_readFirstAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (r F idx : Term α n) :
    (SetFormula.readFirstAt r F idx).Realize v xs ↔
      ReadFirstOn C (r.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (idx.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.readFirstAt, ReadFirstOn, SetFormula.lift2,
    SetFormula.lift3, SetFormula.lift4,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair,
    ZFCCohenLevy.realize_isVNSucc htrans]
  aesop

 theorem realize_readSecondAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (r F idx : Term α n) :
    (SetFormula.readSecondAt r F idx).Realize v xs ↔
      ReadSecondOn C (r.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (idx.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.readSecondAt, ReadSecondOn, SetFormula.lift2,
    SetFormula.lift3, SetFormula.lift4,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    SetFormula.realize_isKPair_carrier _ _ _ htrans hpair,
    ZFCCohenLevy.realize_isVNSucc htrans]
  aesop

 theorem realize_oddDecodedAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (D F c n : Term α n) :
    (SetFormula.oddDecodedAt D F c n).Realize v xs ↔
      OddDecodedOn C (D.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (n.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.oddDecodedAt, OddDecodedOn, SetFormula.lift2,
    ZFCCohenLevy.realize_isVNSucc htrans,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    realize_readSecondAt htrans hpair]
  constructor
  · rintro ⟨k, ⟨q, hkD, hqC, hn⟩, hkC, hr⟩
    exact ⟨k, hkC, q, hkD, hn, hqC, hr⟩
  · rintro ⟨k, hkC, q, hkD, hn, hqC, hr⟩
    exact ⟨k, ⟨q, hkD, hqC, hn⟩, hkC, hr⟩

 theorem realize_evenDecodedAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (D F d n : Term α n) :
    (SetFormula.evenDecodedAt D F d n).Realize v xs ↔
      EvenDecodedOn C (D.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (d.realize (Sum.elim v xs)).1 (n.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.evenDecodedAt, EvenDecodedOn, SetFormula.lift2,
    SetFormula.lift3, SetFormula.lift4,
    ZFCCohenLevy.realize_isVNSucc htrans,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair,
    realize_readFirstAt htrans hpair]
  constructor
  · rintro ⟨k, ⟨q, hkD, htC, hqC, hn⟩, hskC, hkC, hr⟩
    exact ⟨k, hkC, q, hkD, hn, htC, hskC, hqC, hr⟩
  · rintro ⟨k, hkC, q, hkD, hn, htC, hskC, hqC, hr⟩
    exact ⟨k, ⟨q, hkD, htC, hqC, hn⟩, hskC, hkC, hr⟩

 theorem realize_decodedMemberAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (z D F c d n : Term α n) :
    (SetFormula.decodedMemberAt z D F c d n).Realize v xs ↔
      DecodedMemberOn C (z.realize (Sum.elim v xs)).1
        (D.realize (Sum.elim v xs)).1 (F.realize (Sum.elim v xs)).1
        (c.realize (Sum.elim v xs)).1 (d.realize (Sum.elim v xs)).1
        (n.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.decodedMemberAt, DecodedMemberOn,
    realize_readFirstAt htrans hpair, realize_oddDecodedAt htrans hpair,
    realize_evenDecodedAt htrans hpair, Subtype.ext_iff]

end ReadSemantics

/-- The separated decoded real is internal. -/
theorem decodedRealSet_mem (M : ZFCTransModel.{u})
    {z D F c d : ZFSet.{u}} (hz : z ∈ M.carrier) (hD : D ∈ M.carrier)
    (hF : F ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier) :
    ZFSet.sep (fun n => DecodedMemberOn M.carrier z D F c d n) ZFSet.omega ∈
      M.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize M.omega_mem _
    SetFormula.decodedMemberPredicate
    ![⟨z, hz⟩, ⟨D, hD⟩, ⟨F, hF⟩, ⟨c, hc⟩, ⟨d, hd⟩]
  intro n _hn
  let _ := carrierStructure M.carrier
  simp [UnaryRealize, SetFormula.decodedMemberPredicate,
    realize_decodedMemberAt M.transitive M.pair_mem]

/-- The first-coordinate graph lookup computes the bit after `decodeC`. -/
theorem readFirstOn_boolReal_iff (M : ZFCTransModel.{u})
    (c d r : ℕ → Bool) {B F : ZFSet.{u}}
    (hF : ZFSet.IsFunc ZFSet.omega B F)
    (hspec : ∀ k : ℕ, funcVal F (natZ k) =
      ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)))
    (k : ℕ) :
    ReadFirstOn M.carrier (boolReal.{u} r) F (natZ k) ↔
      r (Woodin.decodeC c d k + 1) = true := by
  constructor
  · rintro ⟨p, a, b, t, hp, hpairs, ht, htr⟩
    have hpval : p.1 = funcVal F (natZ k) :=
      isFunc_value_unique hF hp (ZFCCohenLevy.pair_natZ_funcVal hF k)
    rw [hpval, hspec k] at hpairs
    obtain ⟨ha, _hb⟩ := ZFSet.pair_inj.mp hpairs
    have ha' : a.1 = natZ (Woodin.decodeC c d k) := ha.symm
    have ht' : t.1 = natZ (Woodin.decodeC c d k + 1) := by
      rw [ht, ha', natZ_succ]
    rw [ht'] at htr
    exact (natZ_mem_boolReal r _).mp htr
  · intro hr
    refine ⟨⟨ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)),
        pair_mem_pair M (CohenLevy.natZ_mem_carrier M _)
          (CohenLevy.natZ_mem_carrier M _)⟩,
      ⟨natZ (Woodin.decodeC c d k), CohenLevy.natZ_mem_carrier M _⟩,
      ⟨natZ (Woodin.decodeD c d k), CohenLevy.natZ_mem_carrier M _⟩,
      ⟨natZ (Woodin.decodeC c d k + 1), CohenLevy.natZ_mem_carrier M _⟩,
      ?_, rfl, natZ_succ _, (natZ_mem_boolReal r _).mpr hr⟩
    have hp := ZFCCohenLevy.pair_natZ_funcVal hF k
    rw [hspec k] at hp
    exact hp

/-- The second-coordinate graph lookup computes the bit after `decodeD`. -/
theorem readSecondOn_boolReal_iff (M : ZFCTransModel.{u})
    (c d r : ℕ → Bool) {B F : ZFSet.{u}}
    (hF : ZFSet.IsFunc ZFSet.omega B F)
    (hspec : ∀ k : ℕ, funcVal F (natZ k) =
      ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)))
    (k : ℕ) :
    ReadSecondOn M.carrier (boolReal.{u} r) F (natZ k) ↔
      r (Woodin.decodeD c d k + 1) = true := by
  constructor
  · rintro ⟨p, a, b, t, hp, hpairs, ht, htr⟩
    have hpval : p.1 = funcVal F (natZ k) :=
      isFunc_value_unique hF hp (ZFCCohenLevy.pair_natZ_funcVal hF k)
    rw [hpval, hspec k] at hpairs
    obtain ⟨_ha, hb⟩ := ZFSet.pair_inj.mp hpairs
    have hb' : b.1 = natZ (Woodin.decodeD c d k) := hb.symm
    have ht' : t.1 = natZ (Woodin.decodeD c d k + 1) := by
      rw [ht, hb', natZ_succ]
    rw [ht'] at htr
    exact (natZ_mem_boolReal r _).mp htr
  · intro hr
    refine ⟨⟨ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)),
        pair_mem_pair M (CohenLevy.natZ_mem_carrier M _)
          (CohenLevy.natZ_mem_carrier M _)⟩,
      ⟨natZ (Woodin.decodeC c d k), CohenLevy.natZ_mem_carrier M _⟩,
      ⟨natZ (Woodin.decodeD c d k), CohenLevy.natZ_mem_carrier M _⟩,
      ⟨natZ (Woodin.decodeD c d k + 1), CohenLevy.natZ_mem_carrier M _⟩,
      ?_, rfl, natZ_succ _, (natZ_mem_boolReal r _).mpr hr⟩
    have hp := ZFCCohenLevy.pair_natZ_funcVal hF k
    rw [hspec k] at hp
    exact hp

#print axioms Woodin.Internal.readFirstOn_boolReal_iff
#print axioms Woodin.Internal.readSecondOn_boolReal_iff

/-- The odd separated case is exactly the external odd decoder. -/
theorem oddDecodedOn_boolReal_iff (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) {D F B : ZFSet.{u}}
    (hD : ZFSet.IsFunc ZFSet.omega ZFSet.omega D)
    (hDspec : ∀ k : ℕ, funcVal D (natZ k) = natZ (2 * k))
    (hF : ZFSet.IsFunc ZFSet.omega B F)
    (hFspec : ∀ k : ℕ, funcVal F (natZ k) =
      ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)))
    (n : ℕ) :
    OddDecodedOn M.carrier D F (boolReal.{u} c) (natZ n) ↔
      ∃ k : ℕ, n = 2 * k + 1 ∧ c (Woodin.decodeD c d k + 1) = true := by
  constructor
  · rintro ⟨k, q, hkD, hn, hr⟩
    have hkω : k.1 ∈ ZFSet.omega := CHGraphs.pair_mem_left hD hkD
    obtain ⟨k, hk⟩ := mem_omega_iff.mp hkω
    rw [hk] at hkD hr
    have hqval : q.1 = funcVal D (natZ k) :=
      isFunc_value_unique hD hkD (ZFCCohenLevy.pair_natZ_funcVal hD k)
    have hnZ : natZ n = natZ (2 * k + 1) := by
      calc
        natZ n = insert q.1 q.1 := hn
        _ = natZ (2 * k + 1) := by rw [hqval, hDspec, natZ_succ]
    exact ⟨k, natZ_injective hnZ, (readSecondOn_boolReal_iff M c d c hF hFspec k).mp hr⟩
  · rintro ⟨k, rfl, hc⟩
    let kc : M.carrier := ⟨natZ k, CohenLevy.natZ_mem_carrier M k⟩
    let qc : M.carrier := ⟨natZ (2 * k), CohenLevy.natZ_mem_carrier M (2 * k)⟩
    refine ⟨kc, qc, ?_, natZ_succ (2 * k),
      (readSecondOn_boolReal_iff M c d c hF hFspec k).mpr hc⟩
    have hp := ZFCCohenLevy.pair_natZ_funcVal hD k
    rw [hDspec k] at hp
    exact hp

/-- The positive even separated case is exactly the external even decoder. -/
theorem evenDecodedOn_boolReal_iff (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) {D F B : ZFSet.{u}}
    (hD : ZFSet.IsFunc ZFSet.omega ZFSet.omega D)
    (hDspec : ∀ k : ℕ, funcVal D (natZ k) = natZ (2 * k))
    (hF : ZFSet.IsFunc ZFSet.omega B F)
    (hFspec : ∀ k : ℕ, funcVal F (natZ k) =
      ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)))
    (n : ℕ) :
    EvenDecodedOn M.carrier D F (boolReal.{u} d) (natZ n) ↔
      ∃ k : ℕ, n = 2 * k + 2 ∧ d (Woodin.decodeC c d (k + 1) + 1) = true := by
  constructor
  · rintro ⟨k, q, sk, t, hkD, hsk, ht, hn, hr⟩
    have hkω : k.1 ∈ ZFSet.omega := CHGraphs.pair_mem_left hD hkD
    obtain ⟨k, hk⟩ := mem_omega_iff.mp hkω
    rw [hk] at hkD hsk
    have hqval : q.1 = funcVal D (natZ k) :=
      isFunc_value_unique hD hkD (ZFCCohenLevy.pair_natZ_funcVal hD k)
    have hskZ : sk.1 = natZ (k + 1) := by rw [hsk, natZ_succ]
    have htZ : t.1 = natZ (2 * k + 1) := by rw [ht, hqval, hDspec, natZ_succ]
    have hnZ : natZ n = natZ (2 * k + 2) := by
      calc
        natZ n = insert t.1 t.1 := hn
        _ = natZ ((2 * k + 1) + 1) := by simp only [htZ, natZ_succ]
        _ = natZ (2 * k + 2) := by congr 1
    rw [hskZ] at hr
    exact ⟨k, natZ_injective hnZ, (readFirstOn_boolReal_iff M c d d hF hFspec (k + 1)).mp hr⟩
  · rintro ⟨k, rfl, hc⟩
    let kc : M.carrier := ⟨natZ k, CohenLevy.natZ_mem_carrier M k⟩
    let qc : M.carrier := ⟨natZ (2 * k), CohenLevy.natZ_mem_carrier M (2 * k)⟩
    let skc : M.carrier := ⟨natZ (k + 1), CohenLevy.natZ_mem_carrier M (k + 1)⟩
    let tc : M.carrier := ⟨natZ (2 * k + 1), CohenLevy.natZ_mem_carrier M (2 * k + 1)⟩
    refine ⟨kc, qc, skc, tc, ?_, natZ_succ k, natZ_succ (2 * k), ?_,
      (readFirstOn_boolReal_iff M c d d hF hFspec (k + 1)).mpr hc⟩
    · have hp := ZFCCohenLevy.pair_natZ_funcVal hD k
      rw [hDspec k] at hp
      exact hp
    · rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
      exact natZ_succ (2 * k + 1)

/-- On numerals, the bounded decoded-membership predicate is exactly truth of
the external `decodedReal` function. -/
theorem decodedMemberOn_boolReal_iff (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) {D F B : ZFSet.{u}}
    (hD : ZFSet.IsFunc ZFSet.omega ZFSet.omega D)
    (hDspec : ∀ k : ℕ, funcVal D (natZ k) = natZ (2 * k))
    (hF : ZFSet.IsFunc ZFSet.omega B F)
    (hFspec : ∀ k : ℕ, funcVal F (natZ k) =
      ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k)))
    (n : ℕ) :
    DecodedMemberOn M.carrier (natZ 0) D F (boolReal.{u} c) (boolReal d) (natZ n) ↔
      Woodin.decodedReal c d n = true := by
  constructor
  · rintro (⟨hn, hr⟩ | ho | he)
    · have hn0 : n = 0 := natZ_injective hn
      subst n
      have hb := (readFirstOn_boolReal_iff M c d d hF hFspec 0).mp hr
      simpa only [Woodin.decodedReal_zero, Woodin.decodedZero] using hb
    · obtain ⟨k, rfl, hc⟩ := (oddDecodedOn_boolReal_iff M c d hD hDspec hF hFspec n).mp ho
      rw [Woodin.decodedReal_odd]
      exact hc
    · obtain ⟨k, rfl, hd⟩ := (evenDecodedOn_boolReal_iff M c d hD hDspec hF hFspec n).mp he
      rw [Woodin.decodedReal_even]
      exact hd
  · intro hdecoded
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · cases k with
      | zero =>
          apply Or.inl
          refine ⟨rfl, (readFirstOn_boolReal_iff M c d d hF hFspec 0).mpr ?_⟩
          simpa only [Nat.mul_zero, Woodin.decodedReal_zero, Woodin.decodedZero] using hdecoded
      | succ k =>
          apply Or.inr; apply Or.inr
          have he := hdecoded
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Woodin.decodedReal_even] at he
          apply (evenDecodedOn_boolReal_iff M c d hD hDspec hF hFspec (2 * (k + 1))).mpr
          exact ⟨k, by omega, he⟩
    · apply Or.inr; apply Or.inl
      rw [Woodin.decodedReal_odd] at hdecoded
      exact (oddDecodedOn_boolReal_iff M c d hD hDspec hF hFspec (2 * k + 1)).mpr
        ⟨k, rfl, hdecoded⟩

/-- The internally separated set is precisely the external decoded real. -/
theorem decodedRealSet_eq_boolReal (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) {D F B : ZFSet.{u}}
    (hD : ZFSet.IsFunc ZFSet.omega ZFSet.omega D)
    (hDspec : ∀ k : ℕ, funcVal D (natZ k) = natZ (2 * k))
    (hF : ZFSet.IsFunc ZFSet.omega B F)
    (hFspec : ∀ k : ℕ, funcVal F (natZ k) =
      ZFSet.pair (natZ (Woodin.decodeC c d k)) (natZ (Woodin.decodeD c d k))) :
    ZFSet.sep (fun n => DecodedMemberOn M.carrier (natZ 0) D F
      (boolReal.{u} c) (boolReal d) n) ZFSet.omega =
      boolReal (Woodin.decodedReal c d) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hzω, hmem⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hzω
    apply (natZ_mem_boolReal _ _).mpr
    exact (decodedMemberOn_boolReal_iff M c d hD hDspec hF hFspec n).mp hmem
  · intro hz
    have hzω := boolReal_subset_omega (Woodin.decodedReal c d) hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hzω
    apply ZFSet.mem_sep.mpr
    refine ⟨natZ_mem_omega n, ?_⟩
    apply (decodedMemberOn_boolReal_iff M c d hD hDspec hF hFspec n).mpr
    exact (natZ_mem_boolReal _ _).mp hz

/-- The decoded real belongs to every model containing the two input reals. -/
theorem boolReal_decodedReal_mem (M : ZFCTransModel.{u})
    (c d : ℕ → Bool) (hcM : boolReal.{u} c ∈ M.carrier)
    (hdM : boolReal d ∈ M.carrier) :
    boolReal.{u} (Woodin.decodedReal c d) ∈ M.carrier := by
  obtain ⟨D, hDM, hD, hDspec⟩ := exists_double_graph M
  obtain ⟨F, hFM, hF, hFspec⟩ := exists_decodeLengths_graph M c d hcM hdM
  have hmem := decodedRealSet_mem M (z := natZ 0) (D := D) (F := F)
    (c := boolReal c) (d := boolReal d)
    (CohenLevy.natZ_mem_carrier M 0) hDM hFM hcM hdM
  have heq := decodedRealSet_eq_boolReal M c d hD hDspec hF hFspec
  rw [heq] at hmem
  exact hmem

#print axioms Woodin.Internal.oddDecodedOn_boolReal_iff
#print axioms Woodin.Internal.evenDecodedOn_boolReal_iff
#print axioms Woodin.Internal.decodedMemberOn_boolReal_iff
#print axioms Woodin.Internal.decodedRealSet_eq_boolReal
#print axioms Woodin.Internal.boolReal_decodedReal_mem

/-- A common forcing extension of two models containing the input reals also
contains their decoded real. -/
theorem boolReal_decodedReal_mem_common {N K L : ZFCTransModel.{u}}
    (hNL : ForcingExtends N L) (hKL : ForcingExtends K L)
    (c d : ℕ → Bool) (hc : boolReal.{u} c ∈ N.carrier)
    (hd : boolReal d ∈ K.carrier) :
    boolReal.{u} (Woodin.decodedReal c d) ∈ L.carrier :=
  boolReal_decodedReal_mem L c d (hNL.carrier_subset hc) (hKL.carrier_subset hd)

#print axioms Woodin.Internal.boolReal_decodedReal_mem_common

end Woodin.Internal



set_option warningAsError true
set_option maxHeartbeats 800000

namespace Woodin.OrderType

open FirstOrder
open ZFCForcingHL
open ZFCCohenLevy


/-- The strict part of an internal non-strict order. -/
noncomputable def strictGraph (a r : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => ZFSet.pair x y ∈ r ∧ x ≠ y) a a

@[simp] theorem pair_mem_strictGraph {a r x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ strictGraph a r ↔
      x ∈ a ∧ y ∈ a ∧ ZFSet.pair x y ∈ r ∧ x ≠ y := by
  rw [strictGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, y', hy, hp, hrel, hne⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hx, hy, hrel, hne⟩
  · rintro ⟨hx, hy, hrel, hne⟩
    exact ⟨x, hx, y, hy, rfl, hrel, hne⟩

 theorem strictGraph_subset (a r : ZFSet.{u}) :
    strictGraph a r ⊆ ZFSet.prod a a := by
  intro z hz
  rw [strictGraph, ZFSet.mem_pairSep] at hz
  obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

 theorem strictGraph_mem (N : ZFCTransModel.{u}) {a r : ZFSet.{u}}
    (ha : a ∈ N.carrier) (hr : r ∈ N.carrier) : strictGraph a r ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    ha ha (fun x y => ZFSet.pair x y ∈ r ∧ x ≠ y)
    (ZFCForcingHL.Architecture.pairMem (SetFormula.bvar (n := 2) 1)
      (SetFormula.bvar 0) (SetFormula.param 0) ⊓
      (SetFormula.eq (SetFormula.bvar 1) (SetFormula.bvar 0)).not)
    ![⟨r, hr⟩]
  intro x y
  let _ := carrierStructure N.carrier
  simp [BinaryRealize, ZFCForcingHL.Architecture.realize_pairMem N.transitive N.pair_mem,
    Subtype.ext_iff]

 theorem strictGraph_irrefl {a r x : ZFSet.{u}}
    (h : ZFSet.pair x x ∈ strictGraph a r) : False :=
  (pair_mem_strictGraph.mp h).2.2.2 rfl

 theorem strictGraph_trans {N : ZFCTransModel.{u}} {a r : ZFSet.{u}}
    (hs : IsInternalWellOrder N.carrier a r) {x y z : ZFSet.{u}}
    (hyz : ZFSet.pair y z ∈ strictGraph a r)
    (hzx : ZFSet.pair z x ∈ strictGraph a r) :
    ZFSet.pair y x ∈ strictGraph a r := by
  obtain ⟨hyA, hzA, hyz', hyne⟩ := pair_mem_strictGraph.mp hyz
  obtain ⟨hzA', hxA, hzx', hzne⟩ := pair_mem_strictGraph.mp hzx
  apply pair_mem_strictGraph.mpr
  refine ⟨hyA, hxA, hs.trans hyA hzA hxA hyz' hzx', ?_⟩
  intro hyx
  subst y
  have hwx : z = x := hs.antisymm hzA hxA hzx' hyz'
  subst z
  exact hzne rfl

 theorem strictGraph_total {N : ZFCTransModel.{u}} {a r : ZFSet.{u}}
    (hs : IsInternalWellOrder N.carrier a r) {x y : ZFSet.{u}}
    (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y) :
    ZFSet.pair x y ∈ strictGraph a r ∨ ZFSet.pair y x ∈ strictGraph a r := by
  rcases hs.total hx hy with hxy | hyx
  · exact Or.inl (pair_mem_strictGraph.mpr ⟨hx, hy, hxy, hne⟩)
  · exact Or.inr (pair_mem_strictGraph.mpr ⟨hy, hx, hyx, hne.symm⟩)

/-- External well-foundedness on the domain upgrades to the raw relation on
all sets, using the fact that the strict graph is contained in `a × a`. -/
theorem wellFounded_strictGraph {a r : ZFSet.{u}}
    (hwf : WellFounded (fun x y : ↥a => ZFSet.pair x.1 y.1 ∈ strictGraph a r)) :
    WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ strictGraph a r) := by
  have hOn : (Set.range (fun x : ↥a => x.1)).WellFoundedOn
      (fun x y => ZFSet.pair x y ∈ strictGraph a r) :=
    Set.wellFoundedOn_range.mpr hwf
  have hconj := Set.wellFoundedOn_iff.mp hOn
  apply hconj.mono
  intro x y hxy
  have hp := strictGraph_subset a r hxy
  obtain ⟨hxA, hyA⟩ := ZFSet.pair_mem_prod.mp hp
  exact ⟨hxy, ⟨⟨x, hxA⟩, rfl⟩, ⟨⟨y, hyA⟩, rfl⟩⟩

/-- The set of predecessor values of a graph, computed on a transitive
carrier. -/
def RankStepOn (C : Set ZFSet.{u}) (R H f x y : ZFSet.{u}) : Prop :=
  ∀ v : C, v.1 ∈ y ↔ v.1 ∈ H ∧
    ∃ w : C, ZFSet.pair w.1 x ∈ R ∧ ZFSet.pair w.1 v.1 ∈ f

namespace SetFormula

open ZFCForcingHL.SetFormula
open ZFCForcingHL.Architecture

/-- Bounded form of `RankStepOn`; static parameters are `R,H`. -/
def rankStepAt {α : Type} {n : ℕ} (R H f x y : Term α n) :
    setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift y)).iff
    ((mem (newVar n) (lift H)) ⊓
      ((pairMem (newVar (n + 1)) (Woodin.Internal.SetFormula.lift2 x)
          (Woodin.Internal.SetFormula.lift2 R) ⊓
        pairMem (newVar (n + 1)) (lift (newVar n))
          (Woodin.Internal.SetFormula.lift2 f)).ex))).all

/-- The recursion step with static parameters `R,H`. -/
def rankStepFormula : setLanguage.BoundedFormula (Fin 2 ⊕ Fin 3) 0 :=
  rankStepAt (param (Sum.inl 0)) (param (Sum.inl 1))
    (param (Sum.inr 1)) (param (Sum.inr 0)) (param (Sum.inr 2))

end SetFormula

section RankStepSemantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

open ZFCForcingHL.SetFormula

 theorem realize_rankStepAt
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (R H f x y : Term α n) :
    (SetFormula.rankStepAt R H f x y).Realize v xs ↔
      RankStepOn C (R.realize (Sum.elim v xs)).1 (H.realize (Sum.elim v xs)).1
        (f.realize (Sum.elim v xs)).1 (x.realize (Sum.elim v xs)).1
        (y.realize (Sum.elim v xs)).1 := by
  simp [SetFormula.rankStepAt, RankStepOn, Woodin.Internal.SetFormula.lift2,
    ZFCForcingHL.Architecture.realize_pairMem htrans hpair]

end RankStepSemantics

 theorem stepRealize_rankStepFormula (N : ZFCTransModel.{u})
    (π : Fin 2 → N.carrier) (x f y : N.carrier) :
    InternalRecursion.StepRealize N.carrier SetFormula.rankStepFormula π x f y ↔
      RankStepOn N.carrier (π 0).1 (π 1).1 f.1 x.1 y.1 := by
  let _ := carrierStructure N.carrier
  simp [InternalRecursion.StepRealize, SetFormula.rankStepFormula,
    realize_rankStepAt N.transitive N.pair_mem]

 theorem rankStep_unique (N : ZFCTransModel.{u}) (R H : N.carrier) :
    InternalRecursion.StepUnique N SetFormula.rankStepFormula ![R, H]
      ⟨internalPowerset N H.1 H.2, internalPowerset_mem N H.2⟩ := by
  intro x f y z _hyB _hzB hy hz
  rw [stepRealize_rankStepFormula] at hy hz
  change RankStepOn N.carrier R.1 H.1 f.1 x.1 y.1 at hy
  change RankStepOn N.carrier R.1 H.1 f.1 x.1 z.1 at hz
  apply Subtype.ext
  apply ZFSet.ext
  intro v
  constructor
  · intro hv
    exact (hz ⟨v, N.transitive y.2 hv⟩).mpr ((hy ⟨v, N.transitive y.2 hv⟩).mp hv)
  · intro hv
    exact (hy ⟨v, N.transitive z.2 hv⟩).mpr ((hz ⟨v, N.transitive z.2 hv⟩).mp hv)

 theorem rankStep_total (N : ZFCTransModel.{u}) (R H : N.carrier) :
    InternalRecursion.StepTotal N SetFormula.rankStepFormula ![R, H]
      ⟨internalPowerset N H.1 H.2, internalPowerset_mem N H.2⟩ := by
  intro x f
  let y := OmegaOnePairing.usedSet N R.1 f.1 x.1 H.2 H.2
  have hyM : y ∈ N.carrier := OmegaOnePairing.usedSet_mem N R.1 f.1 x.1
    H.2 H.2 R.2 x.2 f.2
  have hySub : y ⊆ H.1 := by
    intro v hv
    exact (OmegaOnePairing.mem_usedSet N R.1 f.1 x.1 v).mp hv |>.1
  have hyB : y ∈ internalPowerset N H.1 H.2 :=
    (mem_internalPowerset N H.2).mpr ⟨hyM, hySub⟩
  refine ⟨⟨y, hyM⟩, hyB, (stepRealize_rankStepFormula N _ x f ⟨y, hyM⟩).mpr ?_⟩
  intro v
  rw [OmegaOnePairing.mem_usedSet]
  constructor
  · rintro ⟨hvH, w, hwR, hwv⟩
    have hwM := (mem_carrier_of_pair_mem R.2 hwR).1
    exact ⟨hvH, ⟨w, hwM⟩, hwR, hwv⟩
  · rintro ⟨hvH, w, hwR, hwv⟩
    exact ⟨hvH, w.1, hwR, hwv⟩

 theorem rankStep_extensional (N : ZFCTransModel.{u}) (R H : N.carrier) :
    InternalRecursion.StepExtensional N SetFormula.rankStepFormula ![R, H] R := by
  intro x f g y hfg
  rw [stepRealize_rankStepFormula, stepRealize_rankStepFormula]
  constructor
  · intro h v
    rw [h v]
    constructor
    · rintro ⟨hvH, w, hwR, hwv⟩
      exact ⟨hvH, w, hwR, (hfg w v hwR).mp hwv⟩
    · rintro ⟨hvH, w, hwR, hwv⟩
      exact ⟨hvH, w, hwR, (hfg w v hwR).mpr hwv⟩
  · intro h v
    rw [h v]
    constructor
    · rintro ⟨hvH, w, hwR, hwv⟩
      exact ⟨hvH, w, hwR, (hfg w v hwR).mpr hwv⟩
    · rintro ⟨hvH, w, hwR, hwv⟩
      exact ⟨hvH, w, hwR, (hfg w v hwR).mp hwv⟩

/-- The internal graph assigning to every point its set of predecessor
ranks. -/
theorem exists_rank_graph (N : ZFCTransModel.{u}) (A R : N.carrier)
    (hRsub : R.1 ⊆ ZFSet.prod A.1 A.1)
    (hwf : WellFounded (fun x y : ZFSet.{u} => ZFSet.pair x y ∈ R.1)) :
    ∃ F : N.carrier,
      ZFSet.IsFunc A.1 (internalPowerset N
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A))
        (internalPowerset_mem N (Hartogs.hartogsOrdinal_mem N A))) F.1 ∧
      ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
        RankStepOn N.carrier R.1
          (internalPowerset N (Hartogs.hartogsOrdinal N A)
            (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1 := by
  let H : N.carrier := ⟨Hartogs.hartogsOrdinal N A, Hartogs.hartogsOrdinal_mem N A⟩
  let P : N.carrier := ⟨internalPowerset N H.1 H.2, internalPowerset_mem N H.2⟩
  let B : N.carrier := ⟨internalPowerset N P.1 P.2, internalPowerset_mem N P.2⟩
  obtain ⟨F, hF, hrec⟩ := InternalRecursion.internal_recursion_exists N
    SetFormula.rankStepFormula ![R, P] A B R hwf
    (rankStep_extensional N R P) (rankStep_unique N R P) (rankStep_total N R P) hRsub
  refine ⟨F, hF, ?_⟩
  intro x y hxy
  have h := hrec x y hxy
  rw [stepRealize_rankStepFormula] at h
  exact h

/-- Predecessors in an arbitrary base set, with no product-domain
restriction. -/
noncomputable def rankPred (N : ZFCTransModel.{u}) {A R x : ZFSet.{u}}
    (_hA : A ∈ N.carrier) : ZFSet.{u} :=
  ZFSet.sep (fun w => ZFSet.pair w x ∈ R) A

 theorem rankPred_mem (N : ZFCTransModel.{u}) {A R x : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hR : R ∈ N.carrier) (hx : x ∈ N.carrier) :
    rankPred (N := N) (A := A) (R := R) (x := x) hA ∈ N.carrier := by
  apply ZFCForcingTheorem.sep_mem_of_unaryRealize hA _
    (Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 0)
      (SetFormula.param 1)) ![⟨x, hx⟩, ⟨R, hR⟩]
  intro w _hw
  let _ := carrierStructure N.carrier
  change ((Architecture.pairMem (SetFormula.bvar 0) (SetFormula.param 0)
    (SetFormula.param 1)).Realize ![⟨x, hx⟩, ⟨R, hR⟩] ![w] ↔ _)
  rw [Architecture.realize_pairMem N.transitive N.pair_mem]
  simp only [SetFormula.realize_bvar, SetFormula.realize_param, Matrix.cons_val_zero,
    Matrix.cons_val_one]

@[simp] theorem mem_rankPred {N : ZFCTransModel.{u}} {A R x w : ZFSet.{u}}
    {hA : A ∈ N.carrier} :
    w ∈ rankPred (N := N) (A := A) (R := R) (x := x) hA ↔
      w ∈ A ∧ ZFSet.pair w x ∈ R := ZFSet.mem_sep

/-- The cover from predecessors to their values on an arbitrary base. -/
noncomputable def rankCover (N : ZFCTransModel.{u}) {A H : ZFSet.{u}}
    (R F x : ZFSet.{u}) (hA : A ∈ N.carrier) (hH : H ∈ N.carrier) : ZFSet.{u} :=
  ZFSet.pairSep (fun w v => ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ F)
    (rankPred (N := N) (A := A) (R := R) (x := x) hA)
    (OmegaOnePairing.usedSet N R F x hH hH)

 theorem rankCover_mem (N : ZFCTransModel.{u}) {A H R F x : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hH : H ∈ N.carrier) (hR : R ∈ N.carrier)
    (hx : x ∈ N.carrier) (hF : F ∈ N.carrier) :
    rankCover (N := N) (A := A) (H := H) R F x hA hH ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (rankPred_mem N hA hR hx) (OmegaOnePairing.usedSet_mem N R F x hH hH hR hx hF)
    (fun w v => ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ F)
    OmegaOnePairing.usedCoverFormula ![⟨R, hR⟩, ⟨x, hx⟩, ⟨F, hF⟩]
  intro v w
  rw [OmegaOnePairing.binaryRealize_usedCoverFormula N.transitive N.pair_mem]
  rfl

@[simp] theorem pair_mem_rankCover {N : ZFCTransModel.{u}} {A H R F x w v : ZFSet.{u}}
    {hA : A ∈ N.carrier} {hH : H ∈ N.carrier} :
    ZFSet.pair w v ∈ rankCover (N := N) (A := A) (H := H) R F x hA hH ↔
      w ∈ rankPred (N := N) (A := A) (R := R) (x := x) hA ∧
      v ∈ OmegaOnePairing.usedSet N R F x hH hH ∧
      ZFSet.pair w x ∈ R ∧ ZFSet.pair w v ∈ F := by
  rw [rankCover, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨w', hw, v', hv, he, h₁, h₂⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hw, hv, h₁, h₂⟩
  · rintro ⟨hw, hv, h₁, h₂⟩
    exact ⟨w, hw, v, hv, rfl, h₁, h₂⟩

 theorem isFunc_rankCover (N : ZFCTransModel.{u}) {A C H R F x : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hH : H ∈ N.carrier)
    (_hRsub : R ⊆ ZFSet.prod A A) (hF : ZFSet.IsFunc A C F)
    (hval : ∀ w, ZFSet.pair w x ∈ R → funcVal F w ∈ H) :
    ZFSet.IsFunc (rankPred (N := N) (A := A) (R := R) (x := x) hA)
      (OmegaOnePairing.usedSet N R F x hH hH)
      (rankCover (N := N) (A := A) (H := H) R F x hA hH) := by
  constructor
  · intro z hz
    rw [rankCover, ZFSet.mem_pairSep] at hz
    obtain ⟨w, hw, v, hv, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hw, hv⟩
  · intro w hw
    obtain ⟨hwA, hwR⟩ := (mem_rankPred (N := N) (A := A) (R := R) (x := x)).mp hw
    obtain ⟨v, hwv, huniq⟩ := hF.2 w hwA
    have hvval : v = funcVal F w :=
      isFunc_value_unique hF hwv (Hartogs.pair_funcVal hF hwA)
    have hvH : v ∈ H := by
      rw [hvval]
      exact hval w hwR
    have hvU : v ∈ OmegaOnePairing.usedSet N R F x hH hH :=
      (OmegaOnePairing.mem_usedSet N R F x v).mpr ⟨hvH, w, hwR, hwv⟩
    refine ⟨v, (pair_mem_rankCover (N := N) (A := A) (H := H)).mpr
      ⟨hw, hvU, hwR, hwv⟩, ?_⟩
    intro u hwu
    exact huniq u ((pair_mem_rankCover (N := N) (A := A) (H := H)).mp hwu).2.2.2

 theorem rankCover_surjective (N : ZFCTransModel.{u}) {A H R F x : ZFSet.{u}}
    (hA : A ∈ N.carrier) (hH : H ∈ N.carrier)
    (hRsub : R ⊆ ZFSet.prod A A) :
    CHGraphs.GraphSurjective (rankCover (N := N) (A := A) (H := H) R F x hA hH)
      (OmegaOnePairing.usedSet N R F x hH hH) := by
  intro v hv
  obtain ⟨_hvH, w, hwR, hwv⟩ := (OmegaOnePairing.mem_usedSet N R F x v).mp hv
  have hwP : w ∈ rankPred (N := N) (A := A) (R := R) (x := x) hA :=
    (mem_rankPred (N := N) (A := A) (R := R) (x := x)).mpr
      ⟨(ZFSet.pair_mem_prod.mp (hRsub hwR)).1, hwR⟩
  exact ⟨w, (pair_mem_rankCover (N := N) (A := A) (H := H)).mpr
    ⟨hwP, hv, hwR, hwv⟩⟩

/-- The value of a rank graph at a point is exactly its internally separated
set of predecessor values. -/
theorem rank_value_eq_usedSet (N : ZFCTransModel.{u}) (A R H : N.carrier)
    {F : N.carrier} {C : ZFSet.{u}}
    (hF : ZFSet.IsFunc A.1 C F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier R.1 (internalPowerset N H.1 H.2) F.1 x.1 y.1)
    {x : ZFSet.{u}} (hx : x ∈ A.1) :
    funcVal F.1 x = OmegaOnePairing.usedSet N R.1 F.1 x
      (internalPowerset_mem N H.2) (internalPowerset_mem N H.2) := by
  let xc : N.carrier := ⟨x, N.transitive A.2 hx⟩
  have hpair := Hartogs.pair_funcVal hF hx
  let yc : N.carrier := ⟨funcVal F.1 x, (mem_carrier_of_pair_mem F.2 hpair).2⟩
  have h := hrec xc yc hpair
  apply ZFSet.ext
  intro v
  constructor
  · intro hv
    have hvM : v ∈ N.carrier := N.transitive yc.2 hv
    have hv' := (h ⟨v, hvM⟩).mp hv
    apply (OmegaOnePairing.mem_usedSet N R.1 F.1 x v).mpr
    obtain ⟨w, hwR, hwv⟩ := hv'.2
    exact ⟨hv'.1, w.1, hwR, hwv⟩
  · intro hv
    obtain ⟨hvH, w, hwR, hwv⟩ := (OmegaOnePairing.mem_usedSet N R.1 F.1 x v).mp hv
    have hvM : v ∈ N.carrier := N.transitive (internalPowerset_mem N H.2) hvH
    apply (h ⟨v, hvM⟩).mpr
    have hwM := (mem_carrier_of_pair_mem R.2 hwR).1
    exact ⟨hvH, ⟨w, hwM⟩, hwR, hwv⟩

/-- Every value of the rank graph is an ordinal injecting into the base set,
and therefore a member of the base set's Hartogs ordinal. -/
theorem rank_value_properties (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hs : IsInternalWellOrder N.carrier A.1 r.1)
    (hwf : WellFounded (fun x y : ZFSet.{u} =>
      ZFSet.pair x y ∈ strictGraph A.1 r.1))
    (hωA : InternalInj N ZFSet.omega A.1)
    {F : N.carrier}
    (hF : ZFSet.IsFunc A.1 (internalPowerset N
      (internalPowerset N (Hartogs.hartogsOrdinal N A)
        (Hartogs.hartogsOrdinal_mem N A))
      (internalPowerset_mem N (Hartogs.hartogsOrdinal_mem N A))) F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier (strictGraph A.1 r.1)
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1) :
    ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A := by
  let H : N.carrier := ⟨Hartogs.hartogsOrdinal N A, Hartogs.hartogsOrdinal_mem N A⟩
  have hRsub : strictGraph A.1 r.1 ⊆ ZFSet.prod A.1 A.1 := strictGraph_subset _ _
  have hStrictM : strictGraph A.1 r.1 ∈ N.carrier :=
    strictGraph_mem N A.2 hs.relation_mem
  intro x
  refine hwf.induction (C := fun x => x ∈ A.1 →
    ZFSet.IsOrdinal (funcVal F.1 x) ∧ InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ H.1) x ?_
  intro x ih hxA
  have hval : funcVal F.1 x = OmegaOnePairing.usedSet N
      (strictGraph A.1 r.1) F.1 x (internalPowerset_mem N H.2) (internalPowerset_mem N H.2) :=
    rank_value_eq_usedSet N A ⟨strictGraph A.1 r.1, hStrictM⟩ H hF hrec hxA
  have hordinal : ZFSet.IsOrdinal (funcVal F.1 x) := by
    rw [hval]
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    constructor
    · intro β hβU α hαβ
      obtain ⟨hβH, w, hwR, hwβ⟩ :=
        (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 x β).mp hβU
      have hwA : w ∈ A.1 := (ZFSet.pair_mem_prod.mp (hRsub hwR)).1
      have hβval : β = funcVal F.1 w :=
        isFunc_value_unique hF hwβ (Hartogs.pair_funcVal hF hwA)
      have hwval := rank_value_eq_usedSet N A
        ⟨strictGraph A.1 r.1, hStrictM⟩ H hF hrec hwA
      rw [hβval, hwval] at hαβ
      obtain ⟨hαH, v, hvR, hvα⟩ :=
        (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 w α).mp hαβ
      have hvA : v ∈ A.1 := (ZFSet.pair_mem_prod.mp (hRsub hvR)).1
      have hvαval : α = funcVal F.1 v :=
        isFunc_value_unique hF hvα (Hartogs.pair_funcVal hF hvA)
      have hvX : ZFSet.pair v x ∈ strictGraph A.1 r.1 :=
        strictGraph_trans hs hvR hwR
      apply (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 x α).mpr
      refine ⟨?_, v, hvX, hvα⟩
      rw [hvαval]
      have hvH := (ih v hvX hvA).2.2
      have hvM := (mem_carrier_of_pair_mem F.2 (Hartogs.pair_funcVal hF hvA)).2
      exact (mem_internalPowerset N H.2).mpr
        ⟨hvM, (Hartogs.isOrdinal_hartogsOrdinal N A).subset_of_mem hvH⟩
    · intro β hβU
      obtain ⟨hβH, w, hwR, hwβ⟩ :=
        (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 x β).mp hβU
      have hwA : w ∈ A.1 := (ZFSet.pair_mem_prod.mp (hRsub hwR)).1
      have hβval : β = funcVal F.1 w :=
        isFunc_value_unique hF hwβ (Hartogs.pair_funcVal hF hwA)
      rw [hβval]
      exact (ih w hwR hwA).1
  have hUsedM : OmegaOnePairing.usedSet N (strictGraph A.1 r.1) F.1 x (internalPowerset_mem N H.2) (internalPowerset_mem N H.2) ∈
      N.carrier := OmegaOnePairing.usedSet_mem N (strictGraph A.1 r.1) F.1 x
    (internalPowerset_mem N H.2) (internalPowerset_mem N H.2) hStrictM (N.transitive A.2 hxA) F.2
  have hcoverM : rankCover (N := N) (A := A.1)
      (H := internalPowerset N H.1 H.2)
      (strictGraph A.1 r.1) F.1 x A.2 (internalPowerset_mem N H.2) ∈ N.carrier :=
    rankCover_mem N A.2 (internalPowerset_mem N H.2) hStrictM
      (N.transitive A.2 hxA) F.2
  have hcover : ZFSet.IsFunc
      (rankPred (N := N) (A := A.1) (R := strictGraph A.1 r.1) (x := x) A.2)
      (OmegaOnePairing.usedSet N (strictGraph A.1 r.1) F.1 x (internalPowerset_mem N H.2) (internalPowerset_mem N H.2))
      (rankCover (N := N) (A := A.1) (H := internalPowerset N H.1 H.2)
        (strictGraph A.1 r.1) F.1 x A.2 (internalPowerset_mem N H.2)) :=
    isFunc_rankCover N A.2 (internalPowerset_mem N H.2) hRsub hF (fun w hwR => by
      have hwA : w ∈ A.1 := (ZFSet.pair_mem_prod.mp (hRsub hwR)).1
      have hwH := (ih w hwR hwA).2.2
      have hwM := (mem_carrier_of_pair_mem F.2 (Hartogs.pair_funcVal hF hwA)).2
      exact (mem_internalPowerset N H.2).mpr
        ⟨hwM, (Hartogs.isOrdinal_hartogsOrdinal N A).subset_of_mem hwH⟩)
  have hback : InternalInj N
      (OmegaOnePairing.usedSet N (strictGraph A.1 r.1) F.1 x (internalPowerset_mem N H.2) (internalPowerset_mem N H.2))
      (rankPred (N := N) (A := A.1) (R := strictGraph A.1 r.1) (x := x) A.2) :=
    ZFCForcingHL.CantorBernstein.internalInjection_of_surjection
      ⟨hcoverM, hcover⟩
      (rankCover_surjective N A.2 (internalPowerset_mem N H.2) hRsub) hUsedM
  have hPM : rankPred (N := N) (A := A.1) (R := strictGraph A.1 r.1) (x := x) A.2 ∈
      N.carrier := rankPred_mem N A.2 hStrictM (N.transitive A.2 hxA)
  have hPsub : rankPred (N := N) (A := A.1) (R := strictGraph A.1 r.1) (x := x) A.2 ⊆
      A.1 := by
    intro w hw
    exact ((mem_rankPred (N := N) (A := A.1) (R := strictGraph A.1 r.1) (x := x)).mp hw).1
  have hPInj : InternalInj N
      (rankPred (N := N) (A := A.1) (R := strictGraph A.1 r.1) (x := x) A.2) A.1 :=
    ⟨Hartogs.inclusionGraph _ _, Hartogs.isInternalInj_inclusionGraph N hPM A.2 hPsub⟩
  have hinj : InternalInj N (funcVal F.1 x) A.1 := by
    rw [hval]
    exact InternalInj.trans hUsedM A.2 hback hPInj
  have hpair := Hartogs.pair_funcVal hF hxA
  have hvalueM : funcVal F.1 x ∈ N.carrier :=
    (mem_carrier_of_pair_mem F.2 hpair).2
  have hsub := Hartogs.subset_hartogsOrdinal_of_internalInj N A
    ⟨funcVal F.1 x, hvalueM⟩ hordinal hinj
  have hmem : funcVal F.1 x ∈ H.1 := by
    rcases hordinal.eq_or_mem_of_subset
      (Hartogs.isOrdinal_hartogsOrdinal N A) hsub with heq | hmem
    · exfalso
      apply Hartogs.not_internalInj_hartogsOrdinal N A hωA
      rwa [heq] at hinj
    · exact hmem
  exact ⟨hordinal, hinj, hmem⟩

/-- Rank values lie in the powerset of the Hartogs ordinal, not merely in
its double powerset. -/
theorem rank_value_mem_power (N : ZFCTransModel.{u}) (A _r : N.carrier)
    {F : N.carrier} {C : ZFSet.{u}} (hF : ZFSet.IsFunc A.1 C F.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A)
    {x : ZFSet.{u}} (hxA : x ∈ A.1) :
    funcVal F.1 x ∈ internalPowerset N (Hartogs.hartogsOrdinal N A)
      (Hartogs.hartogsOrdinal_mem N A) := by
  have hxH := (hprops x hxA).2.2
  have hxM := (mem_carrier_of_pair_mem F.2 (Hartogs.pair_funcVal hF hxA)).2
  exact (mem_internalPowerset N (Hartogs.hartogsOrdinal_mem N A)).mpr
    ⟨hxM, (Hartogs.isOrdinal_hartogsOrdinal N A).subset_of_mem hxH⟩

/-- Rank is strictly monotone. -/
theorem rank_strictMono (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hrM : r.1 ∈ N.carrier) {F : N.carrier} {C : ZFSet.{u}}
    (hF : ZFSet.IsFunc A.1 C F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier (strictGraph A.1 r.1)
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A)
    {y z : ZFSet.{u}} (hyz : ZFSet.pair y z ∈ strictGraph A.1 r.1) :
    funcVal F.1 y ∈ funcVal F.1 z := by
  have hyA : y ∈ A.1 := (ZFSet.pair_mem_prod.mp (strictGraph_subset _ _ hyz)).1
  have hzA : z ∈ A.1 := (ZFSet.pair_mem_prod.mp (strictGraph_subset _ _ hyz)).2
  have hzval := rank_value_eq_usedSet N A
    ⟨strictGraph A.1 r.1, strictGraph_mem N A.2 hrM⟩
    ⟨Hartogs.hartogsOrdinal N A, Hartogs.hartogsOrdinal_mem N A⟩ hF hrec hzA
  rw [hzval]
  exact (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 z
    (funcVal F.1 y)).mpr
    ⟨rank_value_mem_power N A r hF hprops hyA, y, hyz, Hartogs.pair_funcVal hF hyA⟩

/-- Equal ranks imply equal points by totality of the strict order. -/
theorem rank_injective (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hs : IsInternalWellOrder N.carrier A.1 r.1)
    {F : N.carrier} {C : ZFSet.{u}}
    (hF : ZFSet.IsFunc A.1 C F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier (strictGraph A.1 r.1)
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A)
    {y z : ZFSet.{u}} (hyA : y ∈ A.1) (hzA : z ∈ A.1)
    (heq : funcVal F.1 y = funcVal F.1 z) : y = z := by
  by_cases hne : y = z
  · exact hne
  rcases strictGraph_total hs hyA hzA hne with hyz | hzy
  · have hmem := rank_strictMono N A r hs.relation_mem hF hrec hprops hyz
    rw [heq] at hmem
    exact False.elim (ZFSet.mem_irrefl _ hmem)
  · have hmem := rank_strictMono N A r hs.relation_mem hF hrec hprops hzy
    rw [heq] at hmem
    exact False.elim (ZFSet.mem_irrefl _ hmem)

/-- Semantics of the successor relation on a carrier. -/
theorem binaryRealize_vnSucc (N : ZFCTransModel.{u}) (x y : N.carrier) :
    BinaryRealize N.carrier
      (ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1) (SetFormula.bvar 0))
      (fun i => Fin.elim0 i) x y ↔ y.1 = insert x.1 x.1 := by
  let _ := carrierStructure N.carrier
  change ((ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1)
    (SetFormula.bvar 0)).Realize (fun i => Fin.elim0 i) ![x, y] ↔ _)
  exact ZFCCohenLevy.realize_isVNSucc N.transitive _ _

/-- Functionality of successor for Replacement. -/
theorem successor_functional (N : ZFCTransModel.{u}) {s : ZFSet.{u}}
    (_hs : s ∈ N.carrier) : ∀ x : N.carrier, x.1 ∈ s →
      ∃! y : N.carrier, BinaryRealize N.carrier
        (ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1) (SetFormula.bvar 0))
        (fun i => Fin.elim0 i) x y := by
  intro x _hx
  let y : N.carrier := ⟨insert x.1 x.1, by
    simpa only [ZFSet.insert_eq] using union_pair_mem N (singleton_mem N x.2) x.2⟩
  refine ⟨y, (binaryRealize_vnSucc N x y).mpr rfl, ?_⟩
  intro z hz
  apply Subtype.ext
  exact (binaryRealize_vnSucc N x z).mp hz

/-- The image of an internal set under successor, by Replacement. -/
noncomputable def successorImage (N : ZFCTransModel.{u}) {s : ZFSet.{u}}
    (hs : s ∈ N.carrier) : ZFSet.{u} :=
  Classical.choose (N.replacement
    (ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1) (SetFormula.bvar 0))
    (fun i => Fin.elim0 i) hs (successor_functional N hs))

 theorem successorImage_mem (N : ZFCTransModel.{u}) {s : ZFSet.{u}}
    (hs : s ∈ N.carrier) : successorImage N hs ∈ N.carrier :=
  (Classical.choose_spec (N.replacement
    (ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1) (SetFormula.bvar 0))
    (fun i => Fin.elim0 i) hs (successor_functional N hs))).1

@[simp] theorem mem_successorImage (N : ZFCTransModel.{u}) {s y : ZFSet.{u}}
    (hs : s ∈ N.carrier) (hy : y ∈ N.carrier) :
    y ∈ successorImage N hs ↔ ∃ x : N.carrier, x.1 ∈ s ∧ y = insert x.1 x.1 := by
  let spec := (Classical.choose_spec (N.replacement
    (ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1) (SetFormula.bvar 0))
    (fun i => Fin.elim0 i) hs (successor_functional N hs))).2 ⟨y, hy⟩
  change y ∈ Classical.choose (N.replacement
    (ZFCCohenLevy.SetFormula.isVNSucc (SetFormula.bvar 1) (SetFormula.bvar 0))
    (fun i => Fin.elim0 i) hs (successor_functional N hs)) ↔ _
  rw [spec]
  constructor
  · rintro ⟨x, hxs, hxy⟩
    exact ⟨x, hxs, (binaryRealize_vnSucc N x ⟨y, hy⟩).mp hxy⟩
  · rintro ⟨x, hxs, rfl⟩
    exact ⟨x, hxs, (binaryRealize_vnSucc N x ⟨insert x.1 x.1, hy⟩).mpr rfl⟩

/-- The order type is the union of the successors of all rank values. -/
noncomputable def rankOrderType (N : ZFCTransModel.{u}) (A : N.carrier)
    {C F : ZFSet.{u}} (hFM : F ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F) : ZFSet.{u} :=
  (successorImage N (ZFCCohenLevy.graphRange_mem N A.2 hFM hF)).sUnion

 theorem rankOrderType_mem (N : ZFCTransModel.{u}) (A : N.carrier)
    {C F : ZFSet.{u}} (hFM : F ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F) : rankOrderType N A hFM hF ∈ N.carrier :=
  N.union_mem (successorImage_mem N (ZFCCohenLevy.graphRange_mem N A.2 hFM hF))

 theorem isOrdinal_rankOrderType (N : ZFCTransModel.{u}) (A _r : N.carrier)
    {F : N.carrier} {C : ZFSet.{u}} (hFM : F.1 ∈ N.carrier)
    (hF : ZFSet.IsFunc A.1 C F.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A) :
    ZFSet.IsOrdinal (rankOrderType N A hFM hF) := by
  apply RankHierarchy.isOrdinal_sUnion
  intro y hy
  have hyM := N.transitive (successorImage_mem N
    (ZFCCohenLevy.graphRange_mem N A.2 hFM hF)) hy
  obtain ⟨β, hβrange, rfl⟩ := (mem_successorImage N
    (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) hyM).mp hy
  have hβM := N.transitive (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) hβrange
  obtain ⟨x, hxA, hxβ⟩ := (ZFCCohenLevy.mem_graphRange N A.2 hFM hF ⟨β, hβM⟩).mp hβrange
  have hβval : β = funcVal F.1 x :=
    isFunc_value_unique hF hxβ (Hartogs.pair_funcVal hF hxA)
  rw [hβval]
  exact ZFSet.isOrdinal_succ (hprops x hxA).1

/-- Membership in the order type: either a rank itself or a rank of a strict
predecessor. -/
theorem mem_rankOrderType (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hrM : r.1 ∈ N.carrier) {F : N.carrier} {C : ZFSet.{u}}
    (hFM : F.1 ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier (strictGraph A.1 r.1)
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A)
    {α : ZFSet.{u}} (hαM : α ∈ N.carrier) :
    α ∈ rankOrderType N A hFM hF ↔ ∃ x z : ZFSet.{u}, x ∈ A.1 ∧ z ∈ A.1 ∧
      (x = z ∨ ZFSet.pair z x ∈ strictGraph A.1 r.1) ∧ α = funcVal F.1 z := by
  constructor
  · intro hα
    obtain ⟨β, hβsucc, hαβ⟩ := ZFSet.mem_sUnion.mp hα
    have hβM := N.transitive (successorImage_mem N
      (ZFCCohenLevy.graphRange_mem N A.2 hFM hF)) hβsucc
    obtain ⟨γ, hγrange, hβeq⟩ := (mem_successorImage N
      (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) hβM).mp hβsucc
    have hγM := N.transitive (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) hγrange
    obtain ⟨x, hxA, hxγ⟩ := (ZFCCohenLevy.mem_graphRange N A.2 hFM hF ⟨γ, hγM⟩).mp hγrange
    have hγval : γ = funcVal F.1 x :=
      isFunc_value_unique hF hxγ (Hartogs.pair_funcVal hF hxA)
    rw [hγval] at hβeq
    subst β
    rw [ZFSet.mem_insert_iff] at hαβ
    rcases hαβ with hαβ | hαβ
    · exact ⟨x, x, hxA, hxA, Or.inl rfl, hαβ.trans (isFunc_funcVal_eq hF
        (Hartogs.pair_funcVal hF hxA)).symm⟩
    · have hxval := rank_value_eq_usedSet N A
        ⟨strictGraph A.1 r.1, strictGraph_mem N A.2 hrM⟩
        ⟨Hartogs.hartogsOrdinal N A, Hartogs.hartogsOrdinal_mem N A⟩ hF hrec hxA
      rw [hxval] at hαβ
      obtain ⟨hαP, z, hzx, hzα⟩ :=
        (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 x α).mp hαβ
      have hzA : z ∈ A.1 := (ZFSet.pair_mem_prod.mp (strictGraph_subset _ _ hzx)).1
      have hzval : α = funcVal F.1 z :=
        isFunc_value_unique hF hzα (Hartogs.pair_funcVal hF hzA)
      exact ⟨x, z, hxA, hzA, Or.inr hzx, hzval⟩
  · rintro ⟨x, z, hxA, hzA, hxz, rfl⟩
    have hγrange : funcVal F.1 x ∈ ZFCCohenLevy.graphRange N A.2 F.2 hF := by
      have hxM := (mem_carrier_of_pair_mem hFM (Hartogs.pair_funcVal hF hxA)).2
      exact (ZFCCohenLevy.mem_graphRange N A.2 hFM hF ⟨funcVal F.1 x, hxM⟩).mpr
        ⟨⟨x, N.transitive A.2 hxA⟩, hxA, Hartogs.pair_funcVal hF hxA⟩
    have hγM := N.transitive (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) hγrange
    have hsucc : insert (funcVal F.1 x) (funcVal F.1 x) ∈ successorImage N
        (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) := by
      have hsM : insert (funcVal F.1 x) (funcVal F.1 x) ∈ N.carrier := by
        simpa only [ZFSet.insert_eq] using union_pair_mem N (singleton_mem N hγM) hγM
      exact (mem_successorImage N (ZFCCohenLevy.graphRange_mem N A.2 hFM hF) hsM).mpr
        ⟨⟨funcVal F.1 x, hγM⟩, hγrange, rfl⟩
    apply ZFSet.mem_sUnion_of_mem ?_ hsucc
    rcases hxz with rfl | hzx
    · exact ZFSet.mem_insert _ _
    · exact ZFSet.mem_insert_of_mem _ (rank_strictMono N A r hrM hF hrec hprops hzx)

/-- The inverse of the rank graph, restricted to the order type. -/
noncomputable def rankInverse (N : ZFCTransModel.{u}) (A : N.carrier)
    {C F : ZFSet.{u}} (hFM : F ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F) : ZFSet.{u} :=
  ZFSet.pairSep (fun α y => ZFSet.pair y α ∈ F) (rankOrderType N A hFM hF) A.1

 theorem rankInverse_mem (N : ZFCTransModel.{u}) (A : N.carrier)
    {C F : ZFSet.{u}} (hFM : F ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F) :
    rankInverse N A hFM hF ∈ N.carrier := by
  apply ZFCForcingTruth.UniformRepresentation.pairSep_mem_of_binaryFormula
    (rankOrderType_mem N A hFM hF) A.2 (fun α y => ZFSet.pair y α ∈ F)
    (Architecture.pairMem (SetFormula.bvar (n := 2) 0) (SetFormula.bvar 1)
      (SetFormula.param 0)) ![⟨F, hFM⟩]
  intro α y
  let _ := carrierStructure N.carrier
  simp [BinaryRealize, Architecture.realize_pairMem N.transitive N.pair_mem]

@[simp] theorem pair_mem_rankInverse (N : ZFCTransModel.{u}) (A : N.carrier)
    {C F α y : ZFSet.{u}} (hFM : F ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F) :
    ZFSet.pair α y ∈ rankInverse N A hFM hF ↔
      α ∈ rankOrderType N A hFM hF ∧ y ∈ A.1 ∧ ZFSet.pair y α ∈ F := by
  rw [rankInverse, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨α', hα, y', hy, hp, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact ⟨hα, hy, hrel⟩
  · rintro ⟨hα, hy, hrel⟩
    exact ⟨α, hα, y, hy, rfl, hrel⟩

 theorem isFunc_rankInverse (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hs : IsInternalWellOrder N.carrier A.1 r.1) {F : N.carrier} {C : ZFSet.{u}}
    (hFM : F.1 ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier (strictGraph A.1 r.1)
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A) :
    ZFSet.IsFunc (rankOrderType N A hFM hF) A.1 (rankInverse N A hFM hF) := by
  constructor
  · intro z hz
    rw [rankInverse, ZFSet.mem_pairSep] at hz
    obtain ⟨α, hα, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hα, hy⟩
  · intro α hαOT
    have hαM := N.transitive (rankOrderType_mem N A hFM hF) hαOT
    obtain ⟨x, z, hxA, hzA, hxz, hαval⟩ :=
      (mem_rankOrderType N A r hs.relation_mem hFM hF hrec hprops hαM).mp hαOT
    have hzpair : ZFSet.pair z α ∈ F.1 := by
      rw [hαval]
      exact Hartogs.pair_funcVal hF hzA
    refine ⟨z, (pair_mem_rankInverse N A hFM hF).mpr ⟨hαOT, hzA, hzpair⟩, ?_⟩
    intro y hy
    have hyA := (pair_mem_rankInverse N A hFM hF).mp hy |>.2.1
    have hypair := (pair_mem_rankInverse N A hFM hF).mp hy |>.2.2
    have hyval : α = funcVal F.1 y :=
      isFunc_value_unique hF hypair (Hartogs.pair_funcVal hF hyA)
    exact rank_injective N A r hs hF hrec hprops hyA hzA (hyval.symm.trans hαval)

 theorem graphInjective_rankInverse (N : ZFCTransModel.{u}) (A : N.carrier)
    {C F : ZFSet.{u}} (hFM : F ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F) :
    CHGraphs.GraphInjective (rankInverse N A hFM hF) (rankOrderType N A hFM hF) := by
  intro α₁ hα₁ α₂ hα₂ y h₁ h₂
  have hf₁ := (pair_mem_rankInverse N A hFM hF).mp h₁ |>.2.2
  have hf₂ := (pair_mem_rankInverse N A hFM hF).mp h₂ |>.2.2
  exact isFunc_value_unique hF hf₁ hf₂

/-- The inverse rank graph codes exactly the original non-strict order. -/
theorem orderCode_rankInverse (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hs : IsInternalWellOrder N.carrier A.1 r.1)
    {F : N.carrier} {C : ZFSet.{u}}
    (hFM : F.1 ∈ N.carrier) (hF : ZFSet.IsFunc A.1 C F.1)
    (hrec : ∀ x y : N.carrier, ZFSet.pair x.1 y.1 ∈ F.1 →
      RankStepOn N.carrier (strictGraph A.1 r.1)
        (internalPowerset N (Hartogs.hartogsOrdinal N A)
          (Hartogs.hartogsOrdinal_mem N A)) F.1 x.1 y.1)
    (hprops : ∀ x ∈ A.1, ZFSet.IsOrdinal (funcVal F.1 x) ∧
      InternalInj N (funcVal F.1 x) A.1 ∧
      funcVal F.1 x ∈ Hartogs.hartogsOrdinal N A) :
    Hartogs.orderCode A.1 (rankInverse N A hFM hF) (rankOrderType N A hFM hF) = r.1 := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    rw [Hartogs.orderCode, ZFSet.mem_pairSep] at hz
    obtain ⟨m, hmA, n, hnA, rfl, x, y, hxOT, hyOT, hxy, hxG, hyG⟩ := hz
    obtain ⟨_hxOT, hmA', hxF⟩ := (pair_mem_rankInverse N A hFM hF).mp hxG
    obtain ⟨_hyOT, hnA', hyF⟩ := (pair_mem_rankInverse N A hFM hF).mp hyG
    have hxval : x = funcVal F.1 m :=
      isFunc_value_unique hF hxF (Hartogs.pair_funcVal hF hmA')
    have hyval : y = funcVal F.1 n :=
      isFunc_value_unique hF hyF (Hartogs.pair_funcVal hF hnA')
    rcases hxy with hxy | hxy
    · have hnval := rank_value_eq_usedSet N A
        ⟨strictGraph A.1 r.1, strictGraph_mem N A.2 hs.relation_mem⟩
        ⟨Hartogs.hartogsOrdinal N A, Hartogs.hartogsOrdinal_mem N A⟩ hF hrec hnA'
      rw [hyval, hnval] at hxy
      obtain ⟨hxP, m', hmn, hmx⟩ :=
        (OmegaOnePairing.mem_usedSet N (strictGraph A.1 r.1) F.1 n x).mp hxy
      have hm'A : m' ∈ A.1 := (ZFSet.pair_mem_prod.mp (strictGraph_subset _ _ hmn)).1
      have hm'val : x = funcVal F.1 m' :=
        isFunc_value_unique hF hmx (Hartogs.pair_funcVal hF hm'A)
      have hmeq : m' = m := rank_injective N A r hs hF hrec hprops hm'A hmA'
        (hm'val.symm.trans hxval)
      subst m'
      exact (pair_mem_strictGraph.mp hmn).2.2.1
    · have hmeq : m = n := rank_injective N A r hs hF hrec hprops hmA' hnA'
        (by rw [← hxval, ← hyval, hxy])
      subst n
      exact hs.refl m hmA'
  · intro hz
    have hzprod := hs.subset_prod hz
    obtain ⟨m, hmA, n, hnA, rfl⟩ := ZFSet.mem_prod.mp hzprod
    by_cases hmn : m = n
    · subst n
      have hxOT : funcVal F.1 m ∈ rankOrderType N A hFM hF := by
        apply (mem_rankOrderType N A r hs.relation_mem hFM hF hrec hprops
          (mem_carrier_of_pair_mem hFM (Hartogs.pair_funcVal hF hmA)).2).mpr
        exact ⟨m, m, hmA, hmA, Or.inl rfl, rfl⟩
      apply Hartogs.pair_mem_orderCode.mpr
      exact ⟨hmA, hmA, funcVal F.1 m, funcVal F.1 m, hxOT, hxOT, Or.inr rfl,
        (pair_mem_rankInverse N A hFM hF).mpr
          ⟨hxOT, hmA, Hartogs.pair_funcVal hF hmA⟩,
        (pair_mem_rankInverse N A hFM hF).mpr
          ⟨hxOT, hmA, Hartogs.pair_funcVal hF hmA⟩⟩
    · have hstrict : ZFSet.pair m n ∈ strictGraph A.1 r.1 :=
        pair_mem_strictGraph.mpr ⟨hmA, hnA, hz, hmn⟩
      have hxOT : funcVal F.1 m ∈ rankOrderType N A hFM hF := by
        apply (mem_rankOrderType N A r hs.relation_mem hFM hF hrec hprops
          (mem_carrier_of_pair_mem hFM (Hartogs.pair_funcVal hF hmA)).2).mpr
        exact ⟨m, m, hmA, hmA, Or.inl rfl, rfl⟩
      have hyOT : funcVal F.1 n ∈ rankOrderType N A hFM hF := by
        apply (mem_rankOrderType N A r hs.relation_mem hFM hF hrec hprops
          (mem_carrier_of_pair_mem hFM (Hartogs.pair_funcVal hF hnA)).2).mpr
        exact ⟨n, n, hnA, hnA, Or.inl rfl, rfl⟩
      apply Hartogs.pair_mem_orderCode.mpr
      exact ⟨hmA, hnA, funcVal F.1 m, funcVal F.1 n, hxOT, hyOT,
        Or.inl (rank_strictMono N A r hs.relation_mem hF hrec hprops hstrict),
        (pair_mem_rankInverse N A hFM hF).mpr
          ⟨hxOT, hmA, Hartogs.pair_funcVal hF hmA⟩,
        (pair_mem_rankInverse N A hFM hF).mpr
          ⟨hyOT, hnA, Hartogs.pair_funcVal hF hnA⟩⟩

/-- Every internal well-order with external well-foundedness has an internal
ordinal order type and an internal order code for it. -/
theorem exists_orderType_code (N : ZFCTransModel.{u}) (A r : N.carrier)
    (hs : IsInternalWellOrder N.carrier A.1 r.1)
    (hwf : WellFounded (fun x y : ZFSet.{u} =>
      ZFSet.pair x y ∈ strictGraph A.1 r.1))
    (hωA : InternalInj N ZFSet.omega A.1) :
    ∃ δ G : ZFSet.{u}, δ ∈ N.carrier ∧ ZFSet.IsOrdinal δ ∧ G ∈ N.carrier ∧
      ZFSet.IsFunc δ A.1 G ∧ CHGraphs.GraphInjective G δ ∧
      Hartogs.orderCode A.1 G δ = r.1 := by
  let R : N.carrier := ⟨strictGraph A.1 r.1, strictGraph_mem N A.2 hs.relation_mem⟩
  obtain ⟨F, hF, hrec⟩ := exists_rank_graph N A R (strictGraph_subset _ _) hwf
  have hprops := rank_value_properties N A r hs hwf hωA hF hrec
  exact ⟨rankOrderType N A F.2 hF, rankInverse N A F.2 hF,
    rankOrderType_mem N A F.2 hF, isOrdinal_rankOrderType N A r F.2 hF hprops,
    rankInverse_mem N A F.2 hF, isFunc_rankInverse N A r hs F.2 hF hrec hprops,
    graphInjective_rankInverse N A F.2 hF, orderCode_rankInverse N A r hs F.2 hF hrec hprops⟩

/-- The range of an injection restricted to a relation, regarded as a real.
The full model is used only to define the external code; recovery assumes the
code and the same injection belong to the model being inspected. -/
noncomputable def relationCode (F r : ZFSet.{u}) : ZFSet.{u} :=
  ZFCForcingHL.CohenLevy.graphRange fullZFCTransModel
    (mem_fullZFCTransModel
      (ZFCForcingHL.CohenLevy.restrictGraph fullZFCTransModel
        (mem_fullZFCTransModel F) (mem_fullZFCTransModel r))) fullZFCTransModel.omega_mem

@[simp] theorem mem_relationCode {F r y : ZFSet.{u}} :
    y ∈ relationCode F r ↔ y ∈ ZFSet.omega ∧
      ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ F ∧ x ∈ r := by
  rw [relationCode, ZFCForcingHL.CohenLevy.mem_graphRange]
  constructor
  · rintro ⟨hyω, x, hx⟩
    exact ⟨hyω, x, (ZFCForcingHL.CohenLevy.pair_mem_restrictGraph
      fullZFCTransModel (mem_fullZFCTransModel F) (mem_fullZFCTransModel r)).mp hx |>.1,
      (ZFCForcingHL.CohenLevy.pair_mem_restrictGraph
      fullZFCTransModel (mem_fullZFCTransModel F) (mem_fullZFCTransModel r)).mp hx |>.2⟩
  · rintro ⟨hyω, x, hxF, hxr⟩
    exact ⟨hyω, x, (ZFCForcingHL.CohenLevy.pair_mem_restrictGraph
      fullZFCTransModel (mem_fullZFCTransModel F) (mem_fullZFCTransModel r)).mpr
      ⟨hxF, hxr⟩⟩

 theorem relationCode_subset_omega (F r : ZFSet.{u}) : relationCode F r ⊆ ZFSet.omega := by
  intro y hy
  exact (mem_relationCode.mp hy).1

/-- If the code of a relation belongs to a model containing the same
injection, then the relation itself is recovered internally. -/
theorem relation_of_code_mem (N : ZFCTransModel.{u}) {F : ZFSet.{u}}
    (hF : IsInternalInj N F (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega)
    {r : ZFSet.{u}} (hr : r ⊆ ZFSet.prod ZFSet.omega ZFSet.omega)
    (hcode : relationCode F r ∈ N.carrier) : r ∈ N.carrier := by
  have hA : ZFSet.prod ZFSet.omega ZFSet.omega ∈ N.carrier :=
    CohenAdd.prod_mem N N.omega_mem N.omega_mem
  let inv : ZFSet.{u} := CHGraphs.inverseGraph F
    (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega
  have hinvM : inv ∈ N.carrier := inverseGraph_mem N hF.isInternalMap.1 hA N.omega_mem
  let invRest : ZFSet.{u} := ZFCForcingHL.CohenLevy.restrictGraph N hinvM hcode
  have hinvRestM : invRest ∈ N.carrier :=
    ZFCForcingHL.CohenLevy.restrictGraph_mem N hinvM hcode
  let recovered : ZFSet.{u} := ZFCForcingHL.CohenLevy.graphRange N hinvRestM hA
  have pair_mem_inv {y z : ZFSet.{u}} :
      ZFSet.pair y z ∈ inv ↔ y ∈ ZFSet.omega ∧
        z ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧ ZFSet.pair z y ∈ F := by
    exact CHGraphs.mem_inverseGraph
  have pair_mem_invRest {y z : ZFSet.{u}} :
      ZFSet.pair y z ∈ invRest ↔ ZFSet.pair y z ∈ inv ∧ y ∈ relationCode F r := by
    exact ZFCForcingHL.CohenLevy.pair_mem_restrictGraph N hinvM hcode
  have mem_recovered {z : ZFSet.{u}} :
      z ∈ recovered ↔ z ∈ ZFSet.prod ZFSet.omega ZFSet.omega ∧
        ∃ y : ZFSet.{u}, ZFSet.pair y z ∈ invRest := by
    exact ZFCForcingHL.CohenLevy.mem_graphRange N hinvRestM hA
  have heq : recovered = r := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨hzA, y, hy⟩ := mem_recovered.mp hz
      obtain ⟨hyinv, hycode⟩ := pair_mem_invRest.mp hy
      obtain ⟨hyω, _hzA, hzF⟩ := pair_mem_inv.mp hyinv
      obtain ⟨_hyω, x, hxF, hxr⟩ := mem_relationCode.mp hycode
      have hxA : x ∈ ZFSet.prod ZFSet.omega ZFSet.omega := hr hxr
      have hxz : x = z := hF.2 x hxA z hzA y hxF hzF
      simpa [hxz] using hxr
    · intro hzr
      have hzA : z ∈ ZFSet.prod ZFSet.omega ZFSet.omega := hr hzr
      obtain ⟨y, hzF, _⟩ := hF.isInternalMap.2.2 z hzA
      have hyω : y ∈ ZFSet.omega :=
        (ZFSet.pair_mem_prod.mp (hF.isInternalMap.2.1 hzF)).2
      have hycode : y ∈ relationCode F r := mem_relationCode.mpr ⟨hyω, z, hzF, hzr⟩
      have hyinv : ZFSet.pair y z ∈ inv := pair_mem_inv.mpr ⟨hyω, hzA, hzF⟩
      exact mem_recovered.mpr ⟨hzA, y, pair_mem_invRest.mpr ⟨hyinv, hycode⟩⟩
  have hrecM : recovered ∈ N.carrier :=
    ZFCForcingHL.CohenLevy.graphRange_mem N hinvRestM hA
  rwa [heq] at hrecM

/-- The external set of ordinals of a transitive model. -/
noncomputable def ordinalCarrier (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) : ZFSet.{u} :=
  letI := hM.to_subtype
  letI : Small.{u} M.carrier := Countable.toSmall _
  ZFSet.sep (fun α => α ∈ M.carrier ∧ ZFSet.IsOrdinal α)
    (ZFSet.range (fun x : M.carrier => x.1))

@[simp] theorem mem_ordinalCarrier {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {α : ZFSet.{u}} :
    α ∈ ordinalCarrier M hM ↔ α ∈ M.carrier ∧ ZFSet.IsOrdinal α := by
  let _ := hM.to_subtype
  let _ : Small.{u} M.carrier := Countable.toSmall _
  rw [ordinalCarrier, ZFSet.mem_sep, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x, rfl⟩, hxM, hα⟩
    exact ⟨hxM, hα⟩
  · rintro ⟨hαM, hαord⟩
    exact ⟨⟨⟨α, hαM⟩, rfl⟩, hαM, hαord⟩

 theorem isOrdinal_ordinalCarrier (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) :
    ZFSet.IsOrdinal (ordinalCarrier M hM) := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro β hβ α hαβ
    have hβdata := (mem_ordinalCarrier hM).mp hβ
    exact (mem_ordinalCarrier hM).mpr
      ⟨M.transitive hβdata.1 hαβ, hβdata.2.mem hαβ⟩
  · intro β hβ
    exact ((mem_ordinalCarrier hM).mp hβ).2

 theorem ordinalCarrier_not_mem (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) :
    ordinalCarrier M hM ∉ M.carrier := by
  intro hδ
  exact ZFSet.mem_irrefl _ ((mem_ordinalCarrier hM).mpr ⟨hδ, isOrdinal_ordinalCarrier M hM⟩)

 theorem ordinalCarrier_not_mem_of_sameOrdinals {M N : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hSame : OrdinalPreservation.SameOrdinals M N) :
    ordinalCarrier M hM ∉ N.carrier := by
  intro hδ
  exact ordinalCarrier_not_mem M hM
    ((hSame (ordinalCarrier M hM) (isOrdinal_ordinalCarrier M hM)).mpr hδ)

 theorem ordinalCarrier_countable {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) : {x : ZFSet.{u} | x ∈ ordinalCarrier M hM}.Countable := by
  apply Set.Countable.mono _ hM
  intro x hx
  exact ((mem_ordinalCarrier hM).mp hx).1

 theorem omega_subset_ordinalCarrier (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) :
    ZFSet.omega ⊆ ordinalCarrier M hM := by
  intro x hx
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hx
  exact (mem_ordinalCarrier hM).mpr
    ⟨CohenLevy.natZ_mem_carrier M n, isOrdinal_omega.mem (natZ_mem_omega n)⟩

/-- The functional graph of an external enumeration into the naturals. -/
noncomputable def enumGraph (δ : ZFSet.{u}) (e : ↥δ → ℕ) : ZFSet.{u} :=
  ZFSet.range (fun x : ↥δ => ZFSet.pair x.1 (natZ (e x)))

 theorem isFunc_enumGraph {δ : ZFSet.{u}} (e : ↥δ → ℕ) :
    ZFSet.IsFunc δ ZFSet.omega (enumGraph δ e) := by
  constructor
  · intro z hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨i.2, natZ_mem_omega (e i)⟩
  · intro x hx
    let i : ↥δ := ⟨x, hx⟩
    refine ⟨natZ (e i), ZFSet.mem_range.mpr ⟨i, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hy
    have hj' := ZFSet.pair_inj.mp hj
    have hji : j = i := Subtype.ext hj'.1
    subst j
    exact hj'.2.symm

 theorem graphInjective_enumGraph {δ : ZFSet.{u}} {e : ↥δ → ℕ}
    (he : Function.Injective e) : CHGraphs.GraphInjective (enumGraph δ e) δ := by
  intro x₁ hx₁ x₂ hx₂ y h₁ h₂
  obtain ⟨i, hi⟩ := ZFSet.mem_range.mp h₁
  obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h₂
  have hi' := ZFSet.pair_inj.mp hi
  have hj' := ZFSet.pair_inj.mp hj
  have heij : e i = e j := natZ_injective (hi'.2.trans hj'.2.symm)
  have hij : i = j := he heij
  exact hi'.1.symm.trans ((congrArg Subtype.val hij).trans hj'.1)

/-- An injective enumeration of the external ordinals of a countable model. -/
noncomputable def forbiddenEnum {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) : ↥(ordinalCarrier M hM) → ℕ :=
  Classical.choose (Set.countable_iff_exists_injective.mp (ordinalCarrier_countable hM))

 theorem forbiddenEnum_injective {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) : Function.Injective (forbiddenEnum hM) :=
  Classical.choose_spec (Set.countable_iff_exists_injective.mp (ordinalCarrier_countable hM))

/-- Cantor--Bernstein supplies a bijection between the external ordinals and
`ω`, not merely an injection. -/
theorem exists_ordinal_bijection (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) :
    ∃ f : ZFSet.{u}, ZFSet.IsFunc (ordinalCarrier M hM) ZFSet.omega f ∧
      CHGraphs.GraphInjective f (ordinalCarrier M hM) ∧
      CHGraphs.GraphSurjective f ZFSet.omega := by
  let δ := ordinalCarrier M hM
  let e := forbiddenEnum hM
  have hf : IsInternalInj fullZFCTransModel (enumGraph δ e) δ ZFSet.omega :=
    ⟨⟨mem_fullZFCTransModel _, isFunc_enumGraph e⟩,
      graphInjective_enumGraph (forbiddenEnum_injective hM)⟩
  have hg : IsInternalInj fullZFCTransModel
      (Hartogs.inclusionGraph ZFSet.omega δ) ZFSet.omega δ :=
    Hartogs.isInternalInj_inclusionGraph fullZFCTransModel
      (mem_fullZFCTransModel _) (mem_fullZFCTransModel _)
      (omega_subset_ordinalCarrier M hM)
  have hcb := ZFCForcingHL.CantorBernstein.internal_cantor_bernstein hf hg
  obtain ⟨f, hfBij⟩ := hcb
  refine ⟨f, hfBij.1.1.2, hfBij.1.2, ?_⟩
  intro y hy
  obtain ⟨x, _hx, hxy⟩ := hfBij.2 y hy
  exact ⟨x, hxy⟩

/-- The chosen external bijection used for the forbidden order code. -/
noncomputable def forbiddenCodeGraph {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) : ZFSet.{u} :=
  Classical.choose (exists_ordinal_bijection M hM)

 theorem forbiddenCodeGraph_spec {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) :
    ZFSet.IsFunc (ordinalCarrier M hM) ZFSet.omega (forbiddenCodeGraph hM) ∧
      CHGraphs.GraphInjective (forbiddenCodeGraph hM) (ordinalCarrier M hM) ∧
      CHGraphs.GraphSurjective (forbiddenCodeGraph hM) ZFSet.omega :=
  Classical.choose_spec (exists_ordinal_bijection M hM)

/-- A preimage of a natural under a surjective graph from an ordinal. -/
noncomputable def ordinalPreimage {δ f : ZFSet.{u}}
    (hf : ZFSet.IsFunc δ ZFSet.omega f)
    (hsurj : CHGraphs.GraphSurjective f ZFSet.omega) (x : ↥ZFSet.omega) : ↥δ :=
  ⟨Classical.choose (hsurj x.1 x.2),
    CHGraphs.pair_mem_left hf (Classical.choose_spec (hsurj x.1 x.2))⟩

 theorem ordinalPreimage_spec {δ f : ZFSet.{u}}
    (hf : ZFSet.IsFunc δ ZFSet.omega f)
    (hsurj : CHGraphs.GraphSurjective f ZFSet.omega) (x : ↥ZFSet.omega) :
    ZFSet.pair (ordinalPreimage hf hsurj x).1 x.1 ∈ f :=
  Classical.choose_spec (hsurj x.1 x.2)

 theorem ordinalPreimage_unique {δ f : ZFSet.{u}}
    (hf : ZFSet.IsFunc δ ZFSet.omega f)
    (hinj : CHGraphs.GraphInjective f δ)
    (hsurj : CHGraphs.GraphSurjective f ZFSet.omega)
    (x : ↥ZFSet.omega) {α : ZFSet.{u}} (hα : α ∈ δ)
    (h : ZFSet.pair α x.1 ∈ f) : α = (ordinalPreimage hf hsurj x).1 :=
  hinj α hα (ordinalPreimage hf hsurj x).1 (ordinalPreimage hf hsurj x).2 x.1 h
    (ordinalPreimage_spec hf hsurj x)

/-- Entries of the order code are precisely comparisons of the chosen
preimages. -/
theorem orderCode_entry_iff {δ f : ZFSet.{u}}
    (hf : ZFSet.IsFunc δ ZFSet.omega f)
    (hinj : CHGraphs.GraphInjective f δ)
    (hsurj : CHGraphs.GraphSurjective f ZFSet.omega) (x y : ↥ZFSet.omega) :
    (∃ α β : ZFSet.{u}, α ∈ δ ∧ β ∈ δ ∧ (α ∈ β ∨ α = β) ∧
      ZFSet.pair α x.1 ∈ f ∧ ZFSet.pair β y.1 ∈ f) ↔
      ((ordinalPreimage hf hsurj x).1 ∈ (ordinalPreimage hf hsurj y).1 ∨
        (ordinalPreimage hf hsurj x).1 = (ordinalPreimage hf hsurj y).1) := by
  constructor
  · rintro ⟨α, β, hα, hβ, hle, hx, hy⟩
    have hα' := ordinalPreimage_unique hf hinj hsurj x hα hx
    have hβ' := ordinalPreimage_unique hf hinj hsurj y hβ hy
    simpa [hα', hβ'] using hle
  · intro hle
    exact ⟨(ordinalPreimage hf hsurj x).1, (ordinalPreimage hf hsurj y).1,
      (ordinalPreimage hf hsurj x).2, (ordinalPreimage hf hsurj y).2, hle,
      ordinalPreimage_spec hf hsurj x, ordinalPreimage_spec hf hsurj y⟩

/-- A bijection from an ordinal onto `ω` makes its order code an internal
well-order. -/
theorem isInternalWellOrder_orderCode (N : ZFCTransModel.{u})
    {δ f : ZFSet.{u}} (hδord : ZFSet.IsOrdinal δ)
    (hrM : Hartogs.orderCode ZFSet.omega f δ ∈ N.carrier)
    (hf : ZFSet.IsFunc δ ZFSet.omega f)
    (hinj : CHGraphs.GraphInjective f δ)
    (hsurj : CHGraphs.GraphSurjective f ZFSet.omega) :
    IsInternalWellOrder N.carrier ZFSet.omega (Hartogs.orderCode ZFSet.omega f δ) := by
  let pre := ordinalPreimage hf hsurj
  have hentry := orderCode_entry_iff hf hinj hsurj
  have hsub : Hartogs.orderCode ZFSet.omega f δ ⊆
      ZFSet.prod ZFSet.omega ZFSet.omega := by
    intro z hz
    rw [Hartogs.orderCode, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  refine {
    relation_mem := hrM
    subset_prod := hsub
    refl := ?_
    antisymm := ?_
    trans := ?_
    total := ?_
    least := ?_ }
  · intro x hx
    let xc : ↥ZFSet.omega := ⟨x, hx⟩
    apply Hartogs.pair_mem_orderCode.mpr
    exact ⟨hx, hx, (pre xc).1, (pre xc).1, (pre xc).2, (pre xc).2,
      Or.inr rfl, ordinalPreimage_spec hf hsurj xc, ordinalPreimage_spec hf hsurj xc⟩
  · intro x y hx hy hxy hyx
    let xc : ↥ZFSet.omega := ⟨x, hx⟩
    let yc : ↥ZFSet.omega := ⟨y, hy⟩
    have hle₁ := (hentry xc yc).mp (Hartogs.pair_mem_orderCode.mp hxy).2.2
    have hle₂ := (hentry yc xc).mp (Hartogs.pair_mem_orderCode.mp hyx).2.2
    have hpre : pre xc = pre yc := by
      apply Subtype.ext
      rcases hle₁ with h₁ | h₁
      · rcases hle₂ with h₂ | h₂
        · exact False.elim (ZFSet.mem_asymm h₁ h₂)
        · exact h₂.symm
      · exact h₁
    have hxF := ordinalPreimage_spec hf hsurj xc
    have hyF := ordinalPreimage_spec hf hsurj yc
    change (ordinalPreimage hf hsurj xc) = (ordinalPreimage hf hsurj yc) at hpre
    rw [hpre] at hxF
    exact isFunc_value_unique hf hxF hyF
  · intro x y z hx hy hz hxy hyz
    let xc : ↥ZFSet.omega := ⟨x, hx⟩
    let yc : ↥ZFSet.omega := ⟨y, hy⟩
    let zc : ↥ZFSet.omega := ⟨z, hz⟩
    have hle₁ := (hentry xc yc).mp (Hartogs.pair_mem_orderCode.mp hxy).2.2
    have hle₂ := (hentry yc zc).mp (Hartogs.pair_mem_orderCode.mp hyz).2.2
    apply Hartogs.pair_mem_orderCode.mpr
    refine ⟨hx, hz, (hentry xc zc).mpr ?_⟩
    rcases hle₁ with h₁ | h₁
    · rcases hle₂ with h₂ | h₂
      · exact Or.inl ((hδord.mem (pre zc).2).mem_trans h₁ h₂)
      · rw [h₂] at h₁
        exact Or.inl h₁
    · rw [← h₁] at hle₂
      exact hle₂
  · intro x y hx hy
    let xc : ↥ZFSet.omega := ⟨x, hx⟩
    let yc : ↥ZFSet.omega := ⟨y, hy⟩
    rcases ZFSet.IsOrdinal.mem_trichotomous
      (hδord.mem (pre xc).2) (hδord.mem (pre yc).2) with h | h | h
    · exact Or.inl (Hartogs.pair_mem_orderCode.mpr
        ⟨hx, hy, (hentry xc yc).mpr (Or.inl h)⟩)
    · exact Or.inl (Hartogs.pair_mem_orderCode.mpr
        ⟨hx, hy, (hentry xc yc).mpr (Or.inr h)⟩)
    · exact Or.inr (Hartogs.pair_mem_orderCode.mpr
        ⟨hy, hx, (hentry yc xc).mpr (Or.inl h)⟩)
  · intro b _hbM hba hbne
    obtain ⟨x, hx⟩ : ∃ x, x ∈ b := by
      by_contra h
      push Not at h
      exact hbne ((ZFSet.eq_empty _).mpr h)
    let xc : ↥ZFSet.omega := ⟨x, hba hx⟩
    let S : Set ZFSet.{u} := {α | ∃ x : ↥ZFSet.omega, x.1 ∈ b ∧ α = (pre x).1}
    have hSne : S.Nonempty := ⟨(pre xc).1, xc, hx, rfl⟩
    obtain ⟨m, hmS, hmin⟩ := ZFSet.mem_wf.has_min S hSne
    obtain ⟨y, hyb, rfl⟩ := hmS
    refine ⟨y.1, hyb, ?_⟩
    intro z hzb
    let zc : ↥ZFSet.omega := ⟨z, hba hzb⟩
    apply Hartogs.pair_mem_orderCode.mpr
    refine ⟨hba hyb, hba hzb, (hentry y zc).mpr ?_⟩
    rcases ZFSet.IsOrdinal.mem_trichotomous
      (hδord.mem (pre y).2) (hδord.mem (pre zc).2) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hmin (pre zc).1 ⟨zc, hzb, rfl⟩ h)

/-- The strict order code is externally well-founded via ordinal ranks of the
preimages. -/
theorem wellFounded_orderCode (_N : ZFCTransModel.{u})
    {δ f : ZFSet.{u}} (_hδord : ZFSet.IsOrdinal δ)
    (hf : ZFSet.IsFunc δ ZFSet.omega f)
    (hinj : CHGraphs.GraphInjective f δ)
    (hsurj : CHGraphs.GraphSurjective f ZFSet.omega) :
    WellFounded (fun x y : ZFSet.{u} =>
      ZFSet.pair x y ∈ strictGraph ZFSet.omega (Hartogs.orderCode ZFSet.omega f δ)) := by
  let pre := ordinalPreimage hf hsurj
  have hsub : WellFounded (fun x y : ↥ZFSet.omega =>
      ZFSet.pair x.1 y.1 ∈ strictGraph ZFSet.omega (Hartogs.orderCode ZFSet.omega f δ)) := by
    apply Subrelation.wf (r := InvImage (· < ·)
      (fun x : ↥ZFSet.omega => ZFSet.rank (pre x).1))
    · intro x y hxy
      have hentry := (pair_mem_strictGraph.mp hxy).2.2.1
      obtain ⟨_hmω, _hnω, α, β, hα, hβ, hle, hxF, hyF⟩ :=
        Hartogs.pair_mem_orderCode.mp hentry
      have hα' := ordinalPreimage_unique hf hinj hsurj x hα hxF
      have hβ' := ordinalPreimage_unique hf hinj hsurj y hβ hyF
      rcases hle with hlt | heq
      · apply ZFSet.rank_lt_of_mem
        simpa [hα', hβ'] using hlt
      · exfalso
        have hne := (pair_mem_strictGraph.mp hxy).2.2.2
        apply hne
        have hp : pre x = pre y := Subtype.ext (hα'.symm.trans (heq.trans hβ'))
        change (ordinalPreimage hf hsurj x) = (ordinalPreimage hf hsurj y) at hp
        have hxspec := ordinalPreimage_spec hf hsurj x
        have hyspec := ordinalPreimage_spec hf hsurj y
        rw [hp] at hxspec
        exact isFunc_value_unique hf hxspec hyspec
    · exact InvImage.wf _ (WellFoundedRelation.wf)
  exact wellFounded_strictGraph hsub

/-- The external relation of order type `Ord^M`. -/
noncomputable def forbiddenRelation {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) : ZFSet.{u} :=
  Hartogs.orderCode ZFSet.omega (forbiddenCodeGraph hM) (ordinalCarrier M hM)

/-- The forbidden real is the Boolean characteristic function of the coded
relation. -/
noncomputable def forbiddenReal {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (F : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact boolReal (fun n => if natZ n ∈ relationCode F (forbiddenRelation hM) then true else false)

 theorem forbiddenReal_eq_code {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (F : ZFSet.{u}) :
    forbiddenReal hM F = relationCode F (forbiddenRelation hM) := by
  classical
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := mem_realSet.mp hx
    simpa [forbiddenReal] using hn
  · intro hx
    have hxω := relationCode_subset_omega F (forbiddenRelation hM) hx
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hxω
    apply (natZ_mem_boolReal _ _).mpr
    simpa [forbiddenReal] using hx

 theorem forbiddenRelation_subset {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) :
    forbiddenRelation hM ⊆ ZFSet.prod ZFSet.omega ZFSet.omega := by
  intro z hz
  rw [forbiddenRelation, Hartogs.orderCode, ZFSet.mem_pairSep] at hz
  obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

/-- If the forbidden real belongs to a model with the same ordinals and the
same pairing injection, the ground ordinal can be recovered in that model,
which is a contradiction. -/
theorem forbiddenReal_not_mem (M N : ZFCTransModel.{u})
    (hM : M.carrier.Countable) (hSame : OrdinalPreservation.SameOrdinals M N)
    {F : ZFSet.{u}}
    (hF : IsInternalInj N F (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega)
    (hreal : forbiddenReal hM F ∈ N.carrier) : False := by
  have hspec := forbiddenCodeGraph_spec (M := M) hM
  have hcode : relationCode F (forbiddenRelation hM) ∈ N.carrier := by
    rwa [forbiddenReal_eq_code hM F] at hreal
  have hr : forbiddenRelation hM ∈ N.carrier :=
    relation_of_code_mem N hF (forbiddenRelation_subset hM) hcode
  have hs : IsInternalWellOrder N.carrier ZFSet.omega (forbiddenRelation hM) :=
    isInternalWellOrder_orderCode N (isOrdinal_ordinalCarrier M hM) hr
      hspec.1 hspec.2.1 hspec.2.2
  have hwf : WellFounded (fun x y : ZFSet.{u} =>
      ZFSet.pair x y ∈ strictGraph ZFSet.omega (forbiddenRelation hM)) :=
    wellFounded_orderCode N (isOrdinal_ordinalCarrier M hM)
      hspec.1 hspec.2.1 hspec.2.2
  obtain ⟨δ, G, hδN, hδord, hGM, hGfunc, hGinj, hGcode⟩ :=
    exists_orderType_code N ⟨ZFSet.omega, N.omega_mem⟩ ⟨forbiddenRelation hM, hr⟩
      hs hwf (Hartogs.internalInj_omega_self N)
  have hcomputed : Hartogs.CodedOrdinal fullZFCTransModel ZFSet.omega
      (forbiddenRelation hM) δ :=
    ⟨⟨G, mem_fullZFCTransModel G⟩, hGfunc, hGinj, hGcode.symm⟩
  have horiginal : Hartogs.CodedOrdinal fullZFCTransModel ZFSet.omega
      (forbiddenRelation hM) (ordinalCarrier M hM) :=
    ⟨⟨forbiddenCodeGraph hM, mem_fullZFCTransModel _⟩,
      hspec.1, hspec.2.1, rfl⟩
  have heq : δ = ordinalCarrier M hM :=
    Hartogs.codedOrdinal_unique hδord (isOrdinal_ordinalCarrier M hM)
      hcomputed horiginal
  rw [heq] at hδN
  exact ordinalCarrier_not_mem_of_sameOrdinals hM hSame hδN

#print axioms Woodin.OrderType.strictGraph_mem
#print axioms Woodin.OrderType.wellFounded_strictGraph
#print axioms Woodin.OrderType.exists_rank_graph
#print axioms Woodin.OrderType.rank_value_eq_usedSet
#print axioms Woodin.OrderType.rank_value_properties
#print axioms Woodin.OrderType.rank_injective
#print axioms Woodin.OrderType.mem_rankOrderType
#print axioms Woodin.OrderType.isFunc_rankInverse
#print axioms Woodin.OrderType.graphInjective_rankInverse
#print axioms Woodin.OrderType.orderCode_rankInverse
#print axioms Woodin.OrderType.exists_orderType_code
#print axioms Woodin.OrderType.relation_of_code_mem
#print axioms Woodin.OrderType.ordinalCarrier_not_mem_of_sameOrdinals
#print axioms Woodin.OrderType.exists_ordinal_bijection
#print axioms Woodin.OrderType.isInternalWellOrder_orderCode
#print axioms Woodin.OrderType.wellFounded_orderCode
#print axioms Woodin.OrderType.forbiddenReal_eq_code
#print axioms Woodin.OrderType.forbiddenReal_not_mem

/-- Woodin's two Cohen extensions form a genuine non-amalgamating pair. -/
theorem exists_nonAmalgamatingPair (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) :
    ∃ N K : ZFCTransModel.{u}, ZFCCohenLevyAudit.NonAmalgamatingPair M N K := by
  classical
  obtain ⟨F, hF⟩ := OmegaPairing.internalInj_omegaProd M
  let z : ℕ → Bool := fun n =>
    if natZ n ∈ relationCode F (forbiddenRelation hM) then true else false
  have hz : forbiddenReal hM F = boolReal z := by
    unfold forbiddenReal
    rfl
  obtain ⟨A, G, H, N, K, hG, hH, hc, hd, hMN, hMK, hcN, hdK⟩ :=
    Woodin.Cohen.exists_woodin_cohen_extensions hM z
  refine ⟨N, K, hMN, hMK, ?_⟩
  rintro ⟨L, hNL, hKL⟩
  have hgc : cohenReal.{u} G = cohenReal (Woodin.Cohen.filterC A z) :=
    hc.trans (Woodin.Cohen.cohenReal_filterC A z).symm
  have hhd : cohenReal.{u} H = cohenReal (Woodin.Cohen.filterD A z) :=
    hd.trans (Woodin.Cohen.cohenReal_filterD A z).symm
  have hdecoded : boolReal z ∈ L.carrier := by
    have hdecode := Woodin.Cohen.decodedReal_filters A z
    rw [← hgc, ← hhd] at hdecode
    rw [← hdecode]
    exact Woodin.Internal.boolReal_decodedReal_mem_common hNL hKL _ _ hcN hdK
  have hFL : IsInternalInj L F (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega :=
    ⟨⟨(hMN.carrier_subset.trans hNL.carrier_subset) hF.isInternalMap.1,
      hF.isInternalMap.2⟩, hF.2⟩
  have hSame : OrdinalPreservation.SameOrdinals M L := by
    intro x hxord
    exact (OrdinalPreservation.forcingExtends_sameOrdinals hMN x hxord).trans
      (OrdinalPreservation.forcingExtends_sameOrdinals hNL x hxord)
  have hzreal : forbiddenReal hM F ∈ L.carrier := by
    rwa [← hz] at hdecoded
  exact forbiddenReal_not_mem M L hM hSame hFL hzreal

/-- The literal generic-extension directedness law is false. -/
theorem not_genericExtensionDirected (M : ZFCTransModel.{u})
    (hM : M.carrier.Countable) : ¬ ZFCCohenLevyAudit.GenericExtensionDirected.{u} := by
  obtain ⟨N, K, h⟩ := exists_nonAmalgamatingPair M hM
  exact ZFCCohenLevyAudit.not_genericExtensionDirected_of_nonAmalgamatingPair h

#print axioms Woodin.OrderType.exists_nonAmalgamatingPair
#print axioms Woodin.OrderType.not_genericExtensionDirected

end Woodin.OrderType
