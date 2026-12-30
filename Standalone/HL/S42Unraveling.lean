import Standalone.HL.HamkinsLoweIndependentControls
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Chain
import Mathlib.Tactic

set_option warningAsError true

/-!
# Finite rooted S4.2 frames unravel onto finite baled pre-trees

This module proves the modal reduction used in Hamkins--Löwe's Lemma 6.5 and
then combines it with finite S4.2 completeness and independent-control
simulation.  The primary source is *The modal logic of forcing*, Trans. AMS
360 (2008), 1793--1817, DOI `10.1090/S0002-9947-07-04297-3`.  In that edition
the relevant later results are Definition 8, Lemma 9 (large independent
controls on finite pre-Boolean frames), Lemma 10 (the completeness criterion)
and Theorem 11 (the four complete frame classes).  Lemma 10 uses one button
per cluster and enough switches to enumerate each cluster.  The Lean argument
below instead uses the stronger canonical choice of one button and one switch
per unraveled world, supplied by `canonicalClusterSwitchCode`; the alternative
reindexing theorem keeps the two necessary cardinality inequalities explicit.

The geometric construction is the **simple-path variant** of the partial
unraveling.  Hamkins--Löwe use inclusion-maximal chains of clusters in each
interval.  Here every nodup list of clusters, increasing consecutively from
the root, is allowed.  Paths are ordered by prefix and the original largest
cluster is retained as the bale.  This is not claimed to be the literal list
of nodes in the paper: it is a larger, documented variant of the same partial
unraveling.  It still has a surjective bounded morphism, and its back condition
is proved either by changing the representative in the final cluster or by
appending one new cluster.

Rootedness `IsRootedAt F r` is essential for surjectivity onto the whole input
carrier.  The final control theorem therefore obtains a rooted finite
countermodel first, by restriction to the generated subframe.  Controls are
chosen only after the unraveling, with one button and one switch per world of
the resulting finite pre-lattice.  No insufficient fixed finite family is
claimed to suffice.
-/

namespace HamkinsLoweModal.S42Unraveling

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u

/-- `r` is a root of `F`: every world is accessible from it. -/
def IsRootedAt {W α : Type u} (F : ModalFrame W α) (r : W) : Prop :=
  ∀ w : W, F.R r w

/-- A surjective bounded morphism of valued modal frames.

The back condition uses equality with the requested target world.  Thus this
is the pointwise condition needed by the modal truth induction, not merely
accessibility of the image of some successor. -/
structure ModalPMorphism {T W α : Type u}
    (S : ModalFrame T α) (F : ModalFrame W α) : Type u where
  toFun : T → W
  atomic : ∀ (a : α) (t : T), S.V a t ↔ F.V a (toFun t)
  forth : ∀ {s t : T}, S.R s t → F.R (toFun s) (toFun t)
  back : ∀ {s : T} {w : W}, F.R (toFun s) w →
    ∃ t : T, S.R s t ∧ toFun t = w
  surjective : Function.Surjective toFun

namespace ModalPMorphism

variable {T W X α : Type u}
variable {S : ModalFrame T α} {F : ModalFrame W α} {G : ModalFrame X α}

/-- The identity surjective bounded morphism. -/
def id (F : ModalFrame W α) : ModalPMorphism F F where
  toFun := _root_.id
  atomic := by
    intro a w
    rfl
  forth := by
    intro v w h
    exact h
  back := by
    intro v w h
    exact ⟨w, h, rfl⟩
  surjective := Function.surjective_id

/-- Composition of surjective bounded morphisms. -/
def comp (g : ModalPMorphism F G) (f : ModalPMorphism S F) :
    ModalPMorphism S G where
  toFun := g.toFun ∘ f.toFun
  atomic := by
    intro a t
    exact (f.atomic a t).trans (g.atomic a (f.toFun t))
  forth := by
    intro s t h
    exact g.forth (f.forth h)
  back := by
    intro s x hx
    obtain ⟨w, hsw, hw⟩ := g.back hx
    obtain ⟨t, hst, ht⟩ := f.back hsw
    refine ⟨t, hst, ?_⟩
    change g.toFun (f.toFun t) = x
    rw [ht, hw]
  surjective := g.surjective.comp f.surjective

@[simp] theorem id_apply (F : ModalFrame W α) (w : W) :
    (id F).toFun w = w := rfl

@[simp] theorem comp_apply (g : ModalPMorphism F G)
    (f : ModalPMorphism S F) (t : T) :
    (g.comp f).toFun t = g.toFun (f.toFun t) := rfl

end ModalPMorphism

/-- The output interface of the finite unraveling: a finite S4.2 valued frame
with finite joins and a surjective bounded morphism onto the input frame. -/
structure FinitePreLatticeCover {W α : Type u}
    (F : ModalFrame W α) : Type (u + 1) where
  World : Type u
  frame : ModalFrame World α
  finite : Finite World
  isS42 : IsS42Frame frame
  joins : FiniteJoinPreOrder frame
  pmorphism : ModalPMorphism frame F

namespace FinitePreLatticeCover

variable {W α : Type u} {F : ModalFrame W α}

/-- A canonical `Fintype` witness for consumers, such as the control simulation,
which take `[Fintype W]` rather than a `Finite W` argument. -/
@[instance_reducible] noncomputable def fintype
    (C : FinitePreLatticeCover F) : Fintype C.World := by
  letI := C.finite
  exact Fintype.ofFinite C.World

/-- The image of the empty join is a root of every frame covered by a finite
pre-lattice.  This records why a rootedness hypothesis cannot be omitted from
the requested reduction. -/
theorem isRootedAt_image_join_empty (C : FinitePreLatticeCover F) :
    IsRootedAt F (C.pmorphism.toFun (C.joins.join ∅)) := by
  intro w
  obtain ⟨t, ht⟩ := C.pmorphism.surjective w
  have hrel : C.frame.R (C.joins.join ∅) t := by
    apply C.joins.join_le
    intro a ha
    simp at ha
  have himage := C.pmorphism.forth hrel
  rwa [ht] at himage

end FinitePreLatticeCover

end HamkinsLoweModal.S42Unraveling

namespace HamkinsLoweModal.S42Unraveling.Structural

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u

variable {W α : Type u}

/-- A directed rooted frame has a common upper bound for any finite set. -/
theorem exists_upperBound_finset {F : ModalFrame W α} (hF : IsS42Frame F)
    {r : W} (hr : ∀ w, F.R r w) (A : Finset W) :
    ∃ b : W, F.R r b ∧ ∀ a ∈ A, F.R a b := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨r, hF.refl r, by simp⟩
  | @insert a A ha ih =>
      obtain ⟨b, hrb, hb⟩ := ih
      obtain ⟨z, hbz, haz⟩ := hF.directed r b a hrb (hr a)
      refine ⟨z, hF.trans r b z hrb hbz, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact haz
      · exact hF.trans x b z (hb x hxA) hbz

/-- A finite directed rooted frame has a largest cluster, represented by `b`. -/
theorem exists_largest [Finite W] {F : ModalFrame W α} (hF : IsS42Frame F)
    {r : W} (hr : ∀ w, F.R r w) : ∃ b : W, ∀ w, F.R w b := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨b, _, hb⟩ := exists_upperBound_finset hF hr (Finset.univ : Finset W)
  exact ⟨b, fun w => hb w (Finset.mem_univ w)⟩

/-- A rooted preorder which is a tree below one largest cluster.

For a finite preorder this is the intrinsic form of the baled-pre-tree
condition used in Hamkins--Löwe, Lemma 6.5: after passing to the cluster
quotient and removing the largest cluster, every set of predecessors is
linearly ordered.  A root is included because the unravelling is rooted and
because `FiniteJoinPreOrder` also asks for the empty join. -/
structure RootedBaledPreTree (F : ModalFrame W α) : Type u where
  root : W
  bale : W
  refl : IsReflexive F
  trans : IsTransitive F
  root_le : ∀ w, F.R root w
  le_bale : ∀ w, F.R w bale
  predecessors_linear : ∀ {z : W}, ¬ SameCluster F bale z →
    ∀ {x y : W}, F.R x z → F.R y z → F.R x y ∨ F.R y x

namespace RootedBaledPreTree

variable {F : ModalFrame W α}

/-- A baled pre-tree is directed by its largest cluster. -/
theorem isS42Frame (B : RootedBaledPreTree F) : IsS42Frame F where
  refl := B.refl
  trans := B.trans
  directed := by
    intro _ u v _ _
    exact ⟨B.bale, B.le_bale u, B.le_bale v⟩

/-- Membership in the largest cluster is just being above its representative. -/
theorem sameCluster_bale_iff (B : RootedBaledPreTree F) {z : W} :
    SameCluster F B.bale z ↔ F.R B.bale z := by
  exact ⟨fun h => h.1, fun h => ⟨h, B.le_bale z⟩⟩

/-- Every nonempty finite pairwise-comparable set has a largest member. -/
theorem exists_max_mem (B : RootedBaledPreTree F) (A : Finset W)
    (hA : A.Nonempty)
    (hcomp : ∀ x ∈ A, ∀ y ∈ A, F.R x y ∨ F.R y x) :
    ∃ m ∈ A, ∀ a ∈ A, F.R a m := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hA
  | @insert a A ha ih =>
      by_cases hA0 : A.Nonempty
      · obtain ⟨m, hmA, hm⟩ := ih hA0 (by
          intro x hx y hy
          exact hcomp x (Finset.mem_insert_of_mem hx)
            y (Finset.mem_insert_of_mem hy))
        rcases hcomp a (Finset.mem_insert_self a A) m
            (Finset.mem_insert_of_mem hmA) with ham | hma
        · exact ⟨m, Finset.mem_insert_of_mem hmA, by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · exact ham
            · exact hm x hxA⟩
        · refine ⟨a, Finset.mem_insert_self a A, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact B.refl x
          · exact B.trans x m a (hm x hxA) hma
      · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA0
        subst A
        refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxempty
        · exact B.refl _
        · exact (Finset.notMem_empty x hxempty).elim

/-- Finite joins exist in a rooted baled pre-tree.

If a nonempty `A` has an upper bound below the largest cluster, all its
members are predecessors of that bound.  The tree condition therefore makes
`A` comparable, and its largest member is already a least upper bound.  If no
such bound exists, every upper bound lies in the largest cluster, which is
consequently the join. -/
theorem exists_join (B : RootedBaledPreTree F) (A : Finset W) :
    ∃ j : W, (∀ a ∈ A, F.R a j) ∧
      ∀ z : W, (∀ a ∈ A, F.R a z) → F.R j z := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hbound : ∃ z : W, ¬ SameCluster F B.bale z ∧ ∀ a ∈ A, F.R a z
    · obtain ⟨z, hz, hub⟩ := hbound
      obtain ⟨m, hmA, hm⟩ := B.exists_max_mem A hA (by
        intro x hx y hy
        exact B.predecessors_linear hz (hub x hx) (hub y hy))
      exact ⟨m, hm, fun _ hz' => hz' m hmA⟩
    · refine ⟨B.bale, fun a _ => B.le_bale a, ?_⟩
      intro z hz
      have hztop : SameCluster F B.bale z := by
        by_contra hnot
        exact hbound ⟨z, hnot, hz⟩
      exact hztop.1
  · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    exact ⟨B.root, by simp, fun z _ => B.root_le z⟩

/-- The finite-join structure required by the independent-control simulation. -/
noncomputable def finiteJoinPreOrder (B : RootedBaledPreTree F) :
    FiniteJoinPreOrder F where
  join A := Classical.choose (B.exists_join A)
  le_join := by
    intro A a ha
    exact (Classical.choose_spec (B.exists_join A)).1 a ha
  join_le := by
    intro A z hz
    exact (Classical.choose_spec (B.exists_join A)).2 z hz

end RootedBaledPreTree

end HamkinsLoweModal.S42Unraveling.Structural



namespace HamkinsLoweModal.S42Unraveling.SimplePaths

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u

variable {W α : Type u}

/-- Cluster quotient of a finite S4.2 frame. -/
abbrev Cluster (F : ModalFrame W α) (hF : IsS42Frame F) :=
  Quotient (clusterSetoid F hF)

/-- Canonical cluster of a world. -/
def cl (F : ModalFrame W α) (hF : IsS42Frame F) (w : W) : Cluster F hF :=
  @Quotient.mk'' W (clusterSetoid F hF) w

/-- Accessibility on the cluster quotient. -/
def ClusterLE (F : ModalFrame W α) (hF : IsS42Frame F) : Cluster F hF → Cluster F hF → Prop :=
  Quotient.lift₂ (fun u v : W => F.R u v) (by
    intro a b c d hac hbd
    apply propext
    constructor
    · intro hab
      exact hF.trans c a d (hac.2) (hF.trans a b d hab hbd.1)
    · intro hcd
      exact hF.trans a c b (hac.1) (hF.trans c d b hcd hbd.2))

@[simp] theorem clusterLE_cl (F : ModalFrame W α) (hF : IsS42Frame F) (u v : W) :
    ClusterLE F hF (cl F hF u) (cl F hF v) ↔ F.R u v := Iff.rfl

instance clusterPartialOrder (F : ModalFrame W α) (hF : IsS42Frame F) :
    PartialOrder (Cluster F hF) where
  le := ClusterLE F hF
  le_refl := by
    intro x
    refine Quotient.inductionOn x ?_
    intro u
    exact hF.refl u
  le_trans := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro u v w huv hvw
    exact hF.trans u v w huv hvw
  le_antisymm := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv hvu
    exact Quotient.sound ⟨huv, hvu⟩

@[simp] theorem le_cl (F : ModalFrame W α) (hF : IsS42Frame F) (u v : W) :
    cl F hF u ≤ cl F hF v ↔ F.R u v := Iff.rfl

/-- A list with no repeated clusters. -/
abbrev NodupClusters (F : ModalFrame W α) (hF : IsS42Frame F) :=
  {l : List (Cluster F hF) // l.Nodup}

/-- A finite simple path starting at the chosen root cluster. -/
def ClusterPath (F : ModalFrame W α) (hF : IsS42Frame F) (root : Cluster F hF) :=
  {p : NodupClusters F hF // p.1.head? = some root ∧ p.1.IsChain (· ≤ ·)}

noncomputable instance finiteNodupClusters (F : ModalFrame W α) (hF : IsS42Frame F)
    [Finite W] : Finite (NodupClusters F hF) := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite (Cluster F hF)
  infer_instance

noncomputable instance finiteClusterPath (F : ModalFrame W α) (hF : IsS42Frame F)
    [Finite W] (root : Cluster F hF) : Finite (ClusterPath F hF root) := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite (Cluster F hF)
  unfold ClusterPath
  infer_instance

end HamkinsLoweModal.S42Unraveling.SimplePaths

namespace HamkinsLoweModal.S42Unraveling.SimplePaths

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

variable {W α : Type u}
variable {Q : Type*} [Preorder Q]

/-- Every member of a chain is below its last member. -/
theorem le_getLast_of_mem {l : List Q} (hl : l.IsChain (· ≤ ·)) {a : Q} (ha : a ∈ l) :
    a ≤ l.getLast (List.ne_nil_of_mem ha) :=
  (List.isChain_iff_pairwise.mp hl).rel_getLast ha

variable {F : ModalFrame W α} {hF : IsS42Frame F}

/-- The underlying list of a cluster path. -/
def pathList {root : Cluster F hF} (p : ClusterPath F hF root) : List (Cluster F hF) := p.1.1

@[simp] theorem pathList_nodup {root : Cluster F hF} (p : ClusterPath F hF root) :
    (pathList p).Nodup := p.1.2

@[simp] theorem pathList_head {root : Cluster F hF} (p : ClusterPath F hF root) :
    (pathList p).head? = some root := p.2.1

@[simp] theorem pathList_chain {root : Cluster F hF} (p : ClusterPath F hF root) :
    (pathList p).IsChain (· ≤ ·) := p.2.2

theorem pathList_ne_nil {root : Cluster F hF} (p : ClusterPath F hF root) : pathList p ≠ [] := by
  intro h
  have hh := pathList_head p
  rw [h] at hh
  simp at hh

/-- A non-top world together with a simple path to its cluster. -/
def NonTopCopy (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) :=
  {p : W × ClusterPath F hF (cl F hF r) //
    ¬ SameCluster F b p.1 ∧ (pathList p.2).getLast? = some (cl F hF p.1)}

/-- The carrier: the original top cluster plus all non-top path copies. -/
def World (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) :=
  {u : W // SameCluster F b u} ⊕ NonTopCopy F hF r b

noncomputable instance finiteNonTopCopy (F : ModalFrame W α) (hF : IsS42Frame F)
    [Finite W] (r b : W) : Finite (NonTopCopy F hF r b) := by
  unfold NonTopCopy
  infer_instance

noncomputable instance finiteWorld (F : ModalFrame W α) (hF : IsS42Frame F)
    [Finite W] (r b : W) : Finite (World F hF r b) := by
  unfold World
  infer_instance

/-- The world named by a non-top copy. -/
def copyWorld {r b : W} (p : NonTopCopy F hF r b) : W := p.1.1

/-- The path named by a non-top copy. -/
def copyPath {r b : W} (p : NonTopCopy F hF r b) : ClusterPath F hF (cl F hF r) := p.1.2

@[simp] theorem copyPath_last {r b : W} (p : NonTopCopy F hF r b) :
    (pathList (copyPath p)).getLast? = some (cl F hF (copyWorld p)) := p.2.2

@[simp] theorem copyWorld_not_top {r b : W} (p : NonTopCopy F hF r b) :
    ¬ SameCluster F b (copyWorld p) := p.2.1

/-- Projection from the partial unraveling to the original frame. -/
def project (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) : World F hF r b → W
  | .inl u => u.1
  | .inr p => copyWorld p

/-- Prefix order on paths, with the bale above every non-top copy. -/
def Rel (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) :
    World F hF r b → World F hF r b → Prop
  | .inl u, .inl v => SameCluster F u.1 v.1
  | .inl _, .inr _ => False
  | .inr _, .inl _ => True
  | .inr p, .inr q => pathList (copyPath p) <+: pathList (copyPath q)

/-- The unravelled valued frame. -/
def frame (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) :
    ModalFrame (World F hF r b) α where
  R := Rel F hF r b
  V := fun a t => F.V a (project F hF r b t)

/-- Endpoints of comparable paths are comparable in the cluster quotient. -/
theorem copy_endpoint_le {r b : W} {p q : NonTopCopy F hF r b}
    (hpq : pathList (copyPath p) <+: pathList (copyPath q)) :
    cl F hF (copyWorld p) ≤ cl F hF (copyWorld q) := by
  have hpne := pathList_ne_nil (copyPath p)
  have hlastmem : (pathList (copyPath p)).getLast hpne ∈ pathList (copyPath q) :=
    hpq.subset (List.getLast_mem hpne)
  have hlastp : (pathList (copyPath p)).getLast hpne = cl F hF (copyWorld p) := by
    have hm : cl F hF (copyWorld p) ∈ (pathList (copyPath p)).getLast? := by
      rw [copyPath_last]
      exact Option.mem_some_self _
    obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast hm
    exact (List.getLast_congr hpne hne rfl).trans heq.symm
  have hqne : pathList (copyPath q) ≠ [] := pathList_ne_nil (copyPath q)
  have hlastq : (pathList (copyPath q)).getLast hqne = cl F hF (copyWorld q) := by
    have hm : cl F hF (copyWorld q) ∈ (pathList (copyPath q)).getLast? := by
      rw [copyPath_last]
      exact Option.mem_some_self _
    obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast hm
    exact (List.getLast_congr hqne hne rfl).trans heq.symm
  rw [← hlastp, ← hlastq]
  exact le_getLast_of_mem (pathList_chain (copyPath q)) hlastmem

/-- The projection is a forth-morphism. -/
theorem project_forth {r b : W} (hb : ∀ w : W, F.R w b) :
    ∀ {x y : World F hF r b}, Rel F hF r b x y → F.R (project F hF r b x) (project F hF r b y) := by
  intro x y hxy
  cases x with
  | inl u =>
      cases y with
      | inl v => exact hxy.1
      | inr q => exact False.elim hxy
  | inr p =>
      cases y with
      | inl v => exact hF.trans _ b _ (hb _) v.2.1
      | inr q => exact copy_endpoint_le hxy

end HamkinsLoweModal.S42Unraveling.SimplePaths

namespace HamkinsLoweModal.S42Unraveling.SimplePaths

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

variable {W α : Type u}
variable {F : ModalFrame W α} {hF : IsS42Frame F}

/-- Every member of a copy's path lies below its endpoint. -/
theorem copy_mem_le_endpoint {r b : W} {p : NonTopCopy F hF r b}
    {x : Cluster F hF} (hx : x ∈ pathList (copyPath p)) :
    x ≤ cl F hF (copyWorld p) := by
  have hpne := pathList_ne_nil (copyPath p)
  have hlastp : (pathList (copyPath p)).getLast hpne = cl F hF (copyWorld p) := by
    have hm : cl F hF (copyWorld p) ∈ (pathList (copyPath p)).getLast? := by
      rw [copyPath_last]
      exact Option.mem_some_self _
    obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast hm
    exact (List.getLast_congr hpne hne rfl).trans heq.symm
  rw [← hlastp]
  exact le_getLast_of_mem (pathList_chain (copyPath p)) hx

/-- The path of length one at the root cluster. -/
def singletonPath (F : ModalFrame W α) (hF : IsS42Frame F) (root : Cluster F hF) :
    ClusterPath F hF root :=
  ⟨⟨[root], by simp⟩, by simp, by simp⟩

@[simp] theorem pathList_singletonPath (F : ModalFrame W α) (hF : IsS42Frame F)
    (root : Cluster F hF) : pathList (singletonPath F hF root) = [root] := rfl

/-- Back condition: every original successor is represented by an accessible copy. -/
theorem project_back {r b : W} (hb : ∀ w : W, F.R w b) :
    ∀ {x : World F hF r b} {v : W}, F.R (project F hF r b x) v →
      ∃ y : World F hF r b, Rel F hF r b x y ∧ project F hF r b y = v := by
  intro x v hxv
  cases x with
  | inl u =>
      have hbvcl : SameCluster F b v :=
        ⟨hF.trans b u v u.2.1 hxv, hb v⟩
      let y : {z : W // SameCluster F b z} := ⟨v, hbvcl⟩
      refine ⟨.inl y, ?_, rfl⟩
      exact ⟨hxv, hF.trans v b u (hb v) u.2.1⟩
  | inr p =>
      by_cases hbv : SameCluster F b v
      · exact ⟨.inl ⟨v, hbv⟩, trivial, rfl⟩
      · by_cases hcl : cl F hF (copyWorld p) = cl F hF v
        · let q : NonTopCopy F hF r b := ⟨(v, copyPath p), hbv, by
            change (pathList (copyPath p)).getLast? = some (cl F hF v)
            rw [copyPath_last, hcl]⟩
          refine ⟨.inr q, ?_, rfl⟩
          exact List.prefix_refl _
        · let old := pathList (copyPath p)
          let new := old ++ [cl F hF v]
          have holdne : old ≠ [] := pathList_ne_nil (copyPath p)
          have hvold : cl F hF v ∉ old := by
            intro hv
            have hvle : cl F hF v ≤ cl F hF (copyWorld p) :=
              copy_mem_le_endpoint hv
            have huvle : cl F hF (copyWorld p) ≤ cl F hF v := hxv
            exact hcl (le_antisymm huvle hvle)
          have hnewnodup : new.Nodup := by
            apply List.nodup_append.mpr
            refine ⟨pathList_nodup (copyPath p), by simp, ?_⟩
            intro a ha c hc
            rw [List.mem_singleton] at hc
            subst c
            intro hac
            subst a
            exact hvold ha
          have hnewchain : new.IsChain (· ≤ ·) := by
            apply List.isChain_append.mpr
            refine ⟨pathList_chain (copyPath p), by simp, ?_⟩
            intro a ha c hc
            rw [copyPath_last] at ha
            simp only [Option.mem_some_iff] at ha
            simp only [List.head?_singleton, Option.mem_some_iff] at hc
            subst a
            subst c
            exact hxv
          have hnewhead : new.head? = some (cl F hF r) := by
            rw [List.head?_append_of_ne_nil old holdne]
            exact pathList_head (copyPath p)
          let qpath : ClusterPath F hF (cl F hF r) := ⟨⟨new, hnewnodup⟩, hnewhead, hnewchain⟩
          let q : NonTopCopy F hF r b := ⟨(v, qpath), hbv, by
            change new.getLast? = some (cl F hF v)
            simp [new]⟩
          refine ⟨.inr q, ?_, rfl⟩
          exact List.prefix_append old [cl F hF v]

end HamkinsLoweModal.S42Unraveling.SimplePaths

namespace HamkinsLoweModal.S42Unraveling.SimplePaths

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

variable {W α : Type u}
variable {F : ModalFrame W α} {hF : IsS42Frame F}

/-- Truth at a copy agrees with truth at its projection, for every modal formula. -/
theorem satisfies_project_iff {r b : W} (hb : ∀ w : W, F.R w b) :
    ∀ (φ : ModalFormula α) (x : World F hF r b),
      Satisfies (frame F hF r b) x φ ↔ Satisfies F (project F hF r b x) φ
  | .var a, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .imp φ ψ, x => by
      change (Satisfies (frame F hF r b) x φ → Satisfies (frame F hF r b) x ψ) ↔
        (Satisfies F (project F hF r b x) φ → Satisfies F (project F hF r b x) ψ)
      rw [satisfies_project_iff hb φ x, satisfies_project_iff hb ψ x]
  | .box φ, x => by
      constructor
      · intro h v hxv
        obtain ⟨y, hxy, rfl⟩ := project_back hb hxv
        exact (satisfies_project_iff hb φ y).mp (h y hxy)
      · intro h y hxy
        exact (satisfies_project_iff hb φ y).mpr (h _ (project_forth hb hxy))

/-- A designated preimage of the root. -/
theorem exists_root_copy {r b : W} : ∃ x : World F hF r b, project F hF r b x = r := by
  by_cases hbr : SameCluster F b r
  · exact ⟨.inl ⟨r, hbr⟩, rfl⟩
  · let q : NonTopCopy F hF r b :=
      ⟨(r, singletonPath F hF (cl F hF r)), hbr, by simp⟩
    exact ⟨.inr q, rfl⟩

/-- On a rooted frame, the projection is surjective. -/
theorem project_surjective {r b : W} (hb : ∀ w : W, F.R w b)
    (hr : ∀ w : W, F.R r w) : Function.Surjective (project F hF r b) := by
  intro v
  obtain ⟨x, hx⟩ := exists_root_copy (F := F) (hF := hF) (r := r) (b := b)
  have hxv : F.R (project F hF r b x) v := by
    rw [hx]
    exact hr v
  obtain ⟨y, -, hy⟩ := project_back hb hxv
  exact ⟨y, hy⟩

/-- The partial unraveling is reflexive, transitive and directed. -/
theorem frame_isS42 {r b : W} : IsS42Frame (frame F hF r b) where
  refl := by
    intro x
    cases x with
    | inl u => exact sameCluster_refl hF.refl u.1
    | inr p => exact List.prefix_refl _
  trans := by
    intro x y z hxy hyz
    cases x with
    | inl u =>
        cases y with
        | inl v =>
            cases z with
            | inl w => exact sameCluster_trans hF.trans hxy hyz
            | inr q => exact False.elim hyz
        | inr p => exact False.elim hxy
    | inr p =>
        cases y with
        | inl v =>
            cases z with
            | inl w => exact trivial
            | inr q => exact False.elim hyz
        | inr q =>
            cases z with
            | inl w => exact trivial
            | inr s => exact hxy.trans hyz
  directed := by
    intro x y z _ _
    let top : {u : W // SameCluster F b u} := ⟨b, sameCluster_refl hF.refl b⟩
    refine ⟨.inl top, ?_, ?_⟩
    · cases y with
      | inl u => exact sameCluster_symm u.2
      | inr p => exact trivial
    · cases z with
      | inl u => exact sameCluster_symm u.2
      | inr p => exact trivial

end HamkinsLoweModal.S42Unraveling.SimplePaths

namespace HamkinsLoweModal.S42Unraveling.SimplePaths

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

variable {W α : Type u}
variable {F : ModalFrame W α} {hF : IsS42Frame F}

/-- The canonical copy of the root: its singleton path, or its top copy. -/
noncomputable def rootCopy (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) :
    World F hF r b := by
  classical
  exact if h : SameCluster F b r then .inl ⟨r, h⟩ else
    .inr ⟨(r, singletonPath F hF (cl F hF r)), h, by simp⟩

@[simp] theorem project_rootCopy {r b : W} :
    project F hF r b (rootCopy F hF r b) = r := by
  classical
  by_cases hbr : SameCluster F b r
  · simp [rootCopy, hbr, project]
  · simp [rootCopy, hbr, project, copyWorld]

/-- The canonical copy of the bale representative. -/
def baleCopy (F : ModalFrame W α) (hF : IsS42Frame F) (r b : W) : World F hF r b :=
  .inl ⟨b, sameCluster_refl hF.refl b⟩

@[simp] theorem project_baleCopy {r b : W} :
    project F hF r b (baleCopy F hF r b) = b := rfl

/-- The root copy is the bottom of the partial unraveling. -/
theorem rootCopy_le {r b : W} (hb : ∀ w : W, F.R w b) (hr : ∀ w : W, F.R r w) :
    ∀ y : World F hF r b, Rel F hF r b (rootCopy F hF r b) y := by
  classical
  intro y
  by_cases hbr : SameCluster F b r
  · simp [rootCopy, hbr]
    cases y with
    | inl v => exact sameCluster_trans hF.trans (sameCluster_symm hbr) v.2
    | inr q =>
        exact (copyWorld_not_top q
          ⟨hF.trans b r (copyWorld q) hbr.1 (hr _), hb _⟩).elim
  · simp [rootCopy, hbr]
    cases y with
    | inl v => exact trivial
    | inr q =>
        change [cl F hF r] <+: pathList (copyPath q)
        obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp (pathList_head (copyPath q))
        exact ⟨tail, htail.symm⟩

/-- Every world is below the canonical bale copy. -/
theorem le_baleCopy {r b : W} :
    ∀ x : World F hF r b, Rel F hF r b x (baleCopy F hF r b) := by
  intro x
  cases x with
  | inl u => exact sameCluster_symm u.2
  | inr p => exact trivial

/-- Below the bale, predecessors are comparable because they are prefixes. -/
theorem predecessors_linear {r b : W} :
    ∀ {z : World F hF r b}, ¬ SameCluster (frame F hF r b) (baleCopy F hF r b) z →
      ∀ {x y : World F hF r b}, Rel F hF r b x z → Rel F hF r b y z →
        Rel F hF r b x y ∨ Rel F hF r b y x := by
  intro z hz x y hxz hyz
  cases z with
  | inl z =>
      apply False.elim (hz _)
      exact ⟨z.2, sameCluster_symm z.2⟩
  | inr q =>
      cases x with
      | inl u => exact False.elim hxz
      | inr p =>
          cases y with
          | inl v => exact False.elim hyz
          | inr s => exact List.prefix_or_prefix_of_prefix hxz hyz

end HamkinsLoweModal.S42Unraveling.SimplePaths




namespace HamkinsLoweModal.S42Unraveling

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u

namespace ModalPMorphism

variable {T W α : Type u} {S : ModalFrame T α} {F : ModalFrame W α}

/-- A bounded morphism preserves and reflects every modal truth locally. -/
theorem satisfies_iff (π : ModalPMorphism S F) :
    ∀ (φ : ModalFormula α) (t : T),
      Satisfies S t φ ↔ Satisfies F (π.toFun t) φ
  | .var a, t => π.atomic a t
  | .bot, _ => Iff.rfl
  | .imp φ ψ, t => by
      change (Satisfies S t φ → Satisfies S t ψ) ↔
        (Satisfies F (π.toFun t) φ → Satisfies F (π.toFun t) ψ)
      rw [satisfies_iff π φ t, satisfies_iff π ψ t]
  | .box φ, t => by
      constructor
      · intro h w htw
        obtain ⟨s, hts, rfl⟩ := π.back htw
        exact (satisfies_iff π φ s).mp (h s hts)
      · intro h s hts
        exact (satisfies_iff π φ s).mpr (h _ (π.forth hts))

end ModalPMorphism

namespace SimplePaths

variable {W α : Type u} {F : ModalFrame W α} {hF : IsS42Frame F}

/-- The projection as a surjective bounded morphism. -/
def pmorphism {r b : W} (hb : ∀ w : W, F.R w b) (hr : IsRootedAt F r) :
    ModalPMorphism (frame F hF r b) F where
  toFun := project F hF r b
  atomic := by
    intro a t
    rfl
  forth := project_forth hb
  back := project_back hb
  surjective := project_surjective hb hr

/-- The simple-path frame is a rooted baled pre-tree in intrinsic form. -/
noncomputable def baledPreTree {r b : W} (hb : ∀ w : W, F.R w b) (hr : IsRootedAt F r) :
    Structural.RootedBaledPreTree (frame F hF r b) where
  root := rootCopy F hF r b
  bale := baleCopy F hF r b
  refl := frame_isS42.refl
  trans := frame_isS42.trans
  root_le := rootCopy_le hb hr
  le_bale := le_baleCopy
  predecessors_linear := predecessors_linear

end SimplePaths

/-- Every finite rooted S4.2 frame has a finite pre-lattice cover, obtained
from an explicitly constructed rooted baled pre-tree. -/
noncomputable def finitePreLatticeCover {W α : Type u} (F : ModalFrame W α)
    [Finite W] (hF : IsS42Frame F) {r : W} (hr : IsRootedAt F r) :
    FinitePreLatticeCover F := by
  classical
  let b : W := Classical.choose (Structural.exists_largest hF hr)
  have hb : ∀ w : W, F.R w b := Classical.choose_spec (Structural.exists_largest hF hr)
  let B := SimplePaths.baledPreTree (F := F) (hF := hF) (r := r) hb hr
  exact
    { World := SimplePaths.World F hF r b
      frame := SimplePaths.frame F hF r b
      finite := inferInstance
      isS42 := B.isS42Frame
      joins := B.finiteJoinPreOrder
      pmorphism := SimplePaths.pmorphism hb hr }

/-- Existential packaging of the finite rooted S4.2 reduction. -/
theorem rooted_finite_s42_has_preLatticeCover {W α : Type u} (F : ModalFrame W α)
    [Finite W] (hF : IsS42Frame F) {r : W} (hr : IsRootedAt F r) :
    Nonempty (FinitePreLatticeCover F) :=
  ⟨finitePreLatticeCover F hF hr⟩

end HamkinsLoweModal.S42Unraveling

namespace HamkinsLoweModal.S42Integration

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u v v'

/-- Non-derivability is equivalent to the existence of a finite S4.2
countermodel.  The reverse direction is soundness; the forward direction is
the contrapositive of `s42_finite_completeness`. -/
theorem not_s42Derivable_iff_finite_countermodel {α : Type u}
    {φ : ModalFormula α} :
    ¬ S42Derivable φ ↔
      ∃ (W : Type u) (F : ModalFrame W α),
        Finite W ∧ IsS42Frame F ∧ ∃ w : W, ¬ Satisfies F w φ := by
  classical
  constructor
  · intro hφ
    by_contra h
    push Not at h
    exact hφ (s42_finite_completeness (fun G hGfin hGs42 w => h _ G hGfin hGs42 w))
  · rintro ⟨W, F, hWfin, hFs42, w, hw⟩ hderiv
    exact hw (s42_soundness F hFs42 hderiv w)

/-- `r` is a root of `F` when it accesses every world.  Surjectivity of the
partial unraveling cannot be proved without this hypothesis. -/
def IsRootedAt {W α : Type u} (F : ModalFrame W α) (r : W) : Prop :=
  ∀ w : W, F.R r w

/-- Worlds accessible from a chosen base world. -/
abbrev GeneratedWorld {W α : Type u} (F : ModalFrame W α) (r : W) :=
  {w : W // F.R r w}

/-- The generated subframe, with both accessibility and atomic valuation
restricted to the worlds accessible from `r`. -/
def generatedFrame {W α : Type u} (F : ModalFrame W α) (r : W) :
    ModalFrame (GeneratedWorld F r) α where
  R := fun w v => F.R w.1 v.1
  V := fun a w => F.V a w.1

theorem generatedFrame_isS42 {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) (r : W) : IsS42Frame (generatedFrame F r) where
  refl := by
    intro w
    exact hF.refl w.1
  trans := by
    intro w x z hwx hxz
    exact hF.trans w.1 x.1 z.1 hwx hxz
  directed := by
    intro w x y _hwx _hwy
    obtain ⟨z, hxz, hyz⟩ := hF.directed w.1 x.1 y.1 _hwx _hwy
    exact ⟨⟨z, hF.trans r x.1 z x.2 hxz⟩, hxz, hyz⟩

theorem generatedFrame_rooted {W α : Type u} (F : ModalFrame W α)
    (r : W) (hr : F.R r r) :
    IsRootedAt (generatedFrame F r) ⟨r, hr⟩ := by
  intro w
  exact w.2

/-- Truth on a generated subframe agrees with truth in the ambient frame. -/
theorem satisfies_generatedFrame_iff {W α : Type u} (F : ModalFrame W α)
    (hFtrans : IsTransitive F) (r : W) (w : GeneratedWorld F r) :
    ∀ φ : ModalFormula α,
      Satisfies (generatedFrame F r) w φ ↔ Satisfies F w.1 φ := by
  intro φ
  induction φ generalizing w with
  | var a => rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
      change (Satisfies (generatedFrame F r) w φ →
        Satisfies (generatedFrame F r) w ψ) ↔ (Satisfies F w.1 φ → Satisfies F w.1 ψ)
      rw [ihφ, ihψ]
  | box φ ih =>
      constructor
      · intro hsat v hwv
        have hrv : F.R r v := hFtrans r w.1 v w.2 hwv
        exact (ih ⟨v, hrv⟩).mp (hsat ⟨v, hrv⟩ hwv)
      · intro hsat v hwv
        exact (ih v).mpr (hsat v.1 hwv)

/-- The countermodel supplied by finite completeness can always be chosen
rooted, by restriction to the generated subframe. -/
theorem not_s42Derivable_iff_rooted_finite_countermodel {α : Type u}
    {φ : ModalFormula α} :
    ¬ S42Derivable φ ↔
      ∃ (W : Type u) (F : ModalFrame W α), Finite W ∧ IsS42Frame F ∧
        ∃ r : W, IsRootedAt F r ∧ ¬ Satisfies F r φ := by
  classical
  constructor
  · intro hφ
    obtain ⟨W, F, hWfin, hFs42, w, hw⟩ :=
      (not_s42Derivable_iff_finite_countermodel (φ := φ)).mp hφ
    let _ : Finite W := hWfin
    refine ⟨GeneratedWorld F w, generatedFrame F w, inferInstance,
      generatedFrame_isS42 F hFs42 w, ⟨w, hFs42.refl w⟩,
      generatedFrame_rooted F w (hFs42.refl w), ?_⟩
    intro hsat
    exact hw ((satisfies_generatedFrame_iff F hFs42.trans w
      ⟨w, hFs42.refl w⟩ φ).mp hsat)
  · rintro ⟨W, F, _hWfin, hFs42, w, _hroot, hw⟩ hderiv
    exact hw (s42_soundness F hFs42 hderiv w)

namespace IndependentControlFamilyModal

variable {W α : Type u} {F : ModalFrame W α} {r : W}
variable {ι κ : Type v} [Fintype ι] [Fintype κ]
variable {ι' κ' : Type v'} [Fintype ι'] [Fintype κ']

/-- Reindex an independent finite family along embeddings of the button and
switch index types.  The button pattern at a requested world is realized by
adding both the currently pressed old buttons and the embedded requested new
buttons.  The first summand is essential: independence only realizes
supersets of the currently pressed buttons. -/
noncomputable def reindex
    (C : IndependentControlFamilyModal F r ι κ)
    (b : ι' → ι) (hb : Function.Injective b)
    (s : κ' → κ) (hs : Function.Injective s) :
    IndependentControlFamilyModal F r ι' κ' where
  button := C.button ∘ b
  switch := C.switch ∘ s
  initially_unpressed := by
    intro i
    exact C.initially_unpressed (b i)
  realize := by
    classical
    intro w A hA ε
    let oldPressed : Finset ι := pressedButtons F C.button w
    let oldA : Finset ι := oldPressed ∪ A.image b
    let fullε : κ → Bool := Function.extend s ε (fun _ => false)
    obtain ⟨z, hwz, hz⟩ := C.realize w oldA (by
      intro i hi
      exact Finset.mem_union_left _ ((mem_pressedButtons F C.button w i).mpr hi)) fullε
    have hz' := (satisfies_controlPattern F z C.button C.switch oldA fullε).mp hz
    refine ⟨z, hwz, (satisfies_controlPattern F z
      (C.button ∘ b) (C.switch ∘ s) A ε).mpr ⟨?_, ?_⟩⟩
    · intro i
      have hold := hz'.1 (b i)
      constructor
      · intro hiA
        apply hold.1
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)
      · intro hiA hbox
        have hnotOldPressed : b i ∉ oldPressed := by
          intro hiPressed
          have hboxw : Satisfies F w (ModalFormula.box (C.button (b i))) :=
            (mem_pressedButtons F C.button w (b i)).mp hiPressed
          exact hiA (hA i hboxw)
        have hnotImage : b i ∉ A.image b := by
          intro hiImage
          obtain ⟨j, hjA, hjEq⟩ := Finset.mem_image.mp hiImage
          exact hiA (hb hjEq ▸ hjA)
        have hnotOldA : b i ∉ oldA := by
          intro hiOldA
          rcases Finset.mem_union.mp hiOldA with hiPressed | hiImage
          · exact hnotOldPressed hiPressed
          · exact hnotImage hiImage
        exact hold.2 hnotOldA hbox
    · intro j
      have hold := hz'.2 (s j)
      change Satisfies F z (C.switch (s j)) ↔ ε j = true
      rw [← hs.extend_apply ε (fun _ => false) j]
      exact hold

/-- Cardinality form of `reindex`: there must be at least as many old buttons
as worlds of the desired button index type, and at least as many old switches
as desired switch indices. -/
noncomputable def reindexOfCardLe
    (C : IndependentControlFamilyModal F r ι κ)
    (hι : Fintype.card ι' ≤ Fintype.card ι)
    (hκ : Fintype.card κ' ≤ Fintype.card κ) :
    IndependentControlFamilyModal F r ι' κ' := by
  classical
  let b : ι' ↪ ι := Classical.choice (Function.Embedding.nonempty_of_card_le hι)
  let s : κ' ↪ κ := Classical.choice (Function.Embedding.nonempty_of_card_le hκ)
  exact reindex C b b.injective s s.injective

end IndependentControlFamilyModal

/-- Simulation by controls with explicit, checkable cardinality premises.  A
family indexed by arbitrary `ι` and `κ` suffices precisely after reindexing
when `card W ≤ card ι` and the switch-code index `σ` satisfies
`card σ ≤ card κ`. -/
theorem finite_s42_falsifiability_by_controls_of_card_le
    {W α X β ι κ σ : Type u}
    [Fintype W] [Fintype ι] [Fintype κ] [Fintype σ]
    (F : ModalFrame W α) (G : ModalFrame X β) (r : X) (w₀ : W)
    (hF : IsS42Frame F) (J : FiniteJoinPreOrder F)
    (code : ClusterSwitchCode F σ)
    (C : IndependentControlFamilyModal G r ι κ) (hGtrans : IsTransitive G)
    (hbuttons : Fintype.card W ≤ Fintype.card ι)
    (hswitches : Fintype.card σ ≤ Fintype.card κ)
    {φ : ModalFormula α} (hφ : ¬ Satisfies F w₀ φ) :
    ∃ (D : IndependentControlFamilyModal G r W σ) (v : X),
      G.R r v ∧ ¬ Satisfies G v (substitute (atomSubstitution F
        (preLatticeLabel F J code D.button D.switch)) φ) := by
  classical
  let D : IndependentControlFamilyModal G r W σ :=
    HamkinsLoweModal.S42Integration.IndependentControlFamilyModal.reindexOfCardLe
      C hbuttons hswitches
  obtain ⟨v, hrv, hv⟩ := finite_s42_falsifiability_by_controls
    F G r w₀ hF J code D hGtrans hφ
  exact ⟨D, v, hrv, hv⟩

/-- The exact interface consumed from the baled pre-tree/unraveling
construction.  Surjectivity and pointwise truth invariance are included; the
construction theorem must prove these from its p-morphism, rather than assume
this interface as an axiom. -/
def FinitePreLatticeUnravelingReduction : Prop :=
  ∀ {W α : Type u} (F : ModalFrame W α) [Finite W], IsS42Frame F →
    ∀ (r : W), IsRootedAt F r → ∃ (T : Type u) (S : ModalFrame T α),
      Finite T ∧ IsS42Frame S ∧ Nonempty (FiniteJoinPreOrder S) ∧
        ∃ π : T → W, Function.Surjective π ∧
          ∀ (t : T) (φ : ModalFormula α),
            Satisfies S t φ ↔ Satisfies F (π t) φ

/-- A pointed target model having independent finite families of every finite
button/switch size.  This is deliberately stronger than one fixed family: the
required index types become known only after the countermodel is unraveled. -/
def ArbitrarilyLargeIndependentControlsAt
    {X β : Type u} (G : ModalFrame X β) (r : X) : Prop :=
  ∀ (ι κ : Type u) [Fintype ι] [Fintype κ],
    Nonempty (IndependentControlFamilyModal G r ι κ)

/-- Final falsifiability argument, parameterized only by the actual
unraveling theorem interface.  The controls are instantiated with one button
and one switch per world of the *unraveled* countermodel, and with its
canonical cluster switch code.  No claim about an arbitrary fixed finite
family is made. -/
theorem not_s42Derivable_falsifiable_by_controls_of_unraveling_at
    {α β X : Type u} (G : ModalFrame X β) (r : X)
    (hG : IsS42Frame G)
    (hlarge : ArbitrarilyLargeIndependentControlsAt G r)
    (hunravel : FinitePreLatticeUnravelingReduction.{u})
    {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (v : X) (σ : α → ModalFormula β),
      G.R r v ∧ ¬ Satisfies G v (substitute σ φ) := by
  classical
  obtain ⟨W, F, hWfin, hFs42, w, hwroot, hw⟩ :=
    (not_s42Derivable_iff_rooted_finite_countermodel (φ := φ)).mp hφ
  let _ : Finite W := hWfin
  obtain ⟨T, S, hTfin, hSs42, ⟨J⟩, π, hπsurj, htruth⟩ :=
    hunravel (W := W) (α := α) F hFs42 w hwroot
  let _ : Finite T := hTfin
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨t, htπ⟩ := hπsurj w
  have ht : ¬ Satisfies S t φ := by
    intro hsat
    apply hw
    rw [← htπ]
    exact (htruth t φ).mp hsat
  let _ : Nonempty T := ⟨t⟩
  obtain ⟨C⟩ := hlarge T T
  obtain ⟨v, hrv, hv⟩ := finite_s42_falsifiability_by_controls
    S G r t hSs42 J (canonicalClusterSwitchCode S hSs42) C hG.trans ht
  exact ⟨v, atomSubstitution S
    (preLatticeLabel S J (canonicalClusterSwitchCode S hSs42) C.button C.switch), hrv, hv⟩

/-- The class-of-models form of Hamkins--Löwe's arbitrarily-large-controls
hypothesis: for every pair of finite index types, some S4.2 pointed model has
an independent family with those button and switch indices. -/
def ArbitrarilyLargeIndependentControls (β : Type u) : Prop :=
  ∀ (ι κ : Type u) [Fintype ι] [Fintype κ],
    ∃ (X : Type u) (G : ModalFrame X β) (r : X),
      IsS42Frame G ∧ Nonempty (IndependentControlFamilyModal G r ι κ)

/-- Lemma 9-style final integration.  The large-controls hypothesis is used
only after the finite pre-lattice countermodel has been produced, with one
button and one switch per world of that countermodel. -/
theorem not_s42Derivable_falsifiable_by_controls_of_unraveling
    {α β : Type u}
    (hlarge : ArbitrarilyLargeIndependentControls β)
    (hunravel : FinitePreLatticeUnravelingReduction.{u})
    {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (X : Type u) (G : ModalFrame X β) (r v : X) (σ : α → ModalFormula β),
      IsS42Frame G ∧ G.R r v ∧ ¬ Satisfies G v (substitute σ φ) := by
  classical
  obtain ⟨W, F, hWfin, hFs42, w, hwroot, hw⟩ :=
    (not_s42Derivable_iff_rooted_finite_countermodel (φ := φ)).mp hφ
  let _ : Finite W := hWfin
  obtain ⟨T, S, hTfin, hSs42, ⟨J⟩, π, hπsurj, htruth⟩ :=
    hunravel (W := W) (α := α) F hFs42 w hwroot
  let _ : Finite T := hTfin
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨t, htπ⟩ := hπsurj w
  have ht : ¬ Satisfies S t φ := by
    intro hsat
    apply hw
    rw [← htπ]
    exact (htruth t φ).mp hsat
  let _ : Nonempty T := ⟨t⟩
  obtain ⟨X, G, r, hG, ⟨C⟩⟩ := hlarge T T
  obtain ⟨v, hrv, hv⟩ := finite_s42_falsifiability_by_controls
    S G r t hSs42 J (canonicalClusterSwitchCode S hSs42) C hG.trans ht
  exact ⟨X, G, r, v, atomSubstitution S
    (preLatticeLabel S J (canonicalClusterSwitchCode S hSs42) C.button C.switch),
    hG, hrv, hv⟩

end HamkinsLoweModal.S42Integration

namespace HamkinsLoweModal.S42Unraveling

open HamkinsLoweModal
open HamkinsLoweModal.IndependentControls

universe u

/-- The constructed cover discharges the exact interface used by the final
control-completeness argument. -/
theorem finitePreLatticeUnravelingReduction :
    S42Integration.FinitePreLatticeUnravelingReduction.{u} := by
  intro W α F hW hF r hr
  let C := finitePreLatticeCover F hF hr
  exact ⟨C.World, C.frame, C.finite, C.isS42, ⟨C.joins⟩,
    C.pmorphism.toFun, C.pmorphism.surjective,
    fun t φ => C.pmorphism.satisfies_iff φ t⟩

/-- If a pointed S4.2 target has independent finite control families of every
finite size, every non-theorem of S4.2 has a falsifying substitution instance
at an accessible target world. -/
theorem not_s42Derivable_falsifiable_by_controls
    {α β X : Type u} (G : ModalFrame X β) (r : X)
    (hG : IsS42Frame G)
    (hlarge : S42Integration.ArbitrarilyLargeIndependentControlsAt G r)
    {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (v : X) (σ : α → ModalFormula β),
      G.R r v ∧ ¬ Satisfies G v (substitute σ φ) :=
  S42Integration.not_s42Derivable_falsifiable_by_controls_of_unraveling_at
    G r hG hlarge finitePreLatticeUnravelingReduction hφ

/-- Class-of-models form, using families of the required sizes after the
finite pre-lattice countermodel has been constructed. -/
theorem not_s42Derivable_falsifiable_by_controls_some_model
    {α β : Type u}
    (hlarge : S42Integration.ArbitrarilyLargeIndependentControls β)
    {φ : ModalFormula α} (hφ : ¬ S42Derivable φ) :
    ∃ (X : Type u) (G : ModalFrame X β) (r v : X) (σ : α → ModalFormula β),
      IsS42Frame G ∧ G.R r v ∧ ¬ Satisfies G v (substitute σ φ) :=
  S42Integration.not_s42Derivable_falsifiable_by_controls_of_unraveling
    hlarge finitePreLatticeUnravelingReduction hφ

end HamkinsLoweModal.S42Unraveling

#print axioms HamkinsLoweModal.S42Unraveling.SimplePaths.project_back
#print axioms HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree
#print axioms HamkinsLoweModal.S42Unraveling.ModalPMorphism.satisfies_iff
#print axioms HamkinsLoweModal.S42Unraveling.finitePreLatticeCover
#print axioms HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction
#print axioms HamkinsLoweModal.S42Unraveling.not_s42Derivable_falsifiable_by_controls
