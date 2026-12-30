/-
Genuine first-order set syntax and a conditional Hamkins--Löwe forcing interface.

This module does NOT assert CH switchhood or Hamkins--Löwe completeness.  The
included kernel-checked audits show that the current `TransZFModel`,
`IsInternalOmega1`, and external `IsReplacementClosed` definitions are too
 degenerate for those theorems.  K/T/4/.2 are proved only under their exact
mathematical premises.
-/
import DeltaLog.DLForcingNames
import Standalone.HL.HamkinsLoweModal
import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Countable.Basic

set_option warningAsError true

/-
  A genuine first-order set language and a conditional modal translation for
  the Hamkins--Loewe layer.  No set sentence is represented by `M → Prop`.
-/


namespace ForcingModalHL

open FirstOrder
open TransZFStabilizationAndCanon
open HamkinsLoweModal

universe u

/-- The relation symbols of the language of set theory: only binary membership. -/
inductive SetRelation : ℕ → Type
  | mem : SetRelation 2
  deriving DecidableEq

/-- The first-order language `{∈}`, with no function symbols. -/
def setLanguage : FirstOrder.Language :=
  ⟨fun _ => Empty, SetRelation⟩

/-- The membership symbol. -/
abbrev memSymbol : setLanguage.Relations 2 := SetRelation.mem

/-- A sentence is an actual bounded first-order formula with no free variables. -/
abbrev SetSentence : Type := setLanguage.Sentence

/-- Interpret `∈` as ambient `ZFSet` membership on the carrier of `M`. -/
@[instance_reducible] def carrierStructure (M : TransZFModel.{u}) : setLanguage.Structure M.carrier where
  funMap := fun f => Empty.elim f
  RelMap
    | .mem => fun x => (x 0).1 ∈ (x 1).1

/-- Satisfaction of a first-order set sentence in the carrier of `M`. -/
def RealizeIn (M : TransZFModel.{u}) (φ : SetSentence) : Prop :=
  let _ := carrierStructure M
  M.carrier ⊨ φ

/-- The sentence `∀ x, ¬ x ∈ x`, written in the genuine first-order syntax. -/
def membershipIrreflexiveSentence : SetSentence := memSymbol.irreflexive

/-- The genuine sentence above has the intended semantics and holds by
foundation of `ZFSet`. -/
theorem realize_membershipIrreflexiveSentence (M : TransZFModel.{u}) :
    RealizeIn M membershipIrreflexiveSentence := by
  unfold RealizeIn membershipIrreflexiveSentence
  let _ := carrierStructure M
  rw [FirstOrder.Language.Relations.realize_irreflexive]
  refine ⟨?_⟩
  intro x hxx
  exact ZFSet.mem_irrefl x.1 hxx

/-- A nontrivial set-forcing extension: `N` is literally the `TransZFModel`
constructed from an internal poset, an `M`-generic filter and all the residual
closure fields of `PNameGenericExtension`. -/
def ForcingExtends (M N : TransZFModel.{u}) : Prop :=
  ∃ (ℙ : DeltaForcing.ForcingPoset M) (G : Set ZFSet.{u})
    (E : DeltaForcing.PNameGenericExtension ℙ G),
      N = E.toTransZFModel

/-- The genuine generic-extension relation implies the weaker carrier inclusion. -/
theorem ForcingExtends.transExt {M N : TransZFModel.{u}}
    (h : ForcingExtends M N) : TransExt M N := by
  obtain ⟨ℙ, G, E, rfl⟩ := h
  exact E.ext_toModel

/-- Syntax needed to translate a box.  The field `box_correct` is essential:
without it `box` would be an arbitrary endomap on sentences, not forcing. -/
structure ForcingBoxSyntax where
  box : SetSentence → SetSentence
  box_correct : ∀ (M : TransZFModel.{u}) (φ : SetSentence),
    RealizeIn M (box φ) ↔ ∀ N : TransZFModel.{u},
      ForcingExtends M N → RealizeIn N φ

/-- Modal-to-set-theory translation into actual `BoundedFormula` sentences. -/
def ForceTranslation {α : Type (u + 1)} (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) : ModalFormula α → SetSentence
  | .var a => σ a
  | .bot => ⊥
  | .imp φ ψ => (ForceTranslation B σ φ).imp (ForceTranslation B σ ψ)
  | .box φ => B.box (ForceTranslation B σ φ)

@[simp] theorem ForceTranslation_var {α : Type (u + 1)} (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) (a : α) :
    ForceTranslation B σ (.var a) = σ a := rfl

@[simp] theorem ForceTranslation_bot {α : Type (u + 1)} (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) :
    ForceTranslation B σ .bot = ⊥ := rfl

@[simp] theorem ForceTranslation_imp {α : Type (u + 1)} (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) (φ ψ : ModalFormula α) :
    ForceTranslation B σ (.imp φ ψ) =
      (ForceTranslation B σ φ).imp (ForceTranslation B σ ψ) := rfl

@[simp] theorem ForceTranslation_box {α : Type (u + 1)} (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) (φ : ModalFormula α) :
    ForceTranslation B σ (.box φ) = B.box (ForceTranslation B σ φ) := rfl

/-- The Kripke frame whose accessibility is genuine generic extension and whose
atomic valuation is first-order satisfaction. -/
def forcingFrame {α : Type (u + 1)} (σ : α → SetSentence) :
    ModalFrame TransZFModel.{u} α where
  R := ForcingExtends
  V := fun a M => RealizeIn M (σ a)

/-- Faithfulness of the translation, including the modal clause.  This theorem
makes no consistency or independent-controls assumption; those are needed only
for the much stronger completeness claim. -/
theorem realize_forceTranslation {α : Type (u + 1)} (B : ForcingBoxSyntax.{u})
    (σ : α → SetSentence) (φ : ModalFormula α) (M : TransZFModel.{u}) :
    RealizeIn M (ForceTranslation B σ φ) ↔ Satisfies (forcingFrame σ) M φ := by
  induction φ generalizing M with
  | var a => rfl
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      change (RealizeIn M (ForceTranslation B σ φ) →
        RealizeIn M (ForceTranslation B σ ψ)) ↔
        (Satisfies (forcingFrame σ) M φ → Satisfies (forcingFrame σ) M ψ)
      rw [ihφ, ihψ]
  | box φ ih =>
      change RealizeIn M (B.box (ForceTranslation B σ φ)) ↔
        ∀ N : TransZFModel.{u}, ForcingExtends M N → Satisfies (forcingFrame σ) N φ
      rw [B.box_correct]
      apply forall_congr'
      intro N
      apply imp_congr_right
      intro _hMN
      exact ih N


/-- Semantic necessity of a genuine first-order set sentence. -/
def ForceBox (φ : SetSentence) (M : TransZFModel.{u}) : Prop :=
  ∀ N : TransZFModel.{u}, ForcingExtends M N → RealizeIn N φ

/-- Semantic possibility of a genuine first-order set sentence. -/
def ForceDia (φ : SetSentence) (M : TransZFModel.{u}) : Prop :=
  ∃ N : TransZFModel.{u}, ForcingExtends M N ∧ RealizeIn N φ

/-- The usual first-order representation of `◇φ`, namely `¬□¬φ`. -/
def forceDiaSyntax (B : ForcingBoxSyntax.{u}) (φ : SetSentence) : SetSentence :=
  (B.box (φ.imp ⊥)).imp ⊥

/-- Correctness of the syntactic diamond, assuming exactly `box_correct`. -/
theorem realize_forceDiaSyntax (B : ForcingBoxSyntax.{u})
    (φ : SetSentence) (M : TransZFModel.{u}) :
    RealizeIn M (forceDiaSyntax B φ) ↔ ForceDia φ M := by
  unfold forceDiaSyntax ForceDia
  change ((RealizeIn M (B.box (φ.imp ⊥)) → False) ↔
    ∃ N : TransZFModel.{u}, ForcingExtends M N ∧ RealizeIn N φ)
  rw [B.box_correct]
  constructor
  · intro h
    classical
    by_contra hn
    apply h
    intro N hMN hφ
    exact hn ⟨N, hMN, hφ⟩
  · rintro ⟨N, hMN, hφ⟩ h
    exact h N hMN hφ

/-- K for the genuine first-order forcing translation. -/
theorem forceBox_K (B : ForcingBoxSyntax.{u}) (φ ψ : SetSentence)
    (M : TransZFModel.{u}) :
    RealizeIn M (B.box (φ.imp ψ)) → RealizeIn M (B.box φ) →
      RealizeIn M (B.box ψ) := by
  intro himp hφ
  rw [B.box_correct] at himp hφ ⊢
  intro N hMN
  exact himp N hMN (hφ N hMN)

/-- T, with the trivial/self extension kept as an explicit premise. -/
theorem forceBox_T (B : ForcingBoxSyntax.{u}) (φ : SetSentence)
    (M : TransZFModel.{u}) (hrefl : ForcingExtends M M) :
    RealizeIn M (B.box φ) → RealizeIn M φ := by
  intro h
  exact (B.box_correct M φ).mp h M hrefl

/-- Axiom 4, with two-step iteration kept as an explicit premise. -/
theorem forceBox_four (B : ForcingBoxSyntax.{u}) (φ : SetSentence)
    (M : TransZFModel.{u})
    (htrans : ∀ {N K : TransZFModel.{u}},
      ForcingExtends M N → ForcingExtends N K → ForcingExtends M K) :
    RealizeIn M (B.box φ) → RealizeIn M (B.box (B.box φ)) := by
  intro h
  rw [B.box_correct] at h ⊢
  intro N hMN
  rw [B.box_correct]
  intro K hNK
  exact h K (htrans hMN hNK)

/-- Axiom .2, with directedness/product amalgamation as an explicit premise. -/
theorem forceBox_two (B : ForcingBoxSyntax.{u}) (φ : SetSentence)
    (M : TransZFModel.{u})
    (hdir : ∀ {N K : TransZFModel.{u}}, ForcingExtends M N → ForcingExtends M K →
      ∃ L : TransZFModel.{u}, ForcingExtends N L ∧ ForcingExtends K L) :
    RealizeIn M (forceDiaSyntax B (B.box φ)) →
      RealizeIn M (B.box (forceDiaSyntax B φ)) := by
  intro h
  rw [realize_forceDiaSyntax] at h
  rw [B.box_correct]
  intro K hMK
  rw [realize_forceDiaSyntax]
  obtain ⟨N, hMN, hNbox⟩ := h
  obtain ⟨L, hNL, hKL⟩ := hdir hMN hMK
  exact ⟨L, hKL, (B.box_correct N φ).mp hNbox L hNL⟩

/-- The three mathematical laws needed for an S4.2 forcing frame.  They are
assumptions here, not theorems fabricated from carrier inclusion. -/
structure ForcingFrameLaws : Prop where
  refl : ∀ M : TransZFModel.{u}, ForcingExtends M M
  trans : ∀ {M N K : TransZFModel.{u}},
    ForcingExtends M N → ForcingExtends N K → ForcingExtends M K
  directed : ∀ {M N K : TransZFModel.{u}},
    ForcingExtends M N → ForcingExtends M K →
    ∃ L : TransZFModel.{u}, ForcingExtends N L ∧ ForcingExtends K L

theorem forcingFrame_isS42 {α : Type (u + 1)} (σ : α → SetSentence)
    (laws : ForcingFrameLaws.{u}) : IsS42Frame (forcingFrame σ) where
  refl := laws.refl
  trans := by
    intro M N K hMN hNK
    exact laws.trans hMN hNK
  directed := by
    intro M N K hMN hMK
    exact laws.directed hMN hMK

theorem forcing_s42_soundness {α : Type (u + 1)} (σ : α → SetSentence)
    (laws : ForcingFrameLaws.{u}) {φ : ModalFormula α} (h : S42Derivable φ) :
    ∀ M : TransZFModel.{u}, Satisfies (forcingFrame σ) M φ :=
  s42_soundness (forcingFrame σ) (forcingFrame_isS42 σ laws) h

end ForcingModalHL

/-! ## Counterexamples to the current forcing infrastructure -/

namespace ForcingModalHLAudit

open TransZFStabilizationAndCanon

universe u

/-- The empty set belongs to every `TransZFModel`. -/
theorem empty_mem_carrier (M : TransZFModel.{u}) :
    (∅ : ZFSet.{u}) ∈ M.carrier :=
  M.transitive M.omega_mem ZFSet.omega_zero

/-- There is no internal function (hence no internal bijection) from a set with a
chosen element to the empty set. -/
theorem not_internalBij_to_empty {M : TransZFModel.{u}} {a : ZFSet.{u}}
    {x : ZFSet.{u}} (hx : x ∈ a) :
    ¬ InternalBij M a (∅ : ZFSet.{u}) := by
  rintro ⟨f, ⟨⟨_hfM, hf⟩, _hsurj, _hinj⟩⟩
  obtain ⟨y, hy, _⟩ := hf.2 x hx
  have hp := hf.1 hy
  rw [ZFSet.mem_prod] at hp
  obtain ⟨z, _hz, w, hw, _heq⟩ := hp
  exact ZFSet.notMem_empty w hw

/-- The current definition of `IsInternalOmega1` is already satisfied by the
empty ordinal: it omits the requirement that the ordinal be infinite. -/
theorem isInternalOmega1_empty (M : TransZFModel.{u}) :
    IsInternalOmega1 M (∅ : ZFSet.{u}) := by
  refine ⟨?_, not_internalBij_to_empty ZFSet.omega_zero, ?_⟩
  · refine ⟨empty_mem_carrier M, ?_, ?_⟩ <;>
      intro y hy
    · exact False.elim (ZFSet.notMem_empty y hy)
    · exact False.elim (ZFSet.notMem_empty y hy)
  · intro y _hyOrd _hyNotBij
    exact ZFSet.empty_subset y

/-- Consequently every alleged internal `ω₁` in the present sense is empty. -/
theorem isInternalOmega1_eq_empty {M : TransZFModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : w = (∅ : ZFSet.{u}) :=
  internalOmega1_unique hw (isInternalOmega1_empty M)

/-- `CH_internal`, as currently defined, is false in every `TransZFModel`.
This is independent of any forcing or consistency hypothesis. -/
theorem not_CH_internal (M : TransZFModel.{u}) : ¬ CH_internal M := by
  rintro ⟨w, hw, hbij⟩
  have hwempty := isInternalOmega1_eq_empty hw
  subst w
  exact not_internalBij_to_empty
    (a := powersetOmegaObj M)
    (mem_powersetOmegaObj.mpr (ZFSet.empty_subset ZFSet.omega)) hbij

/-- Every ambient subset of `ω` is already a real of every current
`TransZFModel`: transitivity is applied to the *ambient* power-set object. -/
theorem real_mem_of_subset (M : TransZFModel.{u}) {r : ZFSet.{u}}
    (hr : r ⊆ ZFSet.omega) : r ∈ powersetOmega M := by
  rw [mem_powersetOmega_iff]
  have hrPow : r ∈ ZFSet.powerset ZFSet.omega :=
    (mem_powersetOmegaObj (M := M)).mpr hr
  refine ⟨M.transitive (M.powerset_mem M.omega_mem) hrPow, hrPow⟩

/-- The internal reals do not depend on the model at all. -/
theorem powersetOmega_eq_ambient (M : TransZFModel.{u}) :
    powersetOmega M = {r : ZFSet.{u} | r ⊆ ZFSet.omega} := by
  ext r
  constructor
  · intro hr
    exact (mem_powersetOmegaObj (M := M)).mp (mem_powersetOmega_iff.mp hr).2
  · intro hr
    exact real_mem_of_subset M hr

/-- No extension of the current structures can add a real. In particular the
`AddsRealExt` premise used for Cohen extensions is uninhabited. -/
theorem not_addsReal (M N : TransZFModel.{u}) :
    ¬ TransZFStabilizationAndCanon.AddsReal M N := by
  rintro ⟨r, hrN, hrM⟩
  exact hrM (real_mem_of_subset M
    ((mem_powersetOmegaObj (M := N)).mp (mem_powersetOmega_iff.mp hrN).2))

/-- Stronger form: the Cohen-specific relation in `DLForcingNames` is empty. -/
theorem not_addsRealExt (M N : TransZFModel.{u}) :
    ¬ DeltaForcing.AddsRealExt M N := by
  intro h
  exact not_addsReal M N h.addsReal

/-- The strict-growth predicate is vacuously true on the current types: its
`AddsRealExt` premise can never hold.  It therefore supplies no non-degeneracy. -/
theorem strictCanon_vacuous : DeltaForcing.StrictCanon.{u} := by
  intro M N h
  exact False.elim (not_addsRealExt M N h)

/-- The positive half of switchhood for an arbitrary forcing-like relation. -/
def NecessarilyPossibleCH (R : TransZFModel.{u} → TransZFModel.{u} → Prop) : Prop :=
  ∀ M N : TransZFModel.{u}, R M N →
    ∃ K : TransZFModel.{u}, R N K ∧ CH_internal K

/-- `CH_internal` cannot be a switch for *any* reflexive accessibility relation. -/
theorem CH_internal_not_necessarilyPossible {R : TransZFModel.{u} → TransZFModel.{u} → Prop}
    (hrefl : ∀ M, R M M) : ¬ NecessarilyPossibleCH R := by
  intro h
  obtain ⟨M, _hMM, hCH⟩ := h (DeltaForcing.fullTransZFModel)
    DeltaForcing.fullTransZFModel (hrefl _)
  exact not_CH_internal M hCH

/-- No model accessible by `TransExt` can satisfy `CH_internal`. -/
theorem no_accessible_CH_internal (M N : TransZFModel.{u})
    (_hMN : TransExt M N) : ¬ CH_internal N :=
  not_CH_internal N


end ForcingModalHLAudit

namespace ForcingModalHL.Audit

open TransZFStabilizationAndCanon DeltaForcing

universe u

/-- Every metatheoretic subset of `ω` belongs to every current model. -/
theorem real_mem_carrier_of_subset_omega (M : TransZFModel.{u}) {r : ZFSet.{u}}
    (hr : r ⊆ ZFSet.omega) : r ∈ M.carrier :=
  M.transitive (M.powerset_mem M.omega_mem) (ZFSet.mem_powerset.mpr hr)

/-- The `ZFSet` of von Neumann numerals selected by an external set of naturals. -/
noncomputable def realSet (r : Set ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ n : ℕ, z = natZ n ∧ n ∈ r) ZFSet.omega

theorem mem_realSet {r : Set ℕ} {z : ZFSet.{u}} :
    z ∈ realSet.{u} r ↔ ∃ n : ℕ, n ∈ r ∧ z = natZ n := by
  constructor
  · intro h
    rw [realSet, ZFSet.mem_sep] at h
    obtain ⟨_, n, rfl, hn⟩ := h
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    rw [realSet, ZFSet.mem_sep]
    exact ⟨natZ_mem_omega n, n, rfl, hn⟩

theorem natZ_mem_realSet (r : Set ℕ) (n : ℕ) :
    natZ.{u} n ∈ realSet.{u} r ↔ n ∈ r := by
  rw [mem_realSet]
  constructor
  · rintro ⟨k, hk, h⟩
    have hnk : n = k := natZ_injective h
    simpa [hnk] using hk
  · intro hn
    exact ⟨n, hn, rfl⟩

theorem realSet_injective : Function.Injective (realSet.{u}) := by
  intro r s h
  ext n
  apply iff_of_eq
  simpa only [natZ_mem_realSet] using
    congrArg (fun x : ZFSet.{u} => natZ n ∈ x) h

/-- An explicit embedding of the Cantor space `Set ℕ` into any current model. -/
noncomputable def realEmbedding (M : TransZFModel.{u}) : Set ℕ ↪ M.carrier where
  toFun r := ⟨realSet r, real_mem_carrier_of_subset_omega M (by
    intro z hz
    exact (ZFSet.mem_sep.mp hz).1)⟩
  inj' := by
    intro r s h
    exact realSet_injective (congrArg Subtype.val h)

/-- The current carrier cannot be countable, by Cantor's diagonal argument.
Thus the countable-model discussion in `DLForcingNames` is vacuous for this type. -/
theorem not_countable_carrier (M : TransZFModel.{u}) : ¬ M.carrier.Countable := by
  intro h
  rcases h with ⟨⟨g, hg⟩⟩
  apply Function.cantor_injective (fun r => g (realEmbedding M r))
  exact hg.comp (realEmbedding M).injective

/-- Replacement closure makes valuation of every internal name internal again.
The induction uses exactly the range-collection clause of `IsReplacementClosed`;
genericity and the particular poset/filter play no role. -/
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

/-- Under replacement closure, the whole generic-extension carrier equals the ground
carrier.  The reverse inclusion is the existing canonical-name theorem. -/
theorem mgCarrier_eq_ground_of_replacementClosed {M : TransZFModel.{u}}
    (hM : IsReplacementClosed M) {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}
    (E : PNameGenericExtension ℙ G) : mgCarrier ℙ G = M.carrier := by
  apply Set.Subset.antisymm
  · rintro x ⟨τ, hτM, hτN, rfl⟩
    exact valG_mem_carrier_of_replacementClosed hM G hτM hτN
  · exact subset_mgCarrier E.names E.generic

/-- Two `TransZFModel`s with the same carrier are equal; all remaining fields
are proof fields. -/
theorem transZFModel_ext {M N : TransZFModel.{u}} (h : M.carrier = N.carrier) : M = N := by
  obtain ⟨cM, tM, oM, pM, uM, sM, pwM⟩ := M
  obtain ⟨cN, tN, oN, pN, uN, sN, pwN⟩ := N
  simp only at h
  subst h
  rfl

/-- The strong replacement hypothesis needed by the current name construction
collapses every genuine generic extension to the ground model itself. -/
theorem forcingExtends_eq_of_replacementClosed {M N : TransZFModel.{u}}
    (hM : IsReplacementClosed M) (h : ForcingExtends M N) : N = M := by
  obtain ⟨ℙ, G, E, rfl⟩ := h
  exact transZFModel_ext (mgCarrier_eq_ground_of_replacementClosed hM E)

/-- Two-step iteration is therefore composable, but only because both steps are
identity extensions. -/
theorem forcingExtends_trans_of_replacementClosed {M N K : TransZFModel.{u}}
    (hM : IsReplacementClosed M) (hMN : ForcingExtends M N)
    (hNK : ForcingExtends N K) : ForcingExtends M K := by
  have hN : N = M := forcingExtends_eq_of_replacementClosed hM hMN
  subst N
  exact hNK

/-- Directedness likewise holds by identifying all three models, not by a product
forcing construction. -/
theorem forcingExtends_directed_of_replacementClosed {M N K : TransZFModel.{u}}
    (hM : IsReplacementClosed M) (hMN : ForcingExtends M N)
    (hMK : ForcingExtends M K) :
    ∃ L : TransZFModel.{u}, ForcingExtends N L ∧ ForcingExtends K L := by
  have hN : N = M := forcingExtends_eq_of_replacementClosed hM hMN
  have hK : K = M := forcingExtends_eq_of_replacementClosed hM hMK
  subst N
  subst K
  exact ⟨M, hMN, hMK⟩

/-- If a replacement-closed ground model has any generic extension at all, it has
an identity extension, by the collapse theorem. -/
theorem forcingExtends_refl_of_replacementClosed {M : TransZFModel.{u}}
    (hM : IsReplacementClosed M) (hex : ∃ N : TransZFModel.{u}, ForcingExtends M N) :
    ForcingExtends M M := by
  obtain ⟨N, hMN⟩ := hex
  have hN : N = M := forcingExtends_eq_of_replacementClosed hM hMN
  simpa [hN] using hMN

/-- Precise characterization on a replacement-closed ground model with at least
one successor: its generic-extension relation is equality. -/
theorem forcingExtends_iff_eq_of_replacementClosed {M N : TransZFModel.{u}}
    (hM : IsReplacementClosed M) (hex : ∃ K : TransZFModel.{u}, ForcingExtends M K) :
    ForcingExtends M N ↔ N = M := by
  constructor
  · exact forcingExtends_eq_of_replacementClosed hM
  · intro h
    subst N
    exact forcingExtends_refl_of_replacementClosed hM hex

end ForcingModalHL.Audit
