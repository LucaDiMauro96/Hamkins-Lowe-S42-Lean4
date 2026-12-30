/-

Isolated ZFC and forcing infrastructure on transitive carriers of `ZFSet`.

The module uses genuine first-order `{∈}` formulas for separation and
Replacement, genuinely relativized power sets, internal well-order choice and
foundation.  It also contains internal ordinals and CH, recursive `ℙ`-names
and valuations, the atomic and first-order forcing relations, and packaged
generic extensions.

`ForcingTheoremHolds` contains only Truth (on an explicitly supplied generic
filter) and Definability.  It does not assert generic existence, new reals,
strictness, CH, or switchhood.  A concrete full-model counterexample shows
that this interface alone cannot produce a Cohen generic filter.

The `ω₁` acceptance test and the Cohen new-real/non-identity bridges are
proved.  The large-continuum and Lévy-CH statements are proved from explicit
combinatorial certificates; the concrete `Add(ω,ω₂)` and countable-support
`Col` constructions needed to produce those certificates are not claimed here.
-/
import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.Data.Countable.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

set_option warningAsError true

namespace ZFCForcingHL

open FirstOrder

universe u

/-- The only relation symbol of the language of set theory. -/
inductive SetRelation : ℕ → Type
  | mem : SetRelation 2
  deriving DecidableEq

/-- The first-order language `{∈}`, without function symbols. -/
def setLanguage : FirstOrder.Language :=
  ⟨fun _ => Empty, SetRelation⟩

abbrev memSymbol : setLanguage.Relations 2 := SetRelation.mem

/-- Interpret membership by ambient `ZFSet` membership on a carrier. -/
@[instance_reducible] def carrierStructure (C : Set ZFSet.{u}) :
    setLanguage.Structure C where
  funMap := fun f => Empty.elim f
  RelMap
    | .mem => fun x => (x 0).1 ∈ (x 1).1

/-- Realization of a formula in a carrier, with internal assignments. -/
def RealizeFormula (C : Set ZFSet.{u}) {α : Type} (φ : setLanguage.Formula α)
    (v : α → C) : Prop :=
  let _ := carrierStructure C
  φ.Realize v

/-- Realization of a sentence in a carrier. -/
def RealizeSentence (C : Set ZFSet.{u}) (φ : setLanguage.Sentence) : Prop :=
  let _ := carrierStructure C
  C ⊨ φ

/-- Semantics of a unary formula with finitely many internal parameters.
The sole in-scope bounded variable is the distinguished element. -/
def UnaryRealize (C : Set ZFSet.{u}) {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 1)
    (params : Fin n → C) (z : C) : Prop :=
  let _ := carrierStructure C
  φ.Realize params ![z]

/-- Formula separation with one distinguished bounded variable.

The separated set is characterized on elements of the carrier.  This avoids
smuggling arbitrary metatheoretic predicates into the model. -/
def InternalSeparation (C : Set ZFSet.{u}) : Prop :=
  ∀ {n : ℕ} (φ : setLanguage.BoundedFormula (Fin n) 1) (params : Fin n → C),
    ∀ {a : ZFSet.{u}}, a ∈ C → ∃ b ∈ C, ∀ z : C,
      z.1 ∈ b ↔ z.1 ∈ a ∧ UnaryRealize C φ params z


/-- Semantics of a binary formula with finitely many internal parameters.
The two bounded variables are the input and output, respectively. -/
def BinaryRealize (carrier : Set ZFSet.{u}) {n : ℕ}
    (φ : setLanguage.BoundedFormula (Fin n) 2)
    (params : Fin n → carrier) (x y : carrier) : Prop :=
  let _ := carrierStructure carrier
  φ.Realize params ![x, y]

/-- First-order Replacement on a carrier. No external function or family is
quantified, and no codomain containing the range is assumed in advance. -/
def InternalReplacement (carrier : Set ZFSet.{u}) : Prop :=
  ∀ {n : ℕ} (φ : setLanguage.BoundedFormula (Fin n) 2)
    (params : Fin n → carrier) {a : ZFSet.{u}}, a ∈ carrier →
    (∀ x : carrier, x.1 ∈ a → ∃! y : carrier, BinaryRealize carrier φ params x y) →
    ∃ b : ZFSet.{u}, b ∈ carrier ∧ ∀ y : carrier,
      y.1 ∈ b ↔ ∃ x : carrier, x.1 ∈ a ∧ BinaryRealize carrier φ params x y


/-- A relation is an internal well-order of `a`. The least-element clause
quantifies over nonempty subsets in the carrier, not over all metatheoretic
subsets of `a`. -/
structure IsInternalWellOrder (carrier : Set ZFSet.{u}) (a r : ZFSet.{u}) : Prop where
  relation_mem : r ∈ carrier
  subset_prod : r ⊆ ZFSet.prod a a
  refl : ∀ x ∈ a, ZFSet.pair x x ∈ r
  antisymm : ∀ {x y : ZFSet.{u}}, x ∈ a → y ∈ a →
    ZFSet.pair x y ∈ r → ZFSet.pair y x ∈ r → x = y
  trans : ∀ {x y z : ZFSet.{u}}, x ∈ a → y ∈ a → z ∈ a →
    ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r
  total : ∀ {x y : ZFSet.{u}}, x ∈ a → y ∈ a →
    ZFSet.pair x y ∈ r ∨ ZFSet.pair y x ∈ r
  least : ∀ b : ZFSet.{u}, b ∈ carrier → b ⊆ a → b ≠ ∅ →
    ∃ m ∈ b, ∀ x ∈ b, ZFSet.pair m x ∈ r

/-- Internal choice: every internal set carries an internal well-order. -/
def InternalChoice (carrier : Set ZFSet.{u}) : Prop :=
  ∀ {a : ZFSet.{u}}, a ∈ carrier → ∃ r : ZFSet.{u}, IsInternalWellOrder carrier a r

/-- The usual foundation/regularity statement, relative to a carrier. -/
def InternalFoundation (carrier : Set ZFSet.{u}) : Prop :=
  ∀ {a : ZFSet.{u}}, a ∈ carrier → a ≠ ∅ → ∃ y ∈ a, a ∩ y = ∅

/-- Ambient foundation proves foundation on every carrier. -/
theorem internalFoundation (carrier : Set ZFSet.{u}) : InternalFoundation carrier := by
  intro a _ha hne
  exact ZFSet.regularity a hne

/-- The empty relation well-orders the empty set. -/
theorem isInternalWellOrder_empty (carrier : Set ZFSet.{u})
    (hempty : (∅ : ZFSet.{u}) ∈ carrier) :
    IsInternalWellOrder carrier ∅ ∅ where
  relation_mem := hempty
  subset_prod := by
    intro z hz
    exact False.elim (ZFSet.notMem_empty z hz)
  refl := by
    intro x hx
    exact False.elim (ZFSet.notMem_empty x hx)
  antisymm := by
    intro x _y hx
    exact False.elim (ZFSet.notMem_empty x hx)
  trans := by
    intro x _y _z hx
    exact False.elim (ZFSet.notMem_empty x hx)
  total := by
    intro x _y hx
    exact False.elim (ZFSet.notMem_empty x hx)
  least := by
    intro b _hb hba hb
    exfalso
    apply hb
    apply (ZFSet.eq_empty _).mpr
    intro x hx
    exact ZFSet.notMem_empty x (hba hx)


/-- A transitive carrier with formula-internal ZFC operations.  Separation
and Replacement use the genuine `{∈}` syntax; power set is genuinely
relativized, choice is an internal well-order, and foundation is internal. -/
structure ZFCTransModel : Type (u + 1) where
  carrier : Set ZFSet.{u}
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier
  omega_mem : ZFSet.omega ∈ carrier
  pair_mem : ∀ {a b : ZFSet.{u}}, a ∈ carrier → b ∈ carrier →
    ({a, b} : ZFSet.{u}) ∈ carrier
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → a.sUnion ∈ carrier
  sep_mem : InternalSeparation carrier
  powerset_mem : ∀ {x : ZFSet.{u}}, x ∈ carrier → ∃ p ∈ carrier,
    ∀ z : ZFSet.{u}, z ∈ p ↔ z ∈ carrier ∧ z ⊆ x
  replacement : InternalReplacement carrier
  choice : InternalChoice carrier
  foundation : InternalFoundation carrier


/-- The empty set belongs to every core model. -/
theorem empty_mem (M : ZFCTransModel.{u}) : (∅ : ZFSet.{u}) ∈ M.carrier :=
  M.transitive M.omega_mem ZFSet.omega_zero

theorem singleton_mem (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : ({a} : ZFSet.{u}) ∈ M.carrier := by
  simpa using M.pair_mem ha ha

/-- Kuratowski ordered pairs of internal sets are internal. -/
theorem kuratowskiPair_mem (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.pair a b ∈ M.carrier := by
  simpa [ZFSet.pair] using M.pair_mem (singleton_mem M ha) (M.pair_mem ha hb)

/-- Binary unions of internal sets are internal. -/
theorem union_pair_mem (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : (a ∪ b : ZFSet.{u}) ∈ M.carrier := by
  simpa using M.union_mem (M.pair_mem ha hb)

/-- The raw ambient characterization of a set supplied by formula separation. -/
theorem mem_of_separation_ambient (M : ZFCTransModel.{u}) {n : ℕ}
    {φ : setLanguage.BoundedFormula (Fin n) 1} {params : Fin n → M.carrier}
    {a b : ZFSet.{u}} (hb : b ∈ M.carrier)
    (spec : ∀ z : M.carrier, z.1 ∈ b ↔
      z.1 ∈ a ∧ UnaryRealize M.carrier φ params z) (z : ZFSet.{u}) :
    z ∈ b ↔ ∃ hz : z ∈ M.carrier,
      z ∈ a ∧ UnaryRealize M.carrier φ params ⟨z, hz⟩ := by
  constructor
  · intro hz
    have hzM : z ∈ M.carrier := M.transitive hb hz
    obtain ⟨hza, hφ⟩ := (spec ⟨z, hzM⟩).mp hz
    exact ⟨hzM, hza, hφ⟩
  · rintro ⟨hzM, hza, hφ⟩
    exact (spec ⟨z, hzM⟩).mpr ⟨hza, hφ⟩

/-- The chosen internal power-set object. -/
noncomputable def internalPowerset (M : ZFCTransModel.{u}) (x : ZFSet.{u})
    (hx : x ∈ M.carrier) : ZFSet.{u} :=
  Classical.choose (M.powerset_mem hx)

theorem internalPowerset_mem (M : ZFCTransModel.{u}) {x : ZFSet.{u}}
    (hx : x ∈ M.carrier) : internalPowerset M x hx ∈ M.carrier :=
  (Classical.choose_spec (M.powerset_mem hx)).1

@[simp] theorem mem_internalPowerset (M : ZFCTransModel.{u}) {x : ZFSet.{u}}
    (hx : x ∈ M.carrier) {z : ZFSet.{u}} :
    z ∈ internalPowerset M x hx ↔ z ∈ M.carrier ∧ z ⊆ x :=
  (Classical.choose_spec (M.powerset_mem hx)).2 z

/-- Extensionally, the internal power set is exactly the carrier-restricted
ambient power set.  Its membership in the carrier is the substantive condition. -/
theorem internalPowerset_eq_sep (M : ZFCTransModel.{u}) {x : ZFSet.{u}}
    (hx : x ∈ M.carrier) :
    internalPowerset M x hx =
      ZFSet.sep (fun z => z ∈ M.carrier) (ZFSet.powerset x) := by
  apply ZFSet.ext
  intro z
  rw [mem_internalPowerset, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact and_comm

/-- Relativized power-set objects depend only on the carrier, not on the chosen
witness used to construct them. -/
theorem internalPowerset_congr {M N : ZFCTransModel.{u}}
    (h : M.carrier = N.carrier) {x : ZFSet.{u}}
    (hxM : x ∈ M.carrier) (hxN : x ∈ N.carrier) :
    internalPowerset M x hxM = internalPowerset N x hxN := by
  rw [internalPowerset_eq_sep, internalPowerset_eq_sep, h]

/-- Relativized power-set objects grow with the carrier. -/
theorem internalPowerset_subset {M N : ZFCTransModel.{u}}
    (h : M.carrier ⊆ N.carrier) {x : ZFSet.{u}}
    (hxM : x ∈ M.carrier) (hxN : x ∈ N.carrier) :
    internalPowerset M x hxM ⊆ internalPowerset N x hxN := by
  intro z hz
  obtain ⟨hzM, hzx⟩ := (mem_internalPowerset M hxM).mp hz
  exact (mem_internalPowerset N hxN).mpr ⟨h hzM, hzx⟩

/-- The internal object `𝒫(ω)^M`. -/
noncomputable def powersetOmegaObj (M : ZFCTransModel.{u}) : ZFSet.{u} :=
  internalPowerset M ZFSet.omega M.omega_mem

theorem powersetOmegaObj_mem (M : ZFCTransModel.{u}) :
    powersetOmegaObj M ∈ M.carrier :=
  internalPowerset_mem M M.omega_mem

@[simp] theorem mem_powersetOmegaObj {M : ZFCTransModel.{u}} {z : ZFSet.{u}} :
    z ∈ powersetOmegaObj M ↔ z ∈ M.carrier ∧ z ⊆ ZFSet.omega :=
  mem_internalPowerset M M.omega_mem

theorem powersetOmegaObj_eq_sep (M : ZFCTransModel.{u}) :
    powersetOmegaObj M =
      ZFSet.sep (fun z => z ∈ M.carrier) (ZFSet.powerset ZFSet.omega) :=
  internalPowerset_eq_sep M M.omega_mem

theorem powersetOmegaObj_congr {M N : ZFCTransModel.{u}}
    (h : M.carrier = N.carrier) : powersetOmegaObj M = powersetOmegaObj N := by
  rw [powersetOmegaObj_eq_sep, powersetOmegaObj_eq_sep, h]

theorem powersetOmegaObj_subset {M N : ZFCTransModel.{u}}
    (h : M.carrier ⊆ N.carrier) : powersetOmegaObj M ⊆ powersetOmegaObj N :=
  internalPowerset_subset h M.omega_mem N.omega_mem

/-- The metatheoretic collection of reals of `M`. -/
def powersetOmega (M : ZFCTransModel.{u}) : Set ZFSet.{u} :=
  {r | r ∈ M.carrier ∧ r ⊆ ZFSet.omega}

@[simp] theorem mem_powersetOmega {M : ZFCTransModel.{u}} {r : ZFSet.{u}} :
    r ∈ powersetOmega M ↔ r ∈ M.carrier ∧ r ⊆ ZFSet.omega := Iff.rfl

theorem mem_powersetOmega_iff {M : ZFCTransModel.{u}} {r : ZFSet.{u}} :
    r ∈ powersetOmega M ↔ r ∈ M.carrier ∧ r ∈ powersetOmegaObj M := by
  rw [mem_powersetOmega, mem_powersetOmegaObj]
  constructor
  · exact fun h => ⟨h.1, h⟩
  · exact fun h => h.2

/-- A new real is an internal subset of `ω` absent from the ground carrier. -/
def AddsReal (M N : ZFCTransModel.{u}) : Prop :=
  ∃ r : ZFSet.{u}, r ∈ powersetOmega N ∧ r ∉ powersetOmega M

theorem addsReal_iff {M N : ZFCTransModel.{u}} :
    AddsReal M N ↔ ∃ r : ZFSet.{u},
      r ∈ N.carrier ∧ r ⊆ ZFSet.omega ∧ r ∉ M.carrier := by
  constructor
  · rintro ⟨r, ⟨hrN, hrω⟩, hrM⟩
    exact ⟨r, hrN, hrω, fun h => hrM ⟨h, hrω⟩⟩
  · rintro ⟨r, hrN, hrω, hrM⟩
    exact ⟨r, ⟨hrN, hrω⟩, fun h => hrM h.1⟩

theorem powersetOmega_mono {M N : ZFCTransModel.{u}}
    (h : M.carrier ⊆ N.carrier) : powersetOmega M ⊆ powersetOmega N := by
  rintro r ⟨hrM, hrω⟩
  exact ⟨h hrM, hrω⟩

theorem not_addsReal_self (M : ZFCTransModel.{u}) : ¬ AddsReal M M := by
  rintro ⟨r, hr, hnr⟩
  exact hnr hr

/-- Adding a real is sufficient for non-identity; no non-identity conclusion is
built into the definition of `AddsReal` itself. -/
theorem ne_of_addsReal {M N : ZFCTransModel.{u}} (h : AddsReal M N) : N ≠ M := by
  intro hNM
  subst N
  exact not_addsReal_self M h

/-- A new real also makes the two internal `𝒫(ω)` objects extensionally
different, independently of any external cardinality calculation. -/
theorem powersetOmegaObj_ne_of_addsReal {M N : ZFCTransModel.{u}}
    (h : AddsReal M N) : powersetOmegaObj N ≠ powersetOmegaObj M := by
  obtain ⟨r, hrN, hrω, hrM⟩ := addsReal_iff.mp h
  intro heq
  have hrpN : r ∈ powersetOmegaObj N := mem_powersetOmegaObj.mpr ⟨hrN, hrω⟩
  have hrpM : r ∈ powersetOmegaObj M := by rwa [← heq]
  exact hrM (mem_powersetOmegaObj.mp hrpM).1

/-- External separation is the remaining way to collapse all reals into every
carrier.  This theorem records why it cannot be used in `ZFCTransModel`. -/
theorem mem_of_externalSeparation {C : Set ZFSet.{u}}
    (hsep : ∀ {a : ZFSet.{u}} (p : ZFSet.{u} → Prop), a ∈ C → ZFSet.sep p a ∈ C)
    {a r : ZFSet.{u}} (ha : a ∈ C) (hr : r ⊆ a) : r ∈ C := by
  have h := hsep (fun z => z ∈ r) ha
  have heq : ZFSet.sep (fun z => z ∈ r) a = r := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · exact fun hz => hz.2
    · exact fun hz => ⟨hr hz, hz⟩
  rwa [heq] at h

/-- Ambient power-set membership likewise forces every ambient real into a
transitive carrier. -/
theorem real_mem_of_ambientPowerset {C : Set ZFSet.{u}}
    (htrans : ∀ {x y : ZFSet.{u}}, x ∈ C → y ∈ x → y ∈ C)
    (hp : ZFSet.powerset ZFSet.omega ∈ C) {r : ZFSet.{u}}
    (hr : r ⊆ ZFSet.omega) : r ∈ C :=
  htrans hp (ZFSet.mem_powerset.mpr hr)


/-- A minimal bundle containing exactly the three schema/property obligations
studied here. The core model can reuse the three predicates as fields. -/
structure FOZFCFragment : Type (u + 1) where
  carrier : Set ZFSet.{u}
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier
  replacement : InternalReplacement carrier
  choice : InternalChoice carrier
  foundation : InternalFoundation carrier

/-- With a transitive carrier, the internal Replacement specification also
characterizes membership for an arbitrary ambient set. -/
theorem mem_replacement_iff_ambient {carrier : Set ZFSet.{u}}
    (htrans : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier)
    {n : ℕ} {φ : setLanguage.BoundedFormula (Fin n) 2}
    {params : Fin n → carrier} {a b : ZFSet.{u}} (hb : b ∈ carrier)
    (spec : ∀ y : carrier, y.1 ∈ b ↔
      ∃ x : carrier, x.1 ∈ a ∧ BinaryRealize carrier φ params x y)
    (y : ZFSet.{u}) :
    y ∈ b ↔ ∃ hy : y ∈ carrier, ∃ x : carrier,
      x.1 ∈ a ∧ BinaryRealize carrier φ params x ⟨y, hy⟩ := by
  constructor
  · intro hy
    have hyM : y ∈ carrier := htrans hb hy
    obtain ⟨x, hxa, hxy⟩ := (spec ⟨y, hyM⟩).mp hy
    exact ⟨hyM, x, hxa, hxy⟩
  · rintro ⟨hyM, x, hxa, hxy⟩
    exact (spec ⟨y, hyM⟩).mpr ⟨x, hxa, hxy⟩

/-- The genuine binary formula saying that its two bounded variables are equal. -/
def identityBinaryFormula {n : ℕ} : setLanguage.BoundedFormula (Fin n) 2 :=
  (FirstOrder.Language.Term.var (Sum.inr 0)).bdEqual
    (FirstOrder.Language.Term.var (Sum.inr 1))

/-- The variable convention of `BinaryRealize` is the intended one. -/
theorem binaryRealize_identity {carrier : Set ZFSet.{u}} {n : ℕ}
    (params : Fin n → carrier) (x y : carrier) :
    BinaryRealize carrier identityBinaryFormula params x y ↔ x = y := by
  rfl

/-- Replacement applied to the identity formula returns exactly its internal
domain. This is a nontrivial semantic check of the schema and its variables. -/
theorem replacement_identity {carrier : Set ZFSet.{u}}
    (htrans : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier)
    (hrepl : InternalReplacement carrier) {a : ZFSet.{u}} (ha : a ∈ carrier) :
    ∃ b : ZFSet.{u}, b ∈ carrier ∧ b = a := by
  let params : Fin 0 → carrier := fun i => Fin.elim0 i
  have hfun : ∀ x : carrier, x.1 ∈ a →
      ∃! y : carrier, BinaryRealize carrier identityBinaryFormula params x y := by
    intro x _hx
    refine ⟨x, (binaryRealize_identity params x x).mpr rfl, ?_⟩
    intro y hxy
    exact ((binaryRealize_identity params x y).mp hxy).symm
  obtain ⟨b, hb, spec⟩ := hrepl identityBinaryFormula params ha hfun
  refine ⟨b, hb, ?_⟩
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    have hyM : y ∈ carrier := htrans hb hy
    obtain ⟨x, hxa, hxy⟩ := (spec ⟨y, hyM⟩).mp hy
    have hxy' : x.1 = y := congrArg Subtype.val ((binaryRealize_identity params x _).mp hxy)
    rwa [← hxy']
  · intro hy
    have hyM : y ∈ carrier := htrans ha hy
    apply (spec ⟨y, hyM⟩).mpr
    exact ⟨⟨y, hyM⟩, hy, (binaryRealize_identity params _ _).mpr rfl⟩

/-- Graph on `a` induced by a relation on its element type. -/
noncomputable def wellOrderGraph (a : ZFSet.{u}) (r : ↥a → ↥a → Prop) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => ∀ hx : x ∈ a, ∀ hy : y ∈ a, r ⟨x, hx⟩ ⟨y, hy⟩) a a

/-- Membership in the induced graph is exactly the relation on elements. -/
theorem pair_mem_wellOrderGraph_iff {a x y : ZFSet.{u}} (r : ↥a → ↥a → Prop)
    (hx : x ∈ a) (hy : y ∈ a) :
    ZFSet.pair x y ∈ wellOrderGraph a r ↔ r ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [wellOrderGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx', y', hy', hp, hr⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    exact hr hx hy
  · intro hr
    exact ⟨x, hx, y, hy, rfl, fun _ _ => hr⟩

/-- The induced graph is contained in the Cartesian square. -/
theorem wellOrderGraph_subset_prod {a : ZFSet.{u}} (r : ↥a → ↥a → Prop) :
    wellOrderGraph a r ⊆ ZFSet.prod a a := by
  intro z hz
  rw [wellOrderGraph, ZFSet.mem_pairSep] at hz
  obtain ⟨x, hx, y, hy, rfl, _hr⟩ := hz
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩

/-- The graph of the nonstrict closure of a strict well-order on the element
 type is an internal well-order as soon as the graph belongs to the carrier. -/
theorem isInternalWellOrder_wellOrderGraph (carrier : Set ZFSet.{u}) (a : ZFSet.{u})
    (r : ↥a → ↥a → Prop) [IsWellOrder ↥a r]
    (hmem : wellOrderGraph a (fun x y => x = y ∨ r x y) ∈ carrier) :
    IsInternalWellOrder carrier a (wellOrderGraph a (fun x y => x = y ∨ r x y)) where
  relation_mem := hmem
  subset_prod := wellOrderGraph_subset_prod _
  refl := by
    intro x hx
    exact (pair_mem_wellOrderGraph_iff _ hx hx).mpr (Or.inl rfl)
  antisymm := by
    intro x y hx hy hxy hyx
    rcases (pair_mem_wellOrderGraph_iff _ hx hy).mp hxy with hxy | hxy
    · exact congrArg Subtype.val hxy
    rcases (pair_mem_wellOrderGraph_iff _ hy hx).mp hyx with hyx | hyx
    · exact congrArg Subtype.val hyx.symm
    · exact False.elim (asymm_of r hxy hyx)
  trans := by
    intro x y z hx hy hz hxy hyz
    apply (pair_mem_wellOrderGraph_iff _ hx hz).mpr
    rcases (pair_mem_wellOrderGraph_iff _ hx hy).mp hxy with hxy | hxy
    · rw [hxy]
      exact (pair_mem_wellOrderGraph_iff _ hy hz).mp hyz
    rcases (pair_mem_wellOrderGraph_iff _ hy hz).mp hyz with hyz | hyz
    · rw [← hyz]
      exact Or.inr hxy
    · exact Or.inr (trans_of r hxy hyz)
  total := by
    intro x y hx hy
    rcases trichotomous_of r (⟨x, hx⟩ : ↥a) ⟨y, hy⟩ with h | h | h
    · exact Or.inl ((pair_mem_wellOrderGraph_iff _ hx hy).mpr (Or.inr h))
    · exact Or.inl ((pair_mem_wellOrderGraph_iff _ hx hy).mpr (Or.inl h))
    · exact Or.inr ((pair_mem_wellOrderGraph_iff _ hy hx).mpr (Or.inr h))
  least := by
    intro b _hb hba hb
    have hbne : ∃ x : ZFSet.{u}, x ∈ b := by
      by_contra h
      push Not at h
      exact hb ((ZFSet.eq_empty _).mpr h)
    obtain ⟨x, hx⟩ := hbne
    let s : Set ↥a := {z | z.1 ∈ b}
    have hs : s.Nonempty := ⟨⟨x, hba hx⟩, hx⟩
    obtain ⟨m, hm, hmin⟩ := (IsWellFounded.wf : WellFounded r).has_min s hs
    refine ⟨m.1, hm, ?_⟩
    intro z hz
    have hza : z ∈ a := hba hz
    apply (pair_mem_wellOrderGraph_iff _ m.2 hza).mpr
    rcases trichotomous_of r m ⟨z, hza⟩ with hmz | hmz | hzm
    · exact Or.inr hmz
    · exact Or.inl hmz
    · exact False.elim (hmin ⟨z, hza⟩ hz hzm)

/-- The full ambient universe satisfies the formula-based Replacement schema.
Choice is used only to select the already unique output for each input. -/
noncomputable def fullFOZFCFragment : FOZFCFragment.{u} where
  carrier := Set.univ
  transitive := fun _ _ => Set.mem_univ _
  replacement := by
    intro n φ params a _ha hfun
    let f : {x : ZFSet.{u} // x ∈ a} → ZFSet.{u} := fun x =>
      (Classical.choose (hfun ⟨x.1, Set.mem_univ _⟩ x.2)).1
    refine ⟨ZFSet.range f, Set.mem_univ _, ?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hy
      let x : (Set.univ : Set ZFSet.{u}) := ⟨i.1, Set.mem_univ _⟩
      have hx := (Classical.choose_spec (hfun x i.2)).1
      refine ⟨x, i.2, ?_⟩
      have hxy : Classical.choose (hfun x i.2) = y := by
        apply Subtype.ext
        exact hi
      rwa [← hxy]
    · rintro ⟨x, hxa, hxy⟩
      let i : {z : ZFSet.{u} // z ∈ a} := ⟨x.1, hxa⟩
      have hunique := (Classical.choose_spec (hfun x hxa)).2 y hxy
      apply ZFSet.mem_range.mpr
      refine ⟨i, ?_⟩
      have hf : f i = (Classical.choose (hfun x hxa)).1 := by rfl
      rw [hf]
      exact congrArg Subtype.val hunique.symm
  choice := by
    intro a _ha
    refine ⟨wellOrderGraph a (fun x y => x = y ∨ WellOrderingRel x y), ?_⟩
    exact isInternalWellOrder_wellOrderGraph Set.univ a WellOrderingRel (Set.mem_univ _)
  foundation := internalFoundation _


/-- The full ambient universe is a positive inhabitant of the core structure. -/
def fullZFCTransModel : ZFCTransModel.{u} where
  carrier := Set.univ
  transitive := fun _ _ => Set.mem_univ _
  omega_mem := Set.mem_univ _
  pair_mem := fun _ _ => Set.mem_univ _
  union_mem := fun _ => Set.mem_univ _
  sep_mem := by
    intro n φ params a _ha
    let b : ZFSet.{u} := ZFSet.sep
      (fun z => UnaryRealize Set.univ φ params
        (⟨z, Set.mem_univ z⟩ : (Set.univ : Set ZFSet.{u}))) a
    refine ⟨b, Set.mem_univ _, ?_⟩
    intro z
    rw [show b = ZFSet.sep
      (fun w => UnaryRealize Set.univ φ params
        (⟨w, Set.mem_univ w⟩ : (Set.univ : Set ZFSet.{u}))) a from rfl,
      ZFSet.mem_sep]
  powerset_mem := by
    intro x _hx
    refine ⟨ZFSet.powerset x, Set.mem_univ _, ?_⟩
    intro z
    rw [ZFSet.mem_powerset]
    simp only [Set.mem_univ, true_and]
  replacement := fullFOZFCFragment.replacement
  choice := fullFOZFCFragment.choice
  foundation := fullFOZFCFragment.foundation

@[simp] theorem mem_fullZFCTransModel (x : ZFSet.{u}) :
    x ∈ fullZFCTransModel.carrier := Set.mem_univ x

/-- The chosen power set in the full model is extensionally the ambient one. -/
theorem internalPowerset_full (x : ZFSet.{u}) (hx : x ∈ fullZFCTransModel.carrier) :
    internalPowerset fullZFCTransModel x hx = ZFSet.powerset x := by
  apply ZFSet.ext
  intro z
  rw [mem_internalPowerset, ZFSet.mem_powerset]
  exact and_iff_right (mem_fullZFCTransModel z)

/-- In the full model the new-real relation is reflexively empty, as it must
be; this is not asserted for arbitrary relative models. -/
theorem not_addsReal_full : ¬ AddsReal fullZFCTransModel fullZFCTransModel := by
  rintro ⟨r, _hr, hnr⟩
  exact hnr (by simpa using _hr)



/-! ## Internal maps, ordinals, and CH -/



/-- An internal total functional graph with exactly the stated domain and
codomain. -/
def IsInternalMap (M : ZFCTransModel.{u}) (f a b : ZFSet.{u}) : Prop :=
  f ∈ M.carrier ∧ ZFSet.IsFunc a b f

/-- An internal injective functional graph. -/
def IsInternalInj (M : ZFCTransModel.{u}) (f a b : ZFSet.{u}) : Prop :=
  IsInternalMap M f a b ∧
    ∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a → ∀ y : ZFSet.{u},
      ZFSet.pair x₁ y ∈ f → ZFSet.pair x₂ y ∈ f → x₁ = x₂

/-- An internal bijection.  The positive surjectivity clause is onto `b`, not
onto the ambient universe. -/
def IsInternalBij (M : ZFCTransModel.{u}) (f a b : ZFSet.{u}) : Prop :=
  IsInternalInj M f a b ∧
    ∀ y : ZFSet.{u}, y ∈ b → ∃ x : ZFSet.{u}, x ∈ a ∧ ZFSet.pair x y ∈ f

/-- Existence of an internal injection from `a` to `b`. -/
def InternalInj (M : ZFCTransModel.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, IsInternalInj M f a b

/-- Existence of an internal bijection between `a` and `b`. -/
def InternalBij (M : ZFCTransModel.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, IsInternalBij M f a b

theorem IsInternalInj.isInternalMap {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (h : IsInternalInj M f a b) : IsInternalMap M f a b := h.1

theorem IsInternalBij.isInternalInj {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (h : IsInternalBij M f a b) : IsInternalInj M f a b := h.1

theorem IsInternalBij.isInternalMap {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (h : IsInternalBij M f a b) : IsInternalMap M f a b := h.1.1

theorem InternalBij.internalInj {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (h : InternalBij M a b) : InternalInj M a b := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.isInternalInj⟩

/-- Every pair in a functional graph has its first coordinate in the domain. -/
theorem IsInternalMap.mem_dom {M : ZFCTransModel.{u}} {f a b x y : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (hxy : ZFSet.pair x y ∈ f) : x ∈ a := by
  have h := hf.2.1 hxy
  rw [ZFSet.mem_prod] at h
  obtain ⟨x', hx', y', _hy', heq⟩ := h
  rw [ZFSet.pair_inj] at heq
  rwa [heq.1]

/-- Every pair in a functional graph has its second coordinate in the codomain. -/
theorem IsInternalMap.mem_cod {M : ZFCTransModel.{u}} {f a b x y : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (hxy : ZFSet.pair x y ∈ f) : y ∈ b := by
  have h := hf.2.1 hxy
  rw [ZFSet.mem_prod] at h
  obtain ⟨_x', _hx', y', hy', heq⟩ := h
  rw [ZFSet.pair_inj] at heq
  rwa [heq.2]

/-- Functionality expressed at arbitrary graph pairs. -/
theorem IsInternalMap.value_unique {M : ZFCTransModel.{u}} {f a b x y₁ y₂ : ZFSet.{u}}
    (hf : IsInternalMap M f a b) (h₁ : ZFSet.pair x y₁ ∈ f)
    (h₂ : ZFSet.pair x y₂ ∈ f) : y₁ = y₂ := by
  obtain ⟨y, _hy, huniq⟩ := hf.2.2 x (hf.mem_dom h₁)
  exact (huniq y₁ h₁).trans (huniq y₂ h₂).symm

/-- No total functional graph sends a inhabited domain to the empty set. -/
theorem not_isInternalMap_to_empty {M : ZFCTransModel.{u}} {a f x : ZFSet.{u}}
    (hx : x ∈ a) : ¬ IsInternalMap M f a (∅ : ZFSet.{u}) := by
  rintro ⟨_hfM, hfsub, hf⟩
  obtain ⟨y, hy, _⟩ := hf x hx
  have hp := hfsub hy
  rw [ZFSet.mem_prod] at hp
  obtain ⟨z, _hz, w, hw, _heq⟩ := hp
  exact ZFSet.notMem_empty w hw

/-- In particular, there is no internal injection from `ω` to `∅`. -/
theorem not_internalInj_omega_empty (M : ZFCTransModel.{u}) :
    ¬ InternalInj M ZFSet.omega (∅ : ZFSet.{u}) := by
  rintro ⟨f, hf⟩
  exact not_isInternalMap_to_empty ZFSet.omega_zero hf.isInternalMap

/-- An ordinal of the ambient `ZFSet` universe belonging to the internal
carrier.  Using Mathlib's `ZFSet.IsOrdinal` gives the proved comparison and
trichotomy lemmas, rather than merely postulating them. -/
def IsInternalOrdinal (M : ZFCTransModel.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ M.carrier ∧ ZFSet.IsOrdinal x

/-- A faithful internal `ω₁`.

* `uncountable` excludes an internal injection into `ω`, not merely an
  internal bijection with `ω`.
* `injection` explicitly supplies an internal injection from `ω`.
* `omega_subset` is the standard ordinal statement of infinitude and is weaker
  than the derived conclusion `ω ∈ w`.
* every ordinal predecessor is internally countable, again in the injection
  sense.  This is the predecessor form of minimality. -/
structure IsInternalOmega1 (M : ZFCTransModel.{u}) (w : ZFSet.{u}) : Prop where
  ordinal : IsInternalOrdinal M w
  uncountable : ¬ InternalInj M w ZFSet.omega
  injection : InternalInj M ZFSet.omega w
  omega_subset : ZFSet.omega ⊆ w
  predecessors_countable : ∀ y : ZFSet.{u}, IsInternalOrdinal M y → y ∈ w →
    InternalInj M y ZFSet.omega

/-- Positive internal CH: the genuinely relativized power set of `ω` is in
internal bijection with an internal `ω₁`.  Domain and codomain are not swapped
and there is no erroneous outer negation. -/
def CH_internal (M : ZFCTransModel.{u}) : Prop :=
  ∃ w : ZFSet.{u}, IsInternalOmega1 M w ∧
    InternalBij M (internalPowerset M ZFSet.omega M.omega_mem) w

/-- The empty set cannot be an internal `ω₁`; the proof uses the explicitly
required internal injection from `ω`, not an extra nonemptiness field. -/
theorem IsInternalOmega1.ne_empty {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : w ≠ (∅ : ZFSet.{u}) := by
  intro h
  subst w
  exact not_internalInj_omega_empty M hw.injection

private noncomputable def vn : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (vn n) (vn n)

private theorem vn_mem_omega (n : ℕ) : vn.{u} n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

private theorem vn_eq_mk (n : ℕ) : vn.{u} n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show insert (vn n) (vn n) = ZFSet.mk (PSet.ofNat (n + 1))
      rw [ih]
      rfl

private theorem mem_vn_iff {x : ZFSet.{u}} {n : ℕ} :
    x ∈ vn.{u} n ↔ ∃ k < n, x = vn k := by
  induction n with
  | zero => simp [vn]
  | succ n ih =>
      show x ∈ insert (vn n) (vn n) ↔ ∃ k < n + 1, x = vn k
      rw [ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        obtain hkn | rfl := Nat.lt_succ_iff_lt_or_eq.mp hk
        · exact Or.inr ⟨k, hkn, rfl⟩
        · exact Or.inl rfl

private theorem vn_subset_vn_of_le {k n : ℕ} (h : k ≤ n) :
    vn.{u} k ⊆ vn n := by
  intro x hx
  rw [mem_vn_iff] at hx ⊢
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, hj.trans_le h, rfl⟩

private theorem vn_subset_omega (n : ℕ) : vn.{u} n ⊆ ZFSet.omega := by
  intro x hx
  rw [mem_vn_iff] at hx
  obtain ⟨k, _hk, rfl⟩ := hx
  exact vn_mem_omega k

private theorem mem_omega_iff_vn {x : ZFSet.{u}} :
    x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = vn.{u} n := by
  constructor
  · intro h
    rw [ZFSet.omega] at h
    have hx : x = ZFSet.mk x.out := (ZFSet.mk_out x).symm
    rw [hx, ZFSet.mk_mem_iff, PSet.mem_def] at h
    obtain ⟨b, hb⟩ := h
    change ULift ℕ at b
    have hb' : PSet.Equiv x.out (PSet.ofNat b.down) := hb
    refine ⟨b.down, ?_⟩
    calc
      x = ZFSet.mk x.out := (ZFSet.mk_out x).symm
      _ = ZFSet.mk (PSet.ofNat b.down) := ZFSet.sound hb'
      _ = vn b.down := (vn_eq_mk b.down).symm
  · rintro ⟨n, rfl⟩
    exact vn_mem_omega n

/-- `ZFSet.omega` is a genuine von Neumann ordinal. -/
theorem isOrdinal_omega : ZFSet.IsOrdinal (ZFSet.omega : ZFSet.{u}) := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · intro y hy
    rw [mem_omega_iff_vn] at hy
    obtain ⟨n, rfl⟩ := hy
    exact vn_subset_omega n
  · intro y hy
    rw [mem_omega_iff_vn] at hy
    obtain ⟨n, rfl⟩ := hy
    intro z hz
    rw [mem_vn_iff] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    exact vn_subset_vn_of_le (Nat.le_of_lt hk)

/-- Every internal model has `ω` as an internal ordinal. -/
theorem isInternalOrdinal_omega (M : ZFCTransModel.{u}) :
    IsInternalOrdinal M ZFSet.omega := ⟨M.omega_mem, isOrdinal_omega⟩

/-- Strictness of `ω ⊆ w` follows from uncountability and the given internal
injection `ω ↪ w`: if `w = ω`, that same witness is an injection `w ↪ ω`.
No identity-graph construction and no additional closure axiom is needed. -/
theorem IsInternalOmega1.omega_mem {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : ZFSet.omega ∈ w := by
  obtain heq | hmem := (ZFSet.IsOrdinal.subset_iff_eq_or_mem
    isOrdinal_omega hw.ordinal.2).mp hw.omega_subset
  · exfalso
    apply hw.uncountable
    simpa only [← heq] using hw.injection
  · exact hmem

/-- The requested acceptance statement, with neither conjunct stored as a
field of `IsInternalOmega1`. -/
theorem IsInternalOmega1.acceptance {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : w ≠ (∅ : ZFSet.{u}) ∧ ZFSet.omega ∈ w :=
  ⟨hw.ne_empty, hw.omega_mem⟩

/-- Predecessor countability and uncountability prove uniqueness by ordinal
trichotomy.  No external cardinality and no internal Cantor--Bernstein theorem
is used. -/
theorem internalOmega1_unique {M : ZFCTransModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (h₁ : IsInternalOmega1 M w₁) (h₂ : IsInternalOmega1 M w₂) : w₁ = w₂ := by
  obtain hmem | heq | hmem :=
    ZFSet.IsOrdinal.mem_trichotomous h₁.ordinal.2 h₂.ordinal.2
  · exact False.elim (h₁.uncountable
      (h₂.predecessors_countable w₁ h₁.ordinal hmem))
  · exact heq
  · exact False.elim (h₂.uncountable
      (h₁.predecessors_countable w₂ h₂.ordinal hmem))

/-- CH can be tested using any internal `ω₁`, by uniqueness. -/
theorem ch_internal_iff_bij {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    CH_internal M ↔ InternalBij M (internalPowerset M ZFSet.omega M.omega_mem) w := by
  constructor
  · rintro ⟨w', hw', hbij⟩
    rwa [internalOmega1_unique hw' hw] at hbij
  · intro hbij
    exact ⟨w, hw, hbij⟩

/-- The internal reals are exactly the elements of the object used as the
domain of CH; there is no ambient-power-set shortcut. -/
theorem mem_ch_domain {M : ZFCTransModel.{u}} {r : ZFSet.{u}} :
    r ∈ internalPowerset M ZFSet.omega M.omega_mem ↔ r ∈ powersetOmega M := by
  rw [mem_internalPowerset, mem_powersetOmega]



/-! ## Internal posets, names, and their valuations -/

/-- Membership decreases rank; this supplies recursion into `Type`. -/
theorem wf_rankLt :
    WellFounded (InvImage (· < ·) ZFSet.rank : ZFSet.{u} → ZFSet.{u} → Prop) :=
  InvImage.wf _ (WellFoundedRelation.wf : WellFounded (· < · : Ordinal → Ordinal → Prop))

/-- The first component of a Kuratowski pair occurring in a set has smaller rank. -/
theorem rank_lt_of_pair_mem {σ p τ : ZFSet.{u}} (h : ZFSet.pair σ p ∈ τ) :
    ZFSet.rank σ < ZFSet.rank τ := by
  have h1 : ZFSet.rank σ < ZFSet.rank (ZFSet.pair σ p) := by
    have hmem : σ ∈ ZFSet.sUnion (ZFSet.pair σ p) := by
      refine ZFSet.mem_sUnion.mpr ⟨{σ}, ?_, by simp⟩
      simp [ZFSet.pair]
    calc
      ZFSet.rank σ < ZFSet.rank (ZFSet.sUnion (ZFSet.pair σ p)) :=
        ZFSet.rank_lt_of_mem hmem
      _ ≤ ZFSet.rank (ZFSet.pair σ p) := ZFSet.rank_sUnion_le _
  exact lt_trans h1 (ZFSet.rank_lt_of_mem h)

/-- A poset whose underlying set and order graph are both elements of `M`.

The order is `ℙ.le p q`, i.e. `(p,q)` belongs to the internal graph.  Making
the graph data, rather than an arbitrary external predicate, is essential for
the internal dense-set and definability clauses of forcing. -/
structure ForcingPoset (M : ZFCTransModel.{u}) : Type (u + 1) where
  P : ZFSet.{u}
  P_mem : P ∈ M.carrier
  leGraph : ZFSet.{u}
  leGraph_mem : leGraph ∈ M.carrier
  leGraph_spec : ∀ {p q : ZFSet.{u}}, ZFSet.pair p q ∈ leGraph → p ∈ P ∧ q ∈ P
  one : ZFSet.{u}
  one_mem : one ∈ P
  le_refl : ∀ {p : ZFSet.{u}}, p ∈ P → ZFSet.pair p p ∈ leGraph
  le_trans : ∀ {p q r : ZFSet.{u}}, p ∈ P → q ∈ P → r ∈ P →
    ZFSet.pair p q ∈ leGraph → ZFSet.pair q r ∈ leGraph → ZFSet.pair p r ∈ leGraph
  one_le : ∀ {p : ZFSet.{u}}, p ∈ P → ZFSet.pair p one ∈ leGraph

namespace ForcingPoset

variable {M : ZFCTransModel.{u}}

/-- The internal order relation. -/
def le (ℙ : ForcingPoset M) (p q : ZFSet.{u}) : Prop :=
  ZFSet.pair p q ∈ ℙ.leGraph

@[simp] theorem le_def {ℙ : ForcingPoset M} {p q : ZFSet.{u}} :
    ℙ.le p q ↔ ZFSet.pair p q ∈ ℙ.leGraph := Iff.rfl

theorem one_mem_carrier (ℙ : ForcingPoset M) : ℙ.one ∈ M.carrier :=
  M.transitive ℙ.P_mem ℙ.one_mem

theorem mem_carrier (ℙ : ForcingPoset M) {p : ZFSet.{u}} (hp : p ∈ ℙ.P) :
    p ∈ M.carrier :=
  M.transitive ℙ.P_mem hp

theorem le_left {ℙ : ForcingPoset M} {p q : ZFSet.{u}} (h : ℙ.le p q) : p ∈ ℙ.P :=
  (ℙ.leGraph_spec h).1

theorem le_right {ℙ : ForcingPoset M} {p q : ZFSet.{u}} (h : ℙ.le p q) : q ∈ ℙ.P :=
  (ℙ.leGraph_spec h).2

theorem le_refl' (ℙ : ForcingPoset M) {p : ZFSet.{u}} (hp : p ∈ ℙ.P) : ℙ.le p p :=
  ℙ.le_refl hp

theorem le_trans' (ℙ : ForcingPoset M) {p q r : ZFSet.{u}}
    (hp : p ∈ ℙ.P) (hq : q ∈ ℙ.P) (hr : r ∈ ℙ.P)
    (hpq : ℙ.le p q) (hqr : ℙ.le q r) : ℙ.le p r :=
  ℙ.le_trans hp hq hr hpq hqr

theorem one_le' (ℙ : ForcingPoset M) {p : ZFSet.{u}} (hp : p ∈ ℙ.P) : ℙ.le p ℙ.one :=
  ℙ.one_le hp

end ForcingPoset

/-- Density inside the poset: the strengthening condition must itself be a condition. -/
def IsDenseIn {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (D : ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ ℙ.P →
    ∃ q : ZFSet.{u}, q ∈ ℙ.P ∧ q ∈ D ∧ ℙ.le q p

/-- An external filter meeting every dense set which belongs to `M`. -/
structure IsMGenericFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Prop where
  one_mem : ℙ.one ∈ G
  subset : G ⊆ ℙ.P
  upward : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ ℙ.P → ℙ.le p q → q ∈ G
  compatible : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ G →
    ∃ r : ZFSet.{u}, r ∈ G ∧ ℙ.le r p ∧ ℙ.le r q
  dense : ∀ D : ZFSet.{u}, D ∈ M.carrier → IsDenseIn ℙ D →
    ∃ q : ZFSet.{u}, q ∈ D ∧ q ∈ G

/-- The canonical name `{(checkName y, 1) | y ∈ x}`. -/
noncomputable def checkName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (x : ZFSet.{u}) : ZFSet.{u} :=
  wf_rankLt.fix (C := fun _ => ZFSet.{u}) (fun x ih =>
    ZFSet.range (fun y : ↥x => ZFSet.pair (ih y.1 (ZFSet.rank_lt_of_mem y.2)) ℙ.one)) x

theorem checkName_def {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (x : ZFSet.{u}) :
    checkName ℙ x = ZFSet.range (fun y : ↥x => ZFSet.pair (checkName ℙ y.1) ℙ.one) := by
  conv_lhs => unfold checkName
  rw [WellFounded.fix_eq]
  rfl

theorem mem_checkName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {x z : ZFSet.{u}} :
    z ∈ checkName ℙ x ↔ ∃ y ∈ x, z = ZFSet.pair (checkName ℙ y) ℙ.one := by
  rw [checkName_def, ZFSet.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

/-- The standard name for the generic filter. -/
noncomputable def GName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : ZFSet.{u} :=
  ZFSet.range (fun p : ↥ℙ.P => ZFSet.pair (checkName ℙ p.1) p.1)

theorem mem_GName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {z : ZFSet.{u}} :
    z ∈ GName ℙ ↔ ∃ p ∈ ℙ.P, z = ZFSet.pair (checkName ℙ p) p := by
  rw [GName, ZFSet.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- Indices of the pairs in `τ` whose condition lies in `G`. -/
abbrev ValIdx (τ : ZFSet.{u}) (G : Set ZFSet.{u}) : Type (u + 1) :=
  {q : ZFSet.{u} × ZFSet.{u} // ZFSet.pair q.1 q.2 ∈ τ ∧ q.2 ∈ G}

instance valIdxSmall (τ : ZFSet.{u}) (G : Set ZFSet.{u}) : Small.{u} (ValIdx τ G) :=
  small_of_injective
    (f := fun q : ValIdx τ G => (⟨ZFSet.pair q.1.1 q.1.2, q.2.1⟩ : ↥τ))
    (fun a b h => by
      have h' : (⟨ZFSet.pair a.1.1 a.1.2, a.2.1⟩ : ↥τ) =
          ⟨ZFSet.pair b.1.1 b.1.2, b.2.1⟩ := h
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp (congrArg Subtype.val h')
      exact Subtype.ext (Prod.ext h1 h2))

/-- Recursive valuation of a name by an external set of conditions. -/
noncomputable def valG (G : Set ZFSet.{u}) (τ : ZFSet.{u}) : ZFSet.{u} :=
  wf_rankLt.fix (C := fun _ => ZFSet.{u}) (fun τ ih =>
    ZFSet.range (fun q : ValIdx τ G => ih q.1.1 (rank_lt_of_pair_mem q.2.1))) τ

theorem valG_def (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :
    valG G τ = ZFSet.range (fun q : ValIdx τ G => valG G q.1.1) := by
  conv_lhs => unfold valG
  rw [WellFounded.fix_eq]
  rfl

theorem mem_valG {G : Set ZFSet.{u}} {τ x : ZFSet.{u}} :
    x ∈ valG G τ ↔ ∃ σ p : ZFSet.{u},
      ZFSet.pair σ p ∈ τ ∧ p ∈ G ∧ x = valG G σ := by
  rw [valG_def, ZFSet.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, q.2.2, rfl⟩
  · rintro ⟨σ, p, hp, hG, rfl⟩
    exact ⟨⟨(σ, p), hp, hG⟩, rfl⟩

@[simp] theorem valG_empty (G : Set ZFSet.{u}) : valG G (∅ : ZFSet.{u}) = ∅ := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨σ, p, hp, -, -⟩ := mem_valG.mp hx
    exact False.elim (ZFSet.notMem_empty _ hp)
  · intro hx
    exact False.elim (ZFSet.notMem_empty _ hx)

theorem valG_mono_name {G : Set ZFSet.{u}} {σ τ : ZFSet.{u}} (h : σ ⊆ τ) :
    valG G σ ⊆ valG G τ := by
  intro x hx
  obtain ⟨ρ, p, hp, hpG, rfl⟩ := mem_valG.mp hx
  exact mem_valG.mpr ⟨ρ, p, h hp, hpG, rfl⟩

/-- Enlarging a filter can change recursively computed values, so it need not
preserve membership in a valuation. -/
theorem not_valG_mono_filter_witness (p q : ZFSet.{u}) (G H : Set ZFSet.{u})
    (hpG : p ∈ G) (hpH : p ∈ H) (hqH : q ∈ H) (hqG : q ∉ G) :
    ∃ τ : ZFSet.{u}, ¬ valG G τ ⊆ valG H τ := by
  let σ : ZFSet.{u} := {ZFSet.pair ∅ q}
  let τ : ZFSet.{u} := {ZFSet.pair σ p}
  have hσ : valG G σ = ∅ := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨ρ, r, hr, hrG, -⟩ := mem_valG.mp hx
      have hr' : ZFSet.pair ρ r = ZFSet.pair (∅ : ZFSet.{u}) q := by
        simpa [σ] using hr
      obtain ⟨-, rfl⟩ := ZFSet.pair_inj.mp hr'
      exact False.elim (hqG hrG)
    · intro hx
      exact False.elim (ZFSet.notMem_empty _ hx)
  have hsmall : (∅ : ZFSet.{u}) ∈ valG G τ := by
    refine mem_valG.mpr ⟨σ, p, ?_, hpG, hσ.symm⟩
    simp [τ]
  have hlarge : (∅ : ZFSet.{u}) ∉ valG H τ := by
    intro hx
    obtain ⟨ρ, r, hr, -, hxval⟩ := mem_valG.mp hx
    have hr' : ZFSet.pair ρ r = ZFSet.pair σ p := by
      simpa [τ] using hr
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hr'
    have hz : (∅ : ZFSet.{u}) ∈ valG H σ := by
      refine mem_valG.mpr ⟨∅, q, ?_, hqH, ?_⟩
      · simp [σ]
      · simp
    rw [← hxval] at hz
    exact ZFSet.notMem_empty _ hz
  exact ⟨τ, fun h => hlarge (h hsmall)⟩

/-- A concrete counterexample to filter monotonicity of `valG`. -/
theorem valG_not_monotone_in_filter :
    ∃ (G H : Set ZFSet.{u}) (τ : ZFSet.{u}),
      G ⊆ H ∧ ¬ valG G τ ⊆ valG H τ := by
  let G : Set ZFSet.{u} := {∅}
  let H : Set ZFSet.{u} := {∅, {∅}}
  have hq : ({∅} : ZFSet.{u}) ≠ ∅ := by
    intro h
    have hz : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := by simp
    rw [h] at hz
    exact ZFSet.notMem_empty _ hz
  obtain ⟨τ, hτ⟩ := not_valG_mono_filter_witness
    (p := (∅ : ZFSet.{u})) (q := ({∅} : ZFSet.{u})) G H
    (by simp [G]) (by simp [H]) (by simp [H]) (by simp [G, hq])
  exact ⟨G, H, τ, by intro x hx; simp [G, H] at hx ⊢; exact Or.inl hx, hτ⟩

/-- Least class of hereditary `ℙ`-names. -/
def IsPName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (τ : ZFSet.{u}) : Prop :=
  ∀ Q : ZFSet.{u} → Prop,
    (∀ τ : ZFSet.{u},
      (∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ Q σ) → Q τ) → Q τ

namespace IsPName

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}

theorem intro {τ : ZFSet.{u}}
    (h : ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ IsPName ℙ σ) :
    IsPName ℙ τ :=
  fun Q hQ => hQ τ fun z hz => by
    obtain ⟨σ, p, hp, he, hσ⟩ := h z hz
    exact ⟨σ, p, hp, he, hσ Q hQ⟩

theorem elim {Q : ZFSet.{u} → Prop}
    (hQ : ∀ τ : ZFSet.{u},
      (∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ Q σ) → Q τ)
    {τ : ZFSet.{u}} (h : IsPName ℙ τ) : Q τ :=
  h Q hQ

theorem iff {τ : ZFSet.{u}} :
    IsPName ℙ τ ↔
      ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ IsPName ℙ σ := by
  refine ⟨fun h => ?_, fun h => IsPName.intro h⟩
  refine elim (Q := fun τ =>
    ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ IsPName ℙ σ) ?_ h
  intro τ hτ z hz
  obtain ⟨σ, p, hp, he, hQ⟩ := hτ z hz
  exact ⟨σ, p, hp, he, IsPName.intro hQ⟩

theorem of_pair_mem {τ σ p : ZFSet.{u}} (h : IsPName ℙ τ)
    (hp : ZFSet.pair σ p ∈ τ) : IsPName ℙ σ := by
  obtain ⟨σ', p', -, he, hσ'⟩ := iff.mp h _ hp
  obtain ⟨rfl, -⟩ := ZFSet.pair_inj.mp he
  exact hσ'

end IsPName

theorem isPName_empty {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    IsPName ℙ (∅ : ZFSet.{u}) :=
  IsPName.intro fun z hz => absurd hz (ZFSet.notMem_empty z)

theorem isPName_checkName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (x : ZFSet.{u}) : IsPName ℙ (checkName ℙ x) := by
  refine wf_rankLt.induction (C := fun x => IsPName ℙ (checkName ℙ x)) x ?_
  intro x ih
  refine IsPName.intro fun z hz => ?_
  rw [mem_checkName] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨checkName ℙ y, ℙ.one, ℙ.one_mem, rfl, ih y (ZFSet.rank_lt_of_mem hy)⟩

theorem isPName_GName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    IsPName ℙ (GName ℙ) := by
  refine IsPName.intro fun z hz => ?_
  rw [mem_GName] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨checkName ℙ p, p, hp, rfl, isPName_checkName ℙ p⟩

/-- Only the presence of the top condition is needed for canonical evaluation. -/
theorem valG_checkName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (x : ZFSet.{u}) :
    valG G (checkName ℙ x) = x := by
  refine wf_rankLt.induction (C := fun x => valG G (checkName ℙ x) = x) x ?_
  intro x ih
  refine ZFSet.ext fun z => ?_
  simp only [mem_valG, mem_checkName]
  constructor
  · rintro ⟨σ, p, ⟨y, hy, he⟩, -, rfl⟩
    obtain ⟨hσ, -⟩ := ZFSet.pair_inj.mp he
    rw [hσ, ih y (ZFSet.rank_lt_of_mem hy)]
    exact hy
  · intro hz
    exact ⟨checkName ℙ z, ℙ.one, ⟨z, hz, rfl⟩, hone,
      (ih z (ZFSet.rank_lt_of_mem hz)).symm⟩

/-- Full genericity is not needed for evaluating the generic name. -/
theorem valG_GName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) :
    valG G (GName ℙ) = ZFSet.sep (fun p => p ∈ G) ℙ.P := by
  refine ZFSet.ext fun z => ?_
  simp only [mem_valG, ZFSet.mem_sep, mem_GName]
  constructor
  · rintro ⟨σ, p, ⟨q, hq, he⟩, hpG, rfl⟩
    obtain ⟨hσ, hp⟩ := ZFSet.pair_inj.mp he
    rw [hσ, valG_checkName ℙ hone q]
    exact ⟨hq, hp ▸ hpG⟩
  · rintro ⟨hzP, hzG⟩
    exact ⟨checkName ℙ z, z, ⟨z, hzP, rfl⟩, hzG,
      (valG_checkName ℙ hone z).symm⟩

/-- The carrier generated by all values of internal names. -/
def mgCarrier {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {x | ∃ τ : ZFSet.{u}, τ ∈ M.carrier ∧ IsPName ℙ τ ∧ valG G τ = x}

theorem val_mem_mgCarrier {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} {τ : ZFSet.{u}} (hM : τ ∈ M.carrier) (hN : IsPName ℙ τ) :
    valG G τ ∈ mgCarrier ℙ G :=
  ⟨τ, hM, hN, rfl⟩

/-- Name closure is an explicit ground-model obligation, not a conclusion about
new reals, generic existence, or the forcing theorem. -/
structure NameClosed {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop where
  checkName_mem : ∀ {x : ZFSet.{u}}, x ∈ M.carrier → checkName ℙ x ∈ M.carrier
  gName_mem : GName ℙ ∈ M.carrier

/-- Kuratowski pairing is derivable from unordered pairing. -/
theorem pair_mem_pair (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.pair a b ∈ M.carrier := by
  have h1 : ({a} : ZFSet.{u}) ∈ M.carrier := by simpa using M.pair_mem ha ha
  have h2 : ({a, b} : ZFSet.{u}) ∈ M.carrier := M.pair_mem ha hb
  simpa [ZFSet.pair] using M.pair_mem h1 h2

/-- A one-element internal poset.  Its condition happens to be the set `ω`;
any internal singleton would work. -/
noncomputable def trivialPoset (M : ZFCTransModel.{u}) : ForcingPoset M where
  P := {ZFSet.omega}
  P_mem := by simpa using M.pair_mem M.omega_mem M.omega_mem
  leGraph := {ZFSet.pair ZFSet.omega ZFSet.omega}
  leGraph_mem := by
    have hp : ZFSet.pair ZFSet.omega ZFSet.omega ∈ M.carrier :=
      pair_mem_pair M M.omega_mem M.omega_mem
    simpa using M.pair_mem hp hp
  leGraph_spec := by
    intro p q h
    have he : ZFSet.pair p q = ZFSet.pair ZFSet.omega ZFSet.omega := by
      simpa using h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨by simp, by simp⟩
  one := ZFSet.omega
  one_mem := by simp
  le_refl := by
    intro p hp
    have he : p = ZFSet.omega := by simpa using hp
    subst p
    simp
  le_trans := by
    intro p q r hp hq hr hpq hqr
    simp_all
  one_le := by
    intro p hp
    have he : p = ZFSet.omega := by simpa using hp
    subst p
    simp

/-- The singleton filter on the trivial poset is generic over every ground model. -/
theorem trivialPoset_generic (M : ZFCTransModel.{u}) :
    IsMGenericFilter (trivialPoset M) ({ZFSet.omega} : Set ZFSet.{u}) where
  one_mem := by simp [trivialPoset]
  subset := by
    intro p hp
    have he : p = ZFSet.omega := by simpa using hp
    subst p
    simp [trivialPoset]
  upward := by
    intro p q hp hq hpq
    have he : q = ZFSet.omega := by simpa [trivialPoset] using hq
    subst q
    simp
  compatible := by
    intro p q hp hq
    have hp' : p = ZFSet.omega := by simpa using hp
    have hq' : q = ZFSet.omega := by simpa using hq
    subst p
    subst q
    exact ⟨ZFSet.omega, by simp,
      (trivialPoset M).le_refl (by simp [trivialPoset]),
      (trivialPoset M).le_refl (by simp [trivialPoset])⟩
  dense := by
    intro D _hD hDense
    obtain ⟨q, hqP, hqD, hqle⟩ := hDense ZFSet.omega (by simp [trivialPoset])
    have he : q = ZFSet.omega := by simpa [trivialPoset] using hqP
    subst q
    exact ⟨ZFSet.omega, hqD, by simp⟩

/-- Existence of an `M`-generic filter is separate from all name and truth lemmas. -/
def HasMGenericFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∃ G : Set ZFSet.{u}, IsMGenericFilter ℙ G

theorem trivialPoset_hasGeneric (M : ZFCTransModel.{u}) :
    HasMGenericFilter (trivialPoset M) :=
  ⟨{ZFSet.omega}, trivialPoset_generic M⟩

/-- Every condition has two extensions with no common lower bound. -/
def HasLocalSplitting {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ ℙ.P →
    ∃ q r : ZFSet.{u}, q ∈ ℙ.P ∧ r ∈ ℙ.P ∧ ℙ.le q p ∧ ℙ.le r p ∧
      ∀ s : ZFSet.{u}, s ∈ ℙ.P → ¬ (ℙ.le s q ∧ ℙ.le s r)

/-- The ambient set of conditions outside an external candidate filter. -/
noncomputable def filterComplement {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => p ∉ G) ℙ.P

@[simp] theorem mem_filterComplement {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ filterComplement ℙ G ↔ p ∈ ℙ.P ∧ p ∉ G := by
  simp [filterComplement]

/-- Over a splitting poset, the complement of any filter is dense. -/
theorem filterComplement_dense {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    (hsplit : HasLocalSplitting ℙ) : IsDenseIn ℙ (filterComplement ℙ G) := by
  intro p hp
  obtain ⟨q, r, hq, hr, hqp, hrp, hincomp⟩ := hsplit p hp
  have hn : q ∉ G ∨ r ∉ G := by
    by_contra h
    push Not at h
    obtain ⟨s, hsG, hsq, hsr⟩ := hG.compatible h.1 h.2
    exact hincomp s (hG.subset hsG) ⟨hsq, hsr⟩
  rcases hn with hn | hn
  · exact ⟨q, hq, mem_filterComplement.mpr ⟨hq, hn⟩, hqp⟩
  · exact ⟨r, hr, mem_filterComplement.mpr ⟨hr, hn⟩, hrp⟩

/-- Generic filters need not exist.  Over the full ambient carrier, every
splitting poset has the complement of any candidate filter as an internal dense
set, so no filter is generic. -/
theorem not_generic_of_splitting_of_full_carrier {M : ZFCTransModel.{u}}
    (hfull : ∀ x : ZFSet.{u}, x ∈ M.carrier) {ℙ : ForcingPoset M}
    (hsplit : HasLocalSplitting ℙ) (G : Set ZFSet.{u}) :
    ¬ IsMGenericFilter ℙ G := by
  intro hG
  obtain ⟨q, hqD, hqG⟩ := hG.dense (filterComplement ℙ G) (hfull _)
    (filterComplement_dense hG hsplit)
  exact (mem_filterComplement.mp hqD).2 hqG

/-- Consequently `HasMGenericFilter` is not derivable for every internal poset
over a full carrier. -/
theorem not_hasGeneric_of_splitting_of_full_carrier {M : ZFCTransModel.{u}}
    (hfull : ∀ x : ZFSet.{u}, x ∈ M.carrier) {ℙ : ForcingPoset M}
    (hsplit : HasLocalSplitting ℙ) : ¬ HasMGenericFilter ℙ := by
  rintro ⟨G, hG⟩
  exact not_generic_of_splitting_of_full_carrier hfull hsplit G hG

/-- The ground model is contained in every name extension with `1 ∈ G`. -/
theorem subset_mgCarrier {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hone : ℙ.one ∈ G) :
    M.carrier ⊆ mgCarrier ℙ G :=
  fun _ hx => ⟨checkName ℙ _, hN.checkName_mem hx, isPName_checkName ℙ _,
    valG_checkName ℙ hone _⟩

theorem gName_val_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) : valG G (GName ℙ) ∈ mgCarrier ℙ G :=
  val_mem_mgCarrier hN.gName_mem (isPName_GName ℙ)

/-- The name `{(σ,1),(τ,1)}` for an unordered pair. -/
noncomputable def upName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (σ τ : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair σ ℙ.one, ZFSet.pair τ ℙ.one}

theorem isPName_upName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {σ τ : ZFSet.{u}} (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    IsPName ℙ (upName ℙ σ τ) := by
  refine IsPName.intro fun z hz => ?_
  rw [upName, ZFSet.mem_pair] at hz
  rcases hz with rfl | rfl
  · exact ⟨σ, ℙ.one, ℙ.one_mem, rfl, hσ⟩
  · exact ⟨τ, ℙ.one, ℙ.one_mem, rfl, hτ⟩

theorem upName_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {σ τ : ZFSet.{u}}
    (hσ : σ ∈ M.carrier) (hτ : τ ∈ M.carrier) : upName ℙ σ τ ∈ M.carrier :=
  M.pair_mem (pair_mem_pair M hσ ℙ.one_mem_carrier)
    (pair_mem_pair M hτ ℙ.one_mem_carrier)

theorem valG_upName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (σ τ : ZFSet.{u}) :
    valG G (upName ℙ σ τ) = {valG G σ, valG G τ} := by
  refine ZFSet.ext fun z => ?_
  simp only [mem_valG, ZFSet.mem_pair]
  constructor
  · rintro ⟨σ', p, hp, hpG, rfl⟩
    rw [upName, ZFSet.mem_pair] at hp
    rcases hp with he | he
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨σ, ℙ.one, by rw [upName, ZFSet.mem_pair]; exact Or.inl rfl, hone, rfl⟩
    · exact ⟨τ, ℙ.one, by rw [upName, ZFSet.mem_pair]; exact Or.inr rfl, hone, rfl⟩

/-- Transitivity of the name-extension carrier needs no genericity hypothesis. -/
theorem mgCarrier_transitive {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ mgCarrier ℙ G) (hy : y ∈ x) : y ∈ mgCarrier ℙ G := by
  obtain ⟨τ, hτM, hτN, rfl⟩ := hx
  simp only [mem_valG] at hy
  obtain ⟨σ, p, hpτ, -, rfl⟩ := hy
  have hpair : ZFSet.pair σ p ∈ M.carrier := M.transitive hτM hpτ
  have hsing : ({σ} : ZFSet.{u}) ∈ M.carrier := M.transitive hpair (by simp [ZFSet.pair])
  exact val_mem_mgCarrier (M.transitive hsing (by simp)) (IsPName.of_pair_mem hτN hpτ)

theorem omega_mem_mgCarrier {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hone : ℙ.one ∈ G) :
    ZFSet.omega ∈ mgCarrier ℙ G := by
  rw [← valG_checkName ℙ hone ZFSet.omega]
  exact val_mem_mgCarrier (hN.checkName_mem M.omega_mem) (isPName_checkName ℙ _)

theorem pair_mem_mgCarrier {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) {a b : ZFSet.{u}}
    (ha : a ∈ mgCarrier ℙ G) (hb : b ∈ mgCarrier ℙ G) :
    ({a, b} : ZFSet.{u}) ∈ mgCarrier ℙ G := by
  obtain ⟨σ, hσM, hσN, rfl⟩ := ha
  obtain ⟨τ, hτM, hτN, rfl⟩ := hb
  rw [← valG_upName hone]
  exact val_mem_mgCarrier (upName_mem hσM hτM) (isPName_upName hσN hτN)

/-- A new internal real, when supplied by the Cohen/generic argument, makes the
name extension strictly larger.  No forcing-theorem field is used here. -/
theorem mgCarrier_ne_ground_of_mem_not_mem {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} {r : ZFSet.{u}}
    (hrG : r ∈ mgCarrier ℙ G) (hrM : r ∉ M.carrier) : mgCarrier ℙ G ≠ M.carrier := by
  intro h
  exact hrM (h ▸ hrG)



/-! ## First-order forcing interface

The atomic relations use Kunen's bidirectional recursion.  Strengthening and
reflexivity are proved directly, without a generic filter or a forcing theorem.
-/

theorem wf_pair_lex :
    WellFounded (Prod.Lex (InvImage (· < ·) ZFSet.rank : ZFSet.{u} → ZFSet.{u} → Prop)
      (InvImage (· < ·) ZFSet.rank)) :=
  wf_rankLt.prod_lex wf_rankLt

/-- Auxiliary well-founded recursion on pairs of names `(τ₁, τ₂)` ordered
lexicographically by `ZFSet.rank`, defining the forcing relation for equality
(Kunen's bidirectional refinement condition). -/
noncomputable def forcesEqFun {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    ZFSet.{u} × ZFSet.{u} → ZFSet.{u} → Prop :=
  (wf_rankLt.prod_lex wf_rankLt).fix
    (C := fun _ => ZFSet.{u} → Prop)
    (fun ⟨τ₁, τ₂⟩ ih p =>
      (∀ σ q : ZFSet.{u}, (hσq : ZFSet.pair σ q ∈ τ₁) →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q →
          ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧
              ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) (rank_lt_of_pair_mem hσq)) s)
      ∧
      (∀ σ' q' : ZFSet.{u}, (hσ'q' : ZFSet.pair σ' q' ∈ τ₂) →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q' →
          ∃ σ q : ZFSet.{u}, ∃ hσq : ZFSet.pair σ q ∈ τ₁,
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q ∧
              ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) (rank_lt_of_pair_mem hσq)) s))

/-- **Atomic forcing of equality**: `forcesEq ℙ p τ₁ τ₂` says that `p` forces
`τ₁ = τ₂`.  It is the Kunen bidirectional refinement condition: below `p`,
every pair `⟨σ, q⟩ ∈ τ₁` is matched by a pair `⟨σ', q'⟩ ∈ τ₂` with a common
refinement forcing `σ = σ'`, and symmetrically. -/
noncomputable def forcesEq {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  forcesEqFun ℙ (τ₁, τ₂) p

/-- Defining equation of `forcesEq`. -/
theorem forcesEq_def {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) :
    forcesEq ℙ p τ₁ τ₂ ↔
      (∀ σ q : ZFSet.{u}, ZFSet.pair σ q ∈ τ₁ →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q →
          ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧
              forcesEq ℙ s σ σ')
      ∧
      (∀ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q' →
          ∃ σ q : ZFSet.{u}, ∃ (_ : ZFSet.pair σ q ∈ τ₁),
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q ∧
              forcesEq ℙ s σ σ') := by
  unfold forcesEq
  conv_lhs => unfold forcesEqFun
  rw [WellFounded.fix_eq]
  constructor <;> intro h <;> exact h

/-- **Atomic forcing of membership**: `forcesMem ℙ p τ₁ τ₂` says that `p`
forces `τ₁ ∈ τ₂`, i.e. below `p` the conditions `r` that force `τ₁ = σ'`
for some pair `⟨σ', q'⟩ ∈ τ₂` with `r ≤ q'` are dense. -/
noncomputable def forcesMem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
    ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
      ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ ℙ.le r q' ∧ forcesEq ℙ r τ₁ σ'

/-- Defining equation of `forcesMem`. -/
theorem forcesMem_def {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) :
    forcesMem ℙ p τ₁ τ₂ ↔
      ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
          ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ ℙ.le r q' ∧ forcesEq ℙ r τ₁ σ' := by
  simp [forcesMem]

/-- If `τ ∈ M.carrier` and `⟨σ, p⟩ ∈ τ`, then both `σ` and `p` belong to `M.carrier`. -/
theorem mem_carrier_of_pair_mem {M : ZFCTransModel.{u}} {σ p τ : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) (h : ZFSet.pair σ p ∈ τ) :
    σ ∈ M.carrier ∧ p ∈ M.carrier := by
  have hpair : ZFSet.pair σ p ∈ M.carrier := M.transitive hτ h
  have hsing : ({σ} : ZFSet.{u}) ∈ ZFSet.pair σ p := by simp [ZFSet.pair]
  have hsing_c : ({σ} : ZFSet.{u}) ∈ M.carrier := M.transitive hpair hsing
  have hσ : σ ∈ ({σ} : ZFSet.{u}) := by simp
  have hpair2 : ({σ, p} : ZFSet.{u}) ∈ ZFSet.pair σ p := by simp [ZFSet.pair]
  have hpair2_c : ({σ, p} : ZFSet.{u}) ∈ M.carrier := M.transitive hpair hpair2
  have hp : p ∈ ({σ, p} : ZFSet.{u}) := by simp
  exact ⟨M.transitive hsing_c hσ, M.transitive hpair2_c hp⟩

/-- The second component of a pair occurring in a `ℙ`-name is a condition. -/
theorem isPName_cond_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {τ σ p : ZFSet.{u}} (h : IsPName ℙ τ) (hp : ZFSet.pair σ p ∈ τ) : p ∈ ℙ.P := by
  obtain ⟨σ', p', hp', he, _⟩ := IsPName.iff.mp h (ZFSet.pair σ p) hp
  obtain ⟨_, rfl⟩ := ZFSet.pair_inj.mp he
  exact hp'

/-- **Strengthening for equality forcing**: if `p ⊩ τ₁ = τ₂` and `q ≤ p` is a
condition, then `q ⊩ τ₁ = τ₂`. -/
theorem forcesEq_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p q τ₁ τ₂ : ZFSet.{u}} (hp : p ∈ ℙ.P) (h : forcesEq ℙ p τ₁ τ₂)
    (hq : q ∈ ℙ.P) (hqp : ℙ.le q p) : forcesEq ℙ q τ₁ τ₂ := by
  rw [forcesEq_def] at h ⊢
  constructor
  · intro σ q₀ hσq r hrP hrq hrq₀
    exact h.1 σ q₀ hσq r hrP (ℙ.le_trans' hrP hq hp hrq hqp) hrq₀
  · intro σ' q' hσ'q' r hrP hrq hrq'
    exact h.2 σ' q' hσ'q' r hrP (ℙ.le_trans' hrP hq hp hrq hqp) hrq'

/-- **Strengthening for membership forcing**: if `p ⊩ τ₁ ∈ τ₂` and `q ≤ p` is a
condition, then `q ⊩ τ₁ ∈ τ₂`. -/
theorem forcesMem_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {p q τ₁ τ₂ : ZFSet.{u}} (hp : p ∈ ℙ.P) (h : forcesMem ℙ p τ₁ τ₂)
    (hq : q ∈ ℙ.P) (hqp : ℙ.le q p) : forcesMem ℙ q τ₁ τ₂ := by
  intro r hrP hrq
  exact h r hrP (ℙ.le_trans' hrP hq hp hrq hqp)

/-- **Reflexivity of equality forcing**: every condition forces `τ = τ`. -/
theorem forcesEq_refl {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    ∀ τ : ZFSet.{u}, ∀ p : ZFSet.{u}, p ∈ ℙ.P → forcesEq ℙ p τ τ := by
  intro τ
  refine wf_rankLt.induction (C := fun τ => ∀ p : ZFSet.{u}, p ∈ ℙ.P → forcesEq ℙ p τ τ) τ ?_
  intro τ ih p hp
  rw [forcesEq_def]
  constructor
  · intro σ q hσq r hrP hrp hrq
    exact ⟨σ, q, hσq, r, hrP, ℙ.le_refl' hrP, hrq, ih σ (rank_lt_of_pair_mem hσq) r hrP⟩
  · intro σ' q' hσ'q' r hrP hrp hrq'
    exact ⟨σ', q', hσ'q', r, hrP, ℙ.le_refl' hrP, hrq', ih σ' (rank_lt_of_pair_mem hσ'q') r hrP⟩



/-- Evaluate a term of the function-free language `{∈}` as a name. -/
def nameOfTerm {k n : ℕ} (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    setLanguage.Term (Fin k ⊕ Fin n) → ZFSet.{u}
  | .var i => Sum.elim π xs i
  | .func f _ => Empty.elim f

/-- Satisfaction in the values of internal names.  Quantification ranges over
exactly the names whose values form `mgCarrier`, not over all ambient sets. -/
def RealizeVal {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (G : Set ZFSet.{u}) :
    {k n : ℕ} → setLanguage.BoundedFormula (Fin k) n →
      (Fin k → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t₁ t₂, π, xs =>
      valG G (nameOfTerm π xs t₁) = valG G (nameOfTerm π xs t₂)
  | _, _, .rel R ts, π, xs =>
      match R with
      | .mem => valG G (nameOfTerm π xs (ts 0)) ∈ valG G (nameOfTerm π xs (ts 1))
  | _, _, .imp φ ψ, π, xs =>
      RealizeVal ℙ G φ π xs → RealizeVal ℙ G ψ π xs
  | _, _, .all φ, π, xs =>
      ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
        RealizeVal ℙ G φ π (Fin.snoc xs τ)

/-- The forcing relation for arbitrary first-order formulas in `{∈}`. -/
def Forces {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) (p : ZFSet.{u}) :
    {k n : ℕ} → setLanguage.BoundedFormula (Fin k) n →
      (Fin k → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t₁ t₂, π, xs =>
      forcesEq ℙ p (nameOfTerm π xs t₁) (nameOfTerm π xs t₂)
  | _, _, .rel R ts, π, xs =>
      match R with
      | .mem => forcesMem ℙ p (nameOfTerm π xs (ts 0)) (nameOfTerm π xs (ts 1))
  | _, _, .imp φ ψ, π, xs =>
      ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        Forces ℙ q φ π xs → Forces ℙ q ψ π xs
  | _, _, .all φ, π, xs =>
      ∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
        Forces ℙ p φ π (Fin.snoc xs τ)

/-- The parameters of a formula are internal names. -/
def InternalNames {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) {k : ℕ}
    (π : Fin k → ZFSet.{u}) : Prop :=
  ∀ i, π i ∈ M.carrier ∧ IsPName ℙ (π i)

/-- Every term built from internal parameters denotes an internal name. -/
theorem nameOfTerm_internal {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs)
    (t : setLanguage.Term (Fin k ⊕ Fin n)) :
    nameOfTerm π xs t ∈ M.carrier ∧ IsPName ℙ (nameOfTerm π xs t) := by
  cases t with
  | var i =>
      cases i with
      | inl j => exact hπ j
      | inr j => exact hxs j
  | func f _ => exact Empty.elim f

/-- Strengthening preserves forcing of every formula, with no genericity,
truth, definability, or model-extension hypothesis. -/
theorem forces_mono {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    {k n : ℕ} {φ : setLanguage.BoundedFormula (Fin k) n}
    {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    {p q : ZFSet.{u}} (hp : p ∈ ℙ.P) (h : Forces ℙ p φ π xs)
    (hq : q ∈ ℙ.P) (hqp : ℙ.le q p) : Forces ℙ q φ π xs := by
  induction φ generalizing p q with
  | falsum =>
      unfold Forces at h ⊢
      change False at h ⊢
      exact h
  | equal t₁ t₂ =>
      unfold Forces at h ⊢
      change forcesEq ℙ p (nameOfTerm π xs t₁) (nameOfTerm π xs t₂) at h
      exact forcesEq_mono ℙ hp h hq hqp
  | rel R ts =>
      cases R with
      | mem =>
          unfold Forces at h ⊢
          change forcesMem ℙ p (nameOfTerm π xs (ts 0)) (nameOfTerm π xs (ts 1)) at h
          exact forcesMem_mono ℙ hp h hq hqp
  | imp φ ψ ihφ ihψ =>
      unfold Forces at h ⊢
      change (∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
        Forces ℙ r φ π xs → Forces ℙ r ψ π xs) at h
      intro r hrP hrq hrφ
      exact h r hrP (ℙ.le_trans' hrP hq hp hrq hqp) hrφ
  | all φ ih =>
      unfold Forces at h ⊢
      change (∀ τ : ZFSet.{u}, τ ∈ M.carrier → IsPName ℙ τ →
        Forces ℙ p φ π (Fin.snoc xs τ)) at h
      intro τ hτM hτN
      exact ih hp (h τ hτM hτN) hq hqp

/-- The two isolated forcing-theorem obligations.  Truth is conditional on an
explicitly supplied generic filter.  Definability says that, for fixed internal
name parameters, the forcing relation on conditions is an internal set.
Neither field asserts filter existence, a new real, or non-identity. -/
structure ForcingTheoremHolds {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Prop where
  truth : ∀ {G : Set ZFSet.{u}}, IsMGenericFilter ℙ G →
    ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p φ π xs) ↔ RealizeVal ℙ G φ π xs)
  definability : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
    (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
    InternalNames ℙ π → InternalNames ℙ xs →
    ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier

/-- Atomic Truth for equality follows from the isolated Truth Lemma. -/
theorem atomic_truth_equal {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (H : ForcingTheoremHolds ℙ) {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs)
    (t₁ t₂ : setLanguage.Term (Fin k ⊕ Fin n)) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p (.equal t₁ t₂) π xs) ↔
      RealizeVal ℙ G (.equal t₁ t₂) π xs :=
  H.truth hG (.equal t₁ t₂) π xs hπ hxs

/-- Atomic Truth for membership follows from the isolated Truth Lemma. -/
theorem atomic_truth_mem {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    (H : ForcingTheoremHolds ℙ) {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {k n : ℕ} {π : Fin k → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hπ : InternalNames ℙ π) (hxs : InternalNames ℙ xs)
    (ts : Fin 2 → setLanguage.Term (Fin k ⊕ Fin n)) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ Forces ℙ p (.rel SetRelation.mem ts) π xs) ↔
      RealizeVal ℙ G (.rel SetRelation.mem ts) π xs :=
  H.truth hG (.rel SetRelation.mem ts) π xs hπ hxs

/-- Truth alone cannot manufacture a generic filter: if no such filter exists,
its universally quantified genericity premise is empty.  Definability remains
an explicit obligation supplied by the caller. -/
theorem forcingTheoremHolds_of_noGeneric {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (hNo : ¬ ∃ G : Set ZFSet.{u}, IsMGenericFilter ℙ G)
    (hDef : ∀ {k n : ℕ} (φ : setLanguage.BoundedFormula (Fin k) n)
      (π : Fin k → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      InternalNames ℙ π → InternalNames ℙ xs →
      ZFSet.sep (fun p => Forces ℙ p φ π xs) ℙ.P ∈ M.carrier) :
    ForcingTheoremHolds ℙ where
  truth := by
    intro G hG
    exact False.elim (hNo ⟨G, hG⟩)
  definability := hDef


/-- A filter on a forcing poset `ℙ`: it contains the top condition, is upward
closed, consists of conditions, and any two of its conditions have a common
lower bound in the filter. -/
structure IsFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Prop where
  one_mem : ℙ.one ∈ G
  subset : G ⊆ ℙ.P
  upward : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ ℙ.P → ℙ.le p q → q ∈ G
  compatible : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ G →
    ∃ r : ZFSet.{u}, r ∈ G ∧ ℙ.le r p ∧ ℙ.le r q

/-- The descending chain `p₀ ≥ p₁ ≥ ...` built by recursion, with
`p₀ = 1`, `p_{n+1} ∈ D_n` and `p_{n+1} ≤ p_n`. -/
noncomputable def denseChain {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) : ℕ → {p : ZFSet.{u} // p ∈ ℙ.P}
  | 0 => ⟨ℙ.one, ℙ.one_mem⟩
  | n + 1 =>
      let prev := denseChain ℙ D hD hDsub n
      let q := Classical.choose (hD n prev.1 prev.2)
      have hq := Classical.choose_spec (hD n prev.1 prev.2)
      ⟨q, hq.1⟩

theorem denseChain_zero {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) :
    (denseChain ℙ D hD hDsub 0).1 = ℙ.one := by
  simp [denseChain]

theorem denseChain_mem {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (n : ℕ) :
    (denseChain ℙ D hD hDsub n).1 ∈ ℙ.P :=
  (denseChain ℙ D hD hDsub n).2

theorem denseChain_step {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (n : ℕ) :
    (denseChain ℙ D hD hDsub (n + 1)).1 ∈ D n ∧
      ℙ.le (denseChain ℙ D hD hDsub (n + 1)).1 (denseChain ℙ D hD hDsub n).1 := by
  show Classical.choose (hD n (denseChain ℙ D hD hDsub n).1 (denseChain ℙ D hD hDsub n).2) ∈ D n ∧
    ℙ.le (Classical.choose (hD n (denseChain ℙ D hD hDsub n).1 (denseChain ℙ D hD hDsub n).2))
      (denseChain ℙ D hD hDsub n).1
  exact (Classical.choose_spec (hD n (denseChain ℙ D hD hDsub n).1
    (denseChain ℙ D hD hDsub n).2)).2

theorem denseChain_le_of_le {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) {a b : ℕ} (hab : a ≤ b) :
    ℙ.le (denseChain ℙ D hD hDsub b).1 (denseChain ℙ D hD hDsub a).1 := by
  induction b with
  | zero =>
      have ha : a = 0 := Nat.le_zero.mp hab
      subst ha
      exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub 0)
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with hlt | heq
      · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
        exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub (b + 1))
          (denseChain_mem ℙ D hD hDsub b) (denseChain_mem ℙ D hD hDsub a)
          (denseChain_step ℙ D hD hDsub b).2 (ih hab')
      · subst heq
        exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub (b + 1))

/-- The upward closure `G = { q ∈ ℙ.P | ∃ n, p_n ≤ q }` of the chain. -/
noncomputable def denseFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) : Set ZFSet.{u} :=
  fun q => q ∈ ℙ.P ∧ ∃ n : ℕ, ℙ.le (denseChain ℙ D hD hDsub n).1 q

theorem mem_denseFilter_iff {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) {q : ZFSet.{u}} :
    q ∈ denseFilter ℙ D hD hDsub ↔
      q ∈ ℙ.P ∧ ∃ n : ℕ, ℙ.le (denseChain ℙ D hD hDsub n).1 q := Iff.rfl

/-- The upward closure of the chain is a filter. -/
theorem denseFilter_isFilter {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) :
    IsFilter ℙ (denseFilter ℙ D hD hDsub) where
  one_mem := by
    refine ⟨ℙ.one_mem, 0, ?_⟩
    rw [denseChain_zero]
    exact ℙ.le_refl ℙ.one_mem
  subset := fun _ hq => hq.1
  upward := by
    intro p q hpG hqP hle
    obtain ⟨hpP, n, hn⟩ := hpG
    refine ⟨hqP, n, ?_⟩
    exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub n) hpP hqP hn hle
  compatible := by
    intro p q hpG hqG
    obtain ⟨hpP, n, hn⟩ := hpG
    obtain ⟨hqP, m, hm⟩ := hqG
    let k := max n m
    refine ⟨(denseChain ℙ D hD hDsub k).1, ?_, ?_, ?_⟩
    · refine ⟨denseChain_mem ℙ D hD hDsub k, k, ?_⟩
      exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub k)
    · exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub k) (denseChain_mem ℙ D hD hDsub n) hpP
        (denseChain_le_of_le ℙ D hD hDsub (Nat.le_max_left n m)) hn
    · exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub k) (denseChain_mem ℙ D hD hDsub m) hqP
        (denseChain_le_of_le ℙ D hD hDsub (Nat.le_max_right n m)) hm

/-- The filter meets every dense set `D n`. -/
theorem denseFilter_meets {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (n : ℕ) :
    ∃ q : ZFSet.{u}, q ∈ denseFilter ℙ D hD hDsub ∧ q ∈ D n := by
  refine ⟨(denseChain ℙ D hD hDsub (n + 1)).1, ?_, (denseChain_step ℙ D hD hDsub n).1⟩
  refine ⟨denseChain_mem ℙ D hD hDsub (n + 1), n + 1, ?_⟩
  exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub (n + 1))

/-- **Rasiowa–Sikorski lemma (countable family)**: every countable sequence of
dense subsets of `ℙ` admits a filter meeting each of them. -/
theorem exists_generic_filter_of_countable_dense {M : ZFCTransModel.{u}}
    (ℙ : ForcingPoset M) (D : ℕ → ZFSet.{u})
    (hD : ∀ n, IsDenseIn ℙ (D n)) (hDsub : ∀ n, D n ⊆ ℙ.P) :
    ∃ G : Set ZFSet.{u}, IsFilter ℙ G ∧ ∀ n, ∃ q : ZFSet.{u}, q ∈ G ∧ q ∈ D n :=
  ⟨denseFilter ℙ D hD hDsub, denseFilter_isFilter ℙ D hD hDsub,
    denseFilter_meets ℙ D hD hDsub⟩

/-- Rasiowa--Sikorski over a countable transitive carrier.  The countable
surjection enumerates internal dense sets, not external families of values.
No forcing-truth or name-closure assumption is used. -/
theorem exists_mGenericFilter_of_countable_carrier {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (ℙ : ForcingPoset M) :
    ∃ G : Set ZFSet.{u}, IsMGenericFilter ℙ G := by
  let 𝒟 := {D : ZFSet.{u} // D ∈ M.carrier ∧ IsDenseIn ℙ D}
  let _ : Countable M.carrier := hM.to_subtype
  let _ : Countable 𝒟 := Function.Injective.countable
    (f := fun D : 𝒟 => (⟨D.1, D.2.1⟩ : M.carrier))
    (fun x y h => Subtype.ext (congrArg (fun z : M.carrier => z.1) h))
  let D0 : 𝒟 := ⟨ℙ.P, ℙ.P_mem, fun p hp =>
    ⟨p, hp, hp, ℙ.le_refl' hp⟩⟩
  let _ : Nonempty 𝒟 := ⟨D0⟩
  obtain ⟨D, hD⟩ := exists_surjective_nat 𝒟
  let E : ℕ → ZFSet.{u} := fun n => ZFSet.sep (fun q => q ∈ (D n).1) ℙ.P
  have hE : ∀ n, IsDenseIn ℙ (E n) := by
    intro n p hp
    obtain ⟨q, hqP, hqD, hqle⟩ := (D n).2.2 p hp
    exact ⟨q, hqP, ZFSet.mem_sep.mpr ⟨hqP, hqD⟩, hqle⟩
  have hEsub : ∀ n, E n ⊆ ℙ.P := by
    intro n q hq
    exact (ZFSet.mem_sep.mp hq).1
  obtain ⟨G, hG, hmeet⟩ := exists_generic_filter_of_countable_dense ℙ E hE hEsub
  refine ⟨G, hG.one_mem, hG.subset, hG.upward, hG.compatible, ?_⟩
  intro A hAM hAdense
  obtain ⟨n, hn⟩ := hD ⟨A, hAM, hAdense⟩
  obtain ⟨q, hqG, hqE⟩ := hmeet n
  have hqA : q ∈ (D n).1 := (ZFSet.mem_sep.mp hqE).2
  have hn' : (D n).1 = A := congrArg Subtype.val hn
  rw [hn'] at hqA
  exact ⟨q, hqA, hqG⟩



/-- On the full carrier, Definability is immediate.  Thus, for every splitting
poset, Truth/Definability can hold exactly while no generic filter exists.
This is a counterexample schema against using `ForcingTheoremHolds` alone as
an existence hypothesis; it does not assert that every poset splits. -/
theorem forcingTheoremHolds_full_splitting_and_noGeneric
    (ℙ : ForcingPoset fullZFCTransModel.{u}) (hsplit : HasLocalSplitting ℙ) :
    ForcingTheoremHolds ℙ ∧ ¬ HasMGenericFilter ℙ := by
  have hNo : ¬ HasMGenericFilter ℙ :=
    not_hasGeneric_of_splitting_of_full_carrier
      (fun x => mem_fullZFCTransModel x) hsplit
  refine ⟨forcingTheoremHolds_of_noGeneric ℙ hNo ?_, hNo⟩
  intro k n φ π xs _hπ _hxs
  exact Set.mem_univ _



/-! ## Packaged generic extensions -/

/-- Two models with the same carrier are equal: every remaining field is a
proof.  This is useful for comparing concrete name extensions without any
choice of extensional model equality axiom. -/
theorem zfcTransModel_ext {M N : ZFCTransModel.{u}}
    (h : M.carrier = N.carrier) : M = N := by
  obtain ⟨cM, tM, oM, pM, uM, sM, pwM, rM, chM, fM⟩ := M
  obtain ⟨cN, tN, oN, pN, uN, sN, pwN, rN, chN, fN⟩ := N
  simp only at h
  subst h
  rfl

/-- The residual obligations needed to regard `mgCarrier` as a ZFC model.
They are deliberately separate from `ForcingTheoremHolds`: none asserts a new
real, non-identity, CH, or existence of a generic filter. -/
structure PNameGenericExtension {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Prop where
  generic : IsMGenericFilter ℙ G
  names : NameClosed ℙ
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ mgCarrier ℙ G → ZFSet.sUnion a ∈ mgCarrier ℙ G
  sep_mem : InternalSeparation (mgCarrier ℙ G)
  powerset_mem : ∀ {x : ZFSet.{u}}, x ∈ mgCarrier ℙ G → ∃ p ∈ mgCarrier ℙ G,
    ∀ z : ZFSet.{u}, z ∈ p ↔ z ∈ mgCarrier ℙ G ∧ z ⊆ x
  replacement : InternalReplacement (mgCarrier ℙ G)
  choice : InternalChoice (mgCarrier ℙ G)

namespace PNameGenericExtension

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- Package all residual closure obligations as a genuine `ZFCTransModel`. -/
def toZFCTransModel (E : PNameGenericExtension ℙ G) : ZFCTransModel.{u} where
  carrier := mgCarrier ℙ G
  transitive := fun hx hy => mgCarrier_transitive hx hy
  omega_mem := omega_mem_mgCarrier E.names E.generic.one_mem
  pair_mem := fun ha hb => pair_mem_mgCarrier E.generic.one_mem ha hb
  union_mem := E.union_mem
  sep_mem := E.sep_mem
  powerset_mem := E.powerset_mem
  replacement := E.replacement
  choice := E.choice
  foundation := internalFoundation _

/-- Every packaged name extension contains its ground model. -/
theorem ext_toModel (E : PNameGenericExtension ℙ G) :
    M.carrier ⊆ E.toZFCTransModel.carrier :=
  subset_mgCarrier E.names E.generic.one_mem

/-- The generic filter, represented by its canonical generic name, is internal
to the extension. -/
theorem gName_mem_model (E : PNameGenericExtension ℙ G) :
    valG G (GName ℙ) ∈ E.toZFCTransModel.carrier :=
  gName_val_mem E.names

end PNameGenericExtension

/-- Over the full ambient carrier, every filter containing the top condition
has `mgCarrier = Set.univ`: every set is the value of its canonical name. -/
theorem mgCarrier_eq_univ_of_full (ℙ : ForcingPoset fullZFCTransModel.{u})
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) :
    mgCarrier ℙ G = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨checkName ℙ x, mem_fullZFCTransModel _, isPName_checkName ℙ x,
    valG_checkName ℙ hone x⟩

/-- Positive inhabitation check for the residual generic-extension bundle.
This is intentionally not a nontriviality theorem: over the full carrier the
resulting model is again the full ambient model. -/
theorem fullPNameGenericExtension (ℙ : ForcingPoset fullZFCTransModel.{u})
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) :
    PNameGenericExtension ℙ G where
  generic := hG
  names := ⟨fun _hx => mem_fullZFCTransModel _, mem_fullZFCTransModel _⟩
  union_mem := by
    intro a _ha
    rw [mgCarrier_eq_univ_of_full ℙ hG.one_mem]
    exact Set.mem_univ _
  sep_mem := by
    rw [mgCarrier_eq_univ_of_full ℙ hG.one_mem]
    exact fullZFCTransModel.sep_mem
  powerset_mem := by
    rw [mgCarrier_eq_univ_of_full ℙ hG.one_mem]
    exact fullZFCTransModel.powerset_mem
  replacement := by
    rw [mgCarrier_eq_univ_of_full ℙ hG.one_mem]
    exact fullZFCTransModel.replacement
  choice := by
    rw [mgCarrier_eq_univ_of_full ℙ hG.one_mem]
    exact fullZFCTransModel.choice

/-- The preceding positive control really is an identity extension. -/
theorem fullPNameGenericExtension_toModel
    (ℙ : ForcingPoset fullZFCTransModel.{u}) {G : Set ZFSet.{u}}
    (hG : IsMGenericFilter ℙ G) :
    (fullPNameGenericExtension ℙ hG).toZFCTransModel = fullZFCTransModel :=
  zfcTransModel_ext (mgCarrier_eq_univ_of_full ℙ hG.one_mem)

end ZFCForcingHL

/- No-new-reals transport for the genuinely relativized power set. -/


namespace ZFCForcingHL

universe u

/-- In an extension, adding no real is equivalent to equality of the two
relativized power-set objects.  The forward inclusion is carrier monotonicity;
the reverse one is the definition of `AddsReal`, with no external cardinality
or separation principle involved. -/
theorem powersetOmegaObj_eq_of_noAddsReal {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N) :
    powersetOmegaObj N = powersetOmegaObj M := by
  apply ZFSet.ext
  intro r
  constructor
  · intro hrN
    have hrNcarrier : r ∈ N.carrier := (mem_powersetOmegaObj.mp hrN).1
    have hrω : r ⊆ ZFSet.omega := (mem_powersetOmegaObj.mp hrN).2
    have hrNReal : r ∈ powersetOmega N := mem_powersetOmega.mpr ⟨hrNcarrier, hrω⟩
    have hrMreal : r ∈ powersetOmega M := by
      by_contra hrM
      exact hno ⟨r, hrNReal, hrM⟩
    exact (mem_powersetOmega_iff.mp hrMreal).2
  · intro hrM
    obtain ⟨hrMcarrier, hrω⟩ := mem_powersetOmegaObj.mp hrM
    exact mem_powersetOmegaObj.mpr ⟨hsub hrMcarrier, hrω⟩

/-- Package the preceding equality in the usual no-new-reals hypothesis used
by the Lévy argument. -/
theorem noAddsReal_iff_powersetOmegaObj_eq {M N : ZFCTransModel.{u}}
    (hsub : M.carrier ⊆ N.carrier) :
    ¬ AddsReal M N ↔ powersetOmegaObj N = powersetOmegaObj M := by
  constructor
  · exact powersetOmegaObj_eq_of_noAddsReal hsub
  · intro heq hadd
    exact powersetOmegaObj_ne_of_addsReal hadd heq

end ZFCForcingHL

/-
Raw ZFSet graph algebra needed by the Cohen/Lévy CH separation tests.

The proofs in this file are carrier-independent. Carrier membership of the
composite and inverse graphs is deliberately NOT external separation: it must
be supplied by the formula-internal model infrastructure.
-/


namespace ZFCForcingHL.CHGraphs

universe u

/-- The relation reversing every ordered pair in `f`, bounded by `b × a`. -/
def inverseGraph (f a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun y x => ZFSet.pair x y ∈ f) b a

/-- The composition of graphs `f : a → b` and `g : b → c`, bounded by `a × c`. -/
def compGraph (f g a c : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x z => ∃ y : ZFSet.{u},
    ZFSet.pair x y ∈ f ∧ ZFSet.pair y z ∈ g) a c

@[simp] theorem mem_inverseGraph {f a b y x : ZFSet.{u}} :
    ZFSet.pair y x ∈ inverseGraph f a b ↔
      y ∈ b ∧ x ∈ a ∧ ZFSet.pair x y ∈ f := by
  rw [inverseGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨y', hy', x', hx', hp, hxy⟩
    rw [ZFSet.pair_inj] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨hy', hx', hxy⟩
  · rintro ⟨hy, hx, hxy⟩
    exact ⟨y, hy, x, hx, rfl, hxy⟩

@[simp] theorem mem_compGraph {f g a c x z : ZFSet.{u}} :
    ZFSet.pair x z ∈ compGraph f g a c ↔
      x ∈ a ∧ z ∈ c ∧ ∃ y : ZFSet.{u},
        ZFSet.pair x y ∈ f ∧ ZFSet.pair y z ∈ g := by
  rw [compGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, z', hz, hp, y, hxy, hyz⟩
    rw [ZFSet.pair_inj] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨hx, hz, y, hxy, hyz⟩
  · rintro ⟨hx, hz, y, hxy, hyz⟩
    exact ⟨x, hx, z, hz, rfl, y, hxy, hyz⟩

/-- Raw injectivity of a graph on its specified domain. -/
def GraphInjective (f a : ZFSet.{u}) : Prop :=
  ∀ x₁ ∈ a, ∀ x₂ ∈ a, ∀ y : ZFSet.{u},
    ZFSet.pair x₁ y ∈ f → ZFSet.pair x₂ y ∈ f → x₁ = x₂

/-- Raw surjectivity of a graph onto its specified codomain. -/
def GraphSurjective (f b : ZFSet.{u}) : Prop :=
  ∀ y ∈ b, ∃ x : ZFSet.{u}, ZFSet.pair x y ∈ f

lemma pair_mem_left {f a b x y : ZFSet.{u}} (hf : ZFSet.IsFunc a b f)
    (h : ZFSet.pair x y ∈ f) : x ∈ a :=
  (ZFSet.pair_mem_prod.mp (hf.1 h)).1

lemma pair_mem_right {f a b x y : ZFSet.{u}} (hf : ZFSet.IsFunc a b f)
    (h : ZFSet.pair x y ∈ f) : y ∈ b :=
  (ZFSet.pair_mem_prod.mp (hf.1 h)).2

/-- The inverse of a functional, injective, surjective graph is functional. -/
theorem isFunc_inverseGraph {f a b : ZFSet.{u}}
    (hf : ZFSet.IsFunc a b f) (hinj : GraphInjective f a)
    (hsurj : GraphSurjective f b) : ZFSet.IsFunc b a (inverseGraph f a b) := by
  constructor
  · intro z hz
    rw [inverseGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨y, hy, x, hx, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hy, hx⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := hsurj y hy
    have hx : x ∈ a := pair_mem_left hf hxy
    refine ⟨x, mem_inverseGraph.mpr ⟨hy, hx, hxy⟩, ?_⟩
    intro x' hx'
    have hx'pair : ZFSet.pair x' y ∈ f := (mem_inverseGraph.mp hx').2.2
    have hx'a : x' ∈ a := pair_mem_left hf hx'pair
    exact hinj x' hx'a x hx y hx'pair hxy

/-- The inverse of a functional graph is injective. -/
theorem graphInjective_inverseGraph {f a b : ZFSet.{u}}
    (hf : ZFSet.IsFunc a b f) : GraphInjective (inverseGraph f a b) b := by
  intro y₁ hy₁ y₂ hy₂ x h₁ h₂
  have hf₁ : ZFSet.pair x y₁ ∈ f := (mem_inverseGraph.mp h₁).2.2
  have hf₂ : ZFSet.pair x y₂ ∈ f := (mem_inverseGraph.mp h₂).2.2
  have hx : x ∈ a := pair_mem_left hf hf₁
  obtain ⟨y, _, hunique⟩ := hf.2 x hx
  exact (hunique y₁ hf₁).trans (hunique y₂ hf₂).symm

/-- The inverse of a functional graph is surjective onto its domain. -/
theorem graphSurjective_inverseGraph {f a b : ZFSet.{u}}
    (hf : ZFSet.IsFunc a b f) : GraphSurjective (inverseGraph f a b) a := by
  intro x hx
  obtain ⟨y, hxy, _⟩ := hf.2 x hx
  have hy : y ∈ b := pair_mem_right hf hxy
  exact ⟨y, mem_inverseGraph.mpr ⟨hy, hx, hxy⟩⟩

/-- Composition of functional graphs is functional. -/
theorem isFunc_compGraph {f g a b c : ZFSet.{u}}
    (hf : ZFSet.IsFunc a b f) (hg : ZFSet.IsFunc b c g) :
    ZFSet.IsFunc a c (compGraph f g a c) := by
  constructor
  · intro z hz
    rw [compGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, y, hy, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  · intro x hx
    obtain ⟨y, hxy, huniqf⟩ := hf.2 x hx
    have hy : y ∈ b := pair_mem_right hf hxy
    obtain ⟨z, hyz, huniqg⟩ := hg.2 y hy
    have hz : z ∈ c := pair_mem_right hg hyz
    refine ⟨z, mem_compGraph.mpr ⟨hx, hz, y, hxy, hyz⟩, ?_⟩
    intro z' hz'
    obtain ⟨_, _, y', hxy', hy'z'⟩ := mem_compGraph.mp hz'
    have hy'eq : y' = y := huniqf y' hxy'
    subst y'
    exact huniqg z' hy'z'

/-- Composition of injective functional graphs is injective. -/
theorem graphInjective_compGraph {f g a b c : ZFSet.{u}}
    (hf : ZFSet.IsFunc a b f)
    (hfinj : GraphInjective f a) (hginj : GraphInjective g b) :
    GraphInjective (compGraph f g a c) a := by
  intro x₁ hx₁ x₂ hx₂ z h₁ h₂
  obtain ⟨_, _, y₁, hx₁y₁, hy₁z⟩ := mem_compGraph.mp h₁
  obtain ⟨_, _, y₂, hx₂y₂, hy₂z⟩ := mem_compGraph.mp h₂
  have hy₁ : y₁ ∈ b := pair_mem_right hf hx₁y₁
  have hy₂ : y₂ ∈ b := pair_mem_right hf hx₂y₂
  have hyeq : y₁ = y₂ := hginj y₁ hy₁ y₂ hy₂ z hy₁z hy₂z
  subst y₂
  exact hfinj x₁ hx₁ x₂ hx₂ y₁ hx₁y₁ hx₂y₂

/-- Composition of surjective functional graphs is surjective. -/
theorem graphSurjective_compGraph {f g a b c : ZFSet.{u}}
    (hf : ZFSet.IsFunc a b f) (hg : ZFSet.IsFunc b c g)
    (hfsurj : GraphSurjective f b) (hgsurj : GraphSurjective g c) :
    GraphSurjective (compGraph f g a c) c := by
  intro z hz
  obtain ⟨y, hyz⟩ := hgsurj z hz
  have hy : y ∈ b := pair_mem_left hg hyz
  obtain ⟨x, hxy⟩ := hfsurj y hy
  have hx : x ∈ a := pair_mem_left hf hxy
  have hz' : z ∈ c := pair_mem_right hg hyz
  exact ⟨x, mem_compGraph.mpr ⟨hx, hz', y, hxy, hyz⟩⟩

end ZFCForcingHL.CHGraphs

namespace ZFCForcingHL.CHGraphs

universe u

/-- A graph internal to a carrier, with the specified domain and codomain. -/
def Map (C : Set ZFSet.{u}) (f a b : ZFSet.{u}) : Prop :=
  f ∈ C ∧ ZFSet.IsFunc a b f

/-- An internal injective graph. -/
def Inj (C : Set ZFSet.{u}) (f a b : ZFSet.{u}) : Prop :=
  Map C f a b ∧ GraphInjective f a

/-- An internal bijective graph, with positive orientation `a → b`. -/
def Bij (C : Set ZFSet.{u}) (f a b : ZFSet.{u}) : Prop :=
  Inj C f a b ∧ GraphSurjective f b

/-- Existence of an internal injective graph. -/
def InternalInj (C : Set ZFSet.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, Inj C f a b

/-- Existence of an internal bijective graph. -/
def InternalBij (C : Set ZFSet.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, Bij C f a b

/-- The bounded-surjectivity convention used here is equivalent to the more
explicit convention with a domain witness. -/
theorem bij_iff_surj_with_domain {C : Set ZFSet.{u}} {f a b : ZFSet.{u}} :
    Bij C f a b ↔ Inj C f a b ∧ ∀ y ∈ b,
      ∃ x : ZFSet.{u}, x ∈ a ∧ ZFSet.pair x y ∈ f := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro y hy
    obtain ⟨x, hxy⟩ := hf.2 y hy
    exact ⟨x, pair_mem_left hf.1.1.2 hxy, hxy⟩
  · rintro ⟨hf, hsurj⟩
    refine ⟨hf, ?_⟩
    intro y hy
    obtain ⟨x, _hx, hxy⟩ := hsurj y hy
    exact ⟨x, hxy⟩

/-- An ordinal internal to a carrier. -/
def Ordinal (C : Set ZFSet.{u}) (a : ZFSet.{u}) : Prop :=
  a ∈ C ∧ ZFSet.IsOrdinal a

/-- The next internal cardinal after `κ`.  Instantiating `κ` with an internal
`ω₁` gives the missing notion of `ω₂`.  Strictness and minimality are cardinal
statements, not external cardinality calculations. -/
structure IsInternalSuccessorCardinal (C : Set ZFSet.{u}) (κ ell : ZFSet.{u}) : Prop where
  ordinal : Ordinal C ell
  gt : κ ∈ ell
  not_inj : ¬ InternalInj C ell κ
  predecessors : ∀ y : ZFSet.{u}, Ordinal C y → y ∈ ell → InternalInj C y κ

/-- The next internal cardinal is unique by ordinal trichotomy and minimality
of its predecessors. -/
theorem internalSuccessorCardinal_unique {C : Set ZFSet.{u}} {κ ell mu : ZFSet.{u}}
    (hell : IsInternalSuccessorCardinal C κ ell)
    (hmu : IsInternalSuccessorCardinal C κ mu) : ell = mu := by
  obtain hmem | heq | hmem := ZFSet.IsOrdinal.mem_trichotomous
    hell.ordinal.2 hmu.ordinal.2
  · exact False.elim (hell.not_inj (hmu.predecessors ell hell.ordinal hmem))
  · exact heq
  · exact False.elim (hmu.not_inj (hell.predecessors mu hmu.ordinal hmem))

end ZFCForcingHL.CHGraphs




namespace ZFCForcingHL

universe u

noncomputable def natZ : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (natZ n) (natZ n)

theorem natZ_zero : natZ (0 : ℕ) = (∅ : ZFSet.{u}) := by simp [natZ]

theorem natZ_succ (n : ℕ) : natZ (n + 1) = insert (natZ n) (natZ n) := by
  simp [natZ]

theorem natZ_eq_mk (n : ℕ) : natZ n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show insert (natZ n) (natZ n) = ZFSet.mk (PSet.ofNat (n + 1))
      rw [ih]; rfl

theorem natZ_mem_omega (n : ℕ) : natZ n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

theorem natZ_rank (n : ℕ) : ZFSet.rank (natZ n) = (n : Ordinal.{u}) := by
  induction n with
  | zero => simp [natZ]
  | succ n ih =>
      show ZFSet.rank (insert (natZ n) (natZ n)) = ((n + 1 : ℕ) : Ordinal.{u})
      rw [ZFSet.rank_insert, ih, Nat.cast_add, Nat.cast_one]
      simp

theorem natZ_injective : Function.Injective (natZ : ℕ → ZFSet.{u}) := by
  intro m n h
  have hrank := congrArg ZFSet.rank h
  rw [natZ_rank, natZ_rank] at hrank
  exact_mod_cast hrank

theorem mem_natZ_iff {x : ZFSet.{u}} {n : ℕ} :
    x ∈ natZ n ↔ ∃ k < n, x = natZ k := by
  induction n with
  | zero => simp [natZ]
  | succ n ih =>
      show x ∈ insert (natZ n) (natZ n) ↔ ∃ k < n + 1, x = natZ k
      rw [ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inr ⟨k, hlt, rfl⟩
        · exact Or.inl rfl

theorem natZ_mem_natZ_iff {m n : ℕ} : natZ m ∈ natZ n ↔ m < n := by
  rw [mem_natZ_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    have := natZ_injective h
    subst this
    exact hk
  · intro h
    exact ⟨m, h, rfl⟩

theorem natZ_subset_natZ_iff {m k : ℕ} : natZ m ⊆ natZ k ↔ m ≤ k := by
  constructor
  · intro h
    by_contra hle
    have hlt : k < m := Nat.lt_of_not_le hle
    have hm : natZ k ∈ natZ m := natZ_mem_natZ_iff.mpr hlt
    have hk : natZ k ∈ natZ k := h hm
    exact (natZ_mem_natZ_iff.mp hk).false
  · intro h x hx
    rw [mem_natZ_iff] at hx ⊢
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, lt_of_lt_of_le hj h, rfl⟩

theorem natZ_subset_omega (n : ℕ) : natZ n ⊆ ZFSet.omega := by
  intro x hx
  rw [mem_natZ_iff] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact natZ_mem_omega j

theorem mem_omega_iff {x : ZFSet.{u}} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = natZ n := by
  constructor
  · intro h
    rw [ZFSet.omega] at h
    have hx : x = ZFSet.mk x.out := (ZFSet.mk_out x).symm
    rw [hx] at h
    rw [ZFSet.mk_mem_iff] at h
    rw [PSet.mem_def] at h
    obtain ⟨b, hb⟩ := h
    change ULift ℕ at b
    have hb' : PSet.Equiv x.out (PSet.ofNat b.down) := hb
    refine ⟨b.down, ?_⟩
    calc x = ZFSet.mk x.out := (ZFSet.mk_out x).symm
      _ = ZFSet.mk (PSet.ofNat b.down) := ZFSet.sound hb'
      _ = natZ b.down := (natZ_eq_mk b.down).symm
  · rintro ⟨n, rfl⟩
    exact natZ_mem_omega n

/-- The two-element set `2 = {∅, {∅}}`, the codomain of Cohen conditions. -/
noncomputable def cohenTwo : ZFSet.{u} := natZ 2

/-- Embedding of `Bool` into `ZFSet`: `false ↦ ∅`, `true ↦ {∅}`. -/
noncomputable def boolZ : Bool → ZFSet.{u}
  | true => natZ 1
  | false => natZ 0

theorem mem_cohenTwo_iff {x : ZFSet.{u}} : x ∈ cohenTwo ↔ ∃ b : Bool, x = boolZ b := by
  unfold cohenTwo
  rw [mem_natZ_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩

theorem boolZ_mem_cohenTwo (b : Bool) : boolZ b ∈ cohenTwo := by
  rw [mem_cohenTwo_iff]; exact ⟨b, rfl⟩

theorem boolZ_injective : Function.Injective (boolZ : Bool → ZFSet.{u}) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exfalso
    have h' : natZ 0 = natZ 1 := by simpa [boolZ] using h
    exact absurd (natZ_injective h') (by norm_num)
  · exfalso
    have h' : natZ 1 = natZ 0 := by simpa [boolZ] using h
    exact absurd (natZ_injective h') (by norm_num)
  · rfl

theorem isFunc_mem_dom {x y f z w : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hw : ZFSet.pair z w ∈ f) : z ∈ x := by
  have hsub := h.1 hw
  rw [ZFSet.mem_prod] at hsub
  obtain ⟨a, ha, b, hb, heq⟩ := hsub
  rw [ZFSet.pair_inj] at heq
  rw [heq.1]
  exact ha

theorem isFunc_mem_cod {x y f z w : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hw : ZFSet.pair z w ∈ f) : w ∈ y := by
  have hsub := h.1 hw
  rw [ZFSet.mem_prod] at hsub
  obtain ⟨a, ha, b, hb, heq⟩ := hsub
  rw [ZFSet.pair_inj] at heq
  rw [heq.2]
  exact hb

theorem isFunc_value_unique {x y f z w₁ w₂ : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (h1 : ZFSet.pair z w₁ ∈ f) (h2 : ZFSet.pair z w₂ ∈ f) : w₁ = w₂ := by
  have hz : z ∈ x := isFunc_mem_dom h h1
  obtain ⟨w, _, huniq⟩ := h.2 z hz
  exact (huniq w₁ h1).trans (huniq w₂ h2).symm

open Classical in
noncomputable def funcVal (f z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ w, ZFSet.pair z w ∈ f then Classical.choose h else ∅

theorem isFunc_funcVal_eq {x y f z w : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hw : ZFSet.pair z w ∈ f) : funcVal f z = w := by
  have hex : ∃ w', ZFSet.pair z w' ∈ f := ⟨w, hw⟩
  simp only [funcVal, dif_pos hex]
  exact isFunc_value_unique h (Classical.choose_spec hex) hw

theorem isFunc_funcVal_mem {x y f z : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hz : z ∈ x) : funcVal f z ∈ y := by
  obtain ⟨w, hw, _⟩ := h.2 z hz
  rw [isFunc_funcVal_eq h hw]
  exact isFunc_mem_cod h hw

/-- The concrete set of Cohen conditions `Add(ω, 1)`: finite partial functions
from `ω` to `2`, encoded as ZFSet functions `f : natZ n → cohenTwo`. -/
noncomputable def CohenCondSet : ZFSet.{u} :=
  ZFSet.sep (fun f => ∃ n : ℕ, ZFSet.IsFunc (natZ n) cohenTwo f)
    (ZFSet.powerset (ZFSet.prod ZFSet.omega cohenTwo))

/-- The type of finite Cohen conditions `Add(ω, 1)`, packaged as the subtype
of `ZFSet` consisting of elements of `CohenCondSet`. -/
abbrev CohenCond : Type (u + 1) := { f : ZFSet.{u} // f ∈ CohenCondSet }

theorem mem_CohenCondSet_iff {f : ZFSet.{u}} :
    f ∈ CohenCondSet ↔ ∃ n : ℕ, ZFSet.IsFunc (natZ n) cohenTwo f := by
  unfold CohenCondSet
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, n, hn⟩; exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨?_, n, hn⟩
    rw [ZFSet.mem_powerset]
    intro z hz
    have hsub := hn.1 hz
    rw [ZFSet.mem_prod] at hsub ⊢
    obtain ⟨a, ha, b, hb, heq⟩ := hsub
    exact ⟨a, natZ_subset_omega n ha, b, hb, heq⟩

noncomputable def cohenOne : ZFSet.{u} := (∅ : ZFSet.{u})

theorem isFunc_empty : ZFSet.IsFunc (∅ : ZFSet.{u}) cohenTwo (∅ : ZFSet.{u}) := by
  constructor
  · intro z hz; exact absurd hz (ZFSet.notMem_empty z)
  · intro z hz; exact absurd hz (ZFSet.notMem_empty z)

theorem cohenOne_mem_CohenCondSet : cohenOne ∈ CohenCondSet := by
  rw [mem_CohenCondSet_iff]
  refine ⟨0, ?_⟩
  exact isFunc_empty

open Classical in
noncomputable def extendFun (m j : ℕ) (bv : Bool) (f z : ZFSet.{u}) : ZFSet.{u} :=
  if z ∈ natZ m then funcVal f z
  else if z = natZ j then boolZ bv
  else boolZ false

/-- **Extension lemma**: every condition on `natZ m` extends to a condition
on `natZ k` taking the prescribed value `boolZ bv` at the fresh coordinate
`natZ j` (`m ≤ j < k`). -/
theorem isFunc_extend_fresh {m k j : ℕ} {f : ZFSet.{u}} {bv : Bool}
    (hf : ZFSet.IsFunc (natZ m) cohenTwo f) (hmj : m ≤ j) (hjk : j < k) :
    ∃ q : ZFSet.{u}, ZFSet.IsFunc (natZ k) cohenTwo q ∧ f ⊆ q ∧
      ZFSet.pair (natZ j) (boolZ bv) ∈ q := by
  have hdef : ZFSet.Definable₁ (extendFun m j bv f) := Classical.allZFSetDefinable _
  refine ⟨ZFSet.map (extendFun m j bv f) (natZ k), ?_, ?_, ?_⟩
  · rw [ZFSet.map_isFunc]
    intro z hz
    unfold extendFun
    by_cases hzm : z ∈ natZ m
    · rw [if_pos hzm]
      exact isFunc_funcVal_mem hf hzm
    · rw [if_neg hzm]
      by_cases hzj : z = natZ j
      · rw [if_pos hzj]
        exact boolZ_mem_cohenTwo bv
      · rw [if_neg hzj]
        exact boolZ_mem_cohenTwo false
  · intro w hw
    have hsub := hf.1 hw
    rw [ZFSet.mem_prod] at hsub
    obtain ⟨a, ha, b, hb, rfl⟩ := hsub
    rw [ZFSet.mem_map]
    obtain ⟨k', hk', rfl⟩ := mem_natZ_iff.mp ha
    refine ⟨natZ k', ?_, ?_⟩
    · exact natZ_mem_natZ_iff.mpr (lt_of_lt_of_le hk' (le_trans hmj (le_of_lt hjk)))
    · have hval : extendFun m j bv f (natZ k') = b := by
        unfold extendFun
        rw [if_pos ha]
        exact isFunc_funcVal_eq hf hw
      rw [hval]
  · rw [ZFSet.mem_map]
    refine ⟨natZ j, natZ_mem_natZ_iff.mpr hjk, ?_⟩
    show ZFSet.pair (natZ j) (extendFun m j bv f (natZ j)) = ZFSet.pair (natZ j) (boolZ bv)
    have hjm : natZ j ∉ natZ m := by
      intro hmem
      exact absurd (natZ_mem_natZ_iff.mp hmem) (not_lt.mpr hmj)
    unfold extendFun
    rw [if_neg hjm, if_pos rfl]

noncomputable def cohenDenseDiff (y : ℕ → Bool) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ n : ℕ, ∃ b : Bool,
      b ≠ y n ∧ ZFSet.pair (natZ n) (boolZ b) ∈ p) CohenCondSet

theorem mem_cohenDenseDiff {y : ℕ → Bool} {p : ZFSet.{u}} :
    p ∈ cohenDenseDiff y ↔
      p ∈ CohenCondSet ∧ ∃ n : ℕ, ∃ b : Bool,
        b ≠ y n ∧ ZFSet.pair (natZ n) (boolZ b) ∈ p := by
  simp [cohenDenseDiff]

/-- The internal order graph for Cohen forcing: extension of finite graphs. -/
noncomputable def cohenLeGraph : ZFSet.{u} :=
  ZFSet.pairSep (fun p q => q ⊆ p) CohenCondSet CohenCondSet

/-- Concrete `Add(ω,1)`, with its two internal-closure obligations kept
explicit instead of being discharged by ambient separation or power set. -/
noncomputable def cohenForcingPoset (M : ZFCTransModel.{u})
    (hP : CohenCondSet.{u} ∈ M.carrier) (hGraph : cohenLeGraph.{u} ∈ M.carrier) :
    ForcingPoset M where
  P := CohenCondSet
  P_mem := hP
  leGraph := cohenLeGraph
  leGraph_mem := hGraph
  leGraph_spec := by
    intro p q h
    rw [cohenLeGraph, ZFSet.mem_pairSep] at h
    obtain ⟨x, hx, y, hy, he, -⟩ := h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hx, hy⟩
  one := cohenOne
  one_mem := cohenOne_mem_CohenCondSet
  le_refl := by
    intro p hp
    rw [cohenLeGraph, ZFSet.mem_pairSep]
    exact ⟨p, hp, p, hp, rfl, fun _ h => h⟩
  le_trans := by
    intro p q r hp hq hr hpq hqr
    rw [cohenLeGraph, ZFSet.mem_pairSep] at hpq hqr ⊢
    obtain ⟨x, hx, y, hy, he, hxy⟩ := hpq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨x', hx', z, hz, he', hxz⟩ := hqr
    obtain ⟨hxq, rfl⟩ := ZFSet.pair_inj.mp he'
    subst x'
    refine ⟨p, hp, r, hr, rfl, ?_⟩
    exact fun _ h => hxy (hxz h)
  one_le := by
    intro p hp
    rw [cohenLeGraph, ZFSet.mem_pairSep]
    exact ⟨p, hp, cohenOne, cohenOne_mem_CohenCondSet, rfl,
      ZFSet.empty_subset p⟩

@[simp] theorem cohenForcingPoset_P {M : ZFCTransModel.{u}}
    (hP : CohenCondSet.{u} ∈ M.carrier) (hGraph : cohenLeGraph.{u} ∈ M.carrier) :
    (cohenForcingPoset M hP hGraph).P = CohenCondSet := rfl

theorem subset_of_cohenLe {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {p q : ZFSet.{u}} (h : (cohenForcingPoset M hP hGraph).le p q) : q ⊆ p := by
  change ZFSet.pair p q ∈ cohenLeGraph at h
  rw [cohenLeGraph, ZFSet.mem_pairSep] at h
  obtain ⟨x, _hx, y, _hy, he, hxy⟩ := h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
  exact hxy

theorem cohenLe_of_subset {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {p q : ZFSet.{u}} (hp : p ∈ CohenCondSet) (hq : q ∈ CohenCondSet)
    (h : q ⊆ p) : (cohenForcingPoset M hP hGraph).le p q := by
  change ZFSet.pair p q ∈ cohenLeGraph
  rw [cohenLeGraph, ZFSet.mem_pairSep]
  exact ⟨p, hp, q, hq, rfl, h⟩

/-- The disagreement set is dense: given `p` with domain `natZ m`, extend `p`
at the fresh coordinate `m` with the opposite bit `!y m`. -/
theorem isDenseIn_cohenDenseDiff {M : ZFCTransModel.{u}}
    (hP : CohenCondSet.{u} ∈ M.carrier) (hGraph : cohenLeGraph.{u} ∈ M.carrier)
    (y : ℕ → Bool) :
    IsDenseIn (cohenForcingPoset M hP hGraph) (cohenDenseDiff y) := by
  unfold IsDenseIn
  intro p hp
  have hp' : p ∈ CohenCondSet := hp
  rw [mem_CohenCondSet_iff] at hp'
  obtain ⟨m, hm⟩ := hp'
  obtain ⟨q, hq, hsub, hmem⟩ :=
    isFunc_extend_fresh (k := m + 1) (j := m) hm (le_refl m) (Nat.lt_succ_self m) (bv := !y m)
  have hqP : q ∈ CohenCondSet := mem_CohenCondSet_iff.mpr ⟨m + 1, hq⟩
  refine ⟨q, hqP, ?_, ?_⟩
  · rw [mem_cohenDenseDiff]
    exact ⟨hqP, m, !y m, by cases y m <;> simp, hmem⟩
  · exact cohenLe_of_subset hqP hp hsub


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


/-- The subset of `ω` represented by an ambient Boolean sequence. -/
noncomputable def boolReal (y : ℕ → Bool) : ZFSet.{u} :=
  realSet {n | y n = true}

theorem natZ_mem_boolReal (y : ℕ → Bool) (n : ℕ) :
    natZ.{u} n ∈ boolReal.{u} y ↔ y n = true := by
  exact natZ_mem_realSet {n | y n = true} n

theorem boolReal_subset_omega (y : ℕ → Bool) : boolReal.{u} y ⊆ ZFSet.omega := by
  intro z hz
  rw [boolReal, realSet, ZFSet.mem_sep] at hz
  exact hz.1

/-- Forget the genericity clause. -/
theorem IsMGenericFilter.isFilter {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) : IsFilter ℙ G where
  one_mem := hG.one_mem
  subset := hG.subset
  upward := hG.upward
  compatible := hG.compatible

open Classical in
/-- The Boolean Cohen real determined by a filter. -/
noncomputable def cohenReal (G : Set ZFSet.{u}) (n : ℕ) : Bool :=
  if ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p then true else false

/-- A condition in a filter determines the corresponding Cohen bit. -/
theorem cohenReal_eq_of_mem {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (hG : IsFilter (cohenForcingPoset M hP hGraph) G) {p : ZFSet.{u}} (hp : p ∈ G)
    {n : ℕ} {b : Bool} (h : ZFSet.pair (natZ n) (boolZ b) ∈ p) :
    cohenReal G n = b := by
  classical
  cases b with
  | false =>
      have hnot : ¬ ∃ q : ZFSet.{u}, q ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ q := by
        rintro ⟨q, hqG, hq⟩
        obtain ⟨r, hrG, hle_p, hle_q⟩ := hG.compatible hp hqG
        have h1 : ZFSet.pair (natZ n) (boolZ false) ∈ r := (subset_of_cohenLe hle_p) h
        have h2 : ZFSet.pair (natZ n) (boolZ true) ∈ r := (subset_of_cohenLe hle_q) hq
        have hrP : r ∈ CohenCondSet := hG.subset hrG
        rw [mem_CohenCondSet_iff] at hrP
        obtain ⟨m, hm⟩ := hrP
        have hval := isFunc_value_unique hm h1 h2
        exact Bool.noConfusion (boolZ_injective hval)
      show (if ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p then true else false) = false
      rw [if_neg hnot]
  | true =>
      show (if ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p then true else false) = true
      rw [if_pos ⟨p, hp, h⟩]

/-- Index for the explicit name of the Cohen real: a natural and a Cohen
condition which assigns `true` at that natural. -/
abbrev CohenNameIdx {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : Type (u + 1) :=
  Σ n : ℕ, {p : ↥ℙ.P // ZFSet.pair (natZ n) (boolZ true) ∈ p.1}

/-- The concrete name `{(check n, p) | p(n) = true}`. -/
noncomputable def cohenRealName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) : ZFSet.{u} :=
  ZFSet.range (fun q : CohenNameIdx ℙ =>
    ZFSet.pair (checkName ℙ (natZ q.1)) q.2.1.1)

theorem mem_cohenRealName {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M}
    {z : ZFSet.{u}} : z ∈ cohenRealName ℙ ↔
      ∃ n : ℕ, ∃ p : ZFSet.{u}, p ∈ ℙ.P ∧
        ZFSet.pair (natZ n) (boolZ true) ∈ p ∧
        z = ZFSet.pair (checkName ℙ (natZ n)) p := by
  rw [cohenRealName, ZFSet.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, q.2.1.1, q.2.1.2, q.2.2, rfl⟩
  · rintro ⟨n, p, hpP, hp, rfl⟩
    exact ⟨⟨n, ⟨p, hpP⟩, hp⟩, rfl⟩

theorem isPName_cohenRealName {M : ZFCTransModel.{u}} (ℙ : ForcingPoset M) :
    IsPName ℙ (cohenRealName ℙ) := by
  refine IsPName.intro fun z hz => ?_
  obtain ⟨n, p, hpP, _hp, rfl⟩ := mem_cohenRealName.mp hz
  exact ⟨checkName ℙ (natZ n), p, hpP, rfl, isPName_checkName ℙ _⟩

/-- Evaluation of the explicit Cohen name is exactly the Boolean real of `G`. -/
theorem valG_cohenRealName {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter (cohenForcingPoset M hP hGraph) G) :
    valG G (cohenRealName (cohenForcingPoset M hP hGraph)) = boolReal (cohenReal G) := by
  classical
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    rw [mem_valG] at hx
    obtain ⟨σ, p, hpName, hpG, rfl⟩ := hx
    obtain ⟨n, q, hqP, hqbit, heq⟩ := mem_cohenRealName.mp hpName
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    rw [valG_checkName _ hG.one_mem]
    apply (natZ_mem_boolReal _ _).mpr
    have hex : ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p :=
      ⟨p, hpG, hqbit⟩
    unfold cohenReal
    rw [if_pos hex]
  · intro hx
    obtain ⟨n, hn, rfl⟩ := mem_realSet.mp hx
    have hc : cohenReal G n = true := hn
    have hex : ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p := by
      by_contra h
      rw [cohenReal, if_neg h] at hc
      exact Bool.noConfusion hc
    obtain ⟨p, hpG, hpbit⟩ := hex
    rw [mem_valG]
    refine ⟨checkName (cohenForcingPoset M hP hGraph) (natZ n), p, ?_, hpG, ?_⟩
    · exact mem_cohenRealName.mpr ⟨n, p, hG.subset hpG, hpbit, rfl⟩
    · exact (valG_checkName _ hG.one_mem _).symm

/-- The only dense-set internality premise used in the diagonal argument:
when a Boolean real belongs to `M`, its disagreement set belongs to `M`.
This is a Cohen definability obligation, not a new-real hypothesis. -/
def CohenDisagreementDefinable (M : ZFCTransModel.{u}) : Prop :=
  ∀ y : ℕ → Bool, boolReal.{u} y ∈ M.carrier → cohenDenseDiff.{u} y ∈ M.carrier

/-- Genericity makes the Cohen real differ from every ground-model real. -/
theorem cohenReal_ne_of_ground {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter (cohenForcingPoset M hP hGraph) G)
    (hDef : CohenDisagreementDefinable M) {y : ℕ → Bool}
    (hy : boolReal.{u} y ∈ M.carrier) : ∃ n : ℕ, cohenReal G n ≠ y n := by
  obtain ⟨q, hqD, hqG⟩ := hG.dense (cohenDenseDiff y) (hDef y hy)
    (isDenseIn_cohenDenseDiff hP hGraph y)
  obtain ⟨-, n, b, hb, hpair⟩ := mem_cohenDenseDiff.mp hqD
  refine ⟨n, ?_⟩
  have heq := cohenReal_eq_of_mem hG.isFilter hqG hpair
  exact fun hcy => hb (heq.symm.trans hcy)

/-- Consequently the Cohen real is absent from the ground model. -/
theorem boolReal_cohenReal_not_mem_ground {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter (cohenForcingPoset M hP hGraph) G)
    (hDef : CohenDisagreementDefinable M) :
    boolReal.{u} (cohenReal G) ∉ M.carrier := by
  intro hc
  obtain ⟨n, hn⟩ := cohenReal_ne_of_ground hG hDef hc
  exact hn rfl

/-- Positive Cohen acceptance fragment for the name extension.  The remaining
`hName` premise is precisely the internality of the explicit Cohen name. -/
theorem cohen_new_real_mgCarrier {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter (cohenForcingPoset M hP hGraph) G)
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier) :
    ∃ r : ZFSet.{u}, r ∈ mgCarrier (cohenForcingPoset M hP hGraph) G ∧
      r ⊆ ZFSet.omega ∧ r ∉ M.carrier := by
  refine ⟨boolReal (cohenReal G), ?_, boolReal_subset_omega _,
    boolReal_cohenReal_not_mem_ground hG hDef⟩
  rw [← valG_cohenRealName hG]
  exact val_mem_mgCarrier hName (isPName_cohenRealName _)

/-- Non-identity follows from the witnessed new real, not from a separate
non-identity field or from Truth/Definability. -/
theorem cohen_mgCarrier_ne_ground {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter (cohenForcingPoset M hP hGraph) G)
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier) :
    mgCarrier (cohenForcingPoset M hP hGraph) G ≠ M.carrier := by
  obtain ⟨r, hrG, -, hrM⟩ := cohen_new_real_mgCarrier hG hDef hName
  exact mgCarrier_ne_ground_of_mem_not_mem hrG hrM

end ZFCForcingHL

namespace ZFCForcingHL

universe u

/-- Existence of a generic Cohen filter and of its new real from a countable
carrier.  Conditions, disagreement sets and the explicit name still have their
precise internal-definability premises; no Truth Lemma is used. -/
theorem exists_cohen_new_real_of_countable {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) {hP : CohenCondSet.{u} ∈ M.carrier}
    {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier) :
    ∃ (G : Set ZFSet.{u}) (r : ZFSet.{u}),
      IsMGenericFilter (cohenForcingPoset M hP hGraph) G ∧
      r ∈ mgCarrier (cohenForcingPoset M hP hGraph) G ∧
      r ⊆ ZFSet.omega ∧ r ∉ M.carrier := by
  obtain ⟨G, hG⟩ := exists_mGenericFilter_of_countable_carrier hM
    (cohenForcingPoset M hP hGraph)
  obtain ⟨r, hrG, hrω, hrM⟩ := cohen_new_real_mgCarrier hG hDef hName
  exact ⟨G, r, hG, hrG, hrω, hrM⟩

/-- The faithful Cohen acceptance fragment on a packaged ZFC generic
extension.  `E` supplies genericity and model closure; `hDef` and `hName`
supply only the two concrete Cohen definability facts.  Neither
`ForcingTheoremHolds` nor any non-identity premise is hidden in the result. -/
theorem cohen_extension_addsReal_and_ne {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (E : PNameGenericExtension (cohenForcingPoset M hP hGraph) G)
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier) :
    AddsReal M E.toZFCTransModel ∧ E.toZFCTransModel ≠ M := by
  obtain ⟨r, hrG, hrω, hrM⟩ := cohen_new_real_mgCarrier E.generic hDef hName
  have hAdd : AddsReal M E.toZFCTransModel :=
    addsReal_iff.mpr ⟨r, hrG, hrω, hrM⟩
  exact ⟨hAdd, ne_of_addsReal hAdd⟩

end ZFCForcingHL

namespace ZFCForcingHL

universe u

/-- The Cohen internal-closure obligations are inhabited on the full ambient
carrier; this is a coherence check, not a strict-extension claim. -/
theorem cohenCondSet_mem_full : CohenCondSet.{u} ∈ fullZFCTransModel.carrier :=
  mem_fullZFCTransModel _

theorem cohenLeGraph_mem_full : cohenLeGraph.{u} ∈ fullZFCTransModel.carrier :=
  mem_fullZFCTransModel _

theorem cohenRealName_mem_full (ℙ : ForcingPoset fullZFCTransModel.{u}) :
    cohenRealName ℙ ∈ fullZFCTransModel.carrier :=
  mem_fullZFCTransModel _

theorem cohenDisagreementDefinable_full :
    CohenDisagreementDefinable fullZFCTransModel.{u} := by
  intro y _hy
  exact mem_fullZFCTransModel _

/-- Countability of the ground carrier, not Truth/Definability, supplies a
Cohen-generic filter through the independently proved Rasiowa--Sikorski lemma. -/
theorem exists_cohen_generic_of_countable {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hP : CohenCondSet.{u} ∈ M.carrier)
    (hGraph : cohenLeGraph.{u} ∈ M.carrier) :
    ∃ G : Set ZFSet.{u}, IsMGenericFilter (cohenForcingPoset M hP hGraph) G :=
  exists_mGenericFilter_of_countable_carrier hM (cohenForcingPoset M hP hGraph)

/-- Countable-ground existential form.  The remaining premise constructs only
the ZFC closure bundle for each supplied generic; it does not assert a new real
or strictness.  Discharging it is the remaining generic-extension theorem. -/
theorem exists_cohen_acceptance_toModel {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hP : CohenCondSet.{u} ∈ M.carrier)
    (hGraph : cohenLeGraph.{u} ∈ M.carrier)
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier)
    (hE : ∀ G : Set ZFSet.{u},
      IsMGenericFilter (cohenForcingPoset M hP hGraph) G →
      PNameGenericExtension (cohenForcingPoset M hP hGraph) G) :
    ∃ (G : Set ZFSet.{u})
      (E : PNameGenericExtension (cohenForcingPoset M hP hGraph) G),
      AddsReal M E.toZFCTransModel ∧ E.toZFCTransModel ≠ M := by
  obtain ⟨G, hG⟩ := exists_cohen_generic_of_countable hM hP hGraph
  let E := hE G hG
  exact ⟨G, E, cohen_extension_addsReal_and_ne E hDef hName⟩

end ZFCForcingHL
namespace ZFCForcingHL

open FirstOrder

universe u

namespace SetFormula

abbrev Term (α : Type) (n : ℕ) := setLanguage.Term (α ⊕ (Fin n))

def bvar {α : Type} {n : ℕ} (i : Fin n) : Term α n :=
  FirstOrder.Language.Term.var (Sum.inr i)

def param {α : Type} {n : ℕ} (i : α) : Term α n :=
  FirstOrder.Language.Term.var (Sum.inl i)

def newVar {α : Type} (n : ℕ) : Term α (n + 1) := bvar (Fin.last n)

def lift {α : Type} {n : ℕ} (t : Term α n) : Term α (n + 1) :=
  t.relabel (Sum.map id Fin.castSucc)

def mem {α : Type} {n : ℕ} (s t : Term α n) : setLanguage.BoundedFormula α n :=
  memSymbol.boundedFormula₂ s t

def eq {α : Type} {n : ℕ} (s t : Term α n) : setLanguage.BoundedFormula α n :=
  s.bdEqual t

/-- `t = {x}`. -/
def isSingleton {α : Type} {n : ℕ} (t x : Term α n) : setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift t)).iff (eq (newVar n) (lift x))).all

/-- `t = {x, y}`. -/
def isPair {α : Type} {n : ℕ} (t x y : Term α n) : setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift t)).iff
    ((eq (newVar n) (lift x)) ⊔ (eq (newVar n) (lift y)))).all

/-- `z = {{x}, {x, y}}`, the Kuratowski ordered pair. -/
def isKPair {α : Type} {n : ℕ} (z x y : Term α n) : setLanguage.BoundedFormula α n :=
  ((mem (newVar n) (lift z)).iff
    ((isSingleton (newVar n) (lift x)) ⊔
      (isPair (newVar n) (lift x) (lift y)))).all

section Semantics

variable {C : Set ZFSet.{u}} {α : Type} {n : ℕ}
variable {v : α → C} {xs : Fin n → C}

local instance : setLanguage.Structure C := carrierStructure C

@[simp] theorem realize_bvar (i : Fin n) :
    (bvar i).realize (Sum.elim v xs) = xs i := rfl

@[simp] theorem realize_param (i : α) :
    (param (n := n) i).realize (Sum.elim v xs) = v i := rfl

@[simp] theorem realize_lift (t : Term α n) (a : C) :
    (lift t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [lift, FirstOrder.Language.Term.realize_relabel]
  congr 1
  funext i
  cases i <;> simp

@[simp] theorem realize_newVar (a : C) :
    (newVar n).realize (Sum.elim v (Fin.snoc xs a)) = a := by
  simp [newVar, bvar]

@[simp] theorem realize_mem (s t : Term α n) :
    (mem s t).Realize v xs ↔
      (s.realize (Sum.elim v xs)).1 ∈ (t.realize (Sum.elim v xs)).1 := by
  rfl

@[simp] theorem realize_eq (s t : Term α n) :
    (eq s t).Realize v xs ↔
      s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs) := by
  rfl

theorem realize_isSingleton (t x : Term α n) :
    (isSingleton t x).Realize v xs ↔
      ∀ s : C, s.1 ∈ (t.realize (Sum.elim v xs)).1 ↔
        s.1 = (x.realize (Sum.elim v xs)).1 := by
  simp [isSingleton, Subtype.ext_iff]

theorem realize_isPair (t x y : Term α n) :
    (isPair t x y).Realize v xs ↔
      ∀ s : C, s.1 ∈ (t.realize (Sum.elim v xs)).1 ↔
        s.1 = (x.realize (Sum.elim v xs)).1 ∨ s.1 = (y.realize (Sum.elim v xs)).1 := by
  simp [isPair, Subtype.ext_iff]

theorem realize_isKPair (z x y : Term α n) :
    (isKPair z x y).Realize v xs ↔
      ∀ s : C, s.1 ∈ (z.realize (Sum.elim v xs)).1 ↔
        (∀ q : C, q.1 ∈ s.1 ↔ q.1 = (x.realize (Sum.elim v xs)).1) ∨
          (∀ q : C, q.1 ∈ s.1 ↔
            q.1 = (x.realize (Sum.elim v xs)).1 ∨
              q.1 = (y.realize (Sum.elim v xs)).1) := by
  simp [isKPair, realize_isSingleton, realize_isPair]

/-- Internal quantification over elements characterizes a singleton when the
carrier is transitive. -/
theorem internal_forall_singleton_iff {s x : ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hs : s ∈ C) (hx : x ∈ C) :
    (∀ q : C, q.1 ∈ s ↔ q.1 = x) ↔ s = ({x} : ZFSet.{u}) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro q
    constructor
    · intro hq
      have hqC := htrans hs hq
      have hqx := (h ⟨q, hqC⟩).mp hq
      simpa [hqx]
    · intro hq
      have hqx : q = x := by simpa using hq
      subst q
      exact (h ⟨x, hx⟩).mpr rfl
  · intro h q
    subst s
    simp

/-- Internal quantification likewise characterizes an unordered pair. -/
theorem internal_forall_pair_iff {s x y : ZFSet.{u}}
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hs : s ∈ C) (hx : x ∈ C) (hy : y ∈ C) :
    (∀ q : C, q.1 ∈ s ↔ q.1 = x ∨ q.1 = y) ↔
      s = ({x, y} : ZFSet.{u}) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro q
    constructor
    · intro hq
      have hqC := htrans hs hq
      simpa using (h ⟨q, hqC⟩).mp hq
    · intro hq
      have hxy : q = x ∨ q = y := by simpa using hq
      obtain hqx | hqy := hxy
      · have hqC : q ∈ C := hqx ▸ hx
        exact (h ⟨q, hqC⟩).mpr (Or.inl hqx)
      · have hqC : q ∈ C := hqy ▸ hy
        exact (h ⟨q, hqC⟩).mpr (Or.inr hqy)
  · intro h q
    subst s
    simp

/-- On a transitive pair-closed carrier, `isKPair` has exactly the intended
`ZFSet.pair` semantics. -/
theorem realize_isKPair_of_mem (z x y : Term α n)
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (hz : (z.realize (Sum.elim v xs)).1 ∈ C)
    (hx : (x.realize (Sum.elim v xs)).1 ∈ C)
    (hy : (y.realize (Sum.elim v xs)).1 ∈ C) :
    (isKPair z x y).Realize v xs ↔
      (z.realize (Sum.elim v xs)).1 =
        ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  have hsing : ({(x.realize (Sum.elim v xs)).1} : ZFSet.{u}) ∈ C := by
    simpa using hpair hx hx
  have hp : ZFSet.pair (x.realize (Sum.elim v xs)).1
      (y.realize (Sum.elim v xs)).1 ∈ C := hpair hsing (hpair hx hy)
  constructor
  · intro h
    rw [realize_isKPair] at h
    apply ZFSet.ext
    intro s
    constructor
    · intro hsZ
      have hsC := htrans hz hsZ
      obtain hsing | hpr := (h ⟨s, hsC⟩).mp hsZ
      · rw [ZFSet.pair, ZFSet.mem_pair]
        exact Or.inl ((internal_forall_singleton_iff htrans hsC hx).mp hsing)
      · rw [ZFSet.pair, ZFSet.mem_pair]
        exact Or.inr ((internal_forall_pair_iff htrans hsC hx hy).mp hpr)
    · intro hs
      have hsC := htrans hp hs
      apply (h ⟨s, hsC⟩).mpr
      rw [ZFSet.pair, ZFSet.mem_pair] at hs
      obtain hsing | hpr := hs
      · exact Or.inl ((internal_forall_singleton_iff htrans hsC hx).mpr hsing)
      · exact Or.inr ((internal_forall_pair_iff htrans hsC hx hy).mpr hpr)
  · intro heq
    rw [realize_isKPair]
    intro s
    rw [heq]
    constructor
    · intro hs
      rw [ZFSet.pair, ZFSet.mem_pair] at hs
      obtain hsing | hpr := hs
      · exact Or.inl ((internal_forall_singleton_iff htrans s.2 hx).mpr hsing)
      · exact Or.inr ((internal_forall_pair_iff htrans s.2 hx hy).mpr hpr)
    · intro hs
      rw [ZFSet.pair, ZFSet.mem_pair]
      obtain hsing | hpr := hs
      · exact Or.inl ((internal_forall_singleton_iff htrans s.2 hx).mp hsing)
      · exact Or.inr ((internal_forall_pair_iff htrans s.2 hx hy).mp hpr)

/-- Since the language has no function symbols, every term realizes to a
member of the carrier subtype.  The side conditions above are therefore
automatic for every term in this language. -/
theorem realize_isKPair_carrier (z x y : Term α n)
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C) :
    (isKPair z x y).Realize v xs ↔
      (z.realize (Sum.elim v xs)).1 =
        ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 :=
  realize_isKPair_of_mem z x y htrans hpair
    (z.realize (Sum.elim v xs)).2 (x.realize (Sum.elim v xs)).2
    (y.realize (Sum.elim v xs)).2

end Semantics

/-- Parameters for the inverse graph are `f, a, b`.  The body says
`z = ⟨y,x⟩`, `y ∈ b`, `x ∈ a`, and `⟨x,y⟩ ∈ f`. -/
def inverseBody : setLanguage.BoundedFormula (Fin 3) 4 :=
  isKPair (bvar 0) (bvar 1) (bvar 2) ⊓
    (mem (bvar 1) (param 2) ⊓
      (mem (bvar 2) (param 1) ⊓
        (isKPair (bvar 3) (bvar 2) (bvar 1) ⊓
          mem (bvar 3) (param 0))))

def inversePredicate : setLanguage.BoundedFormula (Fin 3) 1 :=
  inverseBody.ex.ex.ex

/-- Parameters for composition are `f, g, a, c`.  The body says
`z = ⟨x,z'⟩`, `x ∈ a`, `z' ∈ c`, and there are `y,p,q` with
`p = ⟨x,y⟩ ∈ f` and `q = ⟨y,z'⟩ ∈ g`. -/
def compBody : setLanguage.BoundedFormula (Fin 4) 6 :=
  isKPair (bvar 0) (bvar 1) (bvar 2) ⊓
    (mem (bvar 1) (param 2) ⊓
      (mem (bvar 2) (param 3) ⊓
        (isKPair (bvar 4) (bvar 1) (bvar 3) ⊓
          (mem (bvar 4) (param 0) ⊓
            (isKPair (bvar 5) (bvar 3) (bvar 2) ⊓
              mem (bvar 5) (param 1))))))

def compPredicate : setLanguage.BoundedFormula (Fin 4) 1 :=
  compBody.ex.ex.ex.ex.ex

section PredicateSemantics

variable {C : Set ZFSet.{u}}

theorem unaryRealize_inversePredicate
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 3 → C) (z : C) :
    UnaryRealize C inversePredicate params z ↔
      ∃ y : C, ∃ x : C, ∃ p : C,
        z.1 = ZFSet.pair y.1 x.1 ∧ y.1 ∈ (params 2).1 ∧ x.1 ∈ (params 1).1 ∧
          p.1 = ZFSet.pair x.1 y.1 ∧ p.1 ∈ (params 0).1 := by
  let _ := carrierStructure C
  change (inversePredicate.Realize params ![z] ↔ _)
  simp [inversePredicate, inverseBody, FirstOrder.Language.BoundedFormula.realize_ex,
    realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair)]

theorem unaryRealize_compPredicate
    (htrans : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ a → b ∈ C)
    (hpair : ∀ {a b : ZFSet.{u}}, a ∈ C → b ∈ C → ({a, b} : ZFSet.{u}) ∈ C)
    (params : Fin 4 → C) (z : C) :
    UnaryRealize C compPredicate params z ↔
      ∃ x : C, ∃ z' : C, ∃ y : C, ∃ p : C, ∃ q : C,
        z.1 = ZFSet.pair x.1 z'.1 ∧ x.1 ∈ (params 2).1 ∧ z'.1 ∈ (params 3).1 ∧
          p.1 = ZFSet.pair x.1 y.1 ∧ p.1 ∈ (params 0).1 ∧
            q.1 = ZFSet.pair y.1 z'.1 ∧ q.1 ∈ (params 1).1 := by
  let _ := carrierStructure C
  change (compPredicate.Realize params ![z] ↔ _)
  simp [compPredicate, compBody, FirstOrder.Language.BoundedFormula.realize_ex,
    realize_isKPair_carrier (C := C) (htrans := htrans) (hpair := hpair)]

end PredicateSemantics

end SetFormula

/-- Binary union is internal from pairing and union. -/
theorem union_mem' (M : ZFCTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : (a ∪ b) ∈ M.carrier := by
  have h := M.union_mem (M.pair_mem ha hb)
  simpa using h

/-- The second relativized power set, with its proof of internality. -/
noncomputable def doubleInternalPowerset (M : ZFCTransModel.{u}) (a : ZFSet.{u})
    (ha : a ∈ M.carrier) : ZFSet.{u} :=
  internalPowerset M (internalPowerset M a ha) (internalPowerset_mem M ha)

theorem doubleInternalPowerset_mem (M : ZFCTransModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : doubleInternalPowerset M a ha ∈ M.carrier :=
  internalPowerset_mem M (internalPowerset_mem M ha)

/-- Ordered pairs of elements of `a` lie in the second *relativized* power set. -/
theorem pair_mem_doubleInternalPowerset (M : ZFCTransModel.{u}) {a x y : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hx : x ∈ a) (hy : y ∈ a) :
    ZFSet.pair x y ∈ doubleInternalPowerset M a ha := by
  have hxM := M.transitive ha hx
  have hyM := M.transitive ha hy
  have hsingM : ({x} : ZFSet.{u}) ∈ M.carrier := by
    simpa using M.pair_mem hxM hxM
  have hprM : ({x, y} : ZFSet.{u}) ∈ M.carrier := M.pair_mem hxM hyM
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
  have hsingP : ({x} : ZFSet.{u}) ∈ internalPowerset M a ha :=
    (mem_internalPowerset M ha).mpr ⟨hsingM, hsingSub⟩
  have hprP : ({x, y} : ZFSet.{u}) ∈ internalPowerset M a ha :=
    (mem_internalPowerset M ha).mpr ⟨hprM, hprSub⟩
  have hpM : ZFSet.pair x y ∈ M.carrier := by
    change ({{x}, {x, y}} : ZFSet.{u}) ∈ M.carrier
    exact M.pair_mem hsingM hprM
  apply (mem_internalPowerset M (internalPowerset_mem M ha)).mpr
  refine ⟨hpM, ?_⟩
  intro z hz
  have hz' : z = ({x} : ZFSet.{u}) ∨ z = ({x, y} : ZFSet.{u}) := by
    simpa [ZFSet.pair] using hz
  obtain rfl | rfl := hz'
  · exact hsingP
  · exact hprP

/-- A canonical internal bound for `a × c` and hence for its subgraphs. -/
noncomputable def pairBound (M : ZFCTransModel.{u}) (a c : ZFSet.{u})
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) : ZFSet.{u} :=
  doubleInternalPowerset M (a ∪ c) (union_mem' M ha hc)

theorem pairBound_mem (M : ZFCTransModel.{u}) {a c : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) : pairBound M a c ha hc ∈ M.carrier :=
  doubleInternalPowerset_mem M (union_mem' M ha hc)

theorem pair_mem_pairBound (M : ZFCTransModel.{u}) {a c x y : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) (hx : x ∈ a) (hy : y ∈ c) :
    ZFSet.pair x y ∈ pairBound M a c ha hc := by
  apply pair_mem_doubleInternalPowerset M (union_mem' M ha hc)
  · exact ZFSet.mem_union.mpr (Or.inl hx)
  · exact ZFSet.mem_union.mpr (Or.inr hy)

/-- The relation reversing every ordered pair in `f`, bounded by `b × a`. -/
def inverseGraph (f a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun y x => ZFSet.pair x y ∈ f) b a

/-- Composition of graphs `f : a → b` and `g : b → c`, bounded by `a × c`. -/
def compGraph (f g a c : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x z => ∃ y : ZFSet.{u},
    ZFSet.pair x y ∈ f ∧ ZFSet.pair y z ∈ g) a c

@[simp] theorem mem_inverseGraph {f a b y x : ZFSet.{u}} :
    ZFSet.pair y x ∈ inverseGraph f a b ↔
      y ∈ b ∧ x ∈ a ∧ ZFSet.pair x y ∈ f := by
  rw [inverseGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨y', hy', x', hx', hp, hxy⟩
    rw [ZFSet.pair_inj] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨hy', hx', hxy⟩
  · rintro ⟨hy, hx, hxy⟩
    exact ⟨y, hy, x, hx, rfl, hxy⟩

@[simp] theorem mem_compGraph {f g a c x z : ZFSet.{u}} :
    ZFSet.pair x z ∈ compGraph f g a c ↔
      x ∈ a ∧ z ∈ c ∧ ∃ y : ZFSet.{u},
        ZFSet.pair x y ∈ f ∧ ZFSet.pair y z ∈ g := by
  rw [compGraph, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, z', hz, hp, y, hxy, hyz⟩
    rw [ZFSet.pair_inj] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨hx, hz, y, hxy, hyz⟩
  · rintro ⟨hx, hz, y, hxy, hyz⟩
    exact ⟨x, hx, z, hz, rfl, y, hxy, hyz⟩

/-- Formula-internal separation proves closure under inverse graphs. -/
theorem inverseGraph_mem (M : ZFCTransModel.{u}) {f a b : ZFSet.{u}}
    (hf : f ∈ M.carrier) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    inverseGraph f a b ∈ M.carrier := by
  let params : Fin 3 → M.carrier := ![⟨f, hf⟩, ⟨a, ha⟩, ⟨b, hb⟩]
  obtain ⟨s, hsM, hs⟩ := M.sep_mem SetFormula.inversePredicate params
    (pairBound_mem M hb ha)
  have heq : s = inverseGraph f a b := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hzS
      have hzM := M.transitive hsM hzS
      obtain ⟨_hzB, hform⟩ := (hs ⟨z, hzM⟩).mp hzS
      rw [SetFormula.unaryRealize_inversePredicate M.transitive M.pair_mem] at hform
      simp only [params, Matrix.cons_val_zero] at hform
      obtain ⟨y, x, p, hzpair, hyb, hxa, hp, hpf⟩ := hform
      rw [inverseGraph, ZFSet.mem_pairSep]
      refine ⟨y.1, hyb, x.1, hxa, hzpair, ?_⟩
      rwa [← hp]
    · intro hz
      rw [inverseGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨y, hyb, x, hxa, rfl, hxy⟩ := hz
      have hzB : ZFSet.pair y x ∈ pairBound M b a hb ha :=
        pair_mem_pairBound M hb ha hyb hxa
      have hzM := M.transitive (pairBound_mem M hb ha) hzB
      apply (hs ⟨ZFSet.pair y x, hzM⟩).mpr
      refine ⟨hzB, ?_⟩
      rw [SetFormula.unaryRealize_inversePredicate M.transitive M.pair_mem]
      have hyM := M.transitive hb hyb
      have hxM := M.transitive ha hxa
      have hpM : ZFSet.pair x y ∈ M.carrier :=
        M.transitive (pairBound_mem M ha hb) (pair_mem_pairBound M ha hb hxa hyb)
      refine ⟨⟨y, hyM⟩, ⟨x, hxM⟩, ⟨ZFSet.pair x y, hpM⟩, rfl, hyb, hxa, rfl, ?_⟩
      simpa [params] using hxy
  rw [← heq]
  exact hsM

/-- Formula-internal separation also proves closure under composition of graphs. -/
theorem compGraph_mem (M : ZFCTransModel.{u}) {f g a c : ZFSet.{u}}
    (hf : f ∈ M.carrier) (hg : g ∈ M.carrier)
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) :
    compGraph f g a c ∈ M.carrier := by
  let params : Fin 4 → M.carrier := ![⟨f, hf⟩, ⟨g, hg⟩, ⟨a, ha⟩, ⟨c, hc⟩]
  obtain ⟨s, hsM, hs⟩ := M.sep_mem SetFormula.compPredicate params
    (pairBound_mem M ha hc)
  have heq : s = compGraph f g a c := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hzS
      have hzM := M.transitive hsM hzS
      obtain ⟨_hzB, hform⟩ := (hs ⟨z, hzM⟩).mp hzS
      rw [SetFormula.unaryRealize_compPredicate M.transitive M.pair_mem] at hform
      simp only [params, Matrix.cons_val_zero] at hform
      obtain ⟨x, z', y, p, q, hzpair, hxa, hzc, hp, hpf, hq, hqg⟩ := hform
      rw [compGraph, ZFSet.mem_pairSep]
      refine ⟨x.1, hxa, z'.1, hzc, hzpair, y.1, ?_, ?_⟩
      · rwa [← hp]
      · rwa [← hq]
    · intro hz
      rw [compGraph, ZFSet.mem_pairSep] at hz
      obtain ⟨x, hxa, z', hzc, rfl, y, hxy, hyz⟩ := hz
      have hzB : ZFSet.pair x z' ∈ pairBound M a c ha hc :=
        pair_mem_pairBound M ha hc hxa hzc
      have hzM := M.transitive (pairBound_mem M ha hc) hzB
      apply (hs ⟨ZFSet.pair x z', hzM⟩).mpr
      refine ⟨hzB, ?_⟩
      rw [SetFormula.unaryRealize_compPredicate M.transitive M.pair_mem]
      have hxM := M.transitive ha hxa
      have hz'M := M.transitive hc hzc
      have hyM := (mem_carrier_of_pair_mem hf hxy).2
      have hpM : ZFSet.pair x y ∈ M.carrier := M.transitive hf hxy
      have hqM : ZFSet.pair y z' ∈ M.carrier := M.transitive hg hyz
      refine ⟨⟨x, hxM⟩, ⟨z', hz'M⟩, ⟨y, hyM⟩, ⟨ZFSet.pair x y, hpM⟩,
        ⟨ZFSet.pair y z', hqM⟩, rfl, hxa, hzc, rfl, hxy, rfl, ?_⟩
      simpa [params] using hyz
  rw [← heq]
  exact hsM

/-- Inverse of an internal bijection.  Internality of the inverse graph is
proved by `inverseGraph_mem`, not assumed as a closure hypothesis. -/
theorem IsInternalBij.inverse {M : ZFCTransModel.{u}} {f a b : ZFSet.{u}}
    (hf : IsInternalBij M f a b) (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    IsInternalBij M (inverseGraph f a b) b a := by
  have hmem := inverseGraph_mem M hf.isInternalMap.1 ha hb
  refine ⟨⟨⟨hmem, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    rw [inverseGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨y, hy, x, hx, rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hy, hx⟩
  · intro y hy
    obtain ⟨x, hxa, hxy⟩ := hf.2 y hy
    refine ⟨x, mem_inverseGraph.mpr ⟨hy, hxa, hxy⟩, ?_⟩
    intro x' hx'
    have hx'a := (mem_inverseGraph.mp hx').2.1
    have hxy' := (mem_inverseGraph.mp hx').2.2
    exact hf.1.2 x' hx'a x hxa y hxy' hxy
  · intro y₁ _hy₁ y₂ _hy₂ x h₁ h₂
    exact hf.isInternalMap.value_unique
      (mem_inverseGraph.mp h₁).2.2 (mem_inverseGraph.mp h₂).2.2
  · intro x hxa
    obtain ⟨y, hxy, _⟩ := hf.isInternalMap.2.2 x hxa
    have hyb := hf.isInternalMap.mem_cod hxy
    exact ⟨y, hyb, mem_inverseGraph.mpr ⟨hyb, hxa, hxy⟩⟩

/-- Symmetry of existence of an internal bijection. -/
theorem InternalBij.symm {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (h : InternalBij M a b) : InternalBij M b a := by
  obtain ⟨f, hf⟩ := h
  exact ⟨inverseGraph f a b, hf.inverse ha hb⟩

/-- Composition of internal injections, with the composite graph constructed by
formula-internal separation. -/
theorem IsInternalInj.comp {M : ZFCTransModel.{u}} {f g a b c : ZFSet.{u}}
    (hf : IsInternalInj M f a b) (hg : IsInternalInj M g b c)
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) :
    IsInternalInj M (compGraph f g a c) a c := by
  have hmem := compGraph_mem M hf.isInternalMap.1 hg.isInternalMap.1 ha hc
  refine ⟨⟨hmem, ?_, ?_⟩, ?_⟩
  · intro z hz
    rw [compGraph, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, z', hz', rfl, _⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hz'⟩
  · intro x hxa
    obtain ⟨y, hxy, huniq⟩ := hf.isInternalMap.2.2 x hxa
    have hyb := hf.isInternalMap.mem_cod hxy
    obtain ⟨z, hyz, huniq'⟩ := hg.isInternalMap.2.2 y hyb
    have hzc := hg.isInternalMap.mem_cod hyz
    refine ⟨z, mem_compGraph.mpr ⟨hxa, hzc, y, hxy, hyz⟩, ?_⟩
    intro z' hz'
    obtain ⟨_, _, y', hxy', hy'z'⟩ := mem_compGraph.mp hz'
    have hy'eq : y' = y := huniq y' hxy'
    subst y'
    exact huniq' z' hy'z'
  · intro x₁ hx₁ x₂ hx₂ z h₁ h₂
    obtain ⟨_, _, y₁, hx₁y₁, hy₁z⟩ := mem_compGraph.mp h₁
    obtain ⟨_, _, y₂, hx₂y₂, hy₂z⟩ := mem_compGraph.mp h₂
    have hy₁b := hf.isInternalMap.mem_cod hx₁y₁
    have hy₂b := hf.isInternalMap.mem_cod hx₂y₂
    have hyeq : y₁ = y₂ := hg.2 y₁ hy₁b y₂ hy₂b z hy₁z hy₂z
    subst y₂
    exact hf.2 x₁ hx₁ x₂ hx₂ y₁ hx₁y₁ hx₂y₂

/-- Transitivity of existence of internal injections. -/
theorem InternalInj.trans {M : ZFCTransModel.{u}} {a b c : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier)
    (hab : InternalInj M a b) (hbc : InternalInj M b c) : InternalInj M a c := by
  obtain ⟨f, hf⟩ := hab
  obtain ⟨g, hg⟩ := hbc
  exact ⟨compGraph f g a c, hf.comp hg ha hc⟩

/-- Composition of internal bijections. -/
theorem IsInternalBij.comp {M : ZFCTransModel.{u}} {f g a b c : ZFSet.{u}}
    (hf : IsInternalBij M f a b) (hg : IsInternalBij M g b c)
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) :
    IsInternalBij M (compGraph f g a c) a c := by
  refine ⟨hf.isInternalInj.comp hg.isInternalInj ha hc, ?_⟩
  intro z hzc
  obtain ⟨y, hyb, hyz⟩ := hg.2 z hzc
  obtain ⟨x, hxa, hxy⟩ := hf.2 y hyb
  exact ⟨x, hxa, mem_compGraph.mpr ⟨hxa, hzc, y, hxy, hyz⟩⟩

/-- Transitivity of existence of internal bijections. -/
theorem InternalBij.trans {M : ZFCTransModel.{u}} {a b c : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier)
    (hab : InternalBij M a b) (hbc : InternalBij M b c) : InternalBij M a c := by
  obtain ⟨f, hf⟩ := hab
  obtain ⟨g, hg⟩ := hbc
  exact ⟨compGraph f g a c, hf.comp hg ha hc⟩

/-- The graph-level obstruction used for large-continuum forcing.  Its only
set-theoretic inputs are internal injections; graph composition is discharged
by the model itself. -/
theorem not_internalBij_of_large {M : ZFCTransModel.{u}} {P w₁ w₂ : ZFSet.{u}}
    (hw₂ : w₂ ∈ M.carrier) (hw₁ : w₁ ∈ M.carrier)
    (hlarge : InternalInj M w₂ P) (hpres : ¬ InternalInj M w₂ w₁) :
    ¬ InternalBij M P w₁ := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hf⟩ := hlarge
  apply hpres
  exact ⟨compGraph f g w₂ w₁, hf.comp hg.isInternalInj hw₂ hw₁⟩

end ZFCForcingHL

namespace ZFCForcingHL

universe u

/-- The root internal-injection predicate is definitionally the graph version
on `M.carrier`. -/
theorem internalInj_toCHGraphs {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (h : InternalInj M a b) : CHGraphs.InternalInj M.carrier a b := h

/-- The converse direction of the preceding definitional identification. -/
theorem internalInj_fromCHGraphs {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (h : CHGraphs.InternalInj M.carrier a b) : InternalInj M a b := h

/-- Internal bijections agree once the raw graph surjectivity is equipped with
its (provable) domain-witness clause. -/
theorem internalBij_toCHGraphs {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (h : InternalBij M a b) : CHGraphs.InternalBij M.carrier a b := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, CHGraphs.bij_iff_surj_with_domain.mpr hf⟩

/-- Convert a graph bijection back to the root internal-bijection predicate. -/
theorem internalBij_fromCHGraphs {M : ZFCTransModel.{u}} {a b : ZFSet.{u}}
    (h : CHGraphs.InternalBij M.carrier a b) : InternalBij M a b := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, CHGraphs.bij_iff_surj_with_domain.mp hf⟩

/-- Acceptance-shaped Cohen separation for the actual `CH_internal`: a large
internal continuum and preservation against `w₂ ↪ w₁` rule out every internal
`ω₁` witness.  Formula-internal graph composition needs only `w₂,w₁ ∈ N`;
there is no global composition-closure premise. -/
theorem not_CH_internal_of_large {N : ZFCTransModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (hw₂ : w₂ ∈ N.carrier) (hw₁ : IsInternalOmega1 N w₁)
    (hlarge : InternalInj N w₂ (powersetOmegaObj N))
    (hpres : ¬ InternalInj N w₂ w₁) : ¬ CH_internal N := by
  rintro ⟨w, hw, hch⟩
  have heq : w = w₁ := internalOmega1_unique hw hw₁
  subst w
  exact not_internalBij_of_large hw₂ hw₁.ordinal.1 hlarge hpres hch

/-- The same negative bridge with an explicit internal second-successor
cardinal certificate. -/
theorem not_CH_internal_of_preserved_omega2 {N : ZFCTransModel.{u}}
    {w₁ w₂ : ZFSet.{u}} (hw₁ : IsInternalOmega1 N w₁)
    (h₂ : CHGraphs.IsInternalSuccessorCardinal N.carrier w₁ w₂)
    (hlarge : InternalInj N w₂ (powersetOmegaObj N)) : ¬ CH_internal N :=
  not_CH_internal_of_large h₂.ordinal.1 hw₁ hlarge h₂.not_inj

/-- Positive Lévy transport for actual `CH_internal`.  No-new-reals identifies
the extension and ground continua; formula-internal separation supplies the
inverse graph because both `w` and the ground continuum are internal.  Thus no
global `InverseClosed` premise is needed. -/
theorem ch_internal_of_noAddsReal_collapse {M N : ZFCTransModel.{u}}
    {w : ZFSet.{u}} (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N)
    (hw : IsInternalOmega1 N w)
    (hcollapse : InternalBij N w (powersetOmegaObj M)) : CH_internal N := by
  refine ⟨w, hw, ?_⟩
  obtain ⟨f, hf⟩ := internalBij_toCHGraphs hcollapse
  apply internalBij_fromCHGraphs
  change CHGraphs.InternalBij N.carrier (powersetOmegaObj N) w
  rw [powersetOmegaObj_eq_of_noAddsReal hsub hno]
  refine ⟨CHGraphs.inverseGraph f w (powersetOmegaObj M), ?_⟩
  refine ⟨⟨⟨?_, CHGraphs.isFunc_inverseGraph hf.1.1.2 hf.1.2 hf.2⟩,
    CHGraphs.graphInjective_inverseGraph hf.1.1.2⟩,
    CHGraphs.graphSurjective_inverseGraph hf.1.1.2⟩
  simpa only [inverseGraph, CHGraphs.inverseGraph] using
    (inverseGraph_mem N hf.1.1.1 hw.ordinal.1
      (hsub (powersetOmegaObj_mem M)))

end ZFCForcingHL


namespace ZFCForcingHL

universe u

/-- Cohen has no generic filter over the full ambient model: its Cohen real
would already be a ground real, contradicting the disagreement lemma. -/
theorem no_cohen_generic_full :
    ¬ ∃ G : Set ZFSet.{u}, IsMGenericFilter
      (cohenForcingPoset fullZFCTransModel.{u}
        cohenCondSet_mem_full cohenLeGraph_mem_full) G := by
  rintro ⟨G, hG⟩
  obtain ⟨n, hn⟩ := cohenReal_ne_of_ground hG cohenDisagreementDefinable_full
    (mem_fullZFCTransModel (boolReal (cohenReal G)))
  exact hn rfl

/-- Truth/Definability does not provide generic filters: the interface is
inhabited on full Cohen forcing although no generic filter exists. -/
theorem cohenForcingTheoremHolds_full :
    ForcingTheoremHolds (cohenForcingPoset fullZFCTransModel.{u}
      cohenCondSet_mem_full cohenLeGraph_mem_full) := by
  apply forcingTheoremHolds_of_noGeneric _ no_cohen_generic_full
  intro k n φ π xs _ _
  exact mem_fullZFCTransModel _

end ZFCForcingHL

namespace ZFCForcingHL

universe u

/-- Uncountability and the explicit infinite injection imply `w ≠ ω`. -/
theorem IsInternalOmega1.ne_omega {M : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) : w ≠ ZFSet.omega := by
  intro h
  subst w
  exact hw.uncountable hw.injection

/-- The predecessor clause yields the usual global minimality statement:
`w` is contained in every uncountable internal ordinal. -/
theorem IsInternalOmega1.subset_of_uncountable {M : ZFCTransModel.{u}}
    {w y : ZFSet.{u}} (hw : IsInternalOmega1 M w)
    (hy : IsInternalOrdinal M y) (hyunc : ¬ InternalInj M y ZFSet.omega) : w ⊆ y := by
  by_contra hnsub
  have hyw : y ∈ w :=
    (ZFSet.IsOrdinal.not_subset_iff_mem hw.ordinal.2 hy.2).mp hnsub
  exact hyunc (hw.predecessors_countable y hy hyw)

/-- Internal `ω₂`, relative to a designated internal `ω₁`.  The `not_inj`
field is exactly the preservation statement used in the large-continuum
argument, while `predecessors` expresses minimality of the next cardinal. -/
structure IsInternalOmega2 (M : ZFCTransModel.{u}) (w₁ w₂ : ZFSet.{u}) : Prop where
  omega1 : IsInternalOmega1 M w₁
  ordinal : IsInternalOrdinal M w₂
  gt : w₁ ∈ w₂
  not_inj : ¬ InternalInj M w₂ w₁
  predecessors : ∀ y : ZFSet.{u}, IsInternalOrdinal M y → y ∈ w₂ →
    InternalInj M y w₁

/-- Internal `ω₂` is unique for a fixed internal `ω₁`. -/
theorem internalOmega2_unique {M : ZFCTransModel.{u}} {w₁ w₂ v₂ : ZFSet.{u}}
    (h₂ : IsInternalOmega2 M w₁ w₂) (hv₂ : IsInternalOmega2 M w₁ v₂) : w₂ = v₂ := by
  obtain hmem | heq | hmem := ZFSet.IsOrdinal.mem_trichotomous
    h₂.ordinal.2 hv₂.ordinal.2
  · exact False.elim (h₂.not_inj (hv₂.predecessors w₂ h₂.ordinal hmem))
  · exact heq
  · exact False.elim (hv₂.not_inj (h₂.predecessors v₂ hv₂.ordinal hmem))

/-- Conditional Cohen acceptance theorem using actual internal `ω₁` and
`ω₂`.  No global graph-closure premise remains: composition is discharged by
formula-internal separation. -/
theorem not_CH_internal_of_cohen_certificate {N : ZFCTransModel.{u}}
    {w₁ w₂ : ZFSet.{u}} (h₂ : IsInternalOmega2 N w₁ w₂)
    (hlarge : InternalInj N w₂ (powersetOmegaObj N)) : ¬ CH_internal N :=
  not_CH_internal_of_large h₂.ordinal.1 h₂.omega1 hlarge h₂.not_inj

/-- Conditional Lévy acceptance theorem using the actual collapse bijection.
Formula-internal separation supplies its inverse, so no extra closure field is
needed. -/
theorem CH_internal_of_levy_certificate {M N : ZFCTransModel.{u}} {w : ZFSet.{u}}
    (hsub : M.carrier ⊆ N.carrier) (hno : ¬ AddsReal M N)
    (hw : IsInternalOmega1 N w)
    (hcollapse : InternalBij N w (powersetOmegaObj M)) : CH_internal N :=
  ch_internal_of_noAddsReal_collapse hsub hno hw hcollapse

end ZFCForcingHL

namespace ZFCForcingHL

universe u

namespace PNameGenericExtension

variable {M : ZFCTransModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- A new real of the name extension is exactly an internal subset of `ω`
absent from the ground model. -/
theorem addsReal_toModel_iff (E : PNameGenericExtension ℙ G) :
    AddsReal M E.toZFCTransModel ↔ ∃ r : ZFSet.{u},
      r ∈ mgCarrier ℙ G ∧ r ⊆ ZFSet.omega ∧ r ∉ M.carrier :=
  addsReal_iff

/-- The Cohen combinatorial witness yields `AddsReal`; Truth and Definability
are not silently treated as that witness. -/
theorem addsReal_of_new_real (E : PNameGenericExtension ℙ G) {r : ZFSet.{u}}
    (hrG : r ∈ mgCarrier ℙ G) (hrω : r ⊆ ZFSet.omega) (hrM : r ∉ M.carrier) :
    AddsReal M E.toZFCTransModel :=
  E.addsReal_toModel_iff.mpr ⟨r, hrG, hrω, hrM⟩

/-- Strictness follows from the new real, not from a stored strictness field. -/
theorem ne_of_new_real (E : PNameGenericExtension ℙ G) {r : ZFSet.{u}}
    (hrG : r ∈ mgCarrier ℙ G) (hrω : r ⊆ ZFSet.omega) (hrM : r ∉ M.carrier) :
    E.toZFCTransModel ≠ M :=
  ne_of_addsReal (E.addsReal_of_new_real hrG hrω hrM)

end PNameGenericExtension

/-- The trivial generic extension over the full ambient model is an explicit
positive inhabitant of the packaged extension data. -/
theorem trivialFullPNameGenericExtension :
    PNameGenericExtension (trivialPoset fullZFCTransModel.{u})
      ({ZFSet.omega} : Set ZFSet.{u}) :=
  fullPNameGenericExtension _ (trivialPoset_generic fullZFCTransModel)

/-- Generic-extension data alone cannot imply strictness: this inhabited
example cannot add a real over the full ground model. -/
theorem not_addsReal_trivialFull :
    ¬ AddsReal fullZFCTransModel
      trivialFullPNameGenericExtension.toZFCTransModel := by
  intro h
  obtain ⟨r, _hrG, _hrω, hrM⟩ :=
    trivialFullPNameGenericExtension.addsReal_toModel_iff.mp h
  exact hrM (mem_fullZFCTransModel r)

/-- Genuine packaged forcing extensions of transitive ZFC carriers. -/
def ForcingExtends (M N : ZFCTransModel.{u}) : Prop :=
  ∃ (ℙ : ForcingPoset M) (G : Set ZFSet.{u})
    (E : PNameGenericExtension ℙ G), N = E.toZFCTransModel

/-- Every such forcing extension includes the ground carrier. -/
theorem ForcingExtends.carrier_subset {M N : ZFCTransModel.{u}}
    (h : ForcingExtends M N) : M.carrier ⊆ N.carrier := by
  obtain ⟨ℙ, G, E, rfl⟩ := h
  exact E.ext_toModel

/-- Acceptance-shaped packaging: an explicitly supplied new-real witness gives
an actual forcing extension which adds a real and is not the ground model. -/
theorem exists_forcingExtends_addsReal_of_new_real {M : ZFCTransModel.{u}}
    {ℙ : ForcingPoset M} {G : Set ZFSet.{u}} (E : PNameGenericExtension ℙ G)
    (hnew : ∃ r : ZFSet.{u},
      r ∈ mgCarrier ℙ G ∧ r ⊆ ZFSet.omega ∧ r ∉ M.carrier) :
    ∃ N : ZFCTransModel.{u},
      ForcingExtends M N ∧ AddsReal M N ∧ N ≠ M := by
  obtain ⟨r, hrG, hrω, hrM⟩ := hnew
  exact ⟨E.toZFCTransModel, ⟨ℙ, G, E, rfl⟩,
    E.addsReal_of_new_real hrG hrω hrM, E.ne_of_new_real hrG hrω hrM⟩

end ZFCForcingHL

namespace ZFCForcingHL

universe u

/-- Cohen's new real, packaged using the genuine forcing-extension relation. -/
theorem cohen_forcingExtends_addsReal_and_ne {M : ZFCTransModel.{u}}
    {hP : CohenCondSet.{u} ∈ M.carrier} {hGraph : cohenLeGraph.{u} ∈ M.carrier}
    {G : Set ZFSet.{u}}
    (E : PNameGenericExtension (cohenForcingPoset M hP hGraph) G)
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier) :
    ∃ N : ZFCTransModel.{u},
      ForcingExtends M N ∧ AddsReal M N ∧ N ≠ M :=
  exists_forcingExtends_addsReal_of_new_real E
    (cohen_new_real_mgCarrier E.generic hDef hName)

/-- Countable-ground existential form with only the remaining definability
and model-closure constructors made explicit. -/
theorem exists_cohen_forcingExtends_of_countable {M : ZFCTransModel.{u}}
    (hM : M.carrier.Countable) (hP : CohenCondSet.{u} ∈ M.carrier)
    (hGraph : cohenLeGraph.{u} ∈ M.carrier)
    (hDef : CohenDisagreementDefinable M)
    (hName : cohenRealName (cohenForcingPoset M hP hGraph) ∈ M.carrier)
    (hE : ∀ G : Set ZFSet.{u},
      IsMGenericFilter (cohenForcingPoset M hP hGraph) G →
      PNameGenericExtension (cohenForcingPoset M hP hGraph) G) :
    ∃ N : ZFCTransModel.{u},
      ForcingExtends M N ∧ AddsReal M N ∧ N ≠ M := by
  obtain ⟨G, E, hAdd, hNe⟩ := exists_cohen_acceptance_toModel
    hM hP hGraph hDef hName hE
  exact ⟨E.toZFCTransModel, ⟨cohenForcingPoset M hP hGraph, G, E, rfl⟩, hAdd, hNe⟩

end ZFCForcingHL
