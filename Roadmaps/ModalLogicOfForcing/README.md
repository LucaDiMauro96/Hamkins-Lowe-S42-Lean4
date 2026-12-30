# Roadmap: the modal logic of forcing

**Summary.** The modal system $\mathsf{S4.2}$ extends classical propositional logic with
a box and its dual diamond. The Hilbert calculus has tautologies, distribution,
necessitation, $T$, $4$ and the Geach scheme
$\Diamond\Box\varphi\Rightarrow\Box\Diamond\varphi$. Kripke semantics evaluates a box at
every accessible world; forcing semantics evaluates it at every generic extension. A
countable transitive model (CTM) of $\mathsf{ZFC}$ supplies the models in which these
two readings meet.

This roadmap builds first-order sentence valuations on the forcing cone above a root
$r$. Each propositional atom is assigned a sentence in the membership language, not an
arbitrary metatheoretic predicate. At every CTM $r$ realizing a genuine closed $V=L$
sentence, the principal theorem is the rooted Hamkins–Löwe equivalence
$$\mathsf{S4.2}\vdash\varphi\quad\Longleftrightarrow\quad
\operatorname{CTMForcingValidAt}(r,\varphi).$$
Validity ranges over every first-order sentence valuation, with each box evaluated on
the current node's forcing successors. The root and its $V=L$ realization are inputs; no
root-existence or consistency theorem is asserted.

The construction contains six principal ingredients:

- global canonicalization and finite rooted filtration, followed by intrinsic
  baled-pre-tree unraveling and finite independent-control simulation;
- relativized transitive $\mathsf{ZFC}$ models, names, the forcing theorem,
  $\mathsf{ZFC}$ closure of $M[G]$, and general two-step iteration $\mathbb
  P*\dot{\mathbb Q}$;
- syntactic box soundness and the sentence-modal $.2$ law, contrasted with Woodin
  non-amalgamation and failure of unrestricted external validity;
- internal Gödel–Tarski satisfaction, Hessenberg square codes, larger-level elementary
  hulls and pointwise condensation $c(L_\beta)=L_{c\beta}$;
- predecessor-GCH internal $\Delta$-systems obtained by pivotal recursion without
  defaults, and positive de dicto GCH switches at current stages $\aleph_{\omega+m+1}$;
- normalized Friedman–Fuchino–Sakai buttons $\mathsf{FSS2}$, written
  $\aleph_{n+2}^L\hookrightarrow\mathcal P(\aleph_n^L)$, whose finite patterns are
  realized by ascending single-factor extensions.

The pure modal layer complements ModalLogicCompleteness: it shares canonical models and
filtration but treats rooted S4.2 frames, pre-lattice covers and independent controls
rather than the six classical systems. Forcing and TransitiveModelsAndAbsoluteness
supply the model-theoretic vocabulary of generic extensions, relativized power set,
internal recursion and absoluteness. This roadmap specializes that vocabulary to
sentence-valued rooted forcing and the FSS2 control construction; it does not replace
the general Boolean-valued or elementary-embedding theories.

Layer 1 develops the pure modal calculus and finite control frames. Layer 2 develops
models, names, generic extensions, products and symbolic trajectories. Layer 3 separates
syntactic modal laws from semantic non-amalgamation. Layer 4 constructs satisfaction and
pointwise condensation. Layer 5 supplies current-GCH switches and internal
$\Delta$-systems. Layer 6 normalizes FSS2 names and assembles the rooted equivalence.

## Conventions

- **Modal formulas.** `ModalFormula α` has variables, falsity, implication and box.
  Negation is $\neg\varphi:=\varphi\to\bot$ and diamond is
  $\Diamond\varphi:=\neg\Box\neg\varphi$. `S42Derivable` is the Hilbert predicate above,
  not a decision procedure.
- **Valued frames.** `ModalFrame W α` contains both `R : W → W → Prop` and `V : α → W →
  Prop`. S4.2 means reflexivity, transitivity and directedness. A finite-join preorder
  additionally assigns a least upper bound to every finite set of worlds.
- **Models.** `ZFCTransModel` carries transitivity, $\omega$, pairing, union,
  formula-internal Separation and Replacement, relativized power set, internal Choice
  and internal Foundation. It has no ambient power-set-closure or external-Replacement
  field. `CTM` adds external countability of the carrier.
- **Syntax.** `SetSentence` is a genuine first-order sentence in the language $\{\in\}$.
  `CTMRealizeIn` interprets it using membership restricted to the carrier. Internal
  formula codes are separate from Lean's metatheoretic propositions.
- **Forcing extension.** `ForcingExtends M N` packages an internal poset, a generic
  filter and a name-generated extension `N = E.toZFCTransModel`. Genericity meets every
  dense set belonging to the ground. Countability is used to construct filters, not to
  define `ForcingTheoremHolds`.
- **Two validities.** `CTMForcingValidAt r φ` quantifies over first-order sentence
  valuations at one root. `ExternalForcingValid φ` quantifies over arbitrary predicate
  valuations and all CTMs. The first is the main semantics; the second is a nonexample
  supplied by non-amalgamation.
- **Internal arithmetic.** Injections, bijections, power sets, antichains, names,
  largeness and smallness are model-internal unless explicitly called external.
  `SmallBelow M κ D` uses an internal injection into an element of $\kappa$, not an
  ambient cardinality estimate.

## Layer 1: Pure $\mathsf{S4.2}$, Finite Filtration, and Baled Pre-Tree Unraveling

### 1.1 Syntax, Kripke semantics, and the Hilbert calculus

Define modal formulas, valued frames, satisfaction and the Hilbert calculus. Prove
soundness by induction: propositional tautologies and modus ponens use implication,
distribution uses the box clause, necessitation quantifies over successors, $T$ uses
reflexivity, $4$ uses transitivity and $.2$ uses a common successor supplied by
directedness. Keep `Derives` for finite hypothesis sets and consistency arguments.

**Checks.**
- At a successor-free world every box is true and every diamond is false, so $\Box\bot$
  holds while $\Diamond(\bot\to\bot)$ fails.
- A non-directed frame can validate particular formulas without being an S4.2 frame;
  soundness is not an assertion that every valued frame is directed.

*Needs:* Mathlib propositional logic and finite sets.

### 1.2 The global canonical model and finite rooted filtration

Use globally maximal consistent sets, the canonical relation and the truth lemma. From a
nonderivable formula, obtain a canonical countermodel and restrict to its generated
rooted subframe. Filter through the finite subformula closure: worlds are realized
Boolean truth codes, and accessibility transports truth of boxed closure formulas rather
than accessibility of arbitrary representatives. Prove reflexivity, transitivity,
directedness and truth preservation, obtaining `s42_finite_completeness`.

**Checks.**
- The six-formula counterexample gives relative maximal consistent sets
  $\Gamma,\Delta,\Lambda$ with $R_{\mathrm{can}}\Gamma\Delta$ and
  $R_{\mathrm{can}}\Delta\Lambda$, but not $R_{\mathrm{can}}\Gamma\Lambda$. Global
  maximality repairs this by axiom $4$; raw finite closures do not.
- Filtration produces a finite countermodel, not a finite canonical model and not an
  executable countermodel search.

*Needs:* §1.1; Mathlib finite sets and Zorn's lemma.

### 1.3 Intrinsic baled pre-trees and pre-lattice covers

Define a rooted baled pre-tree by a root, a largest bale cluster and linear predecessors
outside that cluster. Construct the simple-path cover of a finite rooted S4.2 frame:
non-top copies carry a world and a nodup cluster path, terminal copies carry the bale,
and projection sends a copy to its world. Prove atomic agreement, forth, back,
surjectivity and truth invariance. Use the root for the empty join, the largest member
of a comparable family below the bale, and the bale otherwise.

**Checks.**
- The six-world frame has no finite-join preorder, so the cover is necessary: its common
  upper bounds of $1,2$ are $3,4,5$, and none is below both $3$ and $4$.
- The construction is noncomputable and uses `Classical.choice` for representatives and
  joins; it is not a choice-free algorithm.

*Needs:* §§1.1–1.2; Mathlib quotients and finite lists.

### 1.4 Finite independent controls and Jankov–Fine normal forms

Define buttons, switches, ratchets, cluster-switch codes and independent control
families. Use a finite-join source frame and a finite control family to simulate each
source valuation by a Jankov–Fine substitution. Transport the simulation through the
pre-lattice cover, with one button and one switch per cover world. Normalize the switch
pattern to the root copy when producing a countervaluation at the root.

**Checks.**
- The six-world non-join example prevents direct application of the pre-lattice
  simulation before unraveling.
- The finite-control frame with one button and one switch realizes precisely the
  patterns that do not unpress an already true persistent button; arbitrary Boolean
  reversal of a button is excluded.

*Needs:* §§1.1–1.3; Mathlib finite types.

## Layer 2: Transitive $\mathsf{ZFC}$ Models, Forcing Semantics, and Two-Step Iterations

### 2.1 Models, internal posets, names, and Rasiowa–Sikorski genericity

Define `ZFCTransModel`, internal posets, names and ground-generic filters. Interpret
first-order formulas on the carrier with inherited membership. Prove the
Rasiowa–Sikorski existence theorem by enumerating the internal dense sets of a countable
ground, including seeded generics. Distinguish the legacy transitive-model interface
from the relativized structure used by the rooted theorem.

**Checks.**
- Ambient power-set closure places every real in the carrier and is incompatible with
  countability; relativized power set does not have this defect.
- Genericity is defined without countability; the existence theorem
  `exists_mGenericFilter_of_countable_carrier` has countability as an explicit premise.

*Needs:* Layer 1; Mathlib `ZFSet` and first-order semantics.

### 2.2 Definability, the truth lemma, and $\mathsf{ZFC}$ closure of $M[G]$

Define forcing by recursion on first-order formulas, with quantifiers over internal
names. Prove `ForcingTheoremHolds`: truth at a supplied generic is equivalent to some
condition in the filter forcing the formula, and forcing is definable in the ground.
Package name evaluation into `PNameGenericExtension`, proving internal union,
Separation, power set, Replacement, Choice and Foundation through uniform representation
and internal recursion.

**Checks.**
- The forcing theorem does not construct a generic filter or a strict extension: its
  truth field takes genericity as a premise.
- Trivial forcing gives the ground itself; nontrivial extensions require separate
  generic constructions, not a stronger reading of `ForcingTheoremHolds`.

*Needs:* §2.1; Mathlib first-order recursion and model theory.

### 2.3 Ground–ground products and general two-step iteration

Identify a ground–ground product carrier with the corresponding lifted two-step carrier.
Prove genericity of the second filter by product truth, swap product orientations, and
use the ground–ground projection. For arbitrary second-stage posets, build $\mathbb
P*\dot{\mathbb Q}$ from pairs of a condition and a name, prove genericity of the
composite filter and identify the final carrier. Conclude
`General.two_step_iteration_trans` for countable grounds.

**Checks.**
- The general theorem permits an arbitrary second-stage poset; the ground–ground
  equality is only the lifted special case.
- Fresh product constructions are not assertions of mutual genericity or amalgamation of
  two originally given branches.

*Needs:* §§2.1–2.2; Mathlib products and generic filters.

### 2.4 Bernoulli trajectories and asymptotic buttons and switches

Define symbolic trajectories, one-sided shift, cylinders and the i.i.d. Bernoulli
product. Prove cylinder formulas, full support for positive weights, shift preservation
and tail zero–one ergodicity. Define prefix frequencies and asymptotic buttons. Prove
frequency one for eventual buttons and the strong-law frequency for i.i.d. observables,
including a full-support Boolean switch with prescribed frequency $0<p<1$.

**Checks.**
- A nondegenerate Boolean switch has full support, shift invariance, ergodicity and
  almost-sure frequency $p$; an eventual button has frequency one.
- The Birkhoff adapter is conditional on its convergence and exact-pushforward premises;
  no general forcing/CH frequency lift is asserted.

*Needs:* §2.1; Mathlib measure theory, independence and the strong law.

## Layer 3: Syntactic $\Box$-Soundness vs. Semantic Non-Amalgamation

### 3.1 Woodin non-amalgamation and external non-directedness

Code a well-order on $\omega$ whose order type is the ordinal height of a countable
ground. Its characteristic real cannot belong to a transitive model with the same
ordinals and pairing code. Construct alternating Cohen extensions that decode this real
jointly, so no common further forcing extension exists. Deduce `forcingFrame_notS42`,
`ctmForcingFrame_notS42`, and `sentenceForcingFrame_notS42`. Use the valuation
$V(a,L):=\operatorname{ForcingExtends}(N,L)$ to falsify $.2$ externally.

**Checks.**
- The Woodin pair supplies two genuine forcing extensions with no common further forcing
  extension; carrier containment in a common ambient universe is not a counter-claim.
- `hamkins_lowe_external_validity_mismatch` separates an S4.2 theorem from unrestricted
  external validity, not from rooted first-order sentence validity.

*Needs:* §§2.1–2.3.

### 3.2 The concrete first-order box and sentence-modal $.2$

Construct a closed forcing-box sentence whose realization is truth at the top condition
of every internal poset, hence truth in every CTM forcing extension. Prove the
translation `ForceTranslationZFC` faithful. For $.2$, start with $\Diamond\Box\varphi$,
choose a fresh generic over the second branch, obtain product genericity first for
$(H,J)$, swap to $(J,H)$, and only then apply the ground–ground projection. Identify the
product above the second branch and the fresh first-stage model.

**Checks.**
- Applying projection before the product swap would make the wrong filter generic over
  the wrong extension; the stated order is essential.
- Sentence-modal $.2$ does not assert `IsS42Frame` of the literal sentence frame:
  non-amalgamation refutes that stronger package while the syntactic scheme remains
  valid.

*Needs:* §§2.1–2.3, 3.1.

## Layer 4: Internal Gödel–Tarski Satisfaction, Hessenberg Codes, and Pointwise Condensation

### 4.1 Finite Tarski-section certificates

Represent raw formulas, tuples and assignments by internal codes. Construct finite
subformula-section certificates with arities and satisfaction sets, then prove local
clauses for falsum, equality, membership, implication and universal quantification.
Establish both directions between a good internal certificate and coded realization.
Conclude `uniformSatisfactionFormula`: one parameterless formula realizes coded
satisfaction at every model and every coded quadruple.

**Checks.**
- The root demand is guarded by $x\in W$; no satisfaction claim is made outside the
  carrier or by an arbitrary metatheoretic predicate.
- Uniform coded satisfaction is not Gödel incompleteness or Tarski undefinability of
  truth.

*Needs:* §§2.1–2.2; Mathlib first-order syntax.

### 4.2 The closed $V=L$ sentence and canonical levels

Use the uniform satisfaction formula to construct the genuine closed `V_eq_L_sentence`.
Prove exact CTM realization as semantic `VEqualsL`. Define canonical constructible
levels by unique finite hierarchy approximants. Prove internality, uniqueness and
forcing absoluteness by transporting the same finite approximants, not by treating a
forcing extension as elementary.

**Checks.**
- `ctmRealize_V_eq_L_sentence` distinguishes the closed syntax from its exact semantics
  and from external countability.
- Forcing extensions retain extensionally equal canonical $L$-aleph stages, but current
  GCH is not transferred to every node.

*Needs:* §§3.1–3.2, 4.1.

### 4.3 Internal Hessenberg square codes and regular successors

Construct internal injections $\kappa_n\times\kappa_n\hookrightarrow\kappa_n$. At
$\omega$, use the standard pairing code. At a successor, use least-fresh
max-lexicographic recursion and bound predecessors by $(\max(c,d)+1)^2$. Transport
canonical squares to current-cardinality representatives by internal bijections. Above
$\aleph_\omega$, use Hartogs cofinality at the singular base and the square/regularity
package at successors.

**Checks.**
- The zero stage $\aleph_\omega$ is singular and is not assigned a regularity proof;
  this does not prevent square coding or syntax at that stage.
- Every code is an internal graph injection, not an ambient cardinal equality or an
  external embedding.

*Needs:* §§2.1, 4.2; Mathlib ordinal and cardinal arithmetic.

### 4.4 Larger-level hulls and pointwise condensation

Take a transitive, pairing-closed and definable-closed region $V$, an elementary hull
witness and a finite hierarchy approximant containing $(\beta,L_\beta)$. Reconstruct
pairs, functionality and the domain in the hull. Transfer every recursive hierarchy step
by bounded-formula collapse and definable-over preimages. Identify the collapsed entry
by uniqueness, proving $c(L_\beta)=L_{c\beta}$. Use small hulls to obtain canonical
condensation and finite canonical GCH under genuine $V=L$.

**Checks.**
- `exists_largerLevelHull_collapse_not_level` refutes identification of the whole
  Mostowski collapse with a canonical $L_\alpha$: condensation is pointwise.
- The small-collapse injection is internal; an external embedding into a smaller
  cardinal is not a substitute.

*Needs:* §§4.1–4.3; Mathlib elementary substructures and Mostowski collapse.

## Layer 5: Positive De Dicto $\mathsf{GCH}$ Switches and Internal Pivotal $\Delta$-Systems

### 5.1 Current-aleph stages and unary switch syntax

Define the internal Hartogs tower through $\aleph_\omega$ and its successors
$\aleph_{\omega+m}$. Construct unary aleph specifications and the current-GCH switch
sentence, with base and successor recomputed at every node. Prove exact realization as
`omegaAddGCH`, then shift by one to obtain `shiftedSwitch n = omegaAddSwitch (n+1)` and
`shiftedGCH`.

**Checks.**
- `not_isRegular_aleph_omega0` records singularity at $m=0$; the final controls use
  positive stages $\aleph_{\omega+m+1}$ rather than a regularity assumption at the
  limit.
- De dicto syntax avoids substituting a fixed ground ordinal whose identity may change
  under forcing.

*Needs:* §§2.1, 4.3.

### 5.2 Predecessor-GCH internal $\Delta$-systems by pivotal recursion

Define `HasInternalDeltaSystem` using internal families, small members and
non-injectability for largeness. Under predecessor `omegaAddGCH`, code and synchronize a
large family, find a least unbounded coordinate, and run least-pivotal recursion. At a
default, earlier values lie in the synchronized family and a fresh candidate contradicts
`NoPivotalGood`. Use freshness for largeness, previous-below for bounded intersections,
and predecessor GCH plus traces for a common root.

**Checks.**
- `not_popularFibreBound_canonical` uses the complete unordered-pair family: every star
  is large, every point is popular, and the popular-point set cannot inject into
  $\kappa$. Popular fibres are not a shortcut.
- Every canonical application retains predecessor GCH; the theorem is not an unguarded
  $\Delta$-system assertion at every node.

*Needs:* §§2.1–2.2, 4.3, 5.1.

### 5.3 Positive de dicto flips and lower preservation

Use bounded $\operatorname{Add}$ at positive stages to turn GCH off while preserving lower
coordinates, and the GCH–Lévy collapse $\mathrm{Col}(\kappa^+,\mathcal P(\kappa))$ to
turn it on with lower preservation. Restrict the Add chain condition to nodes with
predecessor GCH, prepare false intervals and restore them from top to bottom. Package
FSS2-reflecting true and false operations, reflecting active buttons. The true operation
preserves switches with \(k<m\); the complete false operation preserves those with
\(k\le m\). Higher values are repaired by finite recursion rather than asserted unchanged.

**Checks.**
- `no_oneStep_two_fixed_GCH_switches` collapses two fixed infinite ground ordinals
  simultaneously, making both predicates CH-equivalent and incompatible with independent
  controls.
- An all-node Add premise can force every shifted switch true after a false stage; the
  local predecessor-GCH premise is the used interface.

*Needs:* §§2.3, 5.1–5.2.

## Layer 6: Normalized $\mathsf{FSS2}$ Buttons and the Rooted Hamkins–Löwe Completeness Theorem

### 6.1 FSS2 sentences, persistence, and initial falsity

Define `FSS2Button w n` by an internal injection of the displayed constructible
$\aleph_{n+2}^L$ into the internal power set of $\aleph_n^L$. Construct the closed
`fss2Sentence` and prove exact realization. Persist an old injection through every
forcing extension. Under genuine $V=L$, finite canonical GCH makes every FSS2 button
initially false. Use current-cardinality representatives to recompute bounded-Add
factors at each node.

**Checks.**
- FSS2 is not the original $\omega_n^L$-noncardinality family:
  `exists_fss2_zero_with_all_original_buttons_unpressed` makes FSS2 zero true while
  every original button is false.
- Initial falsity is at a genuine $V=L$ root, not an assertion at every later node;
  arbitrary-node inactivity supplies separate enumeration data.

*Needs:* §§4.2, 4.4, 5.1.

### 6.2 Uniform antichain normalization and small-section codes

Choose maximal decision antichains uniformly by internal ordinal recursion. Retain only
positive conditions in `normalizedNiceName`, with a fresh parameter vector `![η]` for
every subset name. Prove exact generic evaluation under the stated name, subset and
domain-cover premises. Separate small-section names by `SetAt`, flatten their condition
fibres through an internal injection into $\mathcal P(\kappa)$, and compose domain,
square and GCH injections to obtain `currentSmallSectionPowerSetNameBound`. In
`PowerSetNameBound`, `eval` maps the extension power set into the ground name set and
`bound` maps that ground name set into $\theta$; reversing these directions would not
typecheck the intended preservation argument.

**Checks.**
- Equal flattened codes give equal coded values, equal fibres by injectivity and equal
  names by extensionality, including empty fibres.
- Raw `candidateSubsets` supplies only the ambient candidate universe; antichain
  normalization and small sections are essential to the sharp bound.

*Needs:* §§2.1–2.2, 4.3, 5.2, 6.1.

### 6.3 Compatibility reflection and ascending finite FSS2 patterns

Include $P_k$ literally in $P_{k+1}$, preserving the same strict support witness.
Reflect compatibility by graph agreement and finite union at $\omega$, and by
`levyPadGraph` plus internal Cantor–Bernstein at successor support. Distinguish the two
certificates: inactivity at $m$ supplies `SetAt`, while inactivity at $n$ supplies the
condition-set code. Iterate recomputed single factors, preserving all requested false
coordinates globally and composing extensions by two-step iteration.

**Checks.**
- The condition-code proof includes $n=m+1$, where $m+2=n+1$; it does not incorrectly
  assert the strict support witness $d\in\kappa_n$ when only $d\subseteq\kappa_n$ is
  derived.
- A finite pattern is extended by true outside its finite domain, so no infinite
  simultaneous product or contradictory unpressing is asserted.

*Needs:* §§2.3, 5.3, 6.2.

### 6.4 The rooted Hamkins–Löwe completeness theorem

Instantiate the concrete small-section constructor to obtain the single-factor low-name
bound and every finite FSS2 pattern extending currently pressed buttons. Combine the raw
FSS2 push with shifted-switch flips to form rooted finite-local controls, then
arbitrarily large controls on the generated cone. Soundness uses the concrete
first-order box, reflexivity and two-step transitivity plus sentence-modal $.2$.
Completeness translates a nonderivable finite-control countermodel by
`modalToSentenceValuation` and falsifies it at $r$.

**Checks.**
- The final declaration `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted` has
  only the root $V=L$ realization premise beyond $r$ and $\varphi$; no selected-generic,
  seed, product-complement, shared-prefix or control-constructor premise remains.
- The theorem concerns Hilbert derivability on the rooted sentence cone, not full-frame
  controls, original-button independence, universal full-product preservation or a
  packaged decision algorithm.

*Needs:* Layers 1–5; §§6.1–6.3.

## Scope and ownership

This roadmap owns pure S4.2 syntax and finite completeness; baled-pre-tree covers and
finite independent controls; relativized ZFC models, names, generic extensions and
two-step iteration; the concrete sentence box and its $.2$ law; Woodin non-amalgamation
and external-validity separation; internal satisfaction, constructible levels,
Hessenberg codes and pointwise condensation; predecessor-GCH internal $\Delta$-systems
and shifted flips; normalized FSS2 names, finite patterns and the rooted equivalence.

ModalLogicCompleteness owns the general six-system canonical-model and filtration
theory. Forcing owns general order/generic adapters, Boolean-valued semantics and broad
preservation theory. TransitiveModelsAndAbsoluteness owns the Lévy hierarchy,
reflection, elementary embeddings and the general Mostowski collapse. This roadmap uses
their mathematical vocabulary without duplicating those general theories.

Not treated here: arbitrary external predicate valuations as the main semantics;
full-frame independent controls outside the root cone; independence of the original
$\omega_n^L$-noncardinality buttons; universal complement preservation for every generic
of the full FSS2 product; arbitrary infinite FSS2 patterns; root existence or ZFC
consistency; packaged modal decision procedures and complexity bounds; general Markov
dynamics, general Birkhoff convergence and a forcing/CH trajectory lift. No additional
supplier modules are assumed.

## Exact supplier contracts

### From Mathlib

- Propositional and finite combinatorics: `Finset`, `List`, `Fintype`, `Finite`, Zorn's
  lemma and finite quotients, used by the canonical model, filtration, covers and finite
  controls.
- Set theory and ordinals: `ZFSet`, internal function graphs, ordinals, cardinals,
  Hartogs constructions, well-founded recursion and Mostowski collapse, used by models,
  Hessenberg codes, hulls and name counting.
- First-order model theory: `FirstOrder.Language`, bounded formulas, terms, realization
  and substitution, used by set sentences, forcing translations and satisfaction
  certificates.
- Order and genericity: preorders, dense sets, filters, products and maximal antichains,
  used by Rasiowa–Sikorski, product truth, two-step iteration and normalized names.
- Measure theory and probability: `Measure`, `PMF`, product measures,
  `MeasurePreserving`, `Ergodic`, independence and
  `ProbabilityTheory.strong_law_ae_real`, used by Bernoulli trajectories and frequency
  theorems.

### From Tau Ceti

No Tau Ceti module is imported by the verified supplier development.
ModalLogicCompleteness, Forcing and TransitiveModelsAndAbsoluteness are coordination
boundaries for terminology and shared APIs, not hidden prerequisites of
`Standalone.HL`. The verified facades and definitions used by `Suggested.lean` are the
local modules in `Standalone/HL/` listed in Provenance.

## Provenance

The canonical development has 114,632 lines in 17 modules.
`Standalone.HL.HamkinsLoweFinal` has SHA-256
`9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`, and ledger entry
#272 records `PROVED`. Representative axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`; the source scan finds no `sorry`, `admit` or
`native_decide`.

| Module | Lines | Principal content |
| --- | ---: | --- |
| `HamkinsLoweModal.lean` | 1389 | S4.2 syntax, canonical model, finite completeness and ratchets |
| `HamkinsLoweFiniteCanonicalCounterexample.lean` | 286 | Six-formula raw-closure obstruction |
| `HamkinsLoweIndependentControls.lean` | 909 | Independent controls, Jankov–Fine labels and finite joins |
| `HamkinsLoweIntegrationAudit.lean` | 314 | Regression checks for legacy interfaces |
| `ForcingModalHL.lean` | 507 | First-order forcing syntax and conditional translations |
| `ForcingErgodicHL.lean` | 818 | Bernoulli trajectories, ergodicity and frequencies |
| `ZFCForcingHL.lean` | 3656 | Relativized ZFC models, posets, names and genericity |
| `ZFCForcingTheorem.lean` | 14652 | Uniform forcing theorem and internal recursion |
| `ZFCCohenLevy.lean` | 20460 | Cohen–Lévy infrastructure and Woodin non-amalgamation |
| `HamkinsLoweComplete.lean` | 751 | CTM frames, translation and external boundaries |
| `ZFCForcingIteration.lean` | 1323 | Ground–ground products and two-step equality |
| `HamkinsLoweMain.lean` | 2199 | General iteration and rooted control interfaces |
| `HamkinsLoweUnconditional.lean` | 2662 | Concrete box syntax and sentence-modal $.2$ |
| `ZFCConstructibility.lean` | 2904 | Constructibility, canonical levels and $L$-cardinals |
| `ZFCSatisfactionAndSquares.lean` | 8678 | Tarski certificates, closed $V=L$ and square codes |
| `S42Unraveling.lean` | 1185 | Baled-pre-tree covers and pre-lattice reduction |
| `HamkinsLoweFinal.lean` | 51939 | Condensation, switches, $\Delta$-systems, FSS2 and the rooted theorem |

The final import closure contains 14 modules; the six-formula counterexample, legacy
integration audit and symbolic ergodic module are verified components outside that
closure and are imported directly where their interfaces are needed.

## References

- Joel David Hamkins and Benedikt Löwe, *The modal logic of forcing*, Transactions of
  the American Mathematical Society 360(4):1793–1817, 2008,
  [arXiv:math/0509616](https://arxiv.org/abs/math/0509616): the classical S4.2 theorem
  and forcing controls.
- Joel David Hamkins, George Leibman and Benedikt Löwe, *Structural connections between
  a forcing class and its modal logic*, [arXiv:1207.5841, §4
  aside](https://arxiv.org/html/1207.5841#S4): the unresolved original-button
  independence and alternative families.
- Sy David Friedman, Sakaé Fuchino and Hiroshi Sakai, *On the set-generic multiverse*,
  [arXiv:1607.01625v1, Proposition 5.1](https://arxiv.org/html/1607.01625v1#S5.ThmThm1):
  FSS2 buttons, current-cardinality factors and the full-support above/below strategy;
  the formal proof here uses finite ascending factors instead.
- Richard Zach, *Boxes and Diamonds*, Open Logic Project: canonical models, maximal
  consistent sets, filtration and finite countermodels.
- Kenneth Kunen, *Set Theory*, 2011: posets, names, the forcing theorem, products and
  two-step iterations.
- Thomas Jech, *Set Theory*, third millennium edition, 2003: constructibility,
  condensation, chain conditions and $\Delta$-systems.
- [ModalLogicCompleteness](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ModalLogicCompleteness),
  [Forcing](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/Forcing), and
  [TransitiveModelsAndAbsoluteness](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/TransitiveModelsAndAbsoluteness): the
  adjacent Tau Ceti specifications and their exact supplier boundaries.
- [Tau Ceti Roadmap](https://github.com/TauCetiProject/TauCetiRoadmap): roadmap schema,
  suggested-signature convention and the `Needs`/`Checks` discipline.
