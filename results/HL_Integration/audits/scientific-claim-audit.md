# Scientific claim audit — Hamkins–Löwe rooted release

## 1. Audit identity and bottom line

This is a declaration-level audit of the five requested discovery claims. I read the Lean source and the two primary arXiv sources; `research/hamkins-lowe-current-aleph/proof.md` was used only as a guide to the final FSS2 argument. No verified Lean source, release document, paper, roadmap, or build file was edited.

Verified source identity:

- `Standalone/HL/HamkinsLoweFinal.lean` has SHA-256 `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`, exactly as requested.
- `research/hamkins-lowe-current-aleph/checks/phase19-final-ledger-gate.log:1` says `PROVED #272. The argument was checked by: lean, model.`
- The unique bare declaration is `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`, at `Standalone/HL/HamkinsLoweFinal.lean:51928-51934`:

```lean
theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : ModalFormula α) :
    S42Derivable φ ↔ CTMForcingValidAt r φ
```

`HamkinsLoweMain.CTMForcingValidAt` is validity at the displayed CTM under **every** first-order sentence valuation (`Standalone/HL/HamkinsLoweMain.lean:356-360`). Since the frame relation is `CTMForcingExtends`, modal quantification at `r` ranges over its forcing cone. `CTM` is the subtype of countable transitive ZFC models (`Standalone/HL/HamkinsLoweComplete.lean:289-293`). The sole semantic premise of the final theorem is realization of the genuine closed `V = L` sentence; the normalized-name constructor is supplied by `Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor` (`HamkinsLoweFinal.lean:51922-51926`).

**Overall verdict.** All five discovery areas have substantial proved content, but several claims are correct only with explicit qualifications. The release must not turn them into:

1. unrooted unraveling or a counterexample to the global canonical/filtration construction;
2. directedness of all generic extensions, or merely ground-model two-step iteration;
3. Gödel incompleteness/Tarski undefinability, global condensation, or a wholly unconditional `V = L` theorem in the older conditional module;
4. an independent all-`m` unshifted GCH family, fixed-ground-index controls, or regularity at the singular limit stage;
5. independence of the original `ω_n^L`-noncardinal buttons, an arbitrary infinite/full-support-product FSS2 pattern, or full-frame controls.

The proved final statement is a **rooted CTM sentence-semantics theorem**, not the older bare full-frame control goal and not a metatheoretic `ZFC`-provability formulation.

## 2. Discovery 1 — baled pre-tree unraveling and the six-formula obstruction

### Verified declarations

The finite-cover interface is `HamkinsLoweModal.S42Unraveling.FinitePreLatticeCover` (`Standalone/HL/S42Unraveling.lean:114-123`): a finite S4.2 frame with `FiniteJoinPreOrder` and a surjective bounded morphism to the input.

The concrete baled-pre-tree structure is
`HamkinsLoweModal.S42Unraveling.Structural.RootedBaledPreTree`
(`S42Unraveling.lean:187-202`). It carries a root, a bale/largest-cluster representative, reflexivity, transitivity, and linear predecessors outside the bale cluster. The explicit simple-path construction is
`HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree`
(`S42Unraveling.lean:800-809`), with truth preservation by the surjective bounded morphism at `:765-781` and `:789-798`.

The main completed construction and reduction are:

- `HamkinsLoweModal.S42Unraveling.finitePreLatticeCover`, `:813-828`;
- `HamkinsLoweModal.S42Unraveling.rooted_finite_s42_has_preLatticeCover`, `:830-834`;
- `HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction`, `:1144-1152`.

These require a **finite rooted S4.2 input frame**. Rootedness is not decorative: `FinitePreLatticeCover.isRootedAt_image_join_empty` proves that the image of the empty join is a root of the covered frame (`:136-148`). Arbitrary non-derivability is handled correctly by first restricting a finite countermodel to its generated rooted subframe in `HamkinsLoweModal.S42Integration.not_s42Derivable_iff_rooted_finite_countermodel` (`:918-938`). Thus the final control theorem does not silently assume every finite countermodel was rooted initially.

The six-formula example is independent content in namespace
`HamkinsLoweModal.FiniteCanonicalCounterexample`:

- `sixClosure` is exactly `{p, □p, ¬p, ¬□p, ⊥, ⊤}` (`Standalone/HL/HamkinsLoweFiniteCanonicalCounterexample.lean:65-75`);
- `sixClosure_card` and `sixClosure_subformulaClosed` are at `:77-88`;
- `Gamma`, `Delta`, and `Lambda` are consistent and extension-maximal **relative to that six-formula closure**, not globally maximal (`:23-29`, `:104-197`);
- the raw edges are `R_can_Gamma_Delta`, `R_can_Delta_Lambda`, and `not_R_can_Gamma_Lambda` (`:199-218`);
- `six_formula_counterexample` packages all of this at `:220-228`;
- `R_can_not_transitive_on_sixClosure` and `rawSixClosureFrame_not_transitive` are at `:230-253`.

The same module explicitly proves that the missing `□□p` lies outside the closure (`:255-265`) and that the existing global-MCS and rooted-filtration relations **are transitive** (`:267-278`).

### Required wording and pitfalls

Safe wording: “An explicit simple-path construction unravels every finite **rooted** S4.2 frame to a finite pre-lattice cover through a rooted baled pre-tree; generated-subframe restriction supplies rooted countermodels for the completeness application. Separately, a six-formula subformula closure shows nontransitivity of the **raw finite-closure canonical relation on relative MCSs**.”

Do not say “unravels an arbitrary finite frame” without the rootedness qualification, and do not say “the canonical relation” or “the filtration” is nontransitive. The counterexample is to the raw relative finite-closure relation, not to `global_canonical_transitivity` or `rooted_filtration_transitivity`.

## 3. Discovery 2 — Woodin non-amalgamation, concrete box syntax, `.2`, and iteration

### Non-amalgamation is relational, not the sentence-modal `.2` scheme

`ZFCCohenLevyAudit.NonAmalgamatingPair M N K` means that `N` and `K` are forcing extensions of `M` with **no common further forcing extension** (`Standalone/HL/ZFCCohenLevy.lean:3773-3782`). The concrete construction is
`Woodin.OrderType.exists_nonAmalgamatingPair` (`ZFCCohenLevy.lean:20416-20449`), and
`Woodin.OrderType.not_genericExtensionDirected` (`:20451-20455`) refutes the literal universal relation `ZFCCohenLevyAudit.GenericExtensionDirected` defined at `:3761-3766`.

`ZFCForcingIteration.new_ctm_forcing_not_directed` records the same boundary (`Standalone/HL/ZFCForcingIteration.lean:574-584`). In contrast, `satisfies_two_of_directed` proves only the one-way general modal implication directedness ⇒ `.2` (`:518-530`). It does not establish the converse. Hence Woodin non-amalgamation does **not** contradict the proved sentence-modal `.2` scheme: the latter quantifies over modal formulas interpreted by first-order set sentences, not over arbitrary valuations that could encode the two branches themselves.

The code makes this semantic restriction explicit. `HamkinsLoweComplete.sentenceForcingFrame_notS42` proves that even the first-order-sentence specialization is not an S4.2 frame (`Standalone/HL/HamkinsLoweComplete.lean:370-373`). Moreover, `ax2_not_externalForcingValid` constructs an arbitrary valuation refuting `.2` (`:395-419`), and `exists_s42Derivable_not_externalForcingValid` / `not_s42_sound_for_externalValuations` prove that S4.2 derivability is unsound for unrestricted external-valuation validity (`:421-435`). The final rooted theorem must therefore never be restated using `ExternalForcingValid` or arbitrary propositional valuations.

### Concrete first-order box and the proved `.2`

The interface `HamkinsLoweComplete.CTMForcingBoxSyntax` requires a set-sentence-valued box correct on every CTM (`Standalone/HL/HamkinsLoweComplete.lean:303-308`). It is implemented, not assumed:

- `HamkinsLoweUnconditional.BoxSyntax.newBox` is explicit closed first-order syntax (`Standalone/HL/HamkinsLoweUnconditional.lean:1056-1058`);
- `realize_newBox` identifies it with forcing at the top condition of every internal poset (`:1079-1106`);
- `ctm_forcingBoxSentence_correct` proves equivalence with truth in every CTM forcing extension (`:1129-1171`);
- `HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax` packages the instance (`:1173-1176`).

The target scheme is `ZFCForcingIteration.CTMFirstOrderForcingTwoLaw`, exactly `◇□φ ⇒ □◇φ` on sentence forcing frames (`Standalone/HL/ZFCForcingIteration.lean:150-157`). It is proved by
`HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax`
(`Standalone/HL/HamkinsLoweUnconditional.lean:681-685`). The proof uses
`ProductProjection.groundGroundProductProjection` (`:491-507`) and, critically, a **fresh** generic chosen over the arbitrary second branch (`:597-679`). It does not assume that the two originally given filters are mutually generic and does not amalgamate Woodin’s forbidden pair.

### General iteration is present, but in `HamkinsLoweMain`

There are two distinct results:

- Ground–ground carrier equality and composition are
  `ZFCForcingIteration.product_extension_eq_twoStep` and
  `ZFCForcingIteration.ground_two_step_iteration_trans` (`Standalone/HL/ZFCForcingIteration.lean:1264-1311`). Here the second poset is the lift of a ground-model poset.
- Fully general composition of two arbitrary forcing extensions is
  `ZFCForcingIteration.General.two_step_iteration_trans`
  (`Standalone/HL/HamkinsLoweMain.lean:2160-2171`), using the genuine `twoStepPoset` and `twoStepFilter`. Consequently every CTM sentence forcing frame is transitive (`sentenceForcingFrame_isTransitive`, `:2173-2177`).

The header of `ZFCForcingIteration.lean:18-21` says that **that module** does not supply general `twoStepPoset`; it is not a project-wide statement. Release documentation must cite `HamkinsLoweMain.lean` for general iteration and must not claim that only the ground–ground special case was completed.

Safe combined wording: “Woodin’s pair refutes literal generic-extension directedness. Independently, a concrete first-order forcing box and a fresh ground–ground product projection prove the CTM sentence-modal `.2` scheme; genuine arbitrary two-step iteration in `HamkinsLoweMain` proves transitivity.” Calling the whole generic-extension frame directed, or identifying `.2` with directedness, is incorrect.

## 4. Discovery 3 — internal Tarski/Gödel coding, `V = L`, Hessenberg squares, and condensation

### Formula coding and uniform satisfaction

The coding infrastructure is real and mostly explicit:

- raw set formulas and decoding are in `Standalone/HL/ZFCConstructibility.lean:1300-1394`;
- `rawCode_injective` is at `:1396-1400`;
- `formulaCode` is the internal von-Neumann numeral of `Encodable.encode (m, rawCode φ)` (`:1402-1412`);
- `CodedSatisfaction` is defined by exact realization on every representation of a coded formula/assignment pair (`:1518-1529`);
- `UniformSatisfactionFormula` asks for one genuine `FreeFormula 0 4` with that semantics in every model (`:1531-1537`).

The completed witness is
`SatisfactionExtraction.RootSyntax.tarskiCertificateRootFormula`
(`Standalone/HL/ZFCSatisfactionAndSquares.lean:8492-8493`), and the unconditional theorem is
`SatisfactionExtraction.uniformSatisfactionFormula` (`:8560-8565`).
`SwarmM8.NormalForm.satisfactionFormula` later extracts that chosen formula and proves `satisfactionFormula_spec` (`Standalone/HL/HamkinsLoweFinal.lean:21588-21598`). There is also a separate formula-level Tarski–Vaught hull theorem,
`SwarmM5.InternalSkolemHull.tarskiVaught_definableElements`
(`HamkinsLoweFinal.lean:32282-32324`).

**Terminological correction:** “internal Tarski/Gödel” may informally describe first-order Tarski recursion and Gödel-style numeral coding, but the development does not prove Gödel incompleteness or Tarski undefinability of truth. A case-insensitive scan for `gödel|godel|goedel` over `Standalone/HL/*.lean` found no such declaration or comment. Release text should name the actual results: injectively coded formulas and a uniform first-order coded-satisfaction formula.

### Genuine `V = L` sentence

`SatisfactionExtraction.V_eq_L_sentence` is a closed `ForcingModalHL.SetSentence` (`ZFCSatisfactionAndSquares.lean:8567-8569`), and
`SatisfactionExtraction.ctmRealize_V_eq_L_sentence` proves in **every CTM** that its realization is equivalent to `VEqualsL M.1` (`:8571-8576`).

Older constructors such as `ZFCConstructibility.V_eq_L_of_satisfaction` and
`ctmRealize_V_eq_L_of_satisfaction` take `UniformSatisfactionFormula` as an explicit premise (`Standalone/HL/ZFCConstructibility.lean:1734-1743`). They are valid intermediate results, but the release should use the completed unprimed `SatisfactionExtraction` exports above. The older header at `ZFCConstructibility.lean:19-22` (“first syntactic gap”, “No unconditional `V_eq_L`”) is stale if read project-wide; the downstream module discharges that gap.

### Hessenberg square codes

`ZFCConstructibility.HessenbergRecursion.internalInj_internalHartogsBase_square`
(`ZFCSatisfactionAndSquares.lean:812-825`) gives, for every finite stage `n`, a genuine **internal injection**
`(internalHartogsBase M n × internalHartogsBase M n) ↪ internalHartogsBase M n`.
The successor lift is `internalInj_successorSquare` (`:800-810`), and successor regularity is at `:827-833`.

At current stages above `aleph_omega`,
`HamkinsLoweFinal.BoundedAdd.ChainCondition.internalInj_square_internalAlephOmegaAdd`
(`Standalone/HL/HamkinsLoweFinal.lean:9433-9448`) treats zero by Hartogs cofinality and successors by the Hessenberg recursion. The source explicitly says that no regularity assertion is made at the singular base. Do not inflate this into an unrestricted external cardinal-arithmetic library theorem, and do not assume regularity at `m = 0`.

### Pointwise condensation, not global collapse identification

`SwarmM1.PointwiseCondensation.collapse_canonicalLLevel`
(`HamkinsLoweFinal.lean:41088-41107`) is the advertised pointwise identity
`c(L_β) = L_{c(β)}`. Its premises matter: there is an elementary hull witness with transitivity, pairing, and definable-closure hypotheses; `β` and the canonical level belong to the hull; and a finite `L`-hierarchy approximant containing the entry is also in the hull. The source comment at `:41088-41090` explicitly warns: **“The whole collapse is not asserted to be a canonical level.”**

Separate downstream results are
`canonicalCondensation_of_VEqualsL` (`:41262-41268`) and
`finiteCanonicalGCH_of_VEqualsL` (`:41270-41276`). They may be cited for finite canonical condensation/GCH from genuine `V = L`, but not as a proof of unrestricted condensation for every hull or every set.

Safe wording: “The development proves injective formula coding, a uniform first-order coded-satisfaction predicate, exact `V = L` realization, internal Hartogs square codes, and pointwise condensation for levels represented in the hull, followed by finite canonical condensation from `V = L`.”

## 5. Discovery 4 — positive de dicto GCH switches, internal Δ-systems, and obstructions

### Actual de dicto sentences and the positive shifted family

`HamkinsLoweFinal.FOSyntax.ControlSyntax.currentSwitchCore` existentially quantifies the aleph base **inside each current model** (`Standalone/HL/HamkinsLoweFinal.lean:4786-4792`). `ctmRealize_currentSwitchSentence` gives the corresponding exact semantics (`:4846-4858`).

The unshifted family is
`HamkinsLoweFinal.OmegaAddControlAssembly.omegaAddSwitch m`, with exact realization `omegaAddGCH M m` at `aleph_(omega+m)` and its current successor (`:8577-8599`). The final control construction instead uses
`HamkinsLoweFinal.ShiftedPositiveControlAssembly.shiftedSwitch n`, definitionally the unshifted sentence at `n + 1`, with exact semantics proved at `:13147-13177`.

This is not just an interface left for later work:
`SwarmM1.Phase16FSS2ControlAssembly.rootedFSS2Flips` constructs lower-preserving shifted flips and obtains the needed local Add chain condition from the completed internal Δ-system theorem (`:46061-46088`). `rootedFSS2ControlSequenceOfRawPush` uses these flips and explicitly says it is not promoted to a full-frame control sequence (`:46090-46106`). The true operation is `exists_ctm_setTrue_shiftedSwitch_fss2_reflect` (`:45652-45685`).

Thus the release should say **positive-stage shifted current-GCH switches**, not an independent unshifted family for every `m`, and not fixed ground/`L` indices. The current base and successor are recomputed in each extension.

### Reindexing and fixed-index obstructions

The nonpreservation results explain why that distinction is necessary:

- `HamkinsLoweFinal.CurrentAlephReindexingObstruction.internalAlephOmegaAdd_two_ne_of_gchLevy_of_large_powerset` proves old and new second-successor stages differ after GCH–Lévy forcing when the old power set is large (`HamkinsLoweFinal.lean:8986-9015`). It says higher de dicto stages must be reindexed.
- `internalAlephOmegaAdd_two_lt_of_gchLevy_of_large_powerset` strengthens this to strict upward reindexing under preservation of the intervening successor (`:12041-12087`).
- `HamkinsLoweFinal.ReindexingAdequacy.internalAlephOmegaAdd_two_ne_of_gchLevy_of_not_gchAt` obtains non-equality from GCH failure plus an explicit ordinal enumeration (`:13422-13441`); the well-order version has an external well-foundedness premise (`:13443-13463`).
- `HamkinsLoweFinal.FixedLSwitchRefutation.no_oneStep_two_fixed_GCH_switches` proves that **two** independent one-step GCH switches at fixed infinite ground ordinals cannot exist (`:2108-2138`). A common countable collapse makes both CH-equivalent on a cone.
- `not_ctm_arbitrarilyLargeControlsAt_of_fixed_GCH_family` packages the consequence for the older arbitrarily-large control obligation (`:2140-2161`).

The fixed-index theorem does **not** refute a single GCH switch, the shifted family, or the final rooted modal equivalence. Nor is there a theorem saying that the sentence `omegaAddSwitch 0` does not exist: its realization theorem is proved for every `m`. The `m = 0` issue is the singular limit/reindexing arithmetic and the lack of a regularity assumption, not nonexistence of syntax. Avoid the unsupported blanket phrase “the `m = 0` switch is impossible.”

### Internal generalized Δ-systems proved by pivotal recursion

Distinguish three levels:

1. The ambient cardinal theorem
   `SwarmM1.DeltaSystemPort.IsRegular.delta_system_property_of_powerlt_lt`
   (`HamkinsLoweFinal.lean:19528-19572`) concerns external `Set` families under regularity and power-`<` hypotheses.
2. `SwarmM7.InternalDeltaSetAt.HasInternalDeltaSystem` requires all input/output data, largeness, and smallness to be model-internal (`:23576-23589`). Largeness is expressed as `¬ InternalInj M V κ`, not as an external cardinal comparison.
3. `SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion`
   proves the canonical internal interface with no theorem-level semantic premise (`:43824-43829`). The recursion’s bounded-intersection output is
   `exists_large_boundedIntersectionSubfamily_synchronized` (`:43505-43525`), and the GCH instantiation is `hasLargeBoundedIntersectionSubfamily_of_gch` (`:43744-43800`). The trace/root reduction is
   `SwarmM8.InternalDeltaCombinatorics.canonicalInternalDeltaSystems_of_boundedIntersection` (`:28270-28351`).

The target predicate `SwarmM7.InternalDeltaSetAt.CanonicalInternalDeltaSystems` is itself conditional on `omegaAddGCH w.1 j` at each node and stage (`:24377-24385`). Therefore “the pivotal recursion proves the canonical internal generalized Δ-system interface” is correct; “every family at every node has a Δ-system unconditionally” is not. Likewise, the sharp `SetAt` result at `:24350-24375` has explicit successor, square, column, power, and Δ-system inputs.

## 6. Discovery 5 — FSS2 normalized names and single-factor finite patterns

### Exact FSS2 semantics and genuine sentence

`SwarmM2.DirectRawPushAudit.FSS2Button w n` is an **internal injection**
`canonicalLAleph w (n+2) ↪ internalPowerset w (canonicalLAleph w n)`
(`Standalone/HL/HamkinsLoweFinal.lean:44370-44377`). Persistence is
`fss2Button_persistent` (`:44379-44401`), and initial falsity at genuine `V = L` is
`not_fss2Button_of_VEqualsL` (`:44403-44417`). It uses the completed finite canonical GCH result.

`SwarmM3.Phase16FSS2.fss2Sentence` is not identified with the old collapse-button syntax. Exact realization, persistence, and initial falsity are at `:44610-44653`. The useful distinction theorem
`SwarmM2.DirectRawPushAudit.exists_fss2_zero_with_all_original_buttons_unpressed`
constructs an extension where FSS2 button zero is true while every original fixed-`L` button sentence is false (`:44427-44457`). This shows the alternative is not a repackaging of the original buttons; it is not an independence theorem for those original buttons.

### Normalized names and small-section counting

The normalization chain is concrete:

- `SwarmM1.Phase18NormalizedNames.normalizedNiceName` retains positive conditions from selected maximal antichains (`HamkinsLoweFinal.lean:49559-49565`), and `valG_normalizedNiceName` proves exact original evaluation under its stated genericity/domain/cover hypotheses (`:49697-49720` and following).
- `SwarmM1.Phase19NameCount.smallSectionNames` is an internal separation of candidate names whose condition fibres lie in the prescribed universe (`:50308-50319`).
- `smallNameCode` flattens coded sections (`:50460-50478`), and
  `internalInj_smallSectionNames_powerset_prod` gives the internal injection into `P(D × κ)` (`:50651-50660`).
- `internalInj_smallSectionNames_of_gch` gives the internal bound under domain, square, poset-code, and GCH hypotheses (`:50792-50842`).
- `normalizedSmallSectionPowerSetNameBound` turns those inputs plus `SetAt` into an actual `PowerSetNameBound` (`:50850-50909`).
- `currentSmallSectionPowerSetNameBound` specializes to the current FSS2 representatives (`:50911-50932`), and `not_fss2Button_of_currentSmallSectionPowerSetNameBound` gives preservation of an inactive button (`:50934-50950`).

This is internal name counting, not an external cardinal comparison and not a raw `candidateSubsets` shortcut. Each normalization uses its own parameter vector, visible as `![η]` at `:50876-50902`.

### Single-factor step and the finite pattern actually proved

The factor inclusion
`Phase19.SharedLowPrefix.fss2FactorInclusionMap`
is a `CompatibilityReflectingMap` (`HamkinsLoweFinal.lean:51345-51415`). `SingleFactorLowNameBound` is explicitly a single-low-factor bound, not a nested-product or raw-candidate-name assumption (`:51438-51452`).

`Phase19.SharedLowPrefix.fss2AddPoset_step`
(`:51454-51489`) presses coordinate `m` and preserves every **currently false** coordinate `n ≠ m`:

- `n < m` splits into the successor boundary `m = n+1` and the large-index case `n+2 ≤ m`;
- `m < n` uses `not_fss2Button_singleFactor_of_low_nameBound` and the concrete inclusion;
- already true coordinates persist separately by `fss2Button_persistent`.

`Phase19.SharedLowPrefix.exists_fss2PatternSequence`
iterates these factors in ascending order (`:51753-51816`). Its induction invariant preserves every requested-false coordinate, including coordinates not yet visited; true coordinates below `N` are either already true or pressed at their own step. Empty and singleton patterns are included by the induction.

The exported wrapper
`Phase19.SharedLowPrefix.fss2ButtonPatternOfSingleFactorLowNameBound`
(`:51818-51855`) extends the finite requested assignment by `true` outside `Fin N` and concludes the requested pattern only at the finite indices. Thus a single run enforces finitely many requested true coordinates and all coordinates marked false by that extended assignment, but it does **not** assert an infinite simultaneous true pattern. It is a finite-local construction, not a selected generic of the paper’s full-support product.

The concrete normalized-name constructor is supplied by
`Phase19.SharedLowPrefix.singleFactorLowNameBound_of_smallSection`
(`:51741-51751`) and finally by
`Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor`
(`:51922-51926`). The conditional wrappers at `:51857-51877` are therefore not premises of the bare final theorem.

Two nearby results must not be mistaken for the final pattern theorem:

- `SwarmM3.Phase16FSS2Product.exists_finiteFSS2Product_with_buttons`
  proves only that active buttons become true and explicitly disclaims preservation outside the active pattern (`:45062-45072`).
- `Phase19.RootedAssembly` does not use universal full-product complement preservation. The alternatives `RootedFSS2ProductComplementPreservation` and `RootedFSS2SharedLowPrefix` remain separate interfaces with conditional wrappers at `:46732`, `:46796`, `:50088`, and `:50204`.

## 7. Bibliographic distinction (primary sources checked)

### Hamkins–Leibman–Löwe, arXiv:1207.5841 §4 aside

In [Structural connections between a forcing class and its modal logic](https://arxiv.org/html/1207.5841#S4), the closing aside of §4 says that the original buttons `b_n`, “`ω_n^L` is not a cardinal,” can be pressed in finite patterns over `L`, but genuine independence also requires control in **all forcing extensions**. After describing Rittberg’s counterexample involving a collapse of `ℵ_2^L`, the authors state explicitly: “we do not actually know whether the original buttons … are independent over `L` or not.” The aside then lists alternative families, including FSS2.

Accordingly, the release must not credit the formalization, or the 2012 paper, with a proof of independence of the original fixed-`L` buttons. The completed rooted theorem uses FSS2 instead.

### Friedman–Fuchino–Sakai, arXiv:1607.01625 Proposition 5.1

[On the set-generic multiverse](https://arxiv.org/html/1607.01625v1#S5) introduces
`φ_n :=` “there is an injection from `ℵ_(n+2)^L` to `P(ℵ_n^L)`.” Proposition 5.1 states that, for arbitrary `B ⊆ ω` subject to the already-pressed inclusion in the surrounding argument, one can force all `φ_n` for `n ∈ B` and all `¬φ_n` for `n ∉ B`. Its proof uses a **full-support product** `P = ∏_{n∈ω} P_n`, factorization below/above each `n`, and above/below preservation arguments. The surrounding independence statement assumes a ground model of ZFC + “GCH below `ℵ_ω`” + “`ℵ_n = ℵ_n^L` for every finite `n`”; the proof then describes the argument as working over any ground model where these buttons are unpushed, with `V = L` as the example. Those bibliographic hypotheses should not be silently replaced by an arbitrary-model claim.

The Lean development proves the FSS2 sentence family and a finite-local analogue sufficient for rooted S4.2 controls. It does not formalize the arbitrary infinite `B`, the full-support product, or universal complement preservation for that product. In particular, the comment “matches Proposition 5.1 directly” at `HamkinsLoweFinal.lean:46122-46124` should be read only as the finite pattern needed by the control interface, not as a claim of the proposition’s full infinite strength.

These are different bibliographic roles: the §4 aside is the caveat about the **original** buttons; Proposition 5.1 is the positive construction for the **alternative FSS2** buttons.

## 8. Consolidated release pitfalls and exact corrections

1. **Rooted vs full frame, sentence vs external valuations.** Replace “Hamkins–Löwe unconditionally for all worlds” with “for every CTM `r` satisfying the genuine `V = L` sentence, S4.2 derivability agrees with validity at `r` under all first-order sentence valuations.” Do not identify this with the older bare `exists_ctm_controls_of_V_eq_L` goal or with `ExternalForcingValid`; arbitrary-valuation S4.2 soundness is explicitly refuted.
2. **Original buttons.** Do not claim independence of `lButtonSentence` or of the original `ω_n^L`-noncardinal family. The final controls use `fss2Sentence`; `exists_fss2_zero_with_all_original_buttons_unpressed` is a separation, not independence.
3. **Finite vs infinite patterns.** Say “every finite FSS2 button pattern on the root cone,” not “Proposition 5.1 in full,” “every subset of `ω`,” or “universal full-product complement preservation.”
4. **Single-factor preservation.** Say “each factor presses its coordinate and preserves every other coordinate that is currently false; old true buttons persist.” Do not strengthen this to arbitrary complement preservation under arbitrary products.
5. **Normalized-name scope.** Cite `smallSectionNames`, `smallNameCode`, and `normalizedSmallSectionPowerSetNameBound`; do not substitute the raw `candidateSubsets` bound or an external cardinality assertion.
6. **Unraveling scope.** Include finite rooted input and surjective bounded morphism/truth invariance. The six-formula result concerns relative MCSs and the raw restricted relation only.
7. **Non-amalgamation vs `.2`.** Do not call the generic-extension relation directed, and do not present `.2` as contradicting Woodin. The product proof chooses a fresh generic over the second branch.
8. **Iteration attribution.** General `two_step_iteration_trans` is in `HamkinsLoweMain.lean`; `ground_two_step_iteration_trans` in `ZFCForcingIteration.lean` is the ground–ground special case.
9. **Tarski/Gödel terminology.** Claim uniform coded satisfaction and Tarski–Vaught hull closure, not incompleteness or undefinability of truth.
10. **`V = L` exports.** Use `SatisfactionExtraction.uniformSatisfactionFormula`, `V_eq_L_sentence`, and `ctmRealize_V_eq_L_sentence`. Do not quote the older conditional `ZFCConstructibility` header as current project status.
11. **Condensation.** Preserve the hull-entry and finite-approximant qualifications of `collapse_canonicalLLevel`; do not claim the whole collapse is a canonical level.
12. **GCH indices.** Use `shiftedSwitch n = omegaAddSwitch (n+1)` for final controls. Do not claim independent fixed-ground-index GCH switches, an all-`m` unshifted independent family, or regularity at the singular stage zero.
13. **Internal Δ-systems.** Say the canonical internal interface follows by pivotal recursion; retain its `omegaAddGCH` condition when expanding it. Do not conflate the ambient `DeltaSystemProperty` with `HasInternalDeltaSystem`.
14. **Conditional historical wrappers.** Names such as `hamkins_lowe_unconditional_of_selectedGeneric`, `_of_seed_delta`, `_of_productComplementPreservation`, and `_of_sharedLowPrefix` are not the bare final result. Their extra premises must not leak into descriptions of `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`.
15. **Stale source headers.** `HamkinsLoweUnconditional.lean:22-25` and `ZFCConstructibility.lean:19-22` describe limits later discharged downstream; `HamkinsLoweMain.lean:20-24` similarly says only what that module itself does not provide. `HamkinsLoweFinal.lean:15-23` is a historical overview emphasizing the fixed-switch obstruction, not a description of its actual last section at `:51911-51939`. Release status must be based on declarations, not these scoped comments.

## 9. Checks performed and checks not repeated

- Recomputed the final SHA-256 with `sha256sum`; it matched exactly.
- Read the ledger gate directly; it contains `PROVED #272` and records the supplied 3090-job target and 8730-job full builds.
- Used source `rg`/`nl` inspection for every declaration and scope limitation cited above.
- Ran `lean --stdin` against the built project oleans with no output file. The principal exports for unraveling, Woodin non-amalgamation, the external-valuation counterexamples, box syntax, `.2`, general iteration, satisfaction, `V = L`, Hessenberg squares, pointwise condensation, shifted switches, fixed-index obstruction, pivotal Δ-systems, FSS2 semantics, normalized names, single-factor steps, finite patterns, the concrete constructor, and the final theorem each reported only `propext`, `Classical.choice`, and `Quot.sound`.
- The first combined Lean pass reported `six_formula_counterexample` unknown because `HamkinsLoweFiniteCanonicalCounterexample` is outside `HamkinsLoweFinal`’s import closure. A second direct-import pass resolved both `six_formula_counterexample` and `rawSixClosureFrame_not_transitive`, again with only those three standard axioms. No other name-resolution errors remained.
- Read the primary arXiv HTML for both citations, including the complete §4 aside and Proposition 5.1 proof, rather than relying on search snippets.
- I did **not** rerun the 3090-job target build, the 8730-job full build, the LaTeX build, or the full-repository forbidden-token/axiom scans. The build counts and `warningAsError` status above are the supplied/ledger-recorded facts, not a new independent build claim.
