# Standalone/HL module inventory — read-only audit

## Scope, method, and labels

This is a source-level inventory of all 17 `Standalone/HL/*.lean` files and `lakefile.toml`. It does not audit the paper/release documents or independently assess the bibliographic claims. No verified Lean source was edited and no build command was run.

Line references below are one-based. Line totals are `wc -l` totals; every one of the 17 Lean files ends in a newline, so these also equal their physical `splitlines()` counts. Declaration counts are a census of source declaration headers (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `class`, `inductive`, and `instance`, including `public` and `noncomputable` forms), not a claim about generated auxiliary constants in the Lean environment.

Labels used below:

- **[P]** — a concrete proved theorem/lemma with no remaining project-specific semantic constructor as an input. Ordinary mathematical hypotheses (countability, finiteness, genericity, a root satisfying `V = L`, etc.) can still occur and are noted where important.
- **[C]** — a conditional reduction whose signature still takes a project-specific semantic interface or constructor (for example box syntax, directedness, independent controls, a satisfaction code, or a name bound). A `[C]` result can be closed by a later concrete construction.
- **[def]** — a definition, inductive type, structure, or abbrev. A `noncomputable def` can be a fully proved construction; this label does **not** mean “stub” or “open”.

## 1. Exact census and build configuration

| Lean file | Lines | Source declaration headers | Direct `Standalone.HL` imports |
|---|---:|---:|---|
| `ForcingErgodicHL.lean` | 818 | 83 | none |
| `ForcingModalHL.lean` | 507 | 52 | `HamkinsLoweModal` |
| `HamkinsLoweComplete.lean` | 751 | 60 | `HamkinsLoweModal`, `S42Unraveling`, `ForcingModalHL`, `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy` |
| `HamkinsLoweFinal.lean` | 51,939 | 2,205 | `HamkinsLoweModal`, `S42Unraveling`, `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy`, `HamkinsLoweUnconditional`, `ZFCConstructibility`, `ZFCSatisfactionAndSquares` |
| `HamkinsLoweFiniteCanonicalCounterexample.lean` | 286 | 34 | `HamkinsLoweModal` |
| `HamkinsLoweIndependentControls.lean` | 909 | 68 | `HamkinsLoweModal` (both `public import` and `import all`) |
| `HamkinsLoweIntegrationAudit.lean` | 314 | 37 | none |
| `HamkinsLoweMain.lean` | 2,199 | 122 | `HamkinsLoweModal`, `S42Unraveling`, `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy`, `HamkinsLoweComplete`, `ZFCForcingIteration` |
| `HamkinsLoweModal.lean` | 1,389 | 127 | none |
| `HamkinsLoweUnconditional.lean` | 2,662 | 155 | `HamkinsLoweModal`, `S42Unraveling`, `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy`, `HamkinsLoweComplete`, `ZFCForcingIteration`, `HamkinsLoweMain` |
| `S42Unraveling.lean` | 1,185 | 72 | `HamkinsLoweIndependentControls` |
| `ZFCCohenLevy.lean` | 20,460 | 1,227 | `ZFCForcingHL`, `ZFCForcingTheorem` |
| `ZFCConstructibility.lean` | 2,904 | 160 | `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy`, `HamkinsLoweUnconditional` |
| `ZFCForcingHL.lean` | 3,656 | 340 | none |
| `ZFCForcingIteration.lean` | 1,323 | 86 | `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy`, `HamkinsLoweComplete` |
| `ZFCForcingTheorem.lean` | 14,652 | 879 | `ZFCForcingHL` |
| `ZFCSatisfactionAndSquares.lean` | 8,678 | 493 | `ZFCConstructibility`, `ZFCForcingHL`, `ZFCForcingTheorem`, `ZFCCohenLevy`, `HamkinsLoweUnconditional` |
| **Total** | **114,632** | **6,200** | 17 files |

Additional non-HL dependencies:

- `ForcingModalHL.lean:10` and `HamkinsLoweIntegrationAudit.lean:1` import `DeltaLog.DLForcingNames`.
- `HamkinsLoweModal.lean:8–13` has four `public import Mathlib...` lines and two ordinary Mathlib imports.
- `HamkinsLoweIndependentControls.lean:7–9` has `public import Standalone.HL.HamkinsLoweModal`, `import all Standalone.HL.HamkinsLoweModal`, and `public import Mathlib.Tactic`.
- `ForcingErgodicHL.lean:9` imports all of `Mathlib`.
- The other external imports are visible at `HamkinsLoweFinal.lean:9–10`, `S42Unraveling.lean:2–5`, `ZFCForcingHL.lean:21–27`, and `ForcingModalHL.lean:12–13`.

### `lakefile.toml`

- Package name/default targets: `lakefile.toml:1–3`; `Standalone` is a default target.
- The `Standalone` library begins at `lakefile.toml:22–24`.
- Exactly 17 `Standalone.HL` roots occur at `lakefile.toml:28–44`. Comparing those roots with the filesystem gives 17 roots, 17 files, and no missing/extra entry on either side.
- The three PDL roots immediately before them are at `lakefile.toml:25–27`; they are not part of this 17-file census.
- `HamkinsLoweFinal` is the last HL root at `lakefile.toml:44`.
- Sixteen of the 17 files contain a local `set_option warningAsError true`. The sole exception is `HamkinsLoweModal.lean`. This does not contradict a build globally invoked with warnings as errors, but “every file locally sets `warningAsError`” would be false.

## 2. Module-by-module representative declarations

### `ForcingErgodicHL.lean` — 818 lines

Main namespaces: `ForcingErgodicHL` (`:22–287`), `ForcingErgodicFrequency` (`:304–732`), and `ForcingErgodicFrequency.Integration` (`:745–818`).

- **[def]** `ForcingErgodicHL.Trajectory`, `:27`; symbolic trajectories, with `shift` at `:30`.
- **[P]** `ForcingErgodicHL.ergodic_shift_bernoulliMeasure`, `:216`; concrete Bernoulli-shift ergodicity.
- **[C]** `ForcingErgodicFrequency.ae_limit_frequency_exists_of_birkhoff`, `:479`; explicitly takes the pointwise Birkhoff hypothesis. The file header `:5–7` correctly distinguishes this from an unconditional pointwise ergodic theorem.
- **[P]** `ForcingErgodicFrequency.ae_limit_frequency_exists_iid`, `:598`; proved using the IID strong law, not the preceding conditional interface.
- **[P]** `ForcingErgodicFrequency.Integration.boolTrajectoryMeasure_true_frequency`, `:764`; adapter back to the Boolean trajectory measure.

### `ForcingModalHL.lean` — 507 lines

Main namespaces: `ForcingModalHL`, `ForcingModalHLAudit`, and `ForcingModalHL.Audit`.

- **[def]** `ForcingModalHL.SetSentence`, `:44`, and `ForcingModalHL.RealizeIn`, `:53`; genuine first-order sentences and realization.
- **[def]** `ForcingModalHL.ForcingBoxSyntax`, `:87–91`; its `box_correct` field is a substantive semantic correctness premise.
- **[C]** `ForcingModalHL.realize_forceTranslation`, `:128`; faithful translation relative to a supplied `ForcingBoxSyntax`.
- **[C]** `ForcingModalHL.forceBox_two`, `:211–224`; `.2` requires an explicit directedness/amalgamation premise. Similarly T and 4 keep reflexivity and two-step transitivity explicit at `:191–208`.
- **[def]** `ForcingModalHL.ForcingFrameLaws`, `:228–234`; **[C]** `forcing_s42_soundness`, `:246–249`, consumes those laws.
- **[P]** `ForcingModalHLAudit.not_CH_internal`, `:297`, and `ForcingModalHL.Audit.not_countable_carrier`, `:419`; adversarial facts about the old model interface, not facts about the newer CTM development.

### `HamkinsLoweComplete.lean` — 751 lines

Main namespaces: `ZFCCohenLevy.FrameS42Audit`, `HamkinsLoweComplete.Controls`, and `HamkinsLoweComplete`.

- **[def]** `HamkinsLoweComplete.CTM`, `:290`; countable transitive `ZFCTransModel` subtype.
- **[def]** `HamkinsLoweComplete.CTMForcingBoxSyntax`, `:304–308`; correct CTM box interface.
- **[C]** `HamkinsLoweComplete.realize_forceTranslationZFC`, `:331`; correctness relative to that interface.
- **[P]** `HamkinsLoweComplete.ctmForcingFrame_notS42`, `:357–368`, and `sentenceForcingFrame_notS42`, `:371–373`; even the nonempty countable-CTM literal frame is not S4.2.
- **[P]** `HamkinsLoweComplete.ax2_not_externalForcingValid`, `:396`; an external valuation refutes `.2` using non-amalgamation.
- **[def]** `HamkinsLoweComplete.FirstOrderForcingTwoLaw`, `:498–502`; old `TransZFModel` semantic `.2` proposition.
- **[C]** `HamkinsLoweComplete.zfcProvableForcingValid_of_twoLaw`, `:544–558`; requires old-model reflexivity, transitivity, and `FirstOrderForcingTwoLaw`.
- **[C]** `HamkinsLoweComplete.not_s42Derivable_falsifiable_of_sentence_controls`, `:677–688`; transitivity and arbitrarily large sentence controls remain inputs.
- **[C]** `HamkinsLoweComplete.hamkins_lowe_completeness`, `:711–727`; its own documentation `:704–710` says that the two conjuncts use different model interfaces. It is not the final rooted theorem.
- **[P]** `HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch`, `:731–734`; S4.2 provability differs from validity under arbitrary external valuations.

### `HamkinsLoweFinal.lean` — 51,939 lines

This file contains many phase/audit namespaces; declarations must not be prefixed mechanically with `HamkinsLoweFinal`.

- **[P]** `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`, `:51928–51934`; the completed rooted equivalence.
- **[def]** `Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor`, `:51922–51926`; supplies the last constructor from `SwarmM1.Phase19NameCount.currentSmallSectionPowerSetNameBound`.
- **[P]** `SwarmM1.PointwiseCondensation.collapse_canonicalLLevel`, `:41091`; pointwise condensation of canonical `L`-levels.
- **[P]** `SwarmM1.PointwiseCondensation.canonicalCondensation_of_VEqualsL`, `:41263`, and `finiteCanonicalGCH_of_VEqualsL`, `:41271`; downstream concrete results from genuine `VEqualsL`.
- **[P]** `SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion`, `:43826–43829`; no semantic premise remains in its type.
- **[def]** `SwarmM2.DirectRawPushAudit.FSS2Button`, `:44374–44377`; **[P]** `fss2Button_persistent`, `:44381`, and `not_fss2Button_of_VEqualsL`, `:44405`.
- **[def]** `SwarmM3.Phase16FSS2.fss2Sentence`, `:44573–44574`; **[P]** `SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence`, `:44612–44630`.
- **[C]** `Phase19.SharedLowPrefix.exists_fss2PatternSequence`, `:51755`, and `Phase19.SharedLowPrefix.fss2ButtonPatternOfSingleFactorLowNameBound`, `:51821`; both still take `SingleFactorLowNameBound`.
- **[C]** `Phase19.SharedLowPrefix.hamkins_lowe_unconditional_rooted_of_smallSectionNameBound`, `:51870–51877`; takes `SmallSectionNameBoundConstructor`. The final `[P]` theorem closes precisely this input at `:51933–51934`.

### `HamkinsLoweFiniteCanonicalCounterexample.lean` — 286 lines

Namespace: `HamkinsLoweModal.FiniteCanonicalCounterexample` (`:17–286`).

- **[def]** `IsRelativeMCS`, `:25–29`; extension-maximality inside a finite closure, not global `MaximalConsistentIn`.
- **[def]** `sixClosure`, `:69`; **[P]** `sixClosure_card`, `:78`; exactly six formulas.
- **[P]** `Gamma_isRelativeMCS`, `:155`, `Delta_isRelativeMCS`, `:170`, and `Lambda_isRelativeMCS`, `:185`; all three worlds have the stated relative maximality.
- **[P]** `six_formula_counterexample`, `:222–228`; packages cardinality, all three relative-MCS proofs, two relations, and failure of the third.
- **[P]** `R_can_not_transitive_on_sixClosure`, `:232`, and `rawSixClosureFrame_not_transitive`, `:249`; the latter is the actual restricted-frame predicate, not merely an unbundled set example.

### `HamkinsLoweIndependentControls.lean` — 909 lines

Main namespace: `HamkinsLoweModal.IndependentControls`, with nested control-family, Jankov–Fine, and finite-join namespaces.

- **[def]** `HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal`, `:253`; semantic finite button/switch control family.
- **[def]** `HamkinsLoweModal.IndependentControls.FiniteJoinPreOrder`, `:442`; the finite pre-lattice interface.
- **[def]** `canonicalClusterSwitchCode`, `:526`; canonical one-switch-per-world code used downstream.
- **[C]** `jankovFineAt_preLattice`, `:715`; constructs Jankov–Fine labels using the pre-lattice and control inputs.
- **[C]** `finite_s42_frame_simulation_by_controls`, `:790`, and `finite_s42_falsifiability_by_controls`, `:845`; concrete modal reductions, but independent controls are explicit inputs.
- **[P]** `sixFrame_isS42`, `:865`, and `sixFrame_no_finiteJoinPreOrder`, `:877`; directed/S4.2 structure alone does not supply finite joins.

### `HamkinsLoweIntegrationAudit.lean` — 314 lines

Namespace: `HamkinsLoweIntegrationAudit`.

- **[P]** `not_CH_internal_every_model`, `:92`, and `not_addsReal_every_pair`, `:101`; limitations of the old `TransZFModel` infrastructure.
- **[def]** `CertifiedForcingExtends`, `:205`; a distinct certified relation, not the later `ZFCForcingHL.ForcingExtends`.
- **[def]** `sixFrame`, `:244`; **[P]** `sixFrame_isS42`, `:248`, and `sixWorld_no_join_left_right`, `:265`; another explicit S4.2/no-join witness.
- **[P]** `transExt_directed_by_full`, `:271`, `transExtFrame_isS42`, `:282`, and `transExt_validates_s42`, `:292`; directedness is witnessed by the improper full carrier and is not evidence of product forcing.

### `HamkinsLoweMain.lean` — 2,199 lines

Important namespaces include `HamkinsLoweMain.Controls`, `HamkinsLoweMain`, `ZFCForcingIteration.ProductSwap`, and `ZFCForcingIteration.General`.

- **[def]** `HamkinsLoweMain.CTMForcingValidAt`, `:358–360`; validity at one fixed CTM under every first-order sentence valuation.
- **[C]** `HamkinsLoweMain.hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls`, `:380–400`; takes box syntax, transitivity, CTM `.2`, and rooted controls.
- **[P]** `ZFCForcingIteration.ProductSwap.productFilter_generic_swap`, `:575`, and `productExtension_swap_eq`, `:638`; concrete ground–ground product symmetry.
- **[P]** `ZFCForcingIteration.General.two_step_iteration_trans`, `:2162–2171`; arbitrary two-step composition over a countable transitive ground model.
- **[P]** `ZFCForcingIteration.General.sentenceForcingFrame_isTransitive`, `:2174–2177`; all CTM sentence frames are transitive.
- **[C]** `ZFCForcingIteration.General.ctm_sentence_s42_soundness_of_twoLaw`, `:2181–2190`; after the iteration theorem, only the CTM `.2` scheme remains an input.

### `HamkinsLoweModal.lean` — 1,389 lines

Main namespace: `HamkinsLoweModal`; nested namespaces include `ModalFormula` and `RootedFiltration`.

- **[def]** `HamkinsLoweModal.ModalFormula`, `:40`, `ModalFrame`, `:96`, `IsS42Frame`, `:135`, and `S42Derivable`, `:159`.
- **[P]** `HamkinsLoweModal.s42_soundness`, `:316`; soundness on an S4.2 frame.
- **[P]** `HamkinsLoweModal.s42_finite_completeness`, `:1219`; finite-model completeness through the rooted filtration, not raw finite-closure transitivity.
- **[P]** `HamkinsLoweModal.natRatchet_isStrictRatchet`, `:1377`; concrete strict-ratchet example.

### `HamkinsLoweUnconditional.lean` — 2,662 lines

This file adds declarations to several namespaces, including `HamkinsLoweModal.IndependentControls`, `HamkinsLoweComplete`, `HamkinsLoweUnconditional.BoxSyntax`, and `HamkinsLoweUnconditional.Constructibility`.

- **[def]** `HamkinsLoweModal.IndependentControls.OneStepControlFamilyModal`, `:38`; one-step control interface.
- **[P]** `HamkinsLoweModal.IndependentControls.nonempty_oneStepControlFamilyModal_iff`, `:279`; equivalence of one-step and complete finite-pattern control packaging.
- **[C]** `HamkinsLoweUnconditional.ctmForcingTwoLaw_of_productProjection`, `:601–679`; requires box syntax and `GroundGroundProductProjection`.
- **[C]** `HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax`, `:682–685`; the projection premise is already discharged, but an arbitrary correct box syntax remains the argument.
- **[def]** `HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax`, `:1174–1176`; the concrete syntax. Thus the closed CTM `.2` term is `ctmForcingTwoLaw_of_boxSyntax BoxSyntax.ctmForcingBoxSyntax`, not a zero-argument theorem named `ctmForcingTwoLaw`.
- **[C]** `HamkinsLoweUnconditional.SwitchBoundary.independent_switches_not_pointwise_equivalent`, `:1286`, and `oneStep_switches_not_pointwise_equivalent`, `:1323`; explicit switch-equivalence obstructions relative to the supplied independent/one-step control family.
- **[def]** `HamkinsLoweUnconditional.Constructibility.UniformDefinableOverFormula`, `:1635`, and `VEqualsL`, `:1715`.
- **[C]** `HamkinsLoweUnconditional.hamkins_lowe_unconditional_of_control_constructor`, `:2648–2658`; box syntax and `.2` are discharged, but a `V_eq_L` sentence and its rooted control constructor remain arguments.

### `S42Unraveling.lean` — 1,185 lines

Important namespaces: `HamkinsLoweModal.S42Unraveling`, `.Structural`, `.SimplePaths`, and `HamkinsLoweModal.S42Integration`.

- **[def]** `HamkinsLoweModal.S42Unraveling.FinitePreLatticeCover`, `:116–123`; finite S4.2 cover, finite joins, and surjective bounded morphism.
- **[def]** `HamkinsLoweModal.S42Unraveling.Structural.RootedBaledPreTree`, `:194`; rooted baled pre-tree interface.
- **[def]** `HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree`, `:801–809`; the explicit simple-path construction.
- **[def]** `HamkinsLoweModal.S42Unraveling.finitePreLatticeCover`, `:815–828`; fully constructed cover from a finite rooted S4.2 frame.
- **[P]** `rooted_finite_s42_has_preLatticeCover`, `:831–834`; existential packaging of that construction.
- **[def]** `HamkinsLoweModal.S42Integration.FinitePreLatticeUnravelingReduction`, `:1045–1051`; the exact consumer interface.
- **[P]** `HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction`, `:1146–1152`; the constructed cover discharges that interface. The similarly named interface and theorem are in different namespaces.
- **[C]** `not_s42Derivable_falsifiable_by_controls`, `:1157–1165`; unraveling is discharged, but arbitrarily large independent controls at the target remain an input.

### `ZFCCohenLevy.lean` — 20,460 lines

Contains `ZFCForcingHL.*`, `ZFCCohenLevy.*`, `ZFCCohenLevyAudit`, and `Woodin.*` namespaces.

- **[P]** `ZFCCohenLevy.Packaging.exists_cohenOmegaTwo_forcingExtends_not_CH_complete`, `:13729`; completed concrete Cohen extension result.
- **[P]** `ZFCCohenLevy.LevyNoNewReals.exists_forcingExtends_CH_levy_of_countable`, `:15017`; concrete Lévy/CH extension from a countable model.
- **[P]** `ZFCCohenLevy.GroundProduct.productFilter_generic`, `:11479`; ground–ground product genericity.
- **[def]** `ZFCCohenLevyAudit.NonAmalgamatingPair`, `:3781–3782`; two siblings with no common further forcing extension.
- **[P]** `ZFCCohenLevyAudit.not_genericExtensionDirected_of_nonAmalgamatingPair`, `:3794`; generic directedness refutation from such a pair.
- **[P]** `Woodin.Cohen.exists_woodin_cohen_extensions`, `:17853`; the concrete two-extension construction.
- **[P]** `Woodin.OrderType.exists_nonAmalgamatingPair`, `:20417–20449`; packages the Woodin pair for a countable ground model.
- **[P]** `Woodin.OrderType.not_genericExtensionDirected`, `:20452–20455`; the literal generic-extension directedness law is false.

### `ZFCConstructibility.lean` — 2,904 lines

Important namespaces: `HamkinsLoweUnconditional.Constructibility`, `ZFCConstructibility`, `ConstructibilityCardinalBridge.Internal.GenericCover`, and `ZFCConstructibility.Regularity`.

- **[def]** `HamkinsLoweUnconditional.Constructibility.DefinableOverRep`, `:433`; **[C]** `realize_definableOverAt`, `:449`; bounded definability syntax/semantics relative to a supplied `DefinableOverRep` correctness proof.
- **[C]** `HamkinsLoweUnconditional.Constructibility.lHierarchyApproxRepresentable_of_uniform`, `:842`; hierarchy representation from `UniformDefinableOverFormula`.
- **[def]** `ZFCConstructibility.V_eq_L`, `:1247`, `V_eq_L_of_uniform`, `:1274`, and `V_eq_L_of_satisfaction`, `:1734`; three constructors at different premise levels.
- **[C]** `ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction`, `:1738–1743`; exact realization relative to a supplied satisfaction code.
- **[def]** `HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula`, `:1533`; the former semantic/syntactic premise, later proved in `ZFCSatisfactionAndSquares`.
- **[C]** `HamkinsLoweUnconditional.Constructibility.uniformDefinableOverFormula_of_uniformSatisfactionFormula`, `:1645`; reduction of uniform definability to that premise.
- **[P]** `ConstructibilityCardinalBridge.Internal.GenericCover.internalInj_omegaOneSquare`, `:2519`; concrete `ω₁` square code.
- **[C]** `ZFCConstructibility.isInternallyRegular_internalHartogsBase_succ_of_prod`, `:2846`; regularity still reduced to a square-code premise here. The premise is discharged for every Hartogs stage in `ZFCSatisfactionAndSquares`.

### `ZFCForcingHL.lean` — 3,656 lines

Principal namespace: `ZFCForcingHL`, with later forcing/Cohen namespaces.

- **[def]** `ZFCForcingHL.ZFCTransModel`, `:163`, `ForcingPoset`, `:863`, `IsMGenericFilter`, `:919`, and `PNameGenericExtension`, `:1852`.
- **[def]** `ZFCForcingHL.ForcingTheoremHolds`, `:1616`; Truth and Definability interface, not generic existence or switchhood.
- **[P]** `exists_generic_filter_of_countable_dense`, `:1778`, and `exists_mGenericFilter_of_countable_carrier`, `:1788`; concrete generic-existence results under countability.
- **[P]** `forcingTheoremHolds_full_splitting_and_noGeneric`, `:1824`; positive control showing why the interface alone cannot produce a generic.
- **[P]** `exists_cohen_new_real_of_countable`, `:2755`, and `exists_cohen_generic_of_countable`, `:2810`.
- **[P]** `no_cohen_generic_full`, `:3472`; full-model obstruction.
- **[def]** `ZFCForcingHL.ForcingExtends`, `:3600`; **[P]** `exists_cohen_forcingExtends_of_countable`, `:3642`.

### `ZFCForcingIteration.lean` — 1,323 lines

Main namespace: `ZFCForcingIteration`, with `ProductTruth` and `ProductCarrier` sections; it also adds to `HamkinsLoweComplete`.

- **[def]** `ZFCForcingIteration.CTMFirstOrderForcingTwoLaw`, `:153–157`; new-model/countable-CTM `.2`, explicitly distinct from the old `FirstOrderForcingTwoLaw`.
- **[P]** `firstOrderForcingTwoLaw_iff_explicit`, `:161–171`; explicit relational form of the **old** law.
- **[P]** `no_old_model_with_ctm_carrier`, `:176`, and `no_carrier_preserving_old_bridge`, `:185`; there is no carrier-preserving bridge between these model classes.
- **[C]** `ctm_sentence_s42_soundness_of_trans_and_twoLaw`, `:208–220`; takes new transitivity and CTM `.2`.
- **[C]** `firstOrderForcingTwoLaw_of_directed`, `:534–542`, and `firstOrderForcingTwoLaw_of_forcingFrameLaws`, `:547–550`; old-interface directedness reductions only.
- **[P]** `new_ctm_forcing_not_directed`, `:578–584`; the new literal relation is not directed, so those old directedness reductions cannot be transferred naïvely.
- **[P]** `ZFCForcingIteration.ProductTruth.exists_product_generic_and_sentence_factor`, `:496`; concrete product/truth bridge.
- **[P]** `ZFCForcingIteration.ground_two_step_iteration_trans`, `:1303–1311`; two-step composition when the second poset is a ground-model lift. General arbitrary two-step composition is later in `HamkinsLoweMain`.

### `ZFCForcingTheorem.lean` — 14,652 lines

Important namespaces: `ZFCForcingTheorem`, `ZFCForcingHL.AtomicTruth`, `ZFCForcingTruth.*`, `ZFCForcingIntegration.*`, and `ChoiceAssembly`.

- **[C]** `ZFCForcingTheorem.definability_of_forcesRepresentable`, `:214`; definability from an explicit representation premise.
- **[P]** `ZFCForcingHL.AtomicTruth.forcingTheoremHolds_trivial`, `:999`; concrete trivial-poset control.
- **[def]** `ZFCForcingHL.UniformForcingDefinability`, `:1288`.
- **[C]** `ZFCForcingTruth.UniformRepresentation.truth`, `:6667`, and `forcingTheoremHolds`, `:6677`; results relative to a uniform representation.
- **[P]** `ZFCForcingTruth.ForcesInduction.forcingTheoremHolds`, `:10669`; formula-induction implementation.
- **[def]** `ZFCForcingIntegration.canonicalUniformRepresentation`, `:12395–12397`; concrete representation, not an assumed parameter.
- **[P]** `ZFCForcingIntegration.forcingTheoremHolds`, `:12401–12402`; every ground model/internal poset, with no genericity or Choice premise.
- **[C]** `ChoiceAssembly.internalChoice`, `:14598–14601`, `pNameGenericExtension`, `:14604–14607`, and `forcingExtends`, `:14610–14613`; generic-extension assembly with `NameClosed` and actual genericity as explicit inputs.

### `ZFCSatisfactionAndSquares.lean` — 8,678 lines

Important namespaces: `ZFCConstructibility.HessenbergRecursion`, `SatisfactionExtraction`, and `SatisfactionDownstream`.

- **[P]** `ZFCConstructibility.HessenbergRecursion.internalInj_successorSquare`, `:801–810`; lifts a square code to an infinite internal successor cardinal.
- **[P]** `ZFCConstructibility.HessenbergRecursion.internalInj_internalHartogsBase_square`, `:814–825`; every Hartogs stage has a genuine internal square injection, by recursion.
- **[P]** `ZFCConstructibility.HessenbergRecursion.isInternallyRegular_internalHartogsBase_succ`, `:829–833`; regularity with no remaining arithmetic premise.
- **[C]** `SatisfactionExtraction.uniformSatisfactionFormula_of_root`, `:2271–2278`; one correct root formula is an explicit input.
- **[C]** `SatisfactionExtraction.uniformSatisfactionFormula_of_internalCertificateRoot`, `:8347–8356`; equivalent internal-certificate root interface.
- **[def]** `SatisfactionExtraction.RootSyntax.tarskiCertificateRootFormula`, `:8492`; concrete root syntax.
- **[P]** `SatisfactionExtraction.uniformSatisfactionFormula`, `:8561–8565`; discharges uniform satisfaction using the concrete root and its realization theorem.
- **[def]** `SatisfactionExtraction.V_eq_L_sentence`, `:8568–8569`; actual closed sentence.
- **[P]** `SatisfactionExtraction.ctmRealize_V_eq_L_sentence`, `:8572–8576`; exact CTM realization iff `VEqualsL`.
- **[P]** `SatisfactionDownstream.isInternallyRegular_internalHartogsBase`, `:5750`, and `SatisfactionExtraction.ctmRealize_V_eq_L_sentence_iff_levels`, `:8634`; downstream regularity and hierarchy-level characterization.

## 3. Requested anchor index (copy-safe full names)

| Topic | Exact declaration and location | Status/scope |
|---|---|---|
| Main rooted theorem | `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`, `HamkinsLoweFinal.lean:51928` | **[P]** Fixed `r : CTM`, hypothesis `hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence`, and arbitrary modal `φ`; concludes `S42Derivable φ ↔ CTMForcingValidAt r φ`. |
| Finite pre-lattice cover interface | `HamkinsLoweModal.S42Unraveling.FinitePreLatticeCover`, `S42Unraveling.lean:116` | **[def]** Structure. |
| Finite pre-lattice cover construction | `HamkinsLoweModal.S42Unraveling.finitePreLatticeCover`, `S42Unraveling.lean:815` | **[def]** Fully constructed from finite S4.2 + rootedness. |
| Unraveling consumer interface | `HamkinsLoweModal.S42Integration.FinitePreLatticeUnravelingReduction`, `S42Unraveling.lean:1045` | **[def]** Proposition interface, not an axiom. |
| Unraveling theorem | `HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction`, `S42Unraveling.lean:1146` | **[P]** Discharges the preceding interface. |
| Non-amalgamation data | `ZFCCohenLevyAudit.NonAmalgamatingPair`, `ZFCCohenLevy.lean:3781` | **[def]** No declaration is named simply `nonAmalgamation`. |
| Concrete Woodin pair | `Woodin.OrderType.exists_nonAmalgamatingPair`, `ZFCCohenLevy.lean:20417` | **[P]** Countable ground-model hypothesis. |
| Directedness failure | `Woodin.OrderType.not_genericExtensionDirected`, `ZFCCohenLevy.lean:20452` | **[P]** Literal full generic-extension directedness is refuted. |
| Old two-law proposition | `HamkinsLoweComplete.FirstOrderForcingTwoLaw`, `HamkinsLoweComplete.lean:498` | **[def]** Old `TransZFModel` class. |
| CTM two-law proposition | `ZFCForcingIteration.CTMFirstOrderForcingTwoLaw`, `ZFCForcingIteration.lean:153` | **[def]** New countable `ZFCTransModel` subtype; not interchangeable with the old law. |
| CTM two-law proof | `HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax`, `HamkinsLoweUnconditional.lean:682` | **[C]** Generic box argument; use concrete `BoxSyntax.ctmForcingBoxSyntax` at `:1174` to close it. |
| General two-step iteration | `ZFCForcingIteration.General.two_step_iteration_trans`, `HamkinsLoweMain.lean:2162` | **[P]** Arbitrary two forcing steps over a countable ground model. Distinct from ground-lift-only `ZFCForcingIteration.ground_two_step_iteration_trans`, `ZFCForcingIteration.lean:1303`. |
| Uniform satisfaction premise | `HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula`, `ZFCConstructibility.lean:1533` | **[def]** Former interface. |
| Uniform satisfaction theorem | `SatisfactionExtraction.uniformSatisfactionFormula`, `ZFCSatisfactionAndSquares.lean:8561` | **[P]** No satisfaction premise in its type. |
| Closed `V = L` sentence | `SatisfactionExtraction.V_eq_L_sentence`, `ZFCSatisfactionAndSquares.lean:8568` | **[def]** Actual sentence, built using the proved satisfaction theorem. |
| `V = L` realization | `SatisfactionExtraction.ctmRealize_V_eq_L_sentence`, `ZFCSatisfactionAndSquares.lean:8572` | **[P]** Exact iff `VEqualsL M.1`. |
| Hessenberg/Hartogs square | `ZFCConstructibility.HessenbergRecursion.internalInj_internalHartogsBase_square`, `ZFCSatisfactionAndSquares.lean:814` | **[P]** Every natural-number Hartogs stage. |
| Pointwise condensation | `SwarmM1.PointwiseCondensation.collapse_canonicalLLevel`, `HamkinsLoweFinal.lean:41091` | **[P]** Equality of collapse of a canonical level with the canonical level at the collapsed ordinal, under the displayed hull/hierarchy hypotheses. |
| Internal Delta-system data | `SwarmM7.InternalDeltaSetAt.HasInternalDeltaSystem`, `HamkinsLoweFinal.lean:23582`; `SwarmM7.InternalDeltaSetAt.CanonicalInternalDeltaSystems`, `:24379` | **[def]** Local and canonical interfaces. |
| Completed internal Delta systems | `SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion`, `HamkinsLoweFinal.lean:43826` | **[P]** Nullary theorem proving `CanonicalInternalDeltaSystems`. |
| FSS2 semantic button | `SwarmM2.DirectRawPushAudit.FSS2Button`, `HamkinsLoweFinal.lean:44374` | **[def]** Internal injection into the current internal power set. |
| FSS2 first-order sentence | `SwarmM3.Phase16FSS2.fss2Sentence`, `HamkinsLoweFinal.lean:44573` | **[def]** Old-language closed sentence. |
| FSS2 sentence correctness | `SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence`, `HamkinsLoweFinal.lean:44612` | **[P]** Realization iff `FSS2Button`. |
| Normalized nice name | `SwarmM1.Phase18NormalizedNames.normalizedNiceName`, `HamkinsLoweFinal.lean:49561` | **[def]** Positive selected-antichain normalization. |
| Normalized power-set bound adapter | `SwarmM3.Phase19FinalAudit.normalizedPowerSetNameBound_of_mem_bound`, `HamkinsLoweFinal.lean:49932` | **[def]** Reduction requiring normalized-name membership and a size bound. |
| Small-section/current name bounds | `SwarmM1.Phase19NameCount.normalizedSmallSectionPowerSetNameBound`, `HamkinsLoweFinal.lean:50852`; `currentSmallSectionPowerSetNameBound`, `:50912` | **[def]** Concrete normalized-name counting constructions under the displayed coding/GCH/chain-condition hypotheses. |
| Single-factor interface | `Phase19.SharedLowPrefix.SingleFactorLowNameBound`, `HamkinsLoweFinal.lean:51441` | **[def]** A `Type (u+1)` input, concerning one low factor, not an uncounted nested product. |
| Small-section constructor interface | `Phase19.SharedLowPrefix.SmallSectionNameBoundConstructor`, `HamkinsLoweFinal.lean:51727` | **[def]** A `Type (u+1)` input supplied concretely at `:51922`. |
| Single-factor adapter | `Phase19.SharedLowPrefix.singleFactorLowNameBound_of_smallSection`, `HamkinsLoweFinal.lean:51743` | **[def]** Turns the small-section constructor into the single-factor bound using proved condition-set certificates. |
| Finite FSS2 patterns | `Phase19.SharedLowPrefix.exists_fss2PatternSequence`, `HamkinsLoweFinal.lean:51755`; `Phase19.SharedLowPrefix.fss2ButtonPatternOfSingleFactorLowNameBound`, `:51821` | **[C]** Conditional on `SingleFactorLowNameBound`; finite ascending iteration, with false-coordinate preservation. |
| Final concrete assembly | `Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor`, `HamkinsLoweFinal.lean:51922`; `hamkins_lowe_unconditional_rooted`, `:51928` | **[def] + [P]** Concrete constructor closes the last conditional interface. |

## 4. Focused read-only Lean verification

Using the existing project `.olean` artifacts, I ran `lean /dev/stdin` with `import Standalone.HL.HamkinsLoweFinal` and checked the principal full names above. All checks elaborated successfully. In particular:

- The main theorem has exactly the root and `V_eq_L_sentence` realization arguments described above.
- `two_step_iteration_trans` has a countable ground-model argument and two arbitrary `ForcingExtends` arguments.
- `canonicalInternalDeltaSystems_of_pivotalRecursion` has no arguments after universe instantiation.
- `fss2ButtonPatternOfSingleFactorLowNameBound` still has the `SingleFactorLowNameBound` argument, confirming its `[C]` classification.
- `#print axioms` for the main theorem, finite pre-lattice unraveling theorem, uniform satisfaction theorem, pointwise condensation theorem, and canonical internal Delta-system theorem each reported only `[propext, Classical.choice, Quot.sound]`.

These checks used existing build artifacts; they were not a fresh source rebuild. Source names/lines were independently checked by direct reads and `rg`.

## 5. Misleading status claims and documentation pitfalls

1. **Do not quote old file headers as global project status.** Several are accurate only about the file in which they occur:
   - `HamkinsLoweMain.lean:20–24` says it does not supply CTM `.2`, box syntax, rooted controls, or the unconditional theorem. Those are downstream tasks, not current global gaps.
   - `HamkinsLoweUnconditional.lean:19–25` says its final assembly leaves a genuine `V_eq_L` and controls. `ZFCSatisfactionAndSquares.lean:8561–8576` later supplies satisfaction/`V = L`, and `HamkinsLoweFinal.lean:51922–51934` closes the final rooted constructor.
   - `ZFCConstructibility.lean:19–22` calls uniform satisfaction the first syntactic gap and the general square injection the arithmetic gap. These are discharged later at `ZFCSatisfactionAndSquares.lean:8561` and `:814`, respectively.
   - `ZFCForcingIteration.lean:18–21` says no general two-step transitivity/unconditional `.2` is asserted there. General two-step iteration is later at `HamkinsLoweMain.lean:2162`, and concrete CTM `.2` follows from `HamkinsLoweUnconditional.lean:682` plus `:1174`.
   - `ZFCForcingHL.lean:16–19` disclaims concrete `Add(ω,ω₂)` and countable-support Lévy constructions **in that file**; `ZFCCohenLevy.lean` subsequently contains the completed concrete developments.

2. **`HamkinsLoweFinal.lean`’s own top summary is incomplete for release purposes.** `:14–24` emphasizes verified components and the fixed-`L` switch obstruction but does not mention the terminal rooted theorem at `:51928`. It should not be used as the current module summary.

3. **“Unconditional” does not remove the root’s `V = L` hypothesis.** The terminal theorem takes a countable transitive `r` and `hr` realizing `V_eq_L_sentence`. It proves a fixed-root equivalence for `CTMForcingValidAt`, not a theorem at an arbitrary CTM with no root assumption.

4. **Do not equate rooted sentence validity with arbitrary external-valuation validity.** `CTMForcingValidAt` is defined at `HamkinsLoweMain.lean:358–360` using first-order sentence valuations. `HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch` (`:731`) explicitly refutes identifying S4.2 with arbitrary external valuations.

5. **Do not claim that the literal full forcing relation is S4.2 or directed.** The counterresults remain proved: `HamkinsLoweComplete.ctmForcingFrame_notS42` (`:357`), `Woodin.OrderType.not_genericExtensionDirected` (`ZFCCohenLevy.lean:20452`), and `ZFCForcingIteration.new_ctm_forcing_not_directed` (`:578`). The final rooted development must not be described as restoring full-frame directedness.

6. **Keep old and new `.2` interfaces separate.** `FirstOrderForcingTwoLaw` and `CTMFirstOrderForcingTwoLaw` quantify over different model types. `no_old_model_with_ctm_carrier` and `no_carrier_preserving_old_bridge` (`ZFCForcingIteration.lean:176–190`) explicitly block a carrier-preserving conversion.

7. **Distinguish ground-lift iteration from general two-step iteration.** `ZFCForcingIteration.ground_two_step_iteration_trans` (`ZFCForcingIteration.lean:1303`) handles a lifted ground poset; `ZFCForcingIteration.General.two_step_iteration_trans` (`HamkinsLoweMain.lean:2162`) is the arbitrary two-step result.

8. **Do not confuse an interface definition with an unproved theorem.** Examples include `FinitePreLatticeUnravelingReduction`, `UniformSatisfactionFormula`, `SingleFactorLowNameBound`, and `SmallSectionNameBoundConstructor`. Conversely, do not dismiss a `noncomputable def` as a stub: `finitePreLatticeCover`, `BoxSyntax.ctmForcingBoxSyntax`, and `concreteSmallSectionNameBoundConstructor` are substantive constructions.

9. **The six-formula result is specifically about relative MCSs.** See the explicit warning at `HamkinsLoweFiniteCanonicalCounterexample.lean:6–12`. It does not contradict `global_canonical_transitivity` (`:268`) or rooted-filtration transitivity (`:274`). Calling its worlds global maximal consistent sets would be incorrect.

10. **The unraveling is a documented simple-path variant, not a claim of literal node-for-node reproduction.** `S42Unraveling.lean:24–32` explicitly contrasts the simple-path construction with the paper’s inclusion-maximal-chain description. Release prose should retain that qualification.

11. **Filename-derived namespaces are often wrong.** Notable examples are `Phase19.RootedAssembly`, `Phase19.SharedLowPrefix`, `SwarmM1.PointwiseCondensation`, `SwarmM2.InternalDeltaInduction`, `SatisfactionExtraction`, `Woodin.OrderType`, and `ZFCForcingIteration.General`. Use the full names in the anchor table, not `HamkinsLoweFinal.foo` guesses.

12. **Naïve declaration greps miss real code.** `HamkinsLoweModal.lean` and `HamkinsLoweIndependentControls.lean` use `public` declarations; the latter also uses `import all`. A grep only for lines beginning `theorem ` or `def ` can incorrectly report zero declarations.

13. **The older conditional class-of-models assembly is not the final rooted theorem.** `HamkinsLoweComplete.hamkins_lowe_completeness` (`:711`) remains conditional and its own comment says its conjuncts use different model interfaces. Cite `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted` for the completed rooted result, not the older wrapper.

14. **The final conditional/constructor distinction matters.** `hamkins_lowe_unconditional_rooted_of_smallSectionNameBound` (`HamkinsLoweFinal.lean:51870`) still takes an explicit constructor. Only the application of `concreteSmallSectionNameBoundConstructor` in `hamkins_lowe_unconditional_rooted` (`:51928–51934`) is the completed result.

15. **Verification limit:** I did not rebuild the 3,090-job target or 8,730-job full `Standalone` target, because this task is read-only and a build can update `.lake` artifacts. Those build records, the source SHA-256 manifest, the ledger gate, release/package contents, LaTeX, and roadmap claims require the separate release audit. This inventory verifies source text and performs only non-writing elaboration checks against existing artifacts.
