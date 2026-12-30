# Canonical Hamkins–Löwe modules: inventory and proof status

`Standalone/HL/` è la sede canonica dei 17 moduli HL. I file sono sorgenti complete, non wrapper.

**Convenzione.** `[P]` indica un risultato concreto chiuso (inclusi i contro-teoremi); `[C]` una riduzione la cui conclusione conserva una premessa semantica progettuale esplicita; `def` una definizione o un costruttore. `[C]` non significa `sorry`: anche queste riduzioni compilano e usano solo assiomi standard.

**Totale: 114632 righe in 17 file; 18/18 checksum in `SHA256SUMS` incluso `lakefile.toml`.**

## 1. `Standalone/HL/HamkinsLoweModal.lean`

- **Righe:** 1389
- **SHA-256:** `cdfa9204a2e5ac41e63e0783d43be0644704a28f3577fbcb707bcec463cf35fb`
- **Ruolo:** Sintassi e semantica S4.2, calcolo di Hilbert, completezza finita, bottoni/switch e ratchet non degeneri.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweModal.ModalFormula`
  - `def` `HamkinsLoweModal.ModalFrame`
  - `def` `HamkinsLoweModal.S42Derivable`
  - `def` `HamkinsLoweModal.IsStrictRatchet`
  - `[P]` `HamkinsLoweModal.s42_finite_completeness`
  - `[P]` `HamkinsLoweModal.strictRatchet_not_const_top`
  - `[P]` `HamkinsLoweModal.button_permanence`
  - `[P]` `HamkinsLoweModal.switch_not_button`

## 2. `Standalone/HL/HamkinsLoweFiniteCanonicalCounterexample.lean`

- **Righe:** 286
- **SHA-256:** `69c145ce197c86c73dbf576d8536b02988e9eddd6f899b6afa7712852c20524f`
- **Ruolo:** Contromodello canonico finito a sei formule e fallimento della transitività grezza.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweModal.FiniteCanonicalCounterexample.IsRelativeMCS`
  - `def` `HamkinsLoweModal.FiniteCanonicalCounterexample.sixClosure`
  - `[P]` `HamkinsLoweModal.FiniteCanonicalCounterexample.six_formula_counterexample`
  - `[P]` `HamkinsLoweModal.FiniteCanonicalCounterexample.rawSixClosureFrame_not_transitive`

## 3. `Standalone/HL/HamkinsLoweIndependentControls.lean`

- **Righe:** 909
- **SHA-256:** `ebbb7a86e3a280c322f4ffef796bff79de3813f5e03ebed8af38f5b233fe70e0`
- **Ruolo:** Controlli indipendenti finiti, etichette Jankov–Fine e ostruzione ai join finiti.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal`
  - `def` `HamkinsLoweModal.IndependentControls.FiniteJoinPreOrder`
  - `def` `HamkinsLoweModal.IndependentControls.preLatticeLabel`
  - `[P]` `HamkinsLoweModal.IndependentControls.sixFrame_no_finiteJoinPreOrder`
  - `[C]` `HamkinsLoweModal.IndependentControls.finite_s42_frame_simulation_by_controls`
  - `[C]` `HamkinsLoweModal.IndependentControls.finite_s42_falsifiability_by_controls`

## 4. `Standalone/HL/HamkinsLoweIntegrationAudit.lean`

- **Righe:** 314
- **SHA-256:** `10a1785a6de1c761fb24c258daf6faf499fcf44b0845537a50184a72dca8648f`
- **Ruolo:** Regressioni kernel su CH legacy, carrier, Replacement e join nel frame a sei mondi.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweIntegrationAudit.CertifiedForcingExtends`
  - `def` `HamkinsLoweIntegrationAudit.sixFrame`
  - `[P]` `HamkinsLoweIntegrationAudit.sixWorld_no_join_left_right`
  - `[P]` `HamkinsLoweIntegrationAudit.not_CH_internal_every_model`
  - `[P]` `HamkinsLoweIntegrationAudit.not_countable_TransZFModel`
  - `[P]` `HamkinsLoweIntegrationAudit.certifiedForcingExtends_eq_of_replacementClosed`

## 5. `Standalone/HL/ForcingModalHL.lean`

- **Righe:** 507
- **SHA-256:** `a2ff64c1e0e110a85c77cf8056e988aa3853e6eee99a1d44db7bc9a79198783e`
- **Ruolo:** Sintassi first-order del forcing, traduzioni modali condizionate e contro-teoremi sul modello legacy.
- **Dichiarazioni principali:**
  - `def` `ForcingModalHL.SetSentence`
  - `def` `ForcingModalHL.ForcingExtends`
  - `def` `ForcingModalHL.ForcingBoxSyntax`
  - `[P]` `ForcingModalHLAudit.not_CH_internal`
  - `[P]` `ForcingModalHL.Audit.not_countable_carrier`
  - `[C]` `ForcingModalHL.realize_forceTranslation`
  - `[C]` `ForcingModalHL.forcing_s42_soundness`

## 6. `Standalone/HL/ForcingErgodicHL.lean`

- **Righe:** 818
- **SHA-256:** `9a14d101e42f3c712f585eb3313f3541472d718c000013738cdb3c87c5354c52`
- **Ruolo:** Traiettorie simboliche, misure Bernoulli a pieno supporto, ergodicità e frequenze iid.
- **Dichiarazioni principali:**
  - `def` `ForcingErgodicHL.Trajectory`
  - `def` `ForcingErgodicHL.bernoulliMeasure`
  - `def` `ForcingErgodicFrequency.HasFrequency`
  - `[P]` `ForcingErgodicHL.ergodic_shift_bernoulliMeasure`
  - `[P]` `ForcingErgodicFrequency.ae_limit_frequency_exists_iid`
  - `[P]` `ForcingErgodicFrequency.Integration.pure_switch_weight_dependence_bool`
  - `[C]` `ForcingErgodicFrequency.ae_limit_frequency_exists_of_birkhoff`

## 7. `Standalone/HL/ZFCForcingHL.lean`

- **Righe:** 3656
- **SHA-256:** `a5b410921186774ebb3dbc488ea5deed1a4a1885f1355d4e487345518c53105c`
- **Ruolo:** Modelli transitivi ZFC relativizzati, ordini di forcing, nomi, genericità e linguaggio {∈}.
- **Dichiarazioni principali:**
  - `def` `ZFCForcingHL.ZFCTransModel`
  - `def` `ZFCForcingHL.ForcingPoset`
  - `def` `ZFCForcingHL.PNameGenericExtension`
  - `def` `ZFCForcingHL.ForcingTheoremHolds`
  - `[C]` `ZFCForcingHL.internalChoice_of_wellOrderableInjections`

## 8. `Standalone/HL/ZFCForcingTheorem.lean`

- **Righe:** 14652
- **SHA-256:** `ab3969f9eb563acf09e552b025473acbd94d5a9debb782d5d6cd3315c111bc58`
- **Ruolo:** Teorema di forcing uniforme, rappresentazioni canoniche, ricorsione e Replacement interno.
- **Dichiarazioni principali:**
  - `def` `ZFCForcingIntegration.canonicalUniformRepresentation`
  - `[C]` `ChoiceAssembly.pNameGenericExtension`
  - `[P]` `ZFCForcingIntegration.forcingTheoremHolds`
  - `[P]` `InternalRecursion.internal_recursion_exists_unique`

## 9. `Standalone/HL/ZFCCohenLevy.lean`

- **Righe:** 20460
- **SHA-256:** `e84e7364b0aa8d2bdc3d777d75f39c821323f0dbab7c807a13b9ab0ff2b1bf65`
- **Ruolo:** Infrastruttura Cohen/Lévy, ordinali, prodotto e non-amalgamazione concreta di Woodin.
- **Dichiarazioni principali:**
  - `def` `ZFCCohenLevyAudit.NonAmalgamatingPair`
  - `def` `ZFCCohenLevy.levyForcingPoset`
  - `def` `Woodin.OrderType.forbiddenRelation`
  - `[P]` `Woodin.OrderType.exists_nonAmalgamatingPair`
  - `[P]` `Woodin.OrderType.not_genericExtensionDirected`

## 10. `Standalone/HL/HamkinsLoweComplete.lean`

- **Righe:** 751
- **SHA-256:** `2f6c07af5d7512b508a8ec8699522cbf06f04d7814c14ec927eb05148cf4c29e`
- **Ruolo:** Frame CTM, traduzione ZFC, confini semantici esterni e completezza da controlli.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweComplete.CTMRealizeIn`
  - `def` `HamkinsLoweComplete.CTMForcingBoxSyntax`
  - `def` `ZFCCohenLevy.FrameS42Audit.forcingFrame`
  - `[P]` `ZFCCohenLevy.FrameS42Audit.forcingFrame_notS42`
  - `[P]` `HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch`
  - `[C]` `HamkinsLoweComplete.hamkins_lowe_completeness`

## 11. `Standalone/HL/ZFCForcingIteration.lean`

- **Righe:** 1323
- **SHA-256:** `0ec8dbcfcf5698df2a14446bf7825d00d810e20798fef03892aa5ab8596bdb72`
- **Ruolo:** Prodotti ground–ground, verità sui fattori e uguaglianza col modello a due passi.
- **Dichiarazioni principali:**
  - `[P]` `ZFCForcingIteration.product_extension_eq_twoStep`
  - `[P]` `ZFCForcingIteration.ground_two_step_iteration_trans`
  - `[P]` `ZFCForcingIteration.ProductTruth.exists_product_generic_and_sentence_factor`
  - `[P]` `ZFCForcingIteration.new_ctm_forcing_not_directed`

## 12. `Standalone/HL/HamkinsLoweMain.lean`

- **Righe:** 2199
- **SHA-256:** `54bd16688043b72dd5feb7157a5fab47db33eea08a697e76fe7e1fab84d98eae`
- **Ruolo:** Iterazione generale a due passi, validità rooted e interfacce del teorema principale.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweMain.CTMForcingValidAt`
  - `def` `ZFCForcingIteration.General.TwoStepData.twoStepPoset`
  - `[P]` `ZFCForcingIteration.General.two_step_iteration_trans`
  - `[P]` `ZFCForcingIteration.General.sentenceForcingFrame_isTransitive`
  - `[C]` `HamkinsLoweMain.hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls`

## 13. `Standalone/HL/HamkinsLoweUnconditional.lean`

- **Righe:** 2662
- **SHA-256:** `b453383b05e7bb59cd4dbd8d5972ffbca9716439e38b19abe33cc99191f1dc9c`
- **Ruolo:** Box forcing concreto, legge .2, proiezione ground–ground e infrastruttura di controllo.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax`
  - `[C]` `HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax`
  - `[P]` `HamkinsLoweUnconditional.ProductProjection.groundGroundProductProjection`
  - `[C]` `HamkinsLoweUnconditional.hamkins_lowe_unconditional_of_control_constructor`

## 14. `Standalone/HL/ZFCConstructibility.lean`

- **Righe:** 2904
- **SHA-256:** `e6daf74f419fffc3a15419bb8c7c16bd450c70cb06b46c65ed0c8f52160dd2be`
- **Ruolo:** Costruibilità interna, livelli canonici, V=L, carrier L e regolarità/cardinalità.
- **Dichiarazioni principali:**
  - `def` `ZFCConstructibility.LCarrier`
  - `def` `ZFCConstructibility.V_eq_L_of_satisfaction`
  - `def` `HamkinsLoweUnconditional.Constructibility.canonicalLLevel`
  - `[P]` `ZFCConstructibility.LCarrier_subset`
  - `[P]` `ZFCConstructibility.Regularity.isInternallyRegular_LOmega1`
  - `[C]` `ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction`

## 15. `Standalone/HL/ZFCSatisfactionAndSquares.lean`

- **Righe:** 8678
- **SHA-256:** `50941e91f2282c0220b0f31a8145235bf9610b7d0f6a74d86cbe686c3fb992f3`
- **Ruolo:** Aritmetizzazione di Gödel/Tarski, soddisfazione uniforme, V=L chiusa e livelli assoluti.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula`
  - `def` `SatisfactionExtraction.V_eq_L_sentence`
  - `def` `SatisfactionExtraction.canonicalLLevel`
  - `[P]` `SatisfactionExtraction.uniformSatisfactionFormula`
  - `[P]` `SatisfactionExtraction.ctmRealize_V_eq_L_sentence`
  - `[P]` `SatisfactionExtraction.canonicalLLevel_forcingExtends_eq`

## 16. `Standalone/HL/S42Unraveling.lean`

- **Righe:** 1185
- **SHA-256:** `3191f5d800558898ee0a52097d414a02c3091f970b85f44decdb984ef773d4b2`
- **Ruolo:** Unraveling dei frame S4.2 finiti rooted su baled pre-trees e coperture pre-reticolari.
- **Dichiarazioni principali:**
  - `def` `HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree`
  - `def` `HamkinsLoweModal.S42Unraveling.finitePreLatticeCover`
  - `[P]` `HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction`

## 17. `Standalone/HL/HamkinsLoweFinal.lean`

- **Righe:** 51939
- **SHA-256:** `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`
- **Ruolo:** Condensation puntuale, switch de dicto, Delta-sistemi interni, FSS2 e teorema rooted finale.
- **Dichiarazioni principali:**
  - `def` `SwarmM3.Phase16FSS2.fss2Sentence`
  - `def` `SwarmM1.Phase19NameCount.smallSectionNames`
  - `def` `Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor`
  - `[P]` `SwarmM1.PointwiseCondensation.canonicalCondensation_of_VEqualsL`
  - `[P]` `SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion`
  - `[P]` `HamkinsLoweFinal.FixedLSwitchRefutation.no_oneStep_two_fixed_GCH_switches`
  - `[P]` `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`
  - `[C]` `SwarmM1.Phase16FSS2ControlAssembly.hamkins_lowe_unconditional_of_fss2ButtonPattern`
  - `[C]` `SwarmM3.Phase19SharedCompositionAudit.hamkins_lowe_unconditional_rooted_of_sharedLowPrefix`
  - `[C]` `Coordinator.RootedAfterCondensation.hamkins_lowe_unconditional_of_selectedGeneric`

## Regola di sviluppo

Nuovi moduli HL devono essere creati qui e importati come `Standalone.HL.<ModuleName>`; non creare alias paralleli in `Standalone/`. Prima di sostituire una sorgente, confrontarne contenuto e hash: mai sostituire una dimostrazione completa con un wrapper.

La build di riferimento è `lake --wfail build Standalone.HL.HamkinsLoweFinal` (3090 job), seguita da `lake --wfail build Standalone` (8730 job). Il report completo è `results/HL_Integration/README.md`.
