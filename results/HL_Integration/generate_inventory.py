#!/usr/bin/env python3
"""Generate the documentary HL inventory; never writes Lean sources."""
from pathlib import Path
import hashlib, json, sys

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'results/HL_Integration'
modules = [
  dict(file='HamkinsLoweModal.lean', role='Sintassi e semantica S4.2, calcolo di Hilbert, completezza finita, bottoni/switch e ratchet non degeneri.', declarations=[
    ('def','HamkinsLoweModal.ModalFormula'),('def','HamkinsLoweModal.ModalFrame'),('def','HamkinsLoweModal.S42Derivable'),('def','HamkinsLoweModal.IsStrictRatchet'),
    ('P','HamkinsLoweModal.s42_finite_completeness'),('P','HamkinsLoweModal.strictRatchet_not_const_top'),('P','HamkinsLoweModal.button_permanence'),('P','HamkinsLoweModal.switch_not_button')]),
  dict(file='HamkinsLoweFiniteCanonicalCounterexample.lean', role='Contromodello canonico finito a sei formule e fallimento della transitività grezza.', declarations=[
    ('def','HamkinsLoweModal.FiniteCanonicalCounterexample.IsRelativeMCS'),('def','HamkinsLoweModal.FiniteCanonicalCounterexample.sixClosure'),
    ('P','HamkinsLoweModal.FiniteCanonicalCounterexample.six_formula_counterexample'),('P','HamkinsLoweModal.FiniteCanonicalCounterexample.rawSixClosureFrame_not_transitive')]),
  dict(file='HamkinsLoweIndependentControls.lean', role='Controlli indipendenti finiti, etichette Jankov–Fine e ostruzione ai join finiti.', declarations=[
    ('def','HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal'),('def','HamkinsLoweModal.IndependentControls.FiniteJoinPreOrder'),('def','HamkinsLoweModal.IndependentControls.preLatticeLabel'),
    ('P','HamkinsLoweModal.IndependentControls.sixFrame_no_finiteJoinPreOrder'),
    ('C','HamkinsLoweModal.IndependentControls.finite_s42_frame_simulation_by_controls'),('C','HamkinsLoweModal.IndependentControls.finite_s42_falsifiability_by_controls')]),
  dict(file='HamkinsLoweIntegrationAudit.lean', role='Regressioni kernel su CH legacy, carrier, Replacement e join nel frame a sei mondi.', declarations=[
    ('def','HamkinsLoweIntegrationAudit.CertifiedForcingExtends'),('def','HamkinsLoweIntegrationAudit.sixFrame'),
    ('P','HamkinsLoweIntegrationAudit.sixWorld_no_join_left_right'),('P','HamkinsLoweIntegrationAudit.not_CH_internal_every_model'),('P','HamkinsLoweIntegrationAudit.not_countable_TransZFModel'),('P','HamkinsLoweIntegrationAudit.certifiedForcingExtends_eq_of_replacementClosed')]),
  dict(file='ForcingModalHL.lean', role='Sintassi first-order del forcing, traduzioni modali condizionate e contro-teoremi sul modello legacy.', declarations=[
    ('def','ForcingModalHL.SetSentence'),('def','ForcingModalHL.ForcingExtends'),('def','ForcingModalHL.ForcingBoxSyntax'),
    ('P','ForcingModalHLAudit.not_CH_internal'),('P','ForcingModalHL.Audit.not_countable_carrier'),
    ('C','ForcingModalHL.realize_forceTranslation'),('C','ForcingModalHL.forcing_s42_soundness')]),
  dict(file='ForcingErgodicHL.lean', role='Traiettorie simboliche, misure Bernoulli a pieno supporto, ergodicità e frequenze iid.', declarations=[
    ('def','ForcingErgodicHL.Trajectory'),('def','ForcingErgodicHL.bernoulliMeasure'),('def','ForcingErgodicFrequency.HasFrequency'),
    ('P','ForcingErgodicHL.ergodic_shift_bernoulliMeasure'),('P','ForcingErgodicFrequency.ae_limit_frequency_exists_iid'),('P','ForcingErgodicFrequency.Integration.pure_switch_weight_dependence_bool'),
    ('C','ForcingErgodicFrequency.ae_limit_frequency_exists_of_birkhoff')]),
  dict(file='ZFCForcingHL.lean', role='Modelli transitivi ZFC relativizzati, ordini di forcing, nomi, genericità e linguaggio {∈}.', declarations=[
    ('def','ZFCForcingHL.ZFCTransModel'),('def','ZFCForcingHL.ForcingPoset'),('def','ZFCForcingHL.PNameGenericExtension'),('def','ZFCForcingHL.ForcingTheoremHolds'),
    ('C','ZFCForcingHL.internalChoice_of_wellOrderableInjections')]),
  dict(file='ZFCForcingTheorem.lean', role='Teorema di forcing uniforme, rappresentazioni canoniche, ricorsione e Replacement interno.', declarations=[
    ('def','ZFCForcingIntegration.canonicalUniformRepresentation'),('C','ChoiceAssembly.pNameGenericExtension'),
    ('P','ZFCForcingIntegration.forcingTheoremHolds'),('P','InternalRecursion.internal_recursion_exists_unique')]),
  dict(file='ZFCCohenLevy.lean', role='Infrastruttura Cohen/Lévy, ordinali, prodotto e non-amalgamazione concreta di Woodin.', declarations=[
    ('def','ZFCCohenLevyAudit.NonAmalgamatingPair'),('def','ZFCCohenLevy.levyForcingPoset'),('def','Woodin.OrderType.forbiddenRelation'),
    ('P','Woodin.OrderType.exists_nonAmalgamatingPair'),('P','Woodin.OrderType.not_genericExtensionDirected')]),
  dict(file='HamkinsLoweComplete.lean', role='Frame CTM, traduzione ZFC, confini semantici esterni e completezza da controlli.', declarations=[
    ('def','HamkinsLoweComplete.CTMRealizeIn'),('def','HamkinsLoweComplete.CTMForcingBoxSyntax'),('def','ZFCCohenLevy.FrameS42Audit.forcingFrame'),
    ('P','ZFCCohenLevy.FrameS42Audit.forcingFrame_notS42'),('P','HamkinsLoweComplete.hamkins_lowe_external_validity_mismatch'),
    ('C','HamkinsLoweComplete.hamkins_lowe_completeness')]),
  dict(file='ZFCForcingIteration.lean', role='Prodotti ground–ground, verità sui fattori e uguaglianza col modello a due passi.', declarations=[
    ('P','ZFCForcingIteration.product_extension_eq_twoStep'),('P','ZFCForcingIteration.ground_two_step_iteration_trans'),
    ('P','ZFCForcingIteration.ProductTruth.exists_product_generic_and_sentence_factor'),('P','ZFCForcingIteration.new_ctm_forcing_not_directed')]),
  dict(file='HamkinsLoweMain.lean', role='Iterazione generale a due passi, validità rooted e interfacce del teorema principale.', declarations=[
    ('def','HamkinsLoweMain.CTMForcingValidAt'),('def','ZFCForcingIteration.General.TwoStepData.twoStepPoset'),
    ('P','ZFCForcingIteration.General.two_step_iteration_trans'),('P','ZFCForcingIteration.General.sentenceForcingFrame_isTransitive'),
    ('C','HamkinsLoweMain.hamkins_lowe_main_theorem_of_syntax_trans_two_and_controls')]),
  dict(file='HamkinsLoweUnconditional.lean', role='Box forcing concreto, legge .2, proiezione ground–ground e infrastruttura di controllo.', declarations=[
    ('def','HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax'),
    ('C','HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax'),('P','HamkinsLoweUnconditional.ProductProjection.groundGroundProductProjection'),
    ('C','HamkinsLoweUnconditional.hamkins_lowe_unconditional_of_control_constructor')]),
  dict(file='ZFCConstructibility.lean', role='Costruibilità interna, livelli canonici, V=L, carrier L e regolarità/cardinalità.', declarations=[
    ('def','ZFCConstructibility.LCarrier'),('def','ZFCConstructibility.V_eq_L_of_satisfaction'),('def','HamkinsLoweUnconditional.Constructibility.canonicalLLevel'),
    ('P','ZFCConstructibility.LCarrier_subset'),('P','ZFCConstructibility.Regularity.isInternallyRegular_LOmega1'),
    ('C','ZFCConstructibility.ctmRealize_V_eq_L_of_satisfaction')]),
  dict(file='ZFCSatisfactionAndSquares.lean', role='Aritmetizzazione di Gödel/Tarski, soddisfazione uniforme, V=L chiusa e livelli assoluti.', declarations=[
    ('def','HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula'),('def','SatisfactionExtraction.V_eq_L_sentence'),('def','SatisfactionExtraction.canonicalLLevel'),
    ('P','SatisfactionExtraction.uniformSatisfactionFormula'),('P','SatisfactionExtraction.ctmRealize_V_eq_L_sentence'),('P','SatisfactionExtraction.canonicalLLevel_forcingExtends_eq')]),
  dict(file='S42Unraveling.lean', role='Unraveling dei frame S4.2 finiti rooted su baled pre-trees e coperture pre-reticolari.', declarations=[
    ('def','HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree'),
    ('def','HamkinsLoweModal.S42Unraveling.finitePreLatticeCover'),('P','HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction')]),
  dict(file='HamkinsLoweFinal.lean', role='Condensation puntuale, switch de dicto, Delta-sistemi interni, FSS2 e teorema rooted finale.', declarations=[
    ('def','SwarmM3.Phase16FSS2.fss2Sentence'),('def','SwarmM1.Phase19NameCount.smallSectionNames'),('def','Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor'),
    ('P','SwarmM1.PointwiseCondensation.canonicalCondensation_of_VEqualsL'),('P','SwarmM2.InternalDeltaInduction.canonicalInternalDeltaSystems_of_pivotalRecursion'),
    ('P','HamkinsLoweFinal.FixedLSwitchRefutation.no_oneStep_two_fixed_GCH_switches'),('P','Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted'),
    ('C','SwarmM1.Phase16FSS2ControlAssembly.hamkins_lowe_unconditional_of_fss2ButtonPattern'),('C','SwarmM3.Phase19SharedCompositionAudit.hamkins_lowe_unconditional_rooted_of_sharedLowPrefix'),('C','Coordinator.RootedAfterCondensation.hamkins_lowe_unconditional_of_selectedGeneric')]),
]
assert len(modules) == 17
for i,m in enumerate(modules,1):
    m['index']=i
    path=ROOT/'Standalone/HL'/m['file']
    raw=path.read_bytes()
    m['lines']=len(raw.decode().splitlines())
    m['sha256']=hashlib.sha256(raw).hexdigest()
    m['path']=str(path.relative_to(ROOT))

manifest = ''.join(f"{m['sha256']}  {m['path']}\n" for m in modules) + \
    f"{hashlib.sha256((ROOT/'lakefile.toml').read_bytes()).hexdigest()}  lakefile.toml\n"
if '--check' in sys.argv:
    checksum_file = OUT/'SHA256SUMS'
    if not checksum_file.exists():
        raise SystemExit('cannot check: results/HL_Integration/SHA256SUMS is missing')
    expected = checksum_file.read_text()
    if expected != manifest:
        (OUT/'inventory-integrity-failure.log').write_text(
            'EXPECTED\n'+expected+'\nACTUAL\n'+manifest)
        raise SystemExit('HL source/lakefile hash mismatch; see inventory-integrity-failure.log')
    print('OK: all 17 HL source hashes and lakefile.toml match the frozen release manifest')
    raise SystemExit(0)

(OUT/'inventory.json').write_text(json.dumps(modules,indent=2,ensure_ascii=False)+'\n')
(OUT/'SHA256SUMS').write_text(manifest)
ids=sorted({name for m in modules for _,name in m['declarations']} | {
 'SwarmM1.PointwiseCondensation.collapse_canonicalLLevel',
 'SwarmM1.PointwiseCondensation.finiteCanonicalGCH_of_VEqualsL',
 'SwarmM1.Phase17NormalizedNames.internalInj_square_currentLAlephCardinal',
 'SwarmM1.Phase19NameCount.smallNameCode',
 'SwarmM7.InternalDeltaProof.smallSubsetUniverse',
 'ZFCCohenLevy.levyPadGraph',
 'HamkinsLoweComplete.ctmForcingFrame_notS42',
 'HamkinsLoweComplete.sentenceForcingFrame_notS42',
 'SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence',
 'SwarmM3.Phase16FSS2.ctmRealize_fss2Sentence_persistent',
 'Phase19.SharedLowPrefix.fss2AddPoset_step',
 'Phase19.SharedLowPrefix.exists_fss2PatternSequence',
})
(OUT/'release-axiom-identifiers.txt').write_text('\n'.join(ids)+'\n')
old_ids=set((OUT/'document-identifiers.txt').read_text().splitlines()) if (OUT/'document-identifiers.txt').exists() else set()
(OUT/'document-identifiers.txt').write_text('\n'.join(sorted(old_ids|set(ids)))+'\n')
imports=[f'import Standalone.HL.{m["file"][:-5]}' for m in modules]
(OUT/'axiom-commands.txt').write_text('\n'.join(imports+['set_option warningAsError true']+[f'#print axioms {name}' for name in ids])+'\n')

def render(canonical):
    title='# Canonical Hamkins–Löwe modules: inventory and proof status\n\n' if canonical else '# Inventario canonico Hamkins–Löwe: 17 moduli e stato delle prove\n\n'
    text=title
    text+=('`Standalone/HL/` è la sede canonica dei 17 moduli HL. I file sono sorgenti complete, non wrapper.\n\n'
           if canonical else
           'Questo inventario è generato dai sorgenti effettivi. Gli hash completi sono anche in `results/HL_Integration/SHA256SUMS`; i dati leggibili dal software sono in `inventory.json`.\n\n')
    text+=('**Convenzione.** `[P]` indica un risultato concreto chiuso (inclusi i contro-teoremi); `[C]` una riduzione la cui conclusione conserva una premessa semantica progettuale esplicita; `def` una definizione o un costruttore. `[C]` non significa `sorry`: anche queste riduzioni compilano e usano solo assiomi standard.\n\n')
    text+=f"**Totale: {sum(m['lines'] for m in modules)} righe in 17 file; 18/18 checksum in `SHA256SUMS` incluso `lakefile.toml`.**\n\n"
    for m in modules:
        text+=f"## {m['index']}. `{m['path']}`\n\n"
        text+=f"- **Righe:** {m['lines']}\n- **SHA-256:** `{m['sha256']}`\n- **Ruolo:** {m['role']}\n- **Dichiarazioni principali:**\n"
        for status,name in m['declarations']:
            tag='def' if status=='def' else f'[{status}]'
            text+=f"  - `{tag}` `{name}`\n"
        text+='\n'
    if canonical:
        text+=('## Regola di sviluppo\n\nNuovi moduli HL devono essere creati qui e importati come `Standalone.HL.<ModuleName>`; non creare alias paralleli in `Standalone/`. Prima di sostituire una sorgente, confrontarne contenuto e hash: mai sostituire una dimostrazione completa con un wrapper.\n\n'
               'La build di riferimento è `lake --wfail build Standalone.HL.HamkinsLoweFinal` (3090 job), seguita da `lake --wfail build Standalone` (8730 job). Il report completo è `results/HL_Integration/README.md`.\n')
    return text
(OUT/'MODULES.md').write_text(render(False))
(ROOT/'Standalone/HL/README.md').write_text(render(True))
print(f'OK: {len(modules)} modules, {len(ids)} representative declarations; wrote inventory, hashes and module documentation')
