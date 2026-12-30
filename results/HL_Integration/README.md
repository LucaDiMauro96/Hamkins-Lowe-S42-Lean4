> **Standalone export note.** This historical integration report is preserved as
> release evidence. The present repository ships the 17 HL modules, the four
> required DeltaLog compatibility modules, and `Roadmaps/ModalLogicOfForcing/`.
> PDL and the legacy roadmap paths mentioned below are not target build inputs;
> the authoritative file manifest is `COMMIT_FILES.md`, and the supported build
> commands are in the root `README.md`.

# Release Hamkins–Löwe: integrazione completa Fase 19

## Esito finale

**Stato: `PROVED #272`, verificato da Lean; tre audit semantici indipendenti
hanno esaminato i candidati pre-integrazione.** Il goal radicato #1 e le
frontiere #241/#252 sono chiusi. Il file finale è
`Standalone/HL/HamkinsLoweFinal.lean`, SHA-256:

```text
9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1
```

La dichiarazione integrata è:

```lean
theorem hamkins_lowe_unconditional_rooted
    {α : Type (u + 1)} (r : CTM.{u})
    (hr : CTMRealizeIn r SatisfactionExtraction.V_eq_L_sentence.{u})
    (φ : ModalFormula α) :
    S42Derivable φ ↔ CTMForcingValidAt r φ
```

Il nome pieno è `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`.
Non restano premesse selected-generic, seed, normalized-name, shared-prefix o
product-complement: il costruttore concreto `concreteSmallSectionNameBoundConstructor`
è completamente istanziato.

## Perimetro esatto del claim

Il risultato è l'equivalenza S4.2 sul **cono di forcing sopra una radice CTM che
realizza la chiusa `V_eq_L_sentence`**. Non è un teorema full-frame su tutti i
CTM. In particolare, la release non rivendica:

- indipendenza della famiglia originale «`ω_n^L` non è cardinale»;
- preservazione universale del complemento per ogni generico del prodotto FSS2
  completo;
- controlli indipendenti full-frame fuori dal cono radicato;
- completezza S4.2 del frame delle valutazioni esterne arbitrarie, che è anzi
  separato da `forcingFrame_notS42` e `hamkins_lowe_external_validity_mismatch`.

Le vecchie voci di ledger lasciate aperte per queste strade alternative non sono
dipendenze del teorema finale. Il teorema prende `r` e `hr` come input: non
costruisce un CTM che realizza `V=L` né dimostra la consistenza di ZFC.

## Provenienza degli audit

Il manifesto `research/hamkins-lowe-current-aleph/checks/phase19-final-independent-audits.md`
fissa il candidato pre-integrazione con SHA `ff50d7bd…26231`; l'audit dei fattori
registra inoltre il modulo importato con SHA `5d24946e…7fc0`. Quei tre rapporti
sono evidenza semantica sui candidati, **non** audit del file finale con SHA
`9bcb489b…7eebd1`. Le build e gli `#print axioms` riportati sotto, insieme agli
audit documentali del sorgente corrente in `audits/`, forniscono invece evidenza
sulla release effettiva. Le due provenienze non vanno fuse.

## Gate di build e assiomi

Esiti della verifica di release, riproducibili con `results/HL_Integration/verify.sh`:

- `lake --wfail build Standalone.HL.HamkinsLoweFinal`: **3090 job, successo**;
- `lake --wfail build Standalone`: **8730 job, successo**;
- `lake env lean --stdin < results/HL_Integration/axiom-commands.txt`: successo;
- **108/108** report `#print axioms` sugli identificatori documentali: soltanto
  `propext`, `Classical.choice`, `Quot.sound`, eventualmente in sottoinsieme;
- **18/18 checksum** in `SHA256SUMS`: 17 sorgenti HL più `lakefile.toml`;
- scansione del codice di tutti i 17 file: zero `sorry`, `admit`,
  `native_decide`, `sorryAx`, `axiom`, `opaque`;
- le uniche 11 occorrenze lessicali di `axiom`/`opaque` sono prosa nei commenti
  (ad esempio «Axiom 4»), non dichiarazioni o tattiche; `check_sources.py`
  separa lessicalmente commenti e stringhe dal codice;
- il target finale ha esattamente gli assiomi standard
  `[propext, Classical.choice, Quot.sound]`.

La verifica aggregata precedente alla release documentale registra inoltre 2176
report nel target e 2238 nella build completa, tutti standard dopo aver ristampato
esternamente sette occorrenze di `choice` abbreviato da `open Classical`; vedi
`research/hamkins-lowe-current-aleph/checks/phase19-final-verification.log`.

Log locali: `build.log`, `build-standalone.log`, `axioms.log`,
`audit-summary.log`, `forbidden-constructs.log`, `checksums.log`,
`ledger-gate.log`, `paper-final.log` (copia stabile del log LaTeX usata da
`check_latex_quality.py`, anche dopo il cleanup degli ausiliari). Il gate Siege originale è conservato in
`research/hamkins-lowe-current-aleph/checks/phase19-final-ledger-gate.log`.

## I 17 moduli canonici

**Totale: 114.632 righe in 17 file.** La versione espansa, con hash e tutte le
dichiarazioni rappresentative, è in
`MODULES.md`; la stessa tabella canonica è installata in
`Standalone/HL/README.md`. Convenzione: `[P]` risultato concreto chiuso, `[C]`
riduzione con premessa semantica progettuale esplicita, `def` definizione o
costruttore. `[C]` non indica un buco di prova.

| # | File | Righe | Prime dichiarazioni documentate |
|---:|---|---:|---|
| 1 | `Standalone/HL/HamkinsLoweModal.lean` | 1389 | def `HamkinsLoweModal.ModalFormula`; def `HamkinsLoweModal.ModalFrame`; def `HamkinsLoweModal.S42Derivable`; … |
| 2 | `Standalone/HL/HamkinsLoweFiniteCanonicalCounterexample.lean` | 286 | def `HamkinsLoweModal.FiniteCanonicalCounterexample.IsRelativeMCS`; def `HamkinsLoweModal.FiniteCanonicalCounterexample.sixClosure`; [P] `HamkinsLoweModal.FiniteCanonicalCounterexample.six_formula_counterexample`; … |
| 3 | `Standalone/HL/HamkinsLoweIndependentControls.lean` | 909 | def `HamkinsLoweModal.IndependentControls.IndependentControlFamilyModal`; def `HamkinsLoweModal.IndependentControls.FiniteJoinPreOrder`; def `HamkinsLoweModal.IndependentControls.preLatticeLabel`; … |
| 4 | `Standalone/HL/HamkinsLoweIntegrationAudit.lean` | 314 | def `HamkinsLoweIntegrationAudit.CertifiedForcingExtends`; def `HamkinsLoweIntegrationAudit.sixFrame`; [P] `HamkinsLoweIntegrationAudit.sixWorld_no_join_left_right`; … |
| 5 | `Standalone/HL/ForcingModalHL.lean` | 507 | def `ForcingModalHL.SetSentence`; def `ForcingModalHL.ForcingExtends`; def `ForcingModalHL.ForcingBoxSyntax`; … |
| 6 | `Standalone/HL/ForcingErgodicHL.lean` | 818 | def `ForcingErgodicHL.Trajectory`; def `ForcingErgodicHL.bernoulliMeasure`; def `ForcingErgodicFrequency.HasFrequency`; … |
| 7 | `Standalone/HL/ZFCForcingHL.lean` | 3656 | def `ZFCForcingHL.ZFCTransModel`; def `ZFCForcingHL.ForcingPoset`; def `ZFCForcingHL.PNameGenericExtension`; … |
| 8 | `Standalone/HL/ZFCForcingTheorem.lean` | 14652 | def `ZFCForcingIntegration.canonicalUniformRepresentation`; def `ChoiceAssembly.pNameGenericExtension`; [P] `ZFCForcingIntegration.forcingTheoremHolds`; … |
| 9 | `Standalone/HL/ZFCCohenLevy.lean` | 20460 | def `ZFCCohenLevyAudit.NonAmalgamatingPair`; def `ZFCCohenLevy.levyForcingPoset`; def `Woodin.OrderType.forbiddenRelation`; … |
| 10 | `Standalone/HL/HamkinsLoweComplete.lean` | 751 | def `HamkinsLoweComplete.CTMRealizeIn`; def `HamkinsLoweComplete.CTMForcingBoxSyntax`; def `ZFCCohenLevy.FrameS42Audit.forcingFrame`; … |
| 11 | `Standalone/HL/ZFCForcingIteration.lean` | 1323 | [P] `ZFCForcingIteration.product_extension_eq_twoStep`; [P] `ZFCForcingIteration.ground_two_step_iteration_trans`; [P] `ZFCForcingIteration.ProductTruth.exists_product_generic_and_sentence_factor`; … |
| 12 | `Standalone/HL/HamkinsLoweMain.lean` | 2199 | def `HamkinsLoweMain.CTMForcingValidAt`; def `ZFCForcingIteration.General.TwoStepData.twoStepPoset`; [P] `ZFCForcingIteration.General.two_step_iteration_trans`; … |
| 13 | `Standalone/HL/HamkinsLoweUnconditional.lean` | 2662 | def `HamkinsLoweUnconditional.BoxSyntax.ctmForcingBoxSyntax`; [P] `HamkinsLoweUnconditional.ctmForcingTwoLaw_of_boxSyntax`; [P] `HamkinsLoweUnconditional.ProductProjection.groundGroundProductProjection`; … |
| 14 | `Standalone/HL/ZFCConstructibility.lean` | 2904 | def `ZFCConstructibility.LCarrier`; def `ZFCConstructibility.V_eq_L_of_satisfaction`; def `HamkinsLoweUnconditional.Constructibility.canonicalLLevel`; … |
| 15 | `Standalone/HL/ZFCSatisfactionAndSquares.lean` | 8678 | def `HamkinsLoweUnconditional.Constructibility.UniformSatisfactionFormula`; def `SatisfactionExtraction.V_eq_L_sentence`; def `SatisfactionExtraction.canonicalLLevel`; … |
| 16 | `Standalone/HL/S42Unraveling.lean` | 1185 | def `HamkinsLoweModal.S42Unraveling.SimplePaths.baledPreTree`; [P] `HamkinsLoweModal.S42Unraveling.finitePreLatticeCover`; [P] `HamkinsLoweModal.S42Unraveling.finitePreLatticeUnravelingReduction` |
| 17 | `Standalone/HL/HamkinsLoweFinal.lean` | 51939 | def `SwarmM3.Phase16FSS2.fss2Sentence`; def `SwarmM1.Phase19NameCount.smallSectionNames`; def `Phase19.RootedAssembly.concreteSmallSectionNameBoundConstructor`; … |

## Le cinque scoperte formalizzate nel paper

1. **Unraveling.** `finitePreLatticeCover` costruisce una copertura p-morfica di
   un frame S4.2 finito **rooted** su un baled pre-tree;
   `finitePreLatticeUnravelingReduction` chiude l'interfaccia per i controlli.
   Il controesempio a sei formule `six_formula_counterexample` separa la
   transitività globale canonica dalla relazione grezza su chiusure finite.
2. **Due semantiche distinte.** Woodin produce
   `exists_nonAmalgamatingPair` e quindi `forcingFrame_notS42`: la
   direttezza del frame generico arbitrario fallisce. La legge `.2` per la
   sintassi first-order è invece chiusa da `ctmForcingBoxSyntax`,
   `ctmForcingTwoLaw_of_boxSyntax` e dalla proiezione ground–ground;
   `ZFCForcingIteration.General.two_step_iteration_trans` chiude l'iterazione
   generale a due passi.
3. **Aritmetica interna.** `uniformSatisfactionFormula` è costruita da
   certificati finiti di Tarski; `V_eq_L_sentence` ha realizzazione esatta;
   `SwarmM1.Phase17NormalizedNames.internalInj_square_currentLAlephCardinal` dà il codice quadrato corrente;
   `canonicalCondensation_of_VEqualsL` trasferisce puntualmente
   `c(L_β) = L_(cβ)` senza identificare l'intero collasso con un livello.
4. **Switch e Delta-sistemi.** Gli switch GCH positivi sono de dicto su stadi
   `aleph_(omega+m+1)`, evitando sia l'ostruzione `no_oneStep_two_fixed_GCH_switches`
   sia il singolare `m=0`. `canonicalInternalDeltaSystems_of_pivotalRecursion`
   chiude il sistema Delta interno senza popular fibres o cardinalità esterna.
5. **FSS2.** I nomi normalizzati small-section hanno codici interni iniettivi e
   il bound nel successore corrente. L'inclusione letterale `P_k → P_(k+1)`
   riflette compatibilità; i fattori singoli ascendenti realizzano ogni pattern
   finito che estende i bottoni già premuti, preservando tutti i falsi richiesti,
   anche futuri. Non si assume la
   preservazione universale del prodotto pieno.

## Claim-to-Lean Status Table

| Claim | Stato | Evidenza/limite |
|---|---|---|
| Equivalenza S4.2 rooted sotto `V_eq_L_sentence` | **[P]** | `Phase19.RootedAssembly.hamkins_lowe_unconditional_rooted`; nessuna premessa residua oltre la radice. |
| Completezza finita astratta S4.2 | **[P]** | `HamkinsLoweModal.s42_finite_completeness`; non è da sola il teorema di forcing. |
| Unraveling pre-reticolare | **[P]** | `finitePreLatticeCover` e `finitePreLatticeUnravelingReduction`. |
| `.2` per la sintassi first-order concreta | **[P]** | Applicazione di `ctmForcingTwoLaw_of_boxSyntax` a `BoxSyntax.ctmForcingBoxSyntax`; il wrapper generico è [C] e non implica S4.2 per valutazioni esterne arbitrarie. |
| Non-amalgamazione del frame generico | **[P], negativo** | `exists_nonAmalgamatingPair`, `forcingFrame_notS42`. |
| Condensation puntuale e Delta interno | **[P]** | `canonicalCondensation_of_VEqualsL`, `canonicalInternalDeltaSystems_of_pivotalRecursion`. |
| Pattern finiti FSS2 sul cono | **[P]** | `exists_fss2PatternSequence` con costruttore concreto: ogni pattern finito che estende i bottoni già premuti, con `true` fuori dal dominio finito; non ogni sottoinsieme di \(\omega\) in un prodotto pieno. |
| Wrapper selected-generic/product/shared-prefix | **[C]** | Riduzioni compilate con premesse esplicite; non sono la dipendenza finale. |
| Bottoni originali `ω_n^L`, prodotto pieno universale, full-frame | **non rivendicati** | Restano fuori dal teorema finale e dalla sua catena di dipendenze. |

## File del pacchetto

- `README.md`: questo report;
- `MODULES.md`, `inventory.json`: inventario narrativo e dati;
- `audits/`: inventario modulare e audit scientifico indipendenti, letti e
  accettati dal coordinatore; in particolare `current-source-sections-*.md`
  contiene i tre audit accettati sul sorgente `9bcb…7eebd1`, e
  `current-source-coordinator-report.md` registra revisioni, correzioni e limiti
  (i membri non hanno rieseguito le build);
- `audits/publication-*`: referee editoriale JSL/JAR/Hexagon, con tre audit
  accettati su abstract/semantica, tutti i `proof`, TikZ/tipografia; il rapporto
  `publication-coordinator-report.md` documenta la revisione a 25 pagine e
  l'abstract di 201 parole;
- `SHA256SUMS`: 17 hash HL + `lakefile.toml`;
- `STANDALONE_LEAN_BASELINE.SHA256SUMS`: baseline congelata dei 17 file HL e
  dei 3 file PDL, richiesta obbligatoriamente da `verify.sh`;
- `generate_inventory.py`: rigenera inventario, tabelle, identificatori e comandi;
  con `--check` verifica gli hash senza riscrivere alcun file;
- `release-axiom-identifiers.txt`, `axiom-commands.txt`, `axioms.log`: audit via
  stdin, senza creare file `.lean`;
- `check_axioms.py`, `check_sources.py`, `check_build_axioms.py`, `verify.sh`:
  gate meccanici su identificatori, codice e tutti i report delle build;
- `build.log`, `build-standalone.log`, `build-axioms-summary.log`,
  `audit-summary.log`,
  `forbidden-constructs.log`, `checksums.log`, `ledger-gate.log`;
- `DOCUMENTATION_SHA256SUMS`: hash di paper, PDF, roadmap e documentazione di
  release, aggiornati dopo la compilazione finale.

`Verify.lean` è un artefatto storico lasciato invariato, come tutti i file Lean,
ed è esplicitamente escluso dal commit selettivo. L'audit corrente usa invece
`axiom-commands.txt` via stdin. Il manifest dei path destinati al commit è
`COMMIT_FILES.md`.

## Fonti

- Hamkins–Löwe, *The modal logic of forcing*, arXiv:math/0509616, Main Theorem 6.
- Hamkins–Leibman–Löwe,
  [Structural connections between a forcing class and its modal logic](https://arxiv.org/html/1207.5841),
  §4 aside: l'indipendenza dei bottoni originali non è nota; sono offerte famiglie
  alternative.
- Friedman–Fuchino–Sakai,
  [On the set-generic multiverse](https://arxiv.org/html/1607.01625v1),
  Proposizione 5.1: famiglia FSS2 e analisi above/below, nel contesto dichiarato
  dalla fonte (GCH sotto `aleph_omega` e `aleph_n = aleph_n^L` finiti, con
  `V=L` come esempio principale). La Prop. 5.1 appartiene a `1607.01625`, non
  a `1207.5841`.

## Preparazione Git

Nessun file `.lean` è stato modificato dal lavoro documentale: i 20 file in
`Standalone/` (17 HL + 3 PDL) sono confrontati con la baseline congelata inclusa
in `STANDALONE_LEAN_BASELINE.SHA256SUMS`. Il controllo è
`standalone-integrity.log`; `verify.sh` fallisce se la baseline manca o se uno
dei 20 file cambia. La regola mirata in `.gitignore` rende includibili i log di
questa directory senza alterare le regole per gli altri artefatti.

Il working tree conteneva già modifiche e file non tracciati non correlati in
`Collatz/`, `DeltaZPK/`, `Papers/`, `research/` e altre directory. Non sono stati
revertiti, spostati o inclusi nella release. Per questo il pacchetto è pronto per
un **commit selettivo** dei soli documenti indicati, non si dichiara un working
tree globalmente pulito. Nessun commit o push è effettuato da questo pacchetto.
