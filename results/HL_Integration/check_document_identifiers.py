#!/usr/bin/env python3
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2]
full = set((root / 'results/HL_Integration/document-identifiers.txt').read_text().splitlines())
paper = (root / 'Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex').read_text()
hl = (root / 'Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md').read_text()
pdl = (root / 'Roadmaps/TauCeti_Roadmap_PDL_Forcing_Modal_Logic.md').read_text()
pdl_new = pdl[pdl.index('## Milestone 3 '):pdl.index('## References')]
candidates = set()
for text in (paper, hl, pdl_new):
    spans = re.findall(r'\\lean\{([^{}]*)\}', text) + re.findall(r'`([^`\n]+)`', text)
    for span in spans:
        for token in re.findall(r'[A-Za-z][A-Za-z0-9_.]*', span):
            if '_' in token or '.' in token:
                candidates.add(token)

# Explicitly documented open goals, namespaces, standard axioms, and filenames.
allowed = {
    'CHSentence', 'CH_is_switch', 'CH_frequency_weight_dependence', 'fin_cases',
    'hamkins_lowe_completeness', 'ForcingTrajectory', 'ZFCProvesForcing',
    'Add', 'Col', 'Bijection', 'M[G]', 'G', 'M', 'N', 'P', 'Type', 'Type u',
    'Classical.choice', 'Quot.sound', 'propext',
    'ForcingErgodicFrequency.Integration',
    'ForcingErgodicHL.lean', 'ForcingModalHL.lean', 'HL_Integration',
    'HamkinsLoweFiniteCanonicalCounterexample.lean',
    'HamkinsLoweIndependentControls.lean', 'HamkinsLoweIntegrationAudit.lean',
    'HamkinsLoweModal.FiniteCanonicalCounterexample',
    'HamkinsLoweModal.IndependentControls', 'HamkinsLoweModal.lean',
    'ImproveModel.lean', 'PDLAsymptoticCompleteness.lean',
    'PDLFiniteCompleteness.lean', 'PDLStrongCompleteness.lean',
    'Paper_HamkinsLowe_S42.tex', 'Paper_PDL_FiniteCompleteness.tex',
    'README.md', 'Suggested.lean', 'TauCeti_Roadmap_Hamkins_Lowe_S42.md',
    'TauCeti_Roadmap_PDL_Forcing_Modal_Logic.md', 'Verify.lean',
    'axioms.log', 'build.log', 'checksums.log', 'native_decide', 'p_z',
    'standalone.log', 'summary.log', 'verify.sh',
    'HamkinsLoweFinal.lean', 'MODULES.md', 'lakefile.toml', 'proof.md',
    'Standalone.HL.HamkinsLoweFinal', 'L_', 'P_', 'P_k', 'P_m', 'P_m.P',
    'aleph_', 'build-standalone.log', 'document-identifiers.log',
}
def known(token):
    return token in full or token in allowed or any(name.endswith('.' + token) for name in full)
unknown = sorted(token for token in candidates if not known(token))
if unknown:
    raise SystemExit('unverified Lean-like tokens:\n' + '\n'.join(unknown))
print(f'OK: {len(candidates)} Lean-like tokens checked; no unresolved identifiers outside documented open goals/namespaces/files')
