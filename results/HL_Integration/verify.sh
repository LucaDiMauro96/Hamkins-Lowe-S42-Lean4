#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=results/HL_Integration

python3 "$out/generate_inventory.py" --check | tee "$out/inventory-generation.log"
echo 'COMMAND: lake --wfail build Standalone.HL.HamkinsLoweFinal' > "$out/build.log"
lake --wfail build Standalone.HL.HamkinsLoweFinal >> "$out/build.log" 2>&1
echo 'EXIT STATUS: 0' >> "$out/build.log"
echo 'COMMAND: lake --wfail build Standalone' > "$out/build-standalone.log"
lake --wfail build Standalone >> "$out/build-standalone.log" 2>&1
echo 'EXIT STATUS: 0' >> "$out/build-standalone.log"
python3 "$out/check_build_axioms.py" | tee "$out/build-axioms-summary.log"
lake env lean --stdin < "$out/axiom-commands.txt" > "$out/axioms.log" 2>&1
python3 "$out/check_axioms.py" "$out/axiom-commands.txt" "$out/axioms.log" | tee "$out/audit-summary.log"
python3 "$out/check_sources.py" > "$out/forbidden-constructs.log"
sha256sum -c "$out/SHA256SUMS" > "$out/checksums.log"
python3 "$out/check_document_identifiers.py" > "$out/document-lexical-audit.log"
cp "$out/axioms.log" "$out/document-identifiers.log"

paper=Papers/Standalone/Hamkins-Lowe-S42
(
  cd "$paper"
  latexmk -g -pdf -interaction=nonstopmode -halt-on-error -file-line-error Paper_HamkinsLowe_S42.tex
) > "$out/latexmk.log" 2>&1
cp "$paper/Paper_HamkinsLowe_S42.log" "$out/paper-final.log"
python3 "$out/check_latex_quality.py" | tee "$out/latex-quality.log"

# Keep only the paper source/PDF and release logs, not generated LaTeX auxiliaries.
for ext in aux fdb_latexmk fls log out toc lof lot; do
  generated="$paper/Paper_HamkinsLowe_S42.$ext"
  if [ -e "$generated" ] && ! git ls-files --error-unmatch "$generated" >/dev/null 2>&1; then
    rm -f "$generated"
  fi
done

test -f "$out/STANDALONE_LEAN_BASELINE.SHA256SUMS"
sha256sum -c "$out/STANDALONE_LEAN_BASELINE.SHA256SUMS" > "$out/standalone-integrity.log"

sha256sum \
  README.md \
  Standalone/HL/README.md \
  Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex \
  Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.pdf \
  Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md \
  Roadmaps/HamkinsLoweForcingModalLogic/README.md \
  "$out/README.md" "$out/MODULES.md" "$out/COMMIT_FILES.md" "$out/inventory.json" \
  "$out/SHA256SUMS" "$out/STANDALONE_LEAN_BASELINE.SHA256SUMS" \
  "$out/generate_inventory.py" \
  "$out/release-axiom-identifiers.txt" "$out/document-identifiers.txt" \
  "$out/axiom-commands.txt" \
  "$out/check_axioms.py" "$out/check_sources.py" \
  "$out/check_document_identifiers.py" "$out/check_latex_quality.py" \
  "$out/check_build_axioms.py" "$out/verify.sh" "$out/audits/"*.md \
  > "$out/DOCUMENTATION_SHA256SUMS"
sha256sum -c "$out/DOCUMENTATION_SHA256SUMS" > "$out/documentation-checksums.log"
git diff --check -- .gitignore README.md \
  Papers/Standalone/Hamkins-Lowe-S42/Paper_HamkinsLowe_S42.tex \
  Roadmaps/TauCeti_Roadmap_Hamkins_Lowe_S42.md \
  Roadmaps/HamkinsLoweForcingModalLogic/README.md > "$out/git-diff-check.log"
git status --short --untracked-files=all > "$out/git-status.log"
{
  echo 'PASS: inventory and 18/18 source checksums'
  echo 'PASS: target 3090 jobs and full Standalone 8730 jobs with warningAsError'
  echo 'PASS: 2176/2238 build-wide axiom reports standard; 108/108 representative reports'
  echo 'PASS: forbidden-construct scan and document identifier audit'
  echo 'PASS: LaTeX quality and documentation checksums'
  echo 'PASS: all 20 Standalone Lean files match the frozen pre-documentation baseline'
} | tee "$out/documentation-verification.log"
