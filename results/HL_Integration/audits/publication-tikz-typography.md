# TikZ, typography, references, listings, tables, and examples audit

**Direction:** d3 (member m3)  
**Mode:** read-only publication audit. I did not edit the paper, any Lean source, any roadmap, or any release file; I did not compile TeX or run a release script. I rendered pages only from the already existing PDF for visual inspection.

## 1. Evidence and snapshot discipline

The coordinator is editing the `.tex` concurrently. Consequently, **environment names and quoted source fragments are the stable anchors below**; line numbers refer to the latest reads and may move.

- Initial audited paper/PDF pair: source `69a6b1cd25e98b272aa6a01efed8b24a143a5cfa5af487c572120e8bca45fa12`, PDF `5fb6ddfa9c793a4f70d7e1d661bf9ef7c6bac016fdbfc18fd6fe66042d9ed009`, 22 pages.
- `results/HL_Integration/latex-quality.log` passes exactly that **old** source/PDF pair. It is not evidence that the live revised source compiles.
- The latest spot-check of the remaining paper defects used live-source snapshot `25d2906403365fbbf0fc47683af1dd6ec72e807d20790006ab8f57e7ed545583`. Some line anchors immediately below come from reads within a few revisions of that snapshot.
- The pinned final Lean module remains the separate artifact with SHA-256 `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`. Nothing recommended here requires changing a `.lean` file.
- I read all seventeen `Standalone/HL/*.lean` import lists. The dependencies drawn in Figure 1 are genuine imports; the required correction is routing and visual semantics, not inventing or deleting dependencies.

### Already addressed in the live source; retain these fixes

1. Both figures now have prose references: `Figure~\ref{fig:module-dag}` immediately before Figure 1 (about line 420), and `Figure~\ref{fig:fss2-iteration}` immediately before Figure 2 (about line 2006).
2. Both `\resizebox` commands now use `0.98\textwidth`, not exactly `\textwidth` (about lines 425 and 2011).
3. Figure 2 now contains explicit $w_i$ and $w_{i+1}$ nodes and an edge labelled `factor $i$` between them (about lines 2022–2031).
4. The long Section 9 title has been shortened to `Verification Matrix, Audit Methodology, and Release Artifacts` (about line 2086), avoiding the old PDF’s bad `Re-/lease` break.
5. A shared `example` theorem environment and substantive worked examples are now present, including `\label{sec:worked-control}`. This is preferable to adding further release narration.
6. Both module-census groups have been raised from `\tiny` to `\scriptsize` (now about lines 431 and 452). Retain that correction.
7. The coordinator has updated `results/HL_Integration/check_latex_quality.py:40–45` to require 22–25 pages in both the condition and the diagnostic/PASS messages. This was a genuine gate mismatch in the earlier snapshot and is now resolved.

The old PDF nevertheless remains useful as a visual baseline: its page 5 showed the dense DAG and 5-point census; page 19 showed touching FSS2 callouts; page 20 showed the overlong section-heading break; page 22 had enough whitespace to absorb mathematical expansion without shrinking fonts.

## 2. Priority edit list for the remaining live-source defects

| Priority | Anchor | Finding | Required action |
|---|---|---|---|
| P0 | Figure 1, `\draw[dep] (controls) -- (unravel);` | With `audit` at $x=2.4$ between `controls` at $0$ and `unravel` at $4.8$, the straight edge passes through `IntegrationAudit`. | Re-lay layer I as below, or route this edge around `audit`; do not merely draw it on a background layer. |
| P0 | Figure 1, `\draw[dep] (fmodal.west) -- ++(-1.8,0) |- (complete.west);` | The vertical channel crosses the left layer-III label. Worse, the last horizontal segment approaches `complete.west` from the right and therefore crosses the `Complete` node itself. | Replace by the distinct-anchor route below; never route to a west anchor from inside/right of the node. |
| P0 | Figure 1, `\draw[dep] (unravel.south) -- ++(0,-2.55) -| (complete.north);` | Its long vertical channel at the `Complete` $x$-coordinate crosses the left layer-III label. It also converges ambiguously with the other two incoming edges. | Use the right-hand channel and `complete.60` target below; give the other two imports `complete.120` and `complete.north`. |
| P0 | Figure 2, `(high)` at `(2.4,-2.1)`, `(low)` at `(9.0,-2.1)` | The latest boxes are disjoint, but clearance is only $6.6-(6.0+2\cdot0.20)=0.2$ cm before scaling. The earlier PDF had an actual overlap. | Move the centres to $2.2$ and $9.4$, giving $7.2-6.4=0.8$ cm nominal clearance. |
| P1 | Figure 2, callouts to `w0.south` and `wN.south` | The two preservation regimes apply at every nontrivial step, not only at the first and last nodes. | Attach them to distinct lower anchors of `wj` ($w_{i+1}$), or remove the arrows and state that both notes annotate the generic edge. |
| P1 | Figure 2, final edge text `last factor` | With $w_i$ defined as the stage-$N=i$ witness, the final possible nontrivial factor is $N-1$. | Label it `factor $N-1$` and add the stage convention to the caption. |
| P1 | Figure 1, `module/.style ... font=\tiny` and layer-IV spacing $2.2$ cm | The old PDF visibly used approximately 5-point module text. Increasing font size without fixing `inner sep` and spacing would cause new collisions. | Use `font=\scriptsize`, fixed `inner sep=1pt`, and 2.4 cm layer-IV spacing as below. |
| P2 | Module census, now `\scriptsize` with `p{0.34\linewidth}` (about lines 431–455) | The serious 5-point problem is fixed; robustness of the longest 45-character filename and dense rows can still be improved. | Optional: use module column `p{0.38\linewidth}` and modest row stretch. Spend a page if necessary; do not shrink back to `\tiny`. |
| P1 | Paper, `The current monograph is 22 pages.` (about line 2293) | This becomes false as soon as the accepted revisions alter pagination. | Replace with `The final page count and source/PDF hashes are recorded ...`; let the log state the number. |
| P2 | `\begin{lstlisting}[language=bash]` (about line 2297) | This listing alone does not inherit the `lean` style’s `fullflexible`, `breaklines`, and footnotesize setup. The old PDF extraction showed awkward fixed-column spacing. | Use a small dedicated `console` style, or minimally `[style=lean,language=bash]`. |
| P2 | Three `raggedright` blocks (about lines 327, 989, 2285) | Whole mathematical paragraphs become inconsistently aligned merely to avoid local identifier line-breaking. | Retain ordinary justification in the first two mathematical blocks; reword an offending identifier if needed. The release-path paragraph may remain ragged-right if actually necessary. |
| P2 | Bibliography | Static parsing found no undefined citation keys, but `Lean4`, `Mathlib2020`, `Jech`, and `HLIntegration` were uncited. | Cite Lean/Mathlib at the first introduction of the artifact, `HLIntegration` in Release artifacts, and Jech at the relevant standard set-theory conventions—or remove any source not actually used. |

## 3. Figure 2: minimal collision-free and mathematically indexed patch

The current generic edge is now correct. The following is a **small further patch**, not a full redraw and not compile-tested.

### 3.1 Replace the two note centres and callouts

At `\node[note] (high)` through the two grey callout `\draw` commands:

```latex
  \node[note] (high) at (2.2,-2.1) {\textbf{Lower coordinate \(j<i\): high-factor closure}\par
    \(i=j+1\): successor-boundary inactivity\par
    \(j+2\le i\): large-index no-new-short-functions\par
    preserves power sets and both successors};
  \node[note] (low) at (9.4,-2.1) {\textbf{Higher coordinate \(i<j\): normalized names}\par
    \(\operatorname{SetAt}(P_i,\kappa_j)\) from inactivity at \(i\)\par
    \(P_i.P\hookrightarrow\mathcal P(\kappa_j)\) from inactivity at \(j\)\par
    current GCH and small-section name bounds};
  \draw[->,gray!65!black] (high.north) to[out=80,in=240] (wj.240);
  \draw[->,gray!65!black] (low.north) to[out=100,in=300] (wj.300);
```

The angle anchors keep the arrowheads separated. Both notes now visibly annotate the same generic nontrivial step.

### 3.2 Make the last index and invariant placement exact

Replace:

```latex
  \draw[arrow] (dots2) -- node[above,font=\scriptsize]{last factor} (wN);
```

with:

```latex
  \draw[arrow] (dots2) -- node[above,font=\scriptsize]{factor \(N-1\)} (wN);
```

Move `(inv)` from `(5.75,-4.25)` to `(6.05,-4.25)`, centred under the revised chain and notes.

### 3.3 Caption addition

Prepend the following sentence to the existing caption and remove the now-duplicative wording if a shorter caption is needed:

```latex
Here \(w_i\) denotes the witness at induction stage \(N=i\); a nontrivial
edge \(w_i\to w_{i+1}\) presses factor \(i\), while skipped steps are identities.
```

This makes the diagram agree with `exists_fss2PatternSequence`: stage $N$ controls true coordinates $k<N$, and the successor step processes coordinate $N$.

## 4. Figure 1: a concrete DAG re-layout and routing blueprint

The following coordinates avoid all three known node/label intersections while preserving every displayed dependency. It is a **source-level blueprint for the coordinator to compile and inspect**, not a claimed tested replacement.

### 4.1 Styles: fixed padding and legible text

At `module/.style` add fixed `inner sep` and replace `\tiny`:

```latex
  module/.style={draw, rounded corners, align=center, text width=2.05cm,
    minimum height=0.68cm, inner sep=1pt, font=\scriptsize, fill=white},
  release/.style={dashed,fill=gray!5},
```

Fixed padding is important: a font-relative default `inner sep` grows with the font and can defeat the wider spacing.

Apply `release` to `six`, `audit`, and `ergodic`. These are precisely the three displayed release components outside `HamkinsLoweFinal`’s import closure identified in the surrounding prose.

### 4.2 Layer I: separate the main chain from release-only side modules

Replace the five node positions in `local bounding box=L1` with:

```latex
    \node[module] (modal) at (-4.8,0) {HamkinsLowe\\Modal};
    \node[module] (controls) at (-2.4,0) {Independent\\Controls};
    \node[module] (unravel) at (0,0) {S42\\Unraveling};
    \node[module,release] (six) at (-4.8,1.35) {FiniteCanonical\\Counterexample};
    \node[module,release] (audit) at (-2.4,1.35) {Integration\\Audit};
```

Now `modal→controls→unravel` has no intervening node, and the two side imports have short, distinct routes.

### 4.3 Layer IV: make adjacent arrows longer than their arrowheads

Use 2.4 cm spacing rather than 2.2 cm:

```latex
    \node[module] (complete) at (-6.0,-6.0) {HamkinsLowe\\Complete};
    \node[module] (iter) at (-3.6,-6.0) {Forcing\\Iteration};
    \node[module] (main) at (-1.2,-6.0) {HamkinsLowe\\Main};
    \node[module] (uncond) at (1.2,-6.0) {HamkinsLowe\\Unconditional};
    \node[module] (construct) at (3.6,-6.0) {ZFC\\Constructibility};
    \node[module] (satisfy) at (6.0,-6.0) {Satisfaction\\AndSquares};
```

Move only the layer-III label above the right of its frame, freeing the left channel used by `fmodal→complete`:

```latex
  \node[lab,anchor=south east] at ([yshift=1mm]F3.north east)
    {III. ZFC/forcing};
```

### 4.4 Replace the dependency draw block

```latex
  \draw[dep] (modal.north) -- (six.south);
  \draw[dep] (modal.70) -- (audit.south west);
  \draw[dep] (modal.east) -- (controls.west);
  \draw[dep] (modal) -- (fmodal);
  \draw[dep] (controls.east) -- (unravel.west);
  \draw[dep] (fmodal.south) -- (complete.120);
  \draw[dep] (zfc.east) -- (theorem.west);
  \draw[dep] (theorem.east) -- (cohen.west);
  \draw[dep] (cohen.south) -- (complete.north);
  \draw[dep,rounded corners=2mm]
    (unravel.east) -| (5.8,-4.75) -- (complete.60);
  \draw[dep] (complete.east) -- (iter.west);
  \draw[dep] (iter.east) -- (main.west);
  \draw[dep] (main.east) -- (uncond.west);
  \draw[dep] (uncond.east) -- (construct.west);
  \draw[dep] (construct.east) -- (satisfy.west);
  \draw[dep] (satisfy.south) -- (final.north);
```

The three imports into `Complete` are ordered left-to-right by both source and target: `fmodal→complete.120`, `cohen→complete.north`, and `unravel→complete.60`. The last path stays to the right of layers II–III until it is below their nodes, then approaches from above-right. There is no final segment through `Complete`, and no channel through the relocated layer-III label.

### 4.5 Caption semantics

Replace the first part of the caption with:

```latex
\caption{Principal import dependencies by layer. An arrow \(A\to B\) means
that module \(B\) imports module \(A\). Dashed nodes are verified release
components outside the import closure of \leanfile{HamkinsLoweFinal.lean}.
Every named module is a complete source in \leanfile{Standalone/HL/}.}
```

This is clearer than calling the integration audit simply “independent”: it does import `HamkinsLoweModal`, but it is independent of the final theorem’s import closure.

## 5. Tables and listings

### 5.1 Module census

Both census groups now correctly use `\scriptsize`; retain that change. For additional robustness, insert the following local declaration in each group and change `p{0.34\linewidth}` to `p{0.38\linewidth}`:

```latex
\renewcommand{\arraystretch}{1.08}
```

The longest displayed filename is 45 characters (`HamkinsLoweFiniteCanonicalCounterexample.lean`); the extra column width gives it a better chance to remain intact while `tabularx` absorbs the reduction in the final `X` column.

Keep the two blocks as intentional break points. If the page break occurs between them, label the second `Exact module census (continued)` in prose. Do not reduce back to `\tiny` merely to keep the declaration-status subsection on the same page.

### 5.2 Verification matrix

The two matrix blocks already use `\scriptsize` and `tabularx`, with ragged-right fixed columns and an `X` scope column. That is a sound width strategy. Keep them nonfloating/breakable; wrapping the entire matrix in one unbreakable `table` float would make pagination worse.

If the revised matrix exceeds a page, use a real `longtable` with repeated `\endhead`, not smaller type. If it stays on one page, a local `\renewcommand{\arraystretch}{1.05}` is sufficient. No table caption or label is necessary unless the prose refers to it by number; the current “verification matrix” prose is an acceptable inline-display convention.

### 5.3 Listings

Positive static findings:

- There are 54 `lstlisting` environments in the revised source.
- Every non-ASCII character occurring inside a listing is covered by the preamble’s `literate` table.
- No physical source line inside a listing exceeded 80 characters in the checked snapshot.
- `style=lean` already has `columns=fullflexible`, `breaklines=true`, and `breakatwhitespace=false`.

For additional clarity of automatically wrapped Lean identifiers, consider a visible continuation marker such as `postbreak=\mbox{\textcolor{gray}{$\hookrightarrow$}\space}`; this is optional and must be checked for its effect on line breaks.

For the shell commands, either use `[style=lean,language=bash]` or define:

```latex
\lstdefinestyle{console}{
  basicstyle=\ttfamily\footnotesize,
  columns=fullflexible,
  keepspaces=true,
  frame=single,
  breaklines=true,
  breakatwhitespace=false
}
```

Do not use `\seqsplit` on complete shell commands: it would obscure argument boundaries and encourage copied commands to break in misleading places.

## 6. Examples and substantive page-budget policy

The newly inserted worked ten-world cover and FSS2/GCH-switch examples are the right kind of expansion. Further general architecture or audit-history prose is not needed.

If the compiled revision is below 22 pages, one compact mathematical addition remains useful immediately after Figure 2: the five-coordinate pattern $(T,F,T,F,T)$, with all five buttons initially false and values outside the finite domain set to true.

- At $i=0$, press factor 0; higher false coordinates 1 and 3 exercise normalized-name preservation, while future true coordinates 2 and 4 also remain false until their turns.
- At $i=1$, skip the requested-false coordinate.
- At $i=2$, press factor 2; lower false coordinate 1 uses high-factor closure, higher false coordinates 3 and 4 use normalized names, and old true coordinate 0 persists.
- At $i=3$, skip.
- At $i=4$, press factor 4; lower false coordinates 1 and 3 use high-factor closure, and old true coordinates 0 and 2 persist.

This is a genuine illustration of both preservation regimes and of why future requested-true buttons are not lost early. If the revision is already 23–25 pages, omit it rather than crowding the figures or reducing font sizes.

If the final document exceeds 25 pages, first consolidate duplicated release-history and audit-process prose. Do **not** recover space by shrinking the census, matrix, or diagrams below `\scriptsize`, reducing the 2 cm margins, or suppressing mathematical proof details.

## 7. Final editorial and verification checklist

The coordinator should perform these checks on the **new** source/PDF pair after all concurrent edits stop:

- [ ] Confirm that the updated `check_latex_quality.py` still accepts exactly 22–25 pages at lines 40–45 and that its PASS text says 22–25, not 18–22.
- [ ] The paper no longer hard-codes “22 pages”; the recorded source and PDF hashes match the files actually inspected.
- [ ] LaTeX exits successfully with no undefined references/citations, no missing characters, no `??`, and no overfull box greater than 2 pt. The existing script is stricter—it rejects every `Overfull`/`Underfull` line—and retaining that stricter gate is reasonable.
- [ ] At 100% zoom, Figure 1 has no edge through a module or layer label; its three arrowheads at `Complete` are distinct; all module names are legible.
- [ ] Figure 2’s note boxes have visible white space between them; its two callouts terminate at the generic $w_{i+1}$ step, not at $w_0$ and $w_N$; the final edge says $N-1$.
- [ ] Both captions state their conventions, and both existing `Figure~\ref{...}` calls remain immediately before their figures.
- [ ] The census and matrix are at least `\scriptsize`; long filenames and Lean identifiers are neither clipped nor silently corrupted.
- [ ] No subsection heading or worked example is stranded at a page bottom; inspect especially the transitions into Sections 8 and 9 after reflow.
- [ ] All four previously uncited bibliography entries are either cited in appropriate mathematical/artifact contexts or removed.
- [ ] `pdffonts` still reports embedded fonts (`emb=yes`) throughout. It did so for the old PDF, but this must be rechecked after rebuilding.
- [ ] The final Lean module hash remains `9bcb489be20339dca8ba8b8340e6f2bc5e4f8325c7456672344377a147eeebd1`, and the frozen Lean-source baseline still verifies that no verified `.lean` file changed.
- [ ] The old `latex-quality.log` PASS is not reused as evidence for a newer `.tex`; freshness checks must pass after the final compile.

## 8. What this audit did not establish

I did not compile any of the proposed TikZ changes and did not establish a new page count. The coordinate recommendations are derived from the source geometry and the old rendered defects, but only a fresh compile can confirm bounding boxes, float placement, effective scaled font sizes, and the 22–25-page constraint. I also did not rerun Lean verification; my use of the Lean sources here was limited to reading import declarations to check the DAG’s dependency meaning.
