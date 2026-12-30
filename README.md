# Large girth and chromatic number with a 4-colourable side in every anticomplete pair (Erdős Problem #1111)

Problem page: https://www.erdosproblems.com/1111

All graphs are finite. Disjoint vertex sets A, B of a graph G are *anticomplete* if no edge of G
joins A to B. χ is the chromatic number and ω the clique number; χ(A) is the chromatic number of the
subgraph induced on A.

**The problem** (El-Zahar and Erdős, 1985). Is it true that for all t, c ≥ 1 there is d ≥ 1 such that
χ(G) ≥ d and ω(G) < t force anticomplete sets A, B with χ(A), χ(B) ≥ c?

## Prior and concurrent work

- M. El-Zahar and P. Erdős, *On the existence of two non-neighboring subgraphs in a graph*,
  Combinatorica 5 (1985), 295–300. They pose the question and prove that d exists when c = 3, for
  every t; the case c = 2 follows from a theorem of Wagon. So the statement holds for c ≤ 3.
- T. Nguyen, A. Scott and P. Seymour, *On a problem of El-Zahar and Erdős*, arXiv:2303.13449,
  J. Combin. Theory Ser. B 165 (2024), 211–222. A positive result of a different kind: one can
  require minimum degree at least c in G[A] and χ(B) ≥ c.
- C. Liu and B. Meng, *A disproof of the El-Zahar–Erdős conjecture*, arXiv:2611.24735 (18 November
  2026). **The negative answer to the problem is theirs.** For all d ≥ 1 and g ≥ 4 there is a graph
  with χ ≥ d and girth ≥ g in which every anticomplete pair has a side of chromatic number at most
  **6**, so the statement fails for t ≥ 3 and c ≥ 7. It is the first disproof we know of.
- G. Chen and S. Wang, *Coloring, complete pairs, and domination in tournaments*, arXiv:2612.23355
  (14 December 2026), Theorem 3.1. A related layered random graph, for every k ≥ 2 and g ≥ 8 with
  χ = k, again with the constant **6**.
- Lean proofs with the constant 6, all dated before ours:
  [r13n-group/erdos-1111-lean](https://github.com/r13n-group/erdos-1111-lean) (Liu and Meng's own
  manuscript and Lean repository; every girth),
  [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (triangle-free
  graphs), [tokengr1nder/Erdos1111](https://github.com/tokengr1nder/Erdos1111) (clique number below 4
  and c = 7), and [Javilop/erdos-1111-verification](https://github.com/Javilop/erdos-1111-verification)
  (a recheck of the latter).

Related work that does not bear on c ≥ 4 for general graphs (we have not checked its claims):

- Yi Yu, two preprints of 6 December 2026 (aiXiv 2612.02490 and 2612.02484; Zenodo
  [24894541](https://doi.org/10.5281/zenodo.24894541) and
  [24895426](https://doi.org/10.5281/zenodo.24895426)): positive results for intersection graphs of
  products of subtrees of finitely many trees.
- R. R. Kawane ([mrsoarer-rgb](https://github.com/mrsoarer-rgb/erdos-1111); Zenodo
  [25208040](https://doi.org/10.5281/zenodo.25208040),
  [25226503](https://doi.org/10.5281/zenodo.25226503),
  [25700373](https://doi.org/10.5281/zenodo.25700373)): the case c = 3 only (triangle-free graphs
  with no two anticomplete odd cycles).
- [Inaccessible-Aleph/erdos-1111-proofs](https://github.com/Inaccessible-Aleph/erdos-1111-proofs):
  a Lean proof of the El-Zahar–Erdős bound d(3,3) ≤ 8 (c = 3).

The record aiXiv 2611.01983 is an import of Liu and Meng's preprint, not a separate work.

## What this repository adds

**Theorem** (`PROVEN`). For all integers d ≥ 1 and g ≥ 4 there is a graph G with χ(G) ≥ d and girth
at least g such that every anticomplete pair A, B in G satisfies min{χ(A), χ(B)} ≤ **4**.

**Corollary** (`PROVEN`). For every t ≥ 3 and every c ≥ 5, no d has the property asked for. (Take
g = 4: then G has no triangle, so ω(G) < 3 ≤ t.)

The new part is the constant 4 in place of 6, which adds the cases c = 5 and c = 6. For t ≥ 3 the
statement is true for c ≤ 3 and false for c ≥ 5; the case **c = 4 is not settled** here or in any
source we found. For t ≤ 2 the statement holds trivially, because ω(G) < 2 gives χ(G) ≤ 1.

**What is taken from Liu and Meng.** The random graph on ordered blocks, the order on the block
pairs, conditions (L) and (S), and Steps 0 and 1 of the deterministic lemma (their Lemma 2). The
(L), (S) and short-cycle parts of the random-graph lemma are their Lemma 3. The deduction of the
theorem from the two lemmas follows their proof of Theorem 1: r = 2d + 2, the bound on independent
sets, and the deletion of one vertex per short cycle (a method going back to Erdős, 1959).

**What is new here.** Condition (N) on neighbourhoods in the random graph, its proof, and Steps 2 and
3 of the deterministic lemma. Liu and Meng colour the two sides of a cut in the block order with 3
colours each. We move the few vertices of the upper part that have a neighbour in a later block to
the lower part. The enlarged lower part still takes 3 colours, and the rest of the upper part is an
independent set, so 3 + 1 colours are enough. The Lean proof in this repository was written for this
work.

**A remark on c = 4** (`HEURISTIC`). For r ≥ 11 the same random graphs should contain anticomplete
pairs with both sides of chromatic number at least 4, so they would not decide c = 4. This is not
proved.

## The paper

[`paper/erdos-1111.pdf`](paper/erdos-1111.pdf) (8 pages), LaTeX source
[`paper/erdos-1111.tex`](paper/erdos-1111.tex). To rebuild:

```bash
cd paper
latexmk -pdf erdos-1111.tex
```

[`proof.md`](proof.md) is the earlier plain-text form of the same proof; it is the file the AI
referee checked, and the comments in the Lean code refer to its section numbers.

## Lean formalization

Lean 4.37.0 with mathlib v4.37.0. The main theorem is in
[`Erdos1111/Main.lean`](Erdos1111/Main.lean):

```lean
theorem Erdos1111.erdos_1111 (d g : ℕ) (hd : 1 ≤ d) (hg : 4 ≤ g) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (d : ℕ∞) ≤ G.chromaticNumber ∧ (g : ℕ∞) ≤ G.egirth ∧
      ∀ A B : Set V, Anticomplete G A B →
        min (G.induce A).chromaticNumber (G.induce B).chromaticNumber ≤ 4
```

- **External hypotheses:** none. No result from the literature is assumed; `hd` and `hg` are the
  ranges of d and g in the Theorem.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no added
  axiom. (`comparator/Headline/Challenge.lean` contains one `sorry` by design; it is the statement
  to be matched and is not part of the proof.)
- **Girth** is `SimpleGraph.egirth`, which is `⊤` for a graph without cycles.
- **Formalized:** the Theorem, including both lemmas. The Lean proof of the random-graph lemma uses
  an exponential-moment bound where the paper uses a factorial-moment bound.
- **Not formalized:** the Corollary (the step from the Theorem to "no such d exists"), the remark on
  c = 4, and the results of other authors listed above.

Build (needs [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain`):

```bash
lake exe cache get                  # download the mathlib build
lake build                          # the library Erdos1111
lake build Headline                 # comparator/Headline: Challenge and Solution
comparator/check-conformance.sh     # builds Headline and audits the axioms
```

To check the statement without trusting the project, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which imports only
mathlib and restates the definition the theorem needs. The
[leanprover/comparator](https://github.com/leanprover/comparator) run then checks that
`Challenge.lean` and `Solution.lean` state the same theorem and replays the proof in the nanoda kernel
and the Lean kernel. The commands are in [`comparator/README.md`](comparator/README.md); the workflow
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) runs them.

## Search for earlier work

On 29 December 2026 we searched arXiv, Hexagon, Project Diderot, aiXiv, Zenodo, HAL, zbMATH Open,
OpenAlex, OEIS, GitHub, the problem page with its forum thread, the Plasma AI Erdős wiki,
TheoremSearch, Matlas, the open web and our local library. We found no source with a constant below 6
and none settling c = 4. Not reached: MathSciNet, the direct search pages of viXra and rxiv, Wagon's
1980 paper (which bears only on c = 2), and the publisher's version of the Nguyen–Scott–Seymour paper.
Some outside material was read only as abstracts, statements or READMEs, so this is not a guarantee of
priority. If you know of earlier work, please open an issue.

## Files

- [`paper/`](paper/): the paper.
- [`proof.md`](proof.md): the plain-text proof.
- [`Erdos1111/Main.lean`](Erdos1111/Main.lean): the Lean proof; [`Erdos1111.lean`](Erdos1111.lean) is
  the library root.
- [`comparator/`](comparator/): the comparator gate.
- [`referee/`](referee/): the AI referee report and its numerical checks.
- [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json): citation and archive metadata.

## How this was produced and checked

- The proof was written by an AI agent (Anthropic Claude) during a pass over open Erdős problems in
  December 2026.
- One independent AI referee agent, also a Claude model, checked `proof.md` line by line; verdict
  **confirmed**. See [`referee/`](referee/). The report was written before the full Lean proof existed.
- The Lean proof was written by Claude agents on 26 December 2026.
- The paper was written by a Claude agent on 29 December 2026 from `proof.md`; the referee report does
  not cover its text.
- There has been no human peer review.

## How to cite

DOI (all versions): [10.5281/zenodo.25774641](https://doi.org/10.5281/zenodo.25774641).

See [`CITATION.cff`](CITATION.cff). In BibTeX:

```bibtex
@misc{McKenna2026Erdos1111,
  author       = {McKenna, Adam},
  title        = {Graphs of large girth and chromatic number in which every
                  anticomplete pair has a 4-colourable side},
  year         = {2026},
  howpublished = {\url{https://github.com/mysticflounder/erdos-1111}},
  doi          = {10.5281/zenodo.25774641},
  note         = {Version 1.0.0. Manuscript and Lean formalization}
}
```

Please cite Liu and Meng for the disproof of the El-Zahar–Erdős statement.

## Licence

See [`LICENSE`](LICENSE). The paper and the other text are under CC BY 4.0; the code, including all
Lean code, is under the MIT License.
