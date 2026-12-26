# Erdős Problem #1111: large chromatic number and large girth with every anticomplete pair 4-colourable on one side

Problem page: https://www.erdosproblems.com/1111

This repository proves that the El-Zahar–Erdős statement on anticomplete pairs fails for every
c ≥ 5 (and t ≥ 3), and contains a complete Lean 4 proof of the underlying theorem. The statement was
already known to fail for c ≥ 7, by Liu and Meng (November 2026). Our contribution is the constant 4
in place of their 6, which adds the cases c = 5 and c = 6.

## The problem

All graphs are finite. Disjoint vertex sets A, B of a graph G are *anticomplete* if no edge of G
joins A to B. χ is the chromatic number and ω the clique number; χ(A) is the chromatic number of the
subgraph induced on A.

El-Zahar and Erdős (1985): is it true that for all t, c ≥ 1 there is d ≥ 1 such that χ(G) ≥ d and
ω(G) < t force anticomplete sets A, B with χ(A) ≥ χ(B) ≥ c?

## The result

**Theorem.** For all integers d ≥ 1 and g ≥ 4 there is a finite graph G with χ(G) ≥ d and girth at
least g such that every anticomplete pair A, B in G satisfies min{χ(A), χ(B)} ≤ 4.

**Corollary.** For every t ≥ 3 and every c ≥ 5, no d has the property asked for. (Take g = 4: then G
has no triangle, so ω(G) < 3 ≤ t.)

What this leaves open for t ≥ 3: the statement is true for c ≤ 3 (El-Zahar and Erdős) and false for
c ≥ 5. The case c = 4 is not settled here or in any source we read. For t ≤ 2 the statement holds
trivially, because ω(G) < 2 gives χ(G) ≤ 1.

The full proof is in [`proof.md`](proof.md). Its Section 5, on why this construction should not
decide c = 4, is a heuristic remark and not part of the proof.

## What is new and earlier work

**Earlier results**

- M. El-Zahar and P. Erdős, *On the existence of two non-neighboring subgraphs in a graph*,
  Combinatorica 5 (1985), 295–300. They pose the question and prove it for c ≤ 3 and every t. (We
  cite this from later papers; we did not read the 1985 paper itself.)
- T. Nguyen, A. Scott and P. Seymour, *On a problem of El-Zahar and Erdős*, arXiv:2303.13449,
  J. Combin. Theory Ser. B 165 (2024), 211–222. A positive result of a different kind: one can
  require minimum degree at least c in G[A] and χ(B) ≥ c.
- C. Liu and B. Meng, *A disproof of the El-Zahar–Erdős conjecture*, arXiv:2611.24735 (18 November
  2026). This is the first disproof we know of. Their Theorem 1 is our theorem with 6 in place of 4, so the
  statement fails for t ≥ 3 and c ≥ 7.
- G. Chen and S. Wang, *Coloring, complete pairs, and domination in tournaments*, arXiv:2612.23355
  (14 December 2026), Theorem 3.1. A related layered random graph, for every girth g ≥ 8,
  again with the constant 6.
- Lean proofs with the constant 6, all earlier than ours:
  [r13n-group/erdos-1111-lean](https://github.com/r13n-group/erdos-1111-lean) (every girth; the
  closest to ours, `counterexample_large_girth`),
  [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (triangle-free
  graphs), and [tokengr1nder/Erdos1111](https://github.com/tokengr1nder/Erdos1111) (clique number
  below 4 and c = 7).

**What is taken from Liu and Meng.** The random graph on ordered blocks, the order on the block
pairs, conditions (L) and (S) of `proof.md`, and Steps 0 and 1 of its Lemma 1.

**What is ours.** Condition (N) on neighbourhoods in the random graph, and Steps 2 and 3 of Lemma 1.
Liu and Meng colour the two sides of a cut in the block order with 3 colours each. We move the few
vertices of the upper part that have a neighbour in a later block to the lower part. The enlarged
lower part still takes 3 colours, and the rest of the upper part is an independent set, so 3 + 1
colours are enough. The Lean proof is also ours.

**Search for earlier work.** On 24 and 26 December 2026 we searched arXiv, GitHub, Zenodo and the
problem page with its forum thread, and found no earlier source with a constant below 6. Some sources
were read only in part, and some could not be retrieved, so this is not a guarantee of priority. If
you know of earlier work, please open an issue.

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

- **External hypotheses:** none. The result is unconditional; `hd` and `hg` are the ranges of d and g
  in the Theorem.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no added
  axiom.
- **Girth** is `SimpleGraph.egirth`, which is `⊤` for a graph without cycles.
- **Not formalized:** the Corollary (the step from the Theorem to "no such d exists") and Section 5
  of `proof.md`.

Build:

```bash
lake exe cache get     # download the mathlib build
lake build             # the project library Erdos1111
```

Check the statement without trusting the project: read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which imports only
mathlib and restates every definition the theorem needs. Then run

```bash
comparator/check-conformance.sh    # build both modules and audit the axioms
```

and the [leanprover/comparator](https://github.com/leanprover/comparator), which checks that
`Challenge.lean` and `Solution.lean` state the same theorem and replays the proof in the nanoda kernel
and the Lean kernel. The commands are in [`comparator/README.md`](comparator/README.md).

## Files

- [`proof.md`](proof.md): the informal proof.
- [`Erdos1111/Main.lean`](Erdos1111/Main.lean): the full Lean proof.
- [`comparator/`](comparator/): the comparator gate.
- [`Lemma1.lean`](Lemma1.lean): an earlier Lean check of the block argument in Lemma 1 only,
  superseded by the full proof and not part of the library. Run it with `lake env lean Lemma1.lean`.
- [`ref1_checks.py`](ref1_checks.py): the referee's numerical checks of the constants and of the
  order on the block pairs. Run it with `uv run ref1_checks.py`.
- [`referee/1111-proof1.json`](referee/1111-proof1.json): the referee report.

## How this was produced and checked

- The proof was written by an AI agent (Anthropic Claude) during a sweep of the Erdős problems in
  December 2026.
- One independent AI referee agent, also a Claude model, checked it line by line; verdict
  **confirmed**. The report was written before the full Lean proof existed, so it mentions only
  `Lemma1.lean`.
- The Lean proof was written by Claude agents on 26 December 2026.
- There has been no human peer review.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code, including the Lean code.
