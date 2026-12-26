/-
Copyright (c) 2026 mysticflounder.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Erdős problem 1111, constant 4: comparator challenge module (mathlib only)

This file imports mathlib only. It restates the one definition that the headline statement needs
(`Headline.Anticomplete`) and states the headline theorem with a `sorry` proof. A reader of this
file sees exactly what is claimed and does not have to trust any definition of the project.

`Solution.lean` in this directory contains the same definition and the same statement, and proves
the statement from the project theorem `Erdos1111.erdos_1111`. The leanprover/comparator run checks
that the two modules agree and that the proof uses only the axioms listed in `config.json`.

Reading notes: `G.induce A` is the subgraph of `G` induced on `A`, and `chromaticNumber` takes values
in `ℕ∞`. `SimpleGraph.egirth` is the length of a shortest cycle, and `⊤` if there is no cycle. The
vertex type `V` is finite.
-/

namespace Headline

/-- `A` and `B` are *anticomplete* in `G`: they are disjoint and no edge of `G` joins `A` to `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- For all `d ≥ 1` and `g ≥ 4` there is a finite graph with chromatic number at least `d` and girth
at least `g` in which every anticomplete pair has a side of chromatic number at most `4`. -/
theorem erdos_1111 (d g : ℕ) (hd : 1 ≤ d) (hg : 4 ≤ g) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (d : ℕ∞) ≤ G.chromaticNumber ∧ (g : ℕ∞) ≤ G.egirth ∧
      ∀ A B : Set V, Anticomplete G A B →
        min (G.induce A).chromaticNumber (G.induce B).chromaticNumber ≤ 4 :=
  sorry

end Headline
