/-
Copyright (c) 2026 mysticflounder.
Released under the MIT license as described in the file LICENSE.
-/
import Erdos1111

/-!
# Erdős problem 1111, constant 4: comparator solution module

This file imports the project, restates the definition and the headline theorem of `Challenge.lean`
word for word, and proves the theorem from `Erdos1111.erdos_1111`.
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
  Erdos1111.erdos_1111 d g hd hg

end Headline
