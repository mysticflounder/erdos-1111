import Headline.Solution

/-
Axiom audit for the headline theorem listed in `config.json`. The report must be a subset of
{propext, Classical.choice, Quot.sound}: no `sorryAx`, no custom axioms, no `native_decide`.

Run from the repository root: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.erdos_1111
