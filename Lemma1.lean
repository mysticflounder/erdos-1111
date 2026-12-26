import Mathlib

/-! Deterministic part (Lemma 1) of `proof.md` for Erdős problem 1111.

Blocks are the fibres of `b : V → ℕ`, with values below `r`. The thresholds
`s`, `t` and the neighbourhood bound `q` are abstract natural numbers:
`h1` and `h2` are the consequences (1) and (2) of condition (O), `hL` is (L),
`h3` is Step 0 (which `proof.md` derives from (S)), and `hN` is (N). -/

open Finset

namespace Erdos1111

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The part of `X` in block `i`. -/
def part (b : V → ℕ) (X : Finset V) (i : ℕ) : Finset V := X.filter (fun v => b v = i)

omit [Fintype V] [DecidableEq V] in
theorem mem_part {b : V → ℕ} {X : Finset V} {i : ℕ} {v : V} :
    v ∈ part b X i ↔ v ∈ X ∧ b v = i := by simp [part]

/-- `(i, j)` comes strictly before `(k, l)`. -/
def Before (i j k l : ℕ) : Prop := j < l ∨ (j = l ∧ k < i)

/-- `(i, j)` is strong for `X`. -/
def Strong (b : V → ℕ) (t : ℕ → ℕ → ℕ) (X : Finset V) (i j : ℕ) : Prop :=
  i < j ∧ t i j < (part b X i).card ∧ t i j < (part b X j).card

/-- The case in which the first strong pair `(i, j)` belongs to `A`. -/
theorem aux (G : SimpleGraph V) (b : V → ℕ) (r : ℕ) (s t q : ℕ → ℕ → ℕ)
    (hb : ∀ v, b v < r)
    (hind : ∀ u v, G.Adj u v → b u ≠ b v)
    (h1 : ∀ i j k l, i < j → k < l → Before i j k l → s k l < t i j)
    (h2 : ∀ x i y, x ≤ i → i < y → ∑ l ∈ Ioo y r, q i l ≤ t x y)
    (hL : ∀ i j, i < j → ∀ U U' : Finset V, (∀ u ∈ U, b u = i) → (∀ u ∈ U', b u = j) →
      s i j ≤ U.card → s i j ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', G.Adj u u')
    (h3 : ∀ X : Finset V, (∀ i j, ¬ Strong b t X i j) →
      ∃ f : V → Fin 3, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v)
    (hN : ∀ i x y, i < x → x < y → ∀ U W : Finset V, (∀ u ∈ U, b u = y) → U.card ≤ s i y →
      (∀ w ∈ W, b w = x ∧ ∃ u ∈ U, G.Adj w u) → W.card ≤ q i y)
    (A B : Finset V) (hAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (i j : ℕ) (hA : Strong b t A i j)
    (hfirst : ∀ k l, Strong b t B k l → ¬ Before k l i j) :
    ∃ f : V → Fin 4, ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨hij, hAi, hAj⟩ := hA
  -- edges between `A_i` and `B_l`
  have key : ∀ l, i < l → s i l ≤ (part b A i).card → s i l ≤ (part b B l).card → False := by
    intro l hl h h'
    obtain ⟨u, hu, v, hv, huv⟩ := hL i l hl _ _ (fun u hu => (mem_part.1 hu).2)
      (fun u hu => (mem_part.1 hu).2) h h'
    exact hAB u (mem_part.1 hu).1 v (mem_part.1 hv).1 huv
  -- Step 1
  have step1 : ∀ k l, Strong b t B k l → k ≤ i ∧ j ≤ l := by
    intro k l hkl
    have hf := hfirst k l hkl
    obtain ⟨hkl', hBk, hBl⟩ := hkl
    simp only [Before, not_or, not_and, not_lt] at hf
    obtain ⟨hf1, hf2⟩ := hf
    refine ⟨?_, hf1⟩
    by_contra hk
    push_neg at hk
    rcases Nat.lt_or_ge j l with hjl | hjl
    · have a1 := h1 i j i l hij (by omega) (Or.inl hjl)
      have a2 := h1 k l i l hkl' (by omega) (Or.inr ⟨rfl, hk⟩)
      exact key l (by omega) (by omega) (by omega)
    · have := hf2 (by omega)
      omega
  -- Step 2
  have step2 : ∀ l, j < l → (part b B l).card ≤ s i l := by
    intro l hl
    by_contra h
    push_neg at h
    have a1 := h1 i j i l hij (by omega) (Or.inl hl)
    exact key l (by omega) (by omega) (by omega)
  -- Step 3
  let S : Finset V := B.filter (fun v => j ≤ b v ∧ ∃ w ∈ B, b v < b w ∧ G.Adj v w)
  let X : Finset V := B.filter (fun v => b v < j) ∪ S
  have hSB : S ⊆ B := filter_subset _ _
  have hXB : X ⊆ B := union_subset (filter_subset _ _) hSB
  have hweak : ∀ x y, ¬ Strong b t X x y := by
    intro x y hxy
    have hB : Strong b t B x y := by
      refine ⟨hxy.1, lt_of_lt_of_le hxy.2.1 (card_le_card ?_),
        lt_of_lt_of_le hxy.2.2 (card_le_card ?_)⟩ <;>
      · intro v hv
        exact mem_part.2 ⟨hXB (mem_part.1 hv).1, (mem_part.1 hv).2⟩
    obtain ⟨hxi, hjy⟩ := step1 x y hB
    have hiy : i < y := by omega
    have hsub : part b X y ⊆ (Ioo y r).biUnion
        (fun l => (part b B y).filter (fun v => ∃ w ∈ part b B l, G.Adj v w)) := by
      intro v hv
      obtain ⟨hvX, hvy⟩ := mem_part.1 hv
      rcases mem_union.1 hvX with h | h
      · have := (mem_filter.1 h).2
        omega
      · obtain ⟨hvB, _, w, hwB, hlt, hadj⟩ := mem_filter.1 h
        refine mem_biUnion.2 ⟨b w, mem_Ioo.2 ⟨by omega, hb w⟩, ?_⟩
        exact mem_filter.2 ⟨mem_part.2 ⟨hvB, hvy⟩, w, mem_part.2 ⟨hwB, rfl⟩, hadj⟩
    have hcard : (part b X y).card ≤ ∑ l ∈ Ioo y r, q i l := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_))
      intro l hl
      have hyl := (mem_Ioo.1 hl).1
      refine hN i y l hiy hyl (part b B l) _ (fun u hu => (mem_part.1 hu).2)
        (step2 l (by omega)) ?_
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      exact ⟨(mem_part.1 hw1).2, hw2⟩
    have := h2 x i y hxi hiy
    have := hxy.2.2
    omega
  obtain ⟨f, hf⟩ := h3 X hweak
  -- the vertices of `B` outside `X` are independent
  have hI : ∀ u ∈ B, ∀ v ∈ B, u ∉ X → v ∉ X → ¬ G.Adj u v := by
    have main : ∀ u ∈ B, ∀ v ∈ B, u ∉ X → b u < b v → ¬ G.Adj u v := by
      intro u hu v hv huX hlt hadj
      apply huX
      by_cases h : b u < j
      · exact mem_union_left _ (mem_filter.2 ⟨hu, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hu, by omega, v, hv, hlt, hadj⟩)
    intro u hu v hv huX hvX hadj
    rcases Nat.lt_or_gt_of_ne (hind u v hadj) with h | h
    · exact main u hu v hv huX h hadj
    · exact main v hv u hu hvX h hadj.symm
  refine ⟨fun v => if v ∈ X then (f v).castSucc else Fin.last 3, ?_⟩
  intro u hu v hv hadj
  by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
  · simp only [huX, hvX, if_true]
    exact fun h => hf u huX v hvX hadj (Fin.castSucc_injective _ h)
  · simp only [huX, hvX, if_true, if_false]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [huX, hvX, if_true, if_false]
    exact (Fin.castSucc_lt_last _).ne'
  · exact absurd hadj (hI u hu v hv huX hvX)

/-- Lemma 1: one side of every anticomplete pair is 4-colourable. -/
theorem lemma1 (G : SimpleGraph V) (b : V → ℕ) (r : ℕ) (s t q : ℕ → ℕ → ℕ)
    (hb : ∀ v, b v < r)
    (hind : ∀ u v, G.Adj u v → b u ≠ b v)
    (h1 : ∀ i j k l, i < j → k < l → Before i j k l → s k l < t i j)
    (h2 : ∀ x i y, x ≤ i → i < y → ∑ l ∈ Ioo y r, q i l ≤ t x y)
    (hL : ∀ i j, i < j → ∀ U U' : Finset V, (∀ u ∈ U, b u = i) → (∀ u ∈ U', b u = j) →
      s i j ≤ U.card → s i j ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', G.Adj u u')
    (h3 : ∀ X : Finset V, (∀ i j, ¬ Strong b t X i j) →
      ∃ f : V → Fin 3, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v)
    (hN : ∀ i x y, i < x → x < y → ∀ U W : Finset V, (∀ u ∈ U, b u = y) → U.card ≤ s i y →
      (∀ w ∈ W, b w = x ∧ ∃ u ∈ U, G.Adj w u) → W.card ≤ q i y)
    (A B : Finset V) (hAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    (∃ f : V → Fin 4, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u ≠ f v) ∨
    (∃ f : V → Fin 4, ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → f u ≠ f v) := by
  classical
  have lift : ∀ X : Finset V, (∀ i j, ¬ Strong b t X i j) →
      ∃ f : V → Fin 4, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v := by
    intro X hX
    obtain ⟨f, hf⟩ := h3 X hX
    exact ⟨fun v => (f v).castSucc, fun u hu v hv hadj h =>
      hf u hu v hv hadj (Fin.castSucc_injective _ h)⟩
  by_cases hA : ∀ i j, ¬ Strong b t A i j
  · exact Or.inl (lift A hA)
  by_cases hB : ∀ i j, ¬ Strong b t B i j
  · exact Or.inr (lift B hB)
  -- choose the first pair that is strong for `A` or for `B`
  have first : ∀ P : ℕ → ℕ → Prop, (∃ i j, i < j ∧ P i j) → (∀ i j, P i j → i < j) →
      ∃ i j, P i j ∧ ∀ k l, P k l → ¬ Before k l i j := by
    intro P hP hlt
    have hex : ∃ j, ∃ i, P i j := by
      obtain ⟨i, j, _, h⟩ := hP
      exact ⟨j, i, h⟩
    let j := Nat.find hex
    have hj : ∃ i, P i j := Nat.find_spec hex
    have hex' : ∃ m, ∃ i, P i j ∧ m + i = j := by
      obtain ⟨i, hi⟩ := hj
      have := hlt i j hi
      exact ⟨j - i, i, hi, by omega⟩
    obtain ⟨i, hi, hm⟩ := Nat.find_spec hex'
    refine ⟨i, j, hi, ?_⟩
    intro k l hkl hbef
    rcases hbef with h | ⟨h, h'⟩
    · exact Nat.find_min hex h ⟨k, hkl⟩
    · subst h
      have := hlt k _ hkl
      have hmin := Nat.find_min' hex' (m := j - k) ⟨k, hkl, by omega⟩
      omega
  obtain ⟨i, j, hP, hmin⟩ := first (fun i j => Strong b t A i j ∨ Strong b t B i j)
    (by push_neg at hA; obtain ⟨i, j, h⟩ := hA; exact ⟨i, j, h.1, Or.inl h⟩)
    (by rintro i j (h | h) <;> exact h.1)
  rcases hP with h | h
  · exact Or.inr (aux G b r s t q hb hind h1 h2 hL h3 hN A B hAB i j h
      (fun k l hkl => hmin k l (Or.inr hkl)))
  · exact Or.inl (aux G b r s t q hb hind h1 h2 hL h3 hN B A
      (fun u hu v hv hadj => hAB v hv u hu hadj.symm) i j h
      (fun k l hkl => hmin k l (Or.inl hkl)))

end Erdos1111

#print axioms Erdos1111.lemma1
