import Mathlib

/-!
# Erdős problem 1111: the anticomplete-pair constant 4

Main theorem (`Erdos1111.erdos_1111`): for all integers `d ≥ 1` and `g ≥ 4` there is a finite graph
with chromatic number at least `d` and girth at least `g` in which every anticomplete pair `A, B`
satisfies `min (χ(A)) (χ(B)) ≤ 4`.

Informal proof: `proof.md` at the repository root; typeset version `paper/erdos-1111.pdf`.

**Hypotheses.** None. The informal proof is self-contained, so the main theorem has no external
premise.

**Status.** Complete: no `sorry` and no added axiom. Lemma 1 is `lemma1`, Lemma 2 (the random graph,
Section 3 of `proof.md`) is `lemma2`, and Section 4 is carried out in `exists_condO`,
`card_indep_le`, `le_chromaticNumber` and the main theorem.

**Credits** (from `proof.md`). The random graph, the order on the block pairs, conditions (L) and
(S), and Steps 0 and 1 of Lemma 1 are due to Chenghua Liu and Boning Meng, *A disproof of the
El-Zahar–Erdős conjecture*, arXiv:2611.24735, who prove the theorem with the constant 6. The (L),
(S) and short-cycle parts of Lemma 2 are their Lemma 3, and Section 4 follows their proof of
Theorem 1. New are condition (N) and Steps 2 and 3 of Lemma 1. Guantao Chen and Shengze Wang,
arXiv:2612.23355, Theorem 3.1, also obtain the constant 6.

**Conventions.** Blocks are indexed from `0`: the vertex set of `H` is `Fin r × Fin n`, and the
block of `v` is `v.1`. Thresholds are real numbers.
-/

open Finset Filter

namespace Erdos1111

/-! ## The statement's definition -/

/-- `A` and `B` are *anticomplete* in `G`: they are disjoint and no edge of `G` joins `A` to `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-! ## The block argument with abstract real thresholds (Section 2 of `proof.md`) -/

section Abstract

variable {V : Type*} [DecidableEq V]

/-- The part of `X` in block `i`. -/
def part (b : V → ℕ) (X : Finset V) (i : ℕ) : Finset V := X.filter (fun v => b v = i)

omit [DecidableEq V] in
theorem mem_part {b : V → ℕ} {X : Finset V} {i : ℕ} {v : V} :
    v ∈ part b X i ↔ v ∈ X ∧ b v = i := by simp [part]

/-- `(i, j)` comes strictly before `(k, l)`. -/
def Before (i j k l : ℕ) : Prop := j < l ∨ (j = l ∧ k < i)

/-- `(i, j)` is a pair of blocks (`i < j < r`) that is strong for `X`. -/
def Strong (b : V → ℕ) (r : ℕ) (t : ℕ → ℕ → ℝ) (X : Finset V) (i j : ℕ) : Prop :=
  i < j ∧ j < r ∧ t i j < (part b X i).card ∧ t i j < (part b X j).card

/-- Steps 1, 2 and 3 of Lemma 1: the case in which the first strong pair `(i, j)` belongs to `A`. -/
theorem aux (G : SimpleGraph V) (b : V → ℕ) (r : ℕ) (s t q : ℕ → ℕ → ℝ)
    (hb : ∀ v, b v < r)
    (hind : ∀ u v, G.Adj u v → b u ≠ b v)
    (h1 : ∀ i j k l, i < j → j < r → k < l → l < r → Before i j k l → s k l < t i j)
    (h2 : ∀ x i y, x ≤ i → i < y → y < r → ∑ l ∈ Ioo y r, q i l ≤ t x y)
    (hL : ∀ i j, i < j → j < r → ∀ U U' : Finset V, (∀ u ∈ U, b u = i) → (∀ u ∈ U', b u = j) →
      s i j ≤ U.card → s i j ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', G.Adj u u')
    (h3 : ∀ X : Finset V, (∀ i j, ¬ Strong b r t X i j) →
      ∃ f : V → Fin 3, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v)
    (hN : ∀ i x y, i < x → x < y → y < r → ∀ U W : Finset V, (∀ u ∈ U, b u = y) → (U.card : ℝ) ≤ s i y →
      (∀ w ∈ W, b w = x ∧ ∃ u ∈ U, G.Adj w u) → (W.card : ℝ) ≤ q i y)
    (A B : Finset V) (hAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (i j : ℕ) (hA : Strong b r t A i j)
    (hfirst : ∀ k l, Strong b r t B k l → ¬ Before k l i j) :
    ∃ f : V → Fin 4, ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨hij, hjr, hAi, hAj⟩ := hA
  -- edges between `A_i` and `B_l`
  have key : ∀ l, i < l → l < r → s i l ≤ (part b A i).card → s i l ≤ (part b B l).card → False := by
    intro l hl hlr h h'
    obtain ⟨u, hu, v, hv, huv⟩ := hL i l hl hlr _ _ (fun u hu => (mem_part.1 hu).2)
      (fun u hu => (mem_part.1 hu).2) h h'
    exact hAB u (mem_part.1 hu).1 v (mem_part.1 hv).1 huv
  -- Step 1
  have step1 : ∀ k l, Strong b r t B k l → k ≤ i ∧ j ≤ l := by
    intro k l hkl
    have hf := hfirst k l hkl
    obtain ⟨hkl', hlr, hBk, hBl⟩ := hkl
    simp only [Before, not_or, not_and, not_lt] at hf
    obtain ⟨hf1, hf2⟩ := hf
    refine ⟨?_, hf1⟩
    by_contra hk
    push Not at hk
    rcases Nat.lt_or_ge j l with hjl | hjl
    · have a1 := h1 i j i l hij hjr (by omega) hlr (Or.inl hjl)
      have a2 := h1 k l i l hkl' hlr (by omega) hlr (Or.inr ⟨rfl, hk⟩)
      exact key l (by omega) hlr (by linarith) (by linarith)
    · have := hf2 (by omega)
      omega
  -- Step 2
  have step2 : ∀ l, j < l → l < r → ((part b B l).card : ℝ) ≤ s i l := by
    intro l hl hlr
    by_contra h
    push Not at h
    have a1 := h1 i j i l hij hjr (by omega) hlr (Or.inl hl)
    exact key l (by omega) hlr (by linarith) h.le
  -- Step 3
  let S : Finset V := B.filter (fun v => j ≤ b v ∧ ∃ w ∈ B, b v < b w ∧ G.Adj v w)
  let X : Finset V := B.filter (fun v => b v < j) ∪ S
  have hSB : S ⊆ B := filter_subset _ _
  have hXB : X ⊆ B := union_subset (filter_subset _ _) hSB
  have hweak : ∀ x y, ¬ Strong b r t X x y := by
    intro x y hxy
    have hB : Strong b r t B x y := by
      refine ⟨hxy.1, hxy.2.1, lt_of_lt_of_le hxy.2.2.1 (Nat.cast_le.2 (card_le_card ?_)),
        lt_of_lt_of_le hxy.2.2.2 (Nat.cast_le.2 (card_le_card ?_))⟩ <;>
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
    have hcard : ((part b X y).card : ℝ) ≤ ∑ l ∈ Ioo y r, q i l := by
      refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
      rw [Nat.cast_sum]
      refine sum_le_sum ?_
      intro l hl
      obtain ⟨hyl, hlr⟩ := mem_Ioo.1 hl
      refine hN i y l hiy hyl hlr (part b B l) _ (fun u hu => (mem_part.1 hu).2)
        (step2 l (by omega) hlr) ?_
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      exact ⟨(mem_part.1 hw1).2, hw2⟩
    have := h2 x i y hxi hiy hxy.2.1
    have := hxy.2.2.2
    linarith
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
  · simp only [huX, hvX, ite_true]
    exact fun h => hf u huX v hvX hadj (Fin.castSucc_injective _ h)
  · simp only [huX, hvX, ite_true, ite_false]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [huX, hvX, ite_true, ite_false]
    exact (Fin.castSucc_lt_last _).ne'
  · exact absurd hadj (hI u hu v hv huX hvX)

/-- Lemma 1 for abstract thresholds: one side of every anticomplete pair is 4-colourable. Here `h1`
and `h2` are the consequences (1) and (2) of (O), `hL` is (L), `h3` is Step 0, `hN` is (N). -/
theorem lemma1_abstract (G : SimpleGraph V) (b : V → ℕ) (r : ℕ) (s t q : ℕ → ℕ → ℝ)
    (hb : ∀ v, b v < r)
    (hind : ∀ u v, G.Adj u v → b u ≠ b v)
    (h1 : ∀ i j k l, i < j → j < r → k < l → l < r → Before i j k l → s k l < t i j)
    (h2 : ∀ x i y, x ≤ i → i < y → y < r → ∑ l ∈ Ioo y r, q i l ≤ t x y)
    (hL : ∀ i j, i < j → j < r → ∀ U U' : Finset V, (∀ u ∈ U, b u = i) → (∀ u ∈ U', b u = j) →
      s i j ≤ U.card → s i j ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', G.Adj u u')
    (h3 : ∀ X : Finset V, (∀ i j, ¬ Strong b r t X i j) →
      ∃ f : V → Fin 3, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v)
    (hN : ∀ i x y, i < x → x < y → y < r → ∀ U W : Finset V, (∀ u ∈ U, b u = y) → (U.card : ℝ) ≤ s i y →
      (∀ w ∈ W, b w = x ∧ ∃ u ∈ U, G.Adj w u) → (W.card : ℝ) ≤ q i y)
    (A B : Finset V) (hAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    (∃ f : V → Fin 4, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u ≠ f v) ∨
    (∃ f : V → Fin 4, ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → f u ≠ f v) := by
  classical
  have lift : ∀ X : Finset V, (∀ i j, ¬ Strong b r t X i j) →
      ∃ f : V → Fin 4, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v := by
    intro X hX
    obtain ⟨f, hf⟩ := h3 X hX
    exact ⟨fun v => (f v).castSucc, fun u hu v hv hadj h =>
      hf u hu v hv hadj (Fin.castSucc_injective _ h)⟩
  by_cases hA : ∀ i j, ¬ Strong b r t A i j
  · exact Or.inl (lift A hA)
  by_cases hB : ∀ i j, ¬ Strong b r t B i j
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
  obtain ⟨i, j, hP, hmin⟩ := first (fun i j => Strong b r t A i j ∨ Strong b r t B i j)
    (by push Not at hA; obtain ⟨i, j, h⟩ := hA; exact ⟨i, j, h.1, Or.inl h⟩)
    (by rintro i j (h | h) <;> exact h.1)
  rcases hP with h | h
  · exact Or.inr (aux G b r s t q hb hind h1 h2 hL h3 hN A B hAB i j h
      (fun k l hkl => hmin k l (Or.inr hkl)))
  · exact Or.inl (aux G b r s t q hb hind h1 h2 hL h3 hN B A
      (fun u hu v hv hadj => hAB v hv u hu hadj.symm) i j h
      (fun k l hkl => hmin k l (Or.inl hkl)))

end Abstract

/-! ## Notation and conditions of Section 1 of `proof.md` -/

section Concrete

variable {r n : ℕ}

/-- The index of the block containing `v`. -/
def blk (v : Fin r × Fin n) : ℕ := v.1.val

/-- `s_e = n · D_e^(-1/3)`. -/
noncomputable def sThr (n : ℕ) (D : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := n * D i j ^ (-(1 / 3) : ℝ)

/-- `t_e = n · D_e^(-8)`. -/
noncomputable def tThr (n : ℕ) (D : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := n * D i j ^ (-8 : ℝ)

/-- `n · D_e^(-1/4)`, the bound in condition (N). -/
noncomputable def qThr (n : ℕ) (D : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := n * D i j ^ (-(1 / 4) : ℝ)

/-- The pair `(i, j)` is weak for `X`: `min (|X_i|) (|X_j|) ≤ t_ij`. -/
def Weak (D : ℕ → ℕ → ℝ) (X : Finset (Fin r × Fin n)) (i j : ℕ) : Prop :=
  min ((part blk X i).card : ℝ) ((part blk X j).card : ℝ) ≤ tThr n D i j

/-- The graph `W_X`: the edges of `H[X]` between `X_i` and `X_j` for pairs `(i, j)` weak for `X`. -/
def weakGraph (H : SimpleGraph (Fin r × Fin n)) (D : ℕ → ℕ → ℝ) (X : Finset (Fin r × Fin n)) :
    SimpleGraph (Fin r × Fin n) where
  Adj u v := H.Adj u v ∧ u ∈ X ∧ v ∈ X ∧
    ((blk u < blk v ∧ Weak D X (blk u) (blk v)) ∨ (blk v < blk u ∧ Weak D X (blk v) (blk u)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Every block is an independent set of `H`. -/
def BlocksIndep (H : SimpleGraph (Fin r × Fin n)) : Prop := ∀ u v, H.Adj u v → blk u ≠ blk v

/-- Condition (O): `D_e ≥ 100 r³` for every pair, and `D_f ≥ D_e^36` whenever `e ≺ f`. -/
def CondO (r : ℕ) (D : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, i < j → j < r → 100 * (r : ℝ) ^ 3 ≤ D i j) ∧
  ∀ i j k l, i < j → j < r → k < l → l < r → Before i j k l → D i j ^ 36 ≤ D k l

/-- Condition (L): subsets of `V_i` and `V_j` of size at least `s_ij` are joined by an edge. -/
def CondL (H : SimpleGraph (Fin r × Fin n)) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, i < j → j < r → ∀ U U' : Finset (Fin r × Fin n),
    (∀ u ∈ U, blk u = i) → (∀ u ∈ U', blk u = j) →
    sThr n D i j ≤ U.card → sThr n D i j ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', H.Adj u u'

/-- Condition (S): `|E(W_X)| < 3|X|/2` for every nonempty `X`. -/
def CondS (H : SimpleGraph (Fin r × Fin n)) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ X : Finset (Fin r × Fin n), X.Nonempty →
    2 * (weakGraph H D X).edgeSet.ncard < 3 * X.card

/-- Condition (N): for `i < x < y` and `U ⊆ V_y` with `|U| ≤ s_iy`, at most `n · D_iy^(-1/4)`
vertices of `V_x` have a neighbour in `U` (stated for every set `W` of such vertices). -/
def CondN (H : SimpleGraph (Fin r × Fin n)) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ i x y, i < x → x < y → y < r → ∀ U W : Finset (Fin r × Fin n),
    (∀ u ∈ U, blk u = y) → (U.card : ℝ) ≤ sThr n D i y →
    (∀ w ∈ W, blk w = x ∧ ∃ u ∈ U, H.Adj w u) → (W.card : ℝ) ≤ qThr n D i y

/-! ## Lemma 1 -/

theorem CondO.one_lt {D : ℕ → ℕ → ℝ} (hO : CondO r D) {i j : ℕ} (hij : i < j) (hj : j < r) :
    1 < D i j ∧ (r : ℝ) ≤ D i j := by
  have h := hO.1 i j hij hj
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have : (r : ℝ) ≤ r ^ 3 := le_self_pow₀ hr (by norm_num)
  constructor <;> linarith

/-- Consequence (1) of (O): `s_f < t_e` for `e ≺ f`. -/
theorem CondO.eq1 {D : ℕ → ℕ → ℝ} (hO : CondO r D) (hn : 0 < n) (i j k l : ℕ)
    (hij : i < j) (hj : j < r) (hkl : k < l) (hl : l < r) (h : Before i j k l) :
    sThr n D k l < tThr n D i j := by
  have h1 := (hO.one_lt hij hj).1
  have h2 := hO.2 i j k l hij hj hkl hl h
  have h0 : 0 < D i j := by linarith
  refine mul_lt_mul_of_pos_left ?_ (by exact_mod_cast hn)
  calc D k l ^ (-(1 / 3) : ℝ) ≤ (D i j ^ 36) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
    _ = D i j ^ (-12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    _ < D i j ^ (-8 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)

/-- Consequence (2) of (O): `r · n · D_f^(-1/4) ≤ t_e` for `e ≺ f`. -/
theorem CondO.eq2 {D : ℕ → ℕ → ℝ} (hO : CondO r D) (n i j k l : ℕ)
    (hij : i < j) (hj : j < r) (hkl : k < l) (hl : l < r) (h : Before i j k l) :
    r * qThr n D k l ≤ tThr n D i j := by
  obtain ⟨h1, hr⟩ := hO.one_lt hij hj
  have h2 := hO.2 i j k l hij hj hkl hl h
  have h0 : 0 < D i j := by linarith
  have h3 : D k l ^ (-(1 / 4) : ℝ) ≤ D i j ^ (-9 : ℝ) := by
    calc D k l ^ (-(1 / 4) : ℝ) ≤ (D i j ^ 36) ^ (-(1 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
      _ = D i j ^ (-9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have h4 : D i j * D i j ^ (-9 : ℝ) = D i j ^ (-8 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (D i j)]
    rw [← Real.rpow_add h0]; norm_num
  have h5 : (r : ℝ) * D k l ^ (-(1 / 4) : ℝ) ≤ D i j ^ (-8 : ℝ) := by
    rw [← h4]
    exact mul_le_mul hr h3 (Real.rpow_nonneg (by have := (hO.one_lt hkl hl).1; linarith) _) h0.le
  unfold qThr tThr
  calc (r : ℝ) * (n * D k l ^ (-(1 / 4) : ℝ)) = n * (r * D k l ^ (-(1 / 4) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)

theorem weak_of_not_strong {D : ℕ → ℕ → ℝ} {X : Finset (Fin r × Fin n)} {i j : ℕ}
    (hij : i < j) (hj : j < r) (h : ¬ Strong blk r (tThr n D) X i j) : Weak D X i j := by
  unfold Weak
  by_contra hw
  rw [not_le, lt_min_iff] at hw
  exact h ⟨hij, hj, hw.1, hw.2⟩

theorem Weak.mono {D : ℕ → ℕ → ℝ} {X Y : Finset (Fin r × Fin n)} {i j : ℕ} (hYX : Y ⊆ X)
    (h : Weak D X i j) : Weak D Y i j :=
  (min_le_min (Nat.cast_le.2 (card_le_card (filter_subset_filter _ hYX)))
    (Nat.cast_le.2 (card_le_card (filter_subset_filter _ hYX)))).trans h

/-- Step 0 of Lemma 1: a set for which every pair is weak is 3-colourable. -/
theorem step0 {H : SimpleGraph (Fin r × Fin n)} {D : ℕ → ℕ → ℝ} (hB : BlocksIndep H)
    (hS : CondS H D) (X : Finset (Fin r × Fin n))
    (hX : ∀ i j, i < j → j < r → Weak D X i j) :
    ∃ f : Fin r × Fin n → Fin 3, ∀ u ∈ X, ∀ v ∈ X, H.Adj u v → f u ≠ f v := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, by simp⟩
  -- on `X` the graph `W_X` agrees with `H`
  have hW : ∀ u ∈ X, ∀ v ∈ X, H.Adj u v → (weakGraph H D X).Adj u v := by
    intro u hu v hv huv
    refine ⟨huv, hu, hv, ?_⟩
    rcases Nat.lt_or_gt_of_ne (hB u v huv) with h | h
    · exact Or.inl ⟨h, hX _ _ h v.1.isLt⟩
    · exact Or.inr ⟨h, hX _ _ h u.1.isLt⟩
  -- a vertex of degree at most 2
  obtain ⟨v, hvX, hdeg⟩ : ∃ v ∈ X, (weakGraph H D X).degree v ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have h1 := (weakGraph H D X).sum_degrees_eq_twice_card_edges
    have h2 := hS X hne
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at h2
    have h3 : ∑ v ∈ X, 3 ≤ ∑ v ∈ X, (weakGraph H D X).degree v :=
      sum_le_sum fun v hv => hcon v hv
    have h4 : ∑ v ∈ X, (weakGraph H D X).degree v ≤ ∑ v, (weakGraph H D X).degree v :=
      sum_le_sum_of_subset (subset_univ X)
    simp only [sum_const, smul_eq_mul] at h3
    omega
  obtain ⟨f, hf⟩ := ih (X.erase v) (erase_ssubset hvX)
    (fun i j hij hj => (hX i j hij hj).mono (erase_subset _ _))
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ ((weakGraph H D X).neighborFinset v).image f := by
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Finset (Fin 3)).card ≤ _ := card_le_card fun c _ => hcon c
    have h2 := card_image_le (s := (weakGraph H D X).neighborFinset v) (f := f)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    simp only [card_univ, Fintype.card_fin] at h1
    omega
  have hcv : ∀ w ∈ X, H.Adj v w → f w ≠ c := by
    intro w hw hvw h
    exact hc (mem_image.2 ⟨w, by simpa using hW v hvX w hw hvw, h⟩)
  refine ⟨Function.update f v c, ?_⟩
  intro u hu w hw huw
  by_cases h1 : u = v
  · subst h1
    rw [Function.update_self, Function.update_of_ne huw.ne']
    exact (hcv w hw huw).symm
  · by_cases h2 : w = v
    · subst h2
      rw [Function.update_self, Function.update_of_ne h1]
      exact hcv u hu huw.symm
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hf u (mem_erase.2 ⟨h1, hu⟩) w (mem_erase.2 ⟨h2, hw⟩) huw

/-- Lemma 1 of `proof.md`: under (O), (L), (S), (N), one side of every anticomplete pair is
4-colourable. -/
theorem lemma1 {H : SimpleGraph (Fin r × Fin n)} {D : ℕ → ℕ → ℝ} (hn : 0 < n)
    (hB : BlocksIndep H) (hO : CondO r D) (hL : CondL H D) (hS : CondS H D) (hN : CondN H D)
    (A B : Finset (Fin r × Fin n)) (hAB : ∀ u ∈ A, ∀ v ∈ B, ¬ H.Adj u v) :
    (∃ f : Fin r × Fin n → Fin 4, ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → f u ≠ f v) ∨
    (∃ f : Fin r × Fin n → Fin 4, ∀ u ∈ B, ∀ v ∈ B, H.Adj u v → f u ≠ f v) := by
  refine lemma1_abstract H blk r (sThr n D) (tThr n D) (qThr n D) (fun v => v.1.isLt) hB
    (hO.eq1 hn) ?_ hL
    (fun X hX => step0 hB hS X fun i j hij hj => weak_of_not_strong hij hj (hX i j)) hN A B hAB
  intro x i y hxi hiy hy
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have ht : 0 ≤ tThr n D x y / r :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg
      (by have := (hO.one_lt (show x < y by omega) hy).1; linarith) _)) hr.le
  calc ∑ l ∈ Ioo y r, qThr n D i l ≤ ∑ l ∈ Ioo y r, tThr n D x y / r := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨h1, h2⟩ := mem_Ioo.1 hl
        rw [le_div_iff₀ hr, mul_comm]
        exact hO.eq2 n x y i l (by omega) hy (by omega) h2 (Or.inl h1)
    _ = ((Ioo y r).card : ℝ) * (tThr n D x y / r) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ r * (tThr n D x y / r) := by
        refine mul_le_mul_of_nonneg_right ?_ ht
        rw [Nat.card_Ioo]
        exact_mod_cast (by omega : r - y - 1 ≤ r)
    _ = tThr n D x y := by field_simp

/-! ## Lemma 2: the random graph (Section 3 of `proof.md`) -/

/-! ### A finite product measure on edge sets -/

section Prob
open Classical
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The probability of the edge set `S` when each `e` is present independently with
probability `p e`. -/
noncomputable def wt (p : E → ℝ) (S : Finset E) : ℝ := ∏ e, if e ∈ S then p e else 1 - p e

/-- The probability of the event `Q`. -/
noncomputable def Pr (p : E → ℝ) (Q : Finset E → Prop) : ℝ := ∑ S, if Q S then wt p S else 0

theorem sum_prod_ite (a b : E → ℝ) :
    ∑ S : Finset E, ∏ e, (if e ∈ S then a e else b e) = ∏ e, (a e + b e) := by
  rw [Finset.prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite]
  congr 1
  · exact prod_congr (by ext; simp) fun _ _ => rfl
  · exact prod_congr (by ext; simp) fun _ _ => rfl

variable {p : E → ℝ}

theorem wt_nonneg (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (S : Finset E) : 0 ≤ wt p S := by
  refine prod_nonneg fun e _ => ?_
  split_ifs
  · exact (hp e).1
  · linarith [(hp e).2]

theorem sum_wt (p : E → ℝ) : ∑ S, wt p S = 1 := by
  unfold wt
  rw [sum_prod_ite]
  simp

theorem Pr_nonneg (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (Q : Finset E → Prop) : 0 ≤ Pr p Q :=
  sum_nonneg fun S _ => by split_ifs; exacts [wt_nonneg hp S, le_rfl]

/-- An event is bounded by the mean of any nonnegative function that is at least `1` on it. -/
theorem Pr_le_mean (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (Q : Finset E → Prop) (F : Finset E → ℝ)
    (h0 : ∀ S, 0 ≤ F S) (h1 : ∀ S, Q S → 1 ≤ F S) : Pr p Q ≤ ∑ S, wt p S * F S := by
  refine sum_le_sum fun S _ => ?_
  split_ifs with h
  · exact le_mul_of_one_le_right (wt_nonneg hp S) (h1 S h)
  · exact mul_nonneg (wt_nonneg hp S) (h0 S)

theorem Pr_mono (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) {Q R : Finset E → Prop} (h : ∀ S, Q S → R S) :
    Pr p Q ≤ Pr p R := by
  refine sum_le_sum fun S _ => ?_
  by_cases hQ : Q S
  · simp [hQ, h S hQ]
  · simp only [hQ, ite_false]
    split_ifs
    exacts [wt_nonneg hp S, le_rfl]

/-- The union bound. -/
theorem Pr_exists_le (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) {ι : Type*} (I : Finset ι)
    (Q : ι → Finset E → Prop) : Pr p (fun S => ∃ i ∈ I, Q i S) ≤ ∑ i ∈ I, Pr p (Q i) := by
  unfold Pr
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  have h0 : ∀ i ∈ I, (0 : ℝ) ≤ if Q i S then wt p S else 0 := fun i _ => by
    split_ifs; exacts [wt_nonneg hp S, le_rfl]
  split_ifs with h
  · obtain ⟨i, hi, hQ⟩ := h
    refine le_trans ?_ (single_le_sum h0 hi)
    simp [hQ]
  · exact sum_nonneg h0

theorem Pr_eq_sum (Q : Finset E → Prop) (F : Finset E → ℝ) (h1 : ∀ S, Q S → wt p S = F S)
    (h2 : ∀ S, ¬ Q S → 0 = F S) : Pr p Q = ∑ S, F S :=
  sum_congr rfl fun S _ => by split_ifs with h; exacts [h1 S h, h2 S h]

/-- The probability that all elements of `T` are present. -/
theorem Pr_subset (T : Finset E) : Pr p (fun S => T ⊆ S) = ∏ e ∈ T, p e := by
  have h2 : Pr p (fun S => T ⊆ S) =
      ∑ S : Finset E, ∏ e, if e ∈ S then p e else (if e ∈ T then 0 else 1 - p e) := by
    refine Pr_eq_sum _ _ (fun S h => ?_) fun S h => ?_
    · refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · simp [he]
      · have h' : e ∉ T := fun h' => he (h h')
        simp [he, h']
    · obtain ⟨e, he, he'⟩ := not_subset.1 h
      exact (prod_eq_zero (mem_univ e) (by simp [he, he'])).symm
  rw [h2,  sum_prod_ite, ← prod_filter_mul_prod_filter_not univ (· ∈ T)]
  rw [prod_congr rfl (g := p) (fun e he => by simp [(mem_filter.1 he).2]),
    prod_congr rfl (g := fun _ => (1:ℝ)) (s₁ := univ.filter (¬ · ∈ T))
      (fun e he => by simp [(mem_filter.1 he).2])]
  simp

/-- The probability that all elements of `T` are absent. -/
theorem Pr_disjoint_le (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (T : Finset E) :
    Pr p (fun S => ∀ e ∈ T, e ∉ S) ≤ Real.exp (-∑ e ∈ T, p e) := by
  have h2 : Pr p (fun S => ∀ e ∈ T, e ∉ S) =
      ∑ S : Finset E, ∏ e, if e ∈ S then (if e ∈ T then 0 else p e) else 1 - p e := by
    refine Pr_eq_sum _ _ (fun S h => ?_) fun S h => ?_
    · refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · have h' : e ∉ T := fun h' => h e h' he
        simp [he, h']
      · simp [he]
    · push Not at h
      obtain ⟨e, he, he'⟩ := h
      exact (prod_eq_zero (mem_univ e) (by simp [he, he'])).symm
  rw [h2,  sum_prod_ite, ← prod_filter_mul_prod_filter_not univ (· ∈ T)]
  rw [prod_congr rfl (g := fun e => 1 - p e) (fun e he => by simp [(mem_filter.1 he).2]),
    prod_congr rfl (g := fun _ => (1:ℝ)) (s₁ := univ.filter (¬ · ∈ T))
      (fun e he => by simp [(mem_filter.1 he).2])]
  simp only [prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun e _ => by linarith [(hp e).2])
    fun e _ => by linarith [Real.add_one_le_exp (-p e)]

/-- The exponential moment of the number of present elements of `T`. -/
theorem mean_pow_le (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (T : Finset E) {x : ℝ} (hx : 0 ≤ x) :
    ∑ S, wt p S * x ^ (S ∩ T).card ≤ Real.exp (x * ∑ e ∈ T, p e) := by
  have : ∀ S : Finset E, wt p S * x ^ (S ∩ T).card =
      ∏ e, if e ∈ S then (if e ∈ T then x else 1) * p e else 1 - p e := by
    intro S
    have h : x ^ (S ∩ T).card = ∏ e, if e ∈ S then (if e ∈ T then x else 1) else 1 := by
      rw [prod_ite_mem, univ_inter, prod_ite_mem, prod_const]
    rw [h, wt, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl fun S _ => this S, sum_prod_ite, mul_sum, Real.exp_sum,
    ← prod_filter_mul_prod_filter_not univ (· ∈ T)]
  have h1 : ∏ e ∈ univ.filter (¬ · ∈ T), ((if e ∈ T then x else 1) * p e + (1 - p e)) = 1 :=
    prod_eq_one fun e he => by simp [(mem_filter.1 he).2]
  rw [h1, mul_one, filter_mem_eq_inter, univ_inter]
  refine prod_le_prod₀ (fun e he => ?_) fun e he => ?_
  · have := mul_nonneg hx (hp e).1
    simp only [he, ite_true]; linarith [(hp e).2]
  · simp only [he, ite_true]
    have := (hp e).1
    linarith [Real.add_one_le_exp (x * p e)]

/-- The Chernoff bound used in place of (3) of `proof.md`: `P(Z ≥ q) ≤ e^{xμ} x^{-q}`. -/
theorem Pr_card_le (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (T : Finset E) {x q μ : ℝ} (hx : 1 ≤ x)
    (hμ : ∑ e ∈ T, p e ≤ μ) :
    Pr p (fun S => q ≤ (S ∩ T).card) ≤ Real.exp (x * μ) * x ^ (-q) := by
  have hx0 : 0 < x := by linarith
  refine (Pr_le_mean hp _ (fun S => x ^ (S ∩ T).card * x ^ (-q)) (fun S => by positivity) ?_).trans ?_
  · intro S hS
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.one_le_rpow hx (by linarith)
  · simp only [← mul_assoc]
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((mean_pow_le hp T hx0.le).trans ?_) (by positivity)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hμ hx0.le)

/-- Markov's inequality for the number of sets `T a` that are present. -/
theorem Pr_count_le (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) {ι : Type*} (A : Finset ι) (T : ι → Finset E)
    {b : ℝ} (hb : 0 < b) :
    Pr p (fun S => b < (A.filter fun a => T a ⊆ S).card) ≤ (∑ a ∈ A, ∏ e ∈ T a, p e) / b := by
  refine (Pr_le_mean hp _ (fun S => (∑ a ∈ A, if T a ⊆ S then (1 : ℝ) else 0) / b)
    (fun S => div_nonneg (sum_nonneg fun a _ => by split_ifs <;> norm_num) hb.le) ?_).trans ?_
  · intro S hS
    rw [one_le_div hb, sum_boole]
    exact hS.le
  · refine le_of_eq ?_
    simp only [← mul_div_assoc]
    rw [← sum_div]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← Pr_subset]
    refine (Pr_eq_sum _ _ (fun S h => ?_) fun S h => ?_).symm
    · simp [h]
    · simp [h]

/-- If four bad events have probability less than `1/4` each, some outcome avoids them all. -/
theorem exists_good (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (Q₁ Q₂ Q₃ Q₄ : Finset E → Prop)
    (h₁ : Pr p Q₁ < 1 / 4) (h₂ : Pr p Q₂ < 1 / 4) (h₃ : Pr p Q₃ < 1 / 4) (h₄ : Pr p Q₄ < 1 / 4) :
    ∃ S, ¬ Q₁ S ∧ ¬ Q₂ S ∧ ¬ Q₃ S ∧ ¬ Q₄ S := by
  by_contra hcon
  have : ∑ S, wt p S ≤ Pr p Q₁ + Pr p Q₂ + Pr p Q₃ + Pr p Q₄ := by
    unfold Pr
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have h0 := wt_nonneg hp S
    have : Q₁ S ∨ Q₂ S ∨ Q₃ S ∨ Q₄ S := by
      by_contra h
      push Not at h
      exact hcon ⟨S, h⟩
    split_ifs <;> first | linarith | (exfalso; tauto)
  rw [sum_wt] at this
  linarith

end Prob
section Random
open Classical

/-! ### The random graph -/

/-- The probability of the possible edge `e`, oriented from the lower to the higher block. -/
noncomputable def pr (r n : ℕ) (D : ℕ → ℕ → ℝ) (e : (Fin r × Fin n) × (Fin r × Fin n)) : ℝ :=
  if blk e.1 < blk e.2 then D (blk e.1) (blk e.2) / n else 0

/-- The graph with the oriented edge set `S`. -/
def gr (S : Finset ((Fin r × Fin n) × (Fin r × Fin n))) : SimpleGraph (Fin r × Fin n) where
  Adj u v := (blk u < blk v ∧ (u, v) ∈ S) ∨ (blk v < blk u ∧ (v, u) ∈ S)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

theorem gr_indep (S : Finset ((Fin r × Fin n) × (Fin r × Fin n))) : BlocksIndep (gr S) := by
  rintro u v (h | h)
  exacts [h.1.ne, h.1.ne']

theorem pr_nonneg {D : ℕ → ℕ → ℝ} (hO : CondO r D) (e) : 0 ≤ pr r n D e := by
  unfold pr
  split_ifs with h
  · exact div_nonneg (by have := (hO.one_lt h e.2.1.isLt).1; linarith) (Nat.cast_nonneg n)
  · exact le_rfl

theorem pr_le {D : ℕ → ℕ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j, i < j → j < r → D i j ≤ M) (e) :
    pr r n D e ≤ M / n := by
  unfold pr
  split_ifs with h
  · exact div_le_div_of_nonneg_right (hM _ _ h e.2.1.isLt) (Nat.cast_nonneg n)
  · exact div_nonneg hM0 (Nat.cast_nonneg n)

theorem pr_mem {D : ℕ → ℕ → ℝ} {M : ℝ} (hO : CondO r D) (hM0 : 0 ≤ M)
    (hM : ∀ i j, i < j → j < r → D i j ≤ M) (hMn : M ≤ n) (e) :
    0 ≤ pr r n D e ∧ pr r n D e ≤ 1 :=
  ⟨pr_nonneg hO e, (pr_le hM0 hM e).trans (div_le_one_of_le₀ hMn (Nat.cast_nonneg n))⟩

/-- Condition (L) fails with small probability. -/
theorem Pr_condL {D : ℕ → ℕ → ℝ} (hO : CondO r D) (hn : 0 < n)
    (hp : ∀ e, 0 ≤ pr r n D e ∧ pr r n D e ≤ 1) :
    Pr (pr r n D) (fun S => ¬ CondL (gr S) D) ≤ r ^ 2 * Real.exp (-n) := by
  let V := Fin r × Fin n
  let I : Finset ((ℕ × ℕ) × (Finset V × Finset V)) :=
    ((range r ×ˢ range r) ×ˢ (univ ×ˢ univ)).filter fun a => a.1.1 < a.1.2 ∧
      (∀ u ∈ a.2.1, blk u = a.1.1) ∧ (∀ u ∈ a.2.2, blk u = a.1.2) ∧
      sThr n D a.1.1 a.1.2 ≤ a.2.1.card ∧ sThr n D a.1.1 a.1.2 ≤ a.2.2.card
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (Pr_mono hp (R := fun S => ∃ a ∈ I, ∀ e ∈ a.2.1 ×ˢ a.2.2, e ∉ S) ?_).trans ?_
  · intro S hS
    unfold CondL at hS
    push Not at hS
    obtain ⟨i, j, hij, hj, U, U', hU, hU', h1, h2, h3⟩ := hS
    refine ⟨((i, j), (U, U')), mem_filter.2 ⟨by simp; omega, hij, hU, hU', h1, h2⟩, ?_⟩
    rintro ⟨u, v⟩ he heS
    obtain ⟨hu, hv⟩ := mem_product.1 he
    refine h3 u hu v hv (Or.inl ⟨?_, heS⟩)
    rw [hU u hu, hU' v hv]; exact hij
  refine (Pr_exists_le hp I _).trans ?_
  have hterm : ∀ a ∈ I, Pr (pr r n D) (fun S => ∀ e ∈ a.2.1 ×ˢ a.2.2, e ∉ S) ≤
      Real.exp (-(4 * (r * n))) := by
    rintro ⟨⟨i, j⟩, U, U'⟩ ha
    obtain ⟨ha1, hij, hU, hU', h1, h2⟩ := mem_filter.1 ha
    have hj : j < r := by simp at ha1; exact ha1.2
    dsimp only at hij hU hU' h1 h2 ⊢
    refine (Pr_disjoint_le hp _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have hD1 := (hO.one_lt hij hj).1
    have hD0 : 0 < D i j := by linarith
    have hsum : ∑ e ∈ U ×ˢ U', pr r n D e = U.card * U'.card * (D i j / n) := by
      rw [sum_congr rfl (g := fun _ => D i j / n), sum_const, card_product, nsmul_eq_mul]
      · push_cast; ring
      · rintro ⟨u, v⟩ he
        obtain ⟨hu, hv⟩ := mem_product.1 he
        simp only [pr, hU u hu, hU' v hv, hij, ite_true]
    rw [hsum]
    have hs0 : 0 ≤ sThr n D i j := mul_nonneg hn0.le (Real.rpow_nonneg hD0.le _)
    have h4 : 4 * (r : ℝ) ≤ D i j ^ (1 / 3 : ℝ) := by
      have h5 : (4 * (r : ℝ)) ^ 3 ≤ D i j := by
        have := hO.1 i j hij hj
        have : (0 : ℝ) < r ^ 3 := by positivity
        nlinarith
      calc 4 * (r : ℝ) = ((4 * (r : ℝ)) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
    have h6 : sThr n D i j * sThr n D i j * (D i j / n) = n * D i j ^ (1 / 3 : ℝ) := by
      have h7 : D i j ^ (-(1 / 3) : ℝ) * D i j ^ (-(1 / 3) : ℝ) * D i j = D i j ^ (1 / 3 : ℝ) := by
        nth_rewrite 3 [← Real.rpow_one (D i j)]
        rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; norm_num
      unfold sThr
      rw [← h7]
      field_simp
    calc 4 * ((r : ℝ) * n) = n * (4 * r) := by ring
      _ ≤ n * D i j ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h4 hn0.le
      _ = _ := h6.symm
      _ ≤ _ := by gcongr
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (I.card : ℝ) ≤ r ^ 2 * (Real.exp (r * n) * Real.exp (r * n)) := by
    have h1 : I.card ≤ (r * r) * (2 ^ (r * n) * 2 ^ (r * n)) := by
      refine (card_filter_le _ _).trans ?_
      simp [V, card_product, Fintype.card_finset]
    have h2 : ((2 : ℝ) ^ (r * n)) ≤ Real.exp (r * n) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (r * n) ≤ Real.exp 1 ^ (r * n) := pow_le_pow_left₀ (by norm_num) this _
        _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    calc (I.card : ℝ) ≤ (r * r) * (2 ^ (r * n) * 2 ^ (r * n)) := by exact_mod_cast h1
      _ ≤ _ := by rw [← pow_two]; gcongr
  refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith

/-- The vertices of a block. -/
theorem card_blk {i : ℕ} (hi : i < r) :
    (univ.filter fun v : Fin r × Fin n => blk v = i).card = n := by
  have : (univ.filter fun v : Fin r × Fin n => blk v = i) = {(⟨i, hi⟩ : Fin r)} ×ˢ univ := by
    ext v
    rw [mem_filter, mem_product, mem_singleton, Fin.ext_iff]
    simp [blk]
  rw [this, card_product]; simp

/-- The mean number of edges between `V_x` and a subset `U` of `V_y`. -/
theorem sum_pr_blk {D : ℕ → ℕ → ℝ} (hn : 0 < n) {x y : ℕ} (hxy : x < y) (hy : y < r)
    (U : Finset (Fin r × Fin n)) (hU : ∀ u ∈ U, blk u = y) :
    ∑ e ∈ (univ.filter fun v : Fin r × Fin n => blk v = x) ×ˢ U, pr r n D e = U.card * D x y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_congr rfl (g := fun _ => D x y / n), sum_const, card_product, nsmul_eq_mul,
    card_blk (show x < r by omega)]
  · push_cast
    field_simp
  · rintro ⟨w, u⟩ he
    obtain ⟨hw, hu⟩ := mem_product.1 he
    have hw : blk w = x := (mem_filter.1 hw).2
    simp only [pr, hU u hu, hw, hxy, ite_true]

/-- Condition (N) fails with small probability. -/
theorem Pr_condN {D : ℕ → ℕ → ℝ} {M : ℝ} (hO : CondO r D) (hn : 0 < n)
    (hM : ∀ i j, i < j → j < r → D i j ≤ M)
    (hp : ∀ e, 0 ≤ pr r n D e ∧ pr r n D e ≤ 1) :
    Pr (pr r n D) (fun S => ¬ CondN (gr S) D) ≤ r ^ 3 * Real.exp (-(n * M ^ (-(1 / 4) : ℝ))) := by
  let V := Fin r × Fin n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let I : Finset (ℕ × ℕ × ℕ) :=
    (range r ×ˢ range r ×ˢ range r).filter fun a => a.1 < a.2.1 ∧ a.2.1 < a.2.2
  let K : ℕ × ℕ × ℕ → Finset (Finset V) := fun a =>
    (univ.filter fun v : V => blk v = a.2.2).powerset.filter fun U => (U.card : ℝ) ≤ sThr n D a.1 a.2.2
  let T : ℕ × ℕ × ℕ → Finset V → Finset (V × V) := fun a U =>
    (univ.filter fun v : V => blk v = a.2.1) ×ˢ U
  refine (Pr_mono hp (R := fun S => ∃ a ∈ I, ∃ U ∈ K a,
    qThr n D a.1 a.2.2 ≤ (S ∩ T a U).card) ?_).trans ?_
  · intro S hS
    unfold CondN at hS
    push Not at hS
    obtain ⟨i, x, y, hix, hxy, hy, U, W, hU, hUs, hW, hq⟩ := hS
    refine ⟨(i, x, y), mem_filter.2 ⟨by simp; omega, hix, hxy⟩, U,
      mem_filter.2 ⟨mem_powerset.2 fun u hu => mem_filter.2 ⟨mem_univ _, hU u hu⟩, hUs⟩, ?_⟩
    refine hq.le.trans (Nat.cast_le.2 ?_)
    have : W ⊆ (S ∩ T (i, x, y) U).image Prod.fst := by
      intro w hw
      obtain ⟨hwx, u, hu, hadj⟩ := hW w hw
      refine mem_image.2 ⟨(w, u), mem_inter.2 ⟨?_, mem_product.2
        ⟨mem_filter.2 ⟨mem_univ _, hwx⟩, hu⟩⟩, rfl⟩
      rcases hadj with h | h
      · exact h.2
      · have := h.1
        rw [hwx, hU u hu] at this
        omega
    exact (card_le_card this).trans card_image_le
  refine (Pr_exists_le hp I _).trans ?_
  have hterm : ∀ a ∈ I, Pr (pr r n D) (fun S => ∃ U ∈ K a, qThr n D a.1 a.2.2 ≤ (S ∩ T a U).card) ≤
      Real.exp (-(n * M ^ (-(1 / 4) : ℝ))) := by
    rintro ⟨i, x, y⟩ ha
    obtain ⟨ha1, hix, hxy⟩ := mem_filter.1 ha
    dsimp only at hix hxy ⊢
    have hy : y < r := by simp at ha1; exact ha1.2.2
    have hiy : i < y := by omega
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    set E := D i y with hE
    set d := D x y with hd
    have hd100 : 100 ≤ d := by
      have := hO.1 x y hxy hy
      have : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ hr
      linarith
    have hd0 : 0 < d := by linarith
    have hdE : d ^ 36 ≤ E := hO.2 x y i y hxy hy hiy hy (Or.inr ⟨rfl, hix⟩)
    have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hdE
    have hE1 : 1 ≤ E := (hO.one_lt hiy hy).1.le
    set L := Real.log E with hL
    have hlog : 4 ≤ Real.log d := by
      rw [Real.le_log_iff_exp_le hd0]
      have h1 := Real.exp_one_lt_d9
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le _
        _ ≤ 100 := by norm_num
        _ ≤ d := hd100
    have hdL : 36 * Real.log d ≤ L := by
      have := Real.log_le_log (by positivity) hdE
      rwa [Real.log_pow] at this
    have hL144 : 144 ≤ L := by linarith
    have hrp : ∀ a : ℝ, E ^ a = Real.exp (L * a) := fun a => Real.rpow_def_of_pos hE0 a
    set q := qThr n D i y with hq
    set s := sThr n D i y with hs
    have hqe : q = n * Real.exp (L * (-(1 / 4))) := by rw [hq, qThr, ← hE, hrp]
    have hse : s = n * Real.exp (L * (-(1 / 3))) := by rw [hs, sThr, ← hE, hrp]
    have hq0 : 0 < q := by rw [hqe]; positivity
    have hs0 : 0 < s := by rw [hse]; positivity
    -- `s · L ≤ 12 q`
    have hsq : s * L ≤ 12 * q := by
      have h1 : q = s * Real.exp (L / 12) := by
        rw [hqe, hse, mul_assoc, ← Real.exp_add]; ring_nf
      have h2 := Real.add_one_le_exp (L / 12)
      rw [h1]
      nlinarith
    have hU : ∀ U ∈ K (i, x, y), Pr (pr r n D) (fun S => q ≤ (S ∩ T (i, x, y) U).card) ≤
        Real.exp (q - q * L / 18) := by
      intro U hUK
      obtain ⟨hU1, hU2⟩ := mem_filter.1 hUK
      have hU1 : ∀ u ∈ U, blk u = y := fun u hu => (mem_filter.1 (mem_powerset.1 hU1 hu)).2
      have hmean : ∑ e ∈ T (i, x, y) U, pr r n D e ≤ s * d := by
        have h := sum_pr_blk (D := D) hn hxy hy U hU1
        exact h.le.trans (mul_le_mul_of_nonneg_right hU2 hd0.le)
      refine (Pr_card_le hp _ (x := Real.exp (L / 18)) (Real.one_le_exp (by linarith)) hmean).trans ?_
      rw [← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : d ≤ Real.exp (L / 36) := by
        rw [← Real.log_le_iff_le_exp hd0]; linarith
      have h2 : Real.exp (L / 18) * (s * d) ≤ q := by
        calc Real.exp (L / 18) * (s * d) ≤ Real.exp (L / 18) * (s * Real.exp (L / 36)) := by gcongr
          _ = q := by
            rw [hqe, hse, mul_left_comm, mul_assoc, ← Real.exp_add,
              ← Real.exp_add]
            ring_nf
      have h3 : L / 18 * -q = -(q * L / 18) := by ring
      rw [h3]; linarith
    have hcard : ((K (i, x, y)).card : ℝ) ≤ Real.exp (s + s * L / 3) := by
      set z := Real.exp (-(L / 3)) with hz
      have hz1 : ∀ U ∈ K (i, x, y), (1 : ℝ) ≤ z ^ U.card * Real.exp (s * L / 3) := by
        intro U hUK
        have hU2 : (U.card : ℝ) ≤ s := (mem_filter.1 hUK).2
        rw [hz, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (U.card : ℝ) * L ≤ s * L := mul_le_mul_of_nonneg_right hU2 (by linarith)
        linarith
      calc ((K (i, x, y)).card : ℝ) = ∑ U ∈ K (i, x, y), (1 : ℝ) := by simp
        _ ≤ ∑ U ∈ K (i, x, y), z ^ U.card * Real.exp (s * L / 3) := sum_le_sum hz1
        _ ≤ ∑ U ∈ (univ.filter fun v : V => blk v = y).powerset,
              z ^ U.card * Real.exp (s * L / 3) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => by positivity
        _ = (z + 1) ^ n * Real.exp (s * L / 3) := by
            rw [← sum_mul]
            congr 1
            have := Finset.sum_pow_mul_eq_add_pow z 1 (univ.filter fun v : V => blk v = y)
            simpa only [one_pow, mul_one, V, card_blk hy] using this
        _ ≤ Real.exp z ^ n * Real.exp (s * L / 3) := by
            gcongr
            exact Real.add_one_le_exp z
        _ = Real.exp (s + s * L / 3) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add, hse, hz]; ring_nf
    refine (Pr_exists_le hp (K (i, x, y)) _).trans ((sum_le_sum hU).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : n * M ^ (-(1 / 4) : ℝ) ≤ q := by
      refine mul_le_mul_of_nonneg_left ?_ hn0.le
      exact Real.rpow_le_rpow_of_nonpos hE0 (hM i y hiy hy) (by norm_num)
    have h2 : q * 144 ≤ q * L := mul_le_mul_of_nonneg_left hL144 hq0.le
    have h3 : s * 144 ≤ s * L := mul_le_mul_of_nonneg_left hL144 hs0.le
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have : I.card ≤ r ^ 3 := by
    refine (card_filter_le _ _).trans ?_
    simp [card_product, pow_succ, mul_assoc]
  exact_mod_cast this

/-! ### Condition (S) -/

/-- The oriented possible edges inside `X` on pairs weak for `X`. -/
noncomputable def weakSlots (D : ℕ → ℕ → ℝ) (X : Finset (Fin r × Fin n)) :
    Finset ((Fin r × Fin n) × (Fin r × Fin n)) :=
  (X ×ˢ X).filter fun e => blk e.1 < blk e.2 ∧ Weak D X (blk e.1) (blk e.2)

theorem ncard_weakGraph_le (D : ℕ → ℕ → ℝ) (X : Finset (Fin r × Fin n))
    (S : Finset ((Fin r × Fin n) × (Fin r × Fin n))) :
    (weakGraph (gr S) D X).edgeSet.ncard ≤ (S ∩ weakSlots D X).card := by
  have hsub : (weakGraph (gr S) D X).edgeSet ⊆
      ↑((S ∩ weakSlots D X).image fun e => s(e.1, e.2)) := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
    rintro ⟨hadj, hu, hv, h⟩
    rw [mem_coe, mem_image]
    rcases h with h | h
    · refine ⟨(u, v), mem_inter.2 ⟨?_, mem_filter.2 ⟨mem_product.2 ⟨hu, hv⟩, h⟩⟩, rfl⟩
      rcases hadj with h' | h'
      · exact h'.2
      · exact absurd h'.1 (by omega)
    · refine ⟨(v, u), mem_inter.2 ⟨?_, mem_filter.2 ⟨mem_product.2 ⟨hv, hu⟩, h⟩⟩, Sym2.eq_swap⟩
      rcases hadj with h' | h'
      · exact absurd h'.1 (by omega)
      · exact h'.2
  refine (Set.ncard_le_ncard hsub (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le

/-- The numerical estimate for one weak pair. -/
theorem weak_pair_est {R d a ξ : ℝ} (hR : 1 ≤ R) (hd : 100 * R ^ 3 ≤ d) (ha : 0 ≤ a)
    (h1 : a * d ^ 8 ≤ 1) (h2 : a ≤ R * ξ ^ 3) : a * d * (100 * R ^ 2) ≤ ξ ^ 2 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  have h3 : a ^ 2 ≤ (R * ξ ^ 3) ^ 2 := pow_le_pow_left₀ ha h2 2
  have h4 : 10 ^ 6 * R ^ 8 ≤ d ^ 5 := by
    calc 10 ^ 6 * R ^ 8 ≤ 10 ^ 10 * R ^ 15 := by
          have : R ^ 8 ≤ R ^ 15 := pow_le_pow_right₀ hR (by norm_num)
          have : 0 ≤ R ^ 15 := by positivity
          linarith
      _ = (100 * R ^ 3) ^ 5 := by ring
      _ ≤ d ^ 5 := pow_le_pow_left₀ (by positivity) hd 5
  calc (a * d * (100 * R ^ 2)) ^ 3 = a ^ 2 * (a * d ^ 3 * (10 ^ 6 * R ^ 6)) := by ring
    _ ≤ (R * ξ ^ 3) ^ 2 * (a * d ^ 3 * (10 ^ 6 * R ^ 6)) := by gcongr
    _ = ξ ^ 6 * (a * d ^ 3 * (10 ^ 6 * R ^ 8)) := by ring
    _ ≤ ξ ^ 6 * (a * d ^ 3 * d ^ 5) := by gcongr
    _ = ξ ^ 6 * (a * d ^ 8) := by ring
    _ ≤ ξ ^ 6 * 1 := by gcongr
    _ = (ξ ^ 2) ^ 3 := by ring

/-- The mean number of edges of `W_X`. -/
theorem sum_weakSlots_le {D : ℕ → ℕ → ℝ} (hO : CondO r D) (hn : 0 < n) (hr : 0 < r)
    (X : Finset (Fin r × Fin n)) {ξ : ℝ} (hξ3 : ξ ^ 3 = X.card / (r * n)) :
    ∑ e ∈ weakSlots D X, pr r n D e ≤ X.card * ξ ^ 2 / 100 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmaps : ∀ e ∈ weakSlots D X, (blk e.1, blk e.2) ∈ range r ×ˢ range r := fun e _ =>
    mem_product.2 ⟨mem_range.2 e.1.1.isLt, mem_range.2 e.2.1.isLt⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ a ∈ range r ×ˢ range r,
      ∑ e ∈ (weakSlots D X).filter (fun e => (blk e.1, blk e.2) = a), pr r n D e ≤
        X.card * ξ ^ 2 / (100 * r ^ 2) := by
    rintro ⟨i, j⟩ hij
    by_cases h : i < j ∧ Weak D X i j
    · obtain ⟨hlt, hw⟩ := h
      have hj : j < r := (mem_range.1 (mem_product.1 hij).2)
      have hd := hO.1 i j hlt hj
      have hd0 : 0 < D i j := lt_of_lt_of_le (by positivity) hd
      have h1 : ∑ e ∈ (weakSlots D X).filter (fun e => (blk e.1, blk e.2) = (i, j)), pr r n D e ≤
          (part blk X i).card * (part blk X j).card * (D i j / n) := by
        rw [sum_congr rfl (g := fun _ => D i j / n), sum_const, nsmul_eq_mul]
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Nat.cast_mul, ← card_product]
          refine Nat.cast_le.2 (card_le_card ?_)
          rintro ⟨u, v⟩ he
          obtain ⟨he1, he2⟩ := mem_filter.1 he
          obtain ⟨he3, _⟩ := mem_filter.1 he1
          obtain ⟨hu, hv⟩ := mem_product.1 he3
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he2
          exact mem_product.2 ⟨mem_part.2 ⟨hu, h1⟩, mem_part.2 ⟨hv, h2⟩⟩
        · rintro ⟨u, v⟩ he
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_filter.1 he).2
          dsimp only at h1 h2
          simp only [pr, h1, h2, hlt, ite_true]
      refine h1.trans ?_
      have hiX : ((part blk X i).card : ℝ) ≤ X.card := Nat.cast_le.2 (card_filter_le _ _)
      have hjX : ((part blk X j).card : ℝ) ≤ X.card := Nat.cast_le.2 (card_filter_le _ _)
      unfold Weak at hw
      set α := ((part blk X i).card : ℝ)
      set β := ((part blk X j).card : ℝ)
      have hα : 0 ≤ α := Nat.cast_nonneg _
      have hβ : 0 ≤ β := Nat.cast_nonneg _
      have hmin0 : 0 ≤ min α β := le_min hα hβ
      have hmax : max α β ≤ X.card := max_le hiX hjX
      have hest := weak_pair_est (R := r) (d := D i j) (a := min α β / n) (ξ := ξ) hr1 hd
        (by positivity) (by
          have h8 : tThr n D i j * D i j ^ 8 = n := by
            unfold tThr
            rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hd0]
            norm_num
          rw [div_mul_eq_mul_div, div_le_one hn0]
          exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans h8.le) (by
          rw [hξ3]
          have : (r : ℝ) * (X.card / (r * n)) = X.card / n := by field_simp
          rw [this]
          exact div_le_div_of_nonneg_right ((min_le_left _ _).trans hiX) hn0.le)
      rw [← min_mul_max α β, le_div_iff₀ (by positivity)]
      calc min α β * max α β * (D i j / n) * (100 * (r : ℝ) ^ 2)
          = max α β * (min α β / n * D i j * (100 * r ^ 2)) := by ring
        _ ≤ X.card * ξ ^ 2 := by gcongr
    · rw [filter_eq_empty_iff.2, sum_empty]
      · positivity
      · intro e he heq
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
        dsimp only at h1 h2
        have := (mem_filter.1 he).2
        rw [h1, h2] at this
        exact h this
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, card_product, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem geom_aux (N : ℕ) : ∑ k ∈ range N, (1 / 100 : ℝ) ^ (k + 1) ≤ 1 / 99 := by
  have : ∑ k ∈ range N, (1 / 100 : ℝ) ^ (k + 1) = (1 - (1 / 100) ^ N) / 99 := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  rw [this]
  have : (0 : ℝ) < (1 / 100) ^ N := by positivity
  linarith

/-- The binomial estimate in the union bound for (S). -/
theorem choose_est (N m : ℕ) (hN : 0 < N) :
    (N.choose m : ℝ) * (Real.exp 1 * ((m : ℝ) / N) / 1000) ^ m ≤ (1 / 100) ^ m := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.choose m : ℝ) ≤ N ^ m / m.factorial := Nat.choose_le_pow_div m N
  have h2 : (m : ℝ) ^ m / m.factorial ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have h3 : Real.exp m = Real.exp 1 ^ m := by rw [← Real.exp_natCast_mul]; simp
  have h4 : Real.exp 1 * Real.exp 1 ≤ 10 := by
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  calc (N.choose m : ℝ) * (Real.exp 1 * ((m : ℝ) / N) / 1000) ^ m
      ≤ N ^ m / m.factorial * (Real.exp 1 * ((m : ℝ) / N) / 1000) ^ m := by gcongr
    _ = (m : ℝ) ^ m / m.factorial * (Real.exp 1 / 1000) ^ m := by
        have : Real.exp 1 * ((m : ℝ) / N) / 1000 = m * (Real.exp 1 / 1000) / N := by ring
        rw [this, div_pow, mul_pow]
        field_simp
    _ ≤ Real.exp 1 ^ m * (Real.exp 1 / 1000) ^ m := by rw [← h3]; gcongr
    _ = (Real.exp 1 * Real.exp 1 / 1000) ^ m := by rw [← mul_pow]; ring
    _ ≤ (1 / 100) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m

/-- Condition (S) fails with small probability. -/
theorem Pr_condS {D : ℕ → ℕ → ℝ} (hO : CondO r D) (hn : 0 < n) (hr : 0 < r)
    (hp : ∀ e, 0 ≤ pr r n D e ∧ pr r n D e ≤ 1) :
    Pr (pr r n D) (fun S => ¬ CondS (gr S) D) ≤ 1 / 99 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : 0 < r * n := Nat.mul_pos hr hn
  let I : Finset (Finset (Fin r × Fin n)) := univ.filter fun X => X.Nonempty
  let f : ℕ → ℝ := fun m => if m = 0 then 0 else
    (Real.exp 1 * ((m : ℝ) / ((r * n : ℕ) : ℝ)) / 1000) ^ m
  refine (Pr_mono hp (R := fun S => ∃ X ∈ I,
    3 * (X.card : ℝ) / 2 ≤ (S ∩ weakSlots D X).card) ?_).trans ?_
  · intro S hS
    unfold CondS at hS
    push Not at hS
    obtain ⟨X, hX, h⟩ := hS
    refine ⟨X, mem_filter.2 ⟨mem_univ _, hX⟩, ?_⟩
    have := h.trans (Nat.mul_le_mul_left 2 (ncard_weakGraph_le D X S))
    have : (3 : ℝ) * X.card ≤ 2 * (S ∩ weakSlots D X).card := by exact_mod_cast this
    linarith
  refine (Pr_exists_le hp I _).trans ?_
  have hterm : ∀ X ∈ I, Pr (pr r n D) (fun S => 3 * (X.card : ℝ) / 2 ≤ (S ∩ weakSlots D X).card) ≤
      f X.card := by
    intro X hX
    have hXpos : 0 < X.card := card_pos.2 (mem_filter.1 hX).2
    have hX0 : (0 : ℝ) < X.card := by exact_mod_cast hXpos
    have hXle : X.card ≤ r * n := by
      refine (card_le_univ X).trans (le_of_eq ?_)
      simp
    have hXle' : (X.card : ℝ) ≤ r * n := by exact_mod_cast hXle
    obtain ⟨ξ, hξ, hξ3⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ^ 3 = X.card / (r * n) := by
      refine ⟨((X.card : ℝ) / (r * n)) ^ (1 / 3 : ℝ), by positivity, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hξ1 : ξ ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg hξ.le (by norm_num : 3 ≠ 0)).1 ?_
      rw [hξ3]
      exact div_le_one_of_le₀ hXle' (by positivity)
    have hρ : 1 ≤ 10 / ξ := by rw [one_le_div hξ]; linarith
    have hρ0 : 0 < 10 / ξ := by positivity
    refine (Pr_card_le hp _ (x := (10 / ξ) ^ 2) (one_le_pow₀ hρ)
      (sum_weakSlots_le hO hn hr X hξ3)).trans (le_of_eq ?_)
    have h1 : (10 / ξ) ^ 2 * (X.card * ξ ^ 2 / 100) = X.card := by field_simp; norm_num
    have h2 : ((10 / ξ) ^ 2) ^ (-(3 * (X.card : ℝ) / 2)) = ((ξ ^ 3 / 1000)) ^ X.card := by
      rw [← Real.rpow_natCast (10 / ξ), ← Real.rpow_mul hρ0.le]
      have : ((2 : ℕ) : ℝ) * -(3 * (X.card : ℝ) / 2) = -((3 * X.card : ℕ) : ℝ) := by
        push_cast; ring
      rw [this, Real.rpow_neg hρ0.le, Real.rpow_natCast, ← inv_pow, pow_mul]
      congr 1
      field_simp
      norm_num
    have h3 : Real.exp (X.card : ℝ) = Real.exp 1 ^ X.card := by
      rw [← Real.exp_natCast_mul]; simp
    simp only [f, hXpos.ne', ite_false]
    rw [h1, h2, h3, ← mul_pow, hξ3]
    push_cast
    ring
  refine (sum_le_sum hterm).trans ?_
  have hf0 : ∀ m, 0 ≤ f m := by
    intro m
    simp only [f]
    split_ifs <;> positivity
  calc ∑ X ∈ I, f X.card
      ≤ ∑ X ∈ (univ : Finset (Fin r × Fin n)).powerset, f X.card := by
        refine sum_le_sum_of_subset_of_nonneg (fun X _ => mem_powerset.2 (subset_univ X)) ?_
        exact fun X _ _ => hf0 _
    _ = ∑ m ∈ range (r * n + 1), (r * n).choose m • f m := by
        rw [sum_powerset_apply_card f]
        simp
    _ ≤ 1 / 99 := by
        rw [sum_range_succ']
        have h0 : (r * n).choose 0 • f 0 = 0 := by simp [f]
        rw [h0, add_zero]
        refine (sum_le_sum fun k _ => ?_).trans (geom_aux (r * n))
        have := choose_est (r * n) (k + 1) hN
        rw [nsmul_eq_mul]
        simpa only [f, Nat.succ_ne_zero, ite_false] using this

/-! ### Short cycles -/

/-- The oriented possible edges on the closed sequence `c 0, c 1, …, c l, c 0`. -/
noncomputable def cycSlots (l : ℕ) (c : Fin (l + 1) → Fin r × Fin n) :
    Finset ((Fin r × Fin n) × (Fin r × Fin n)) :=
  univ.filter fun e => blk e.1 < blk e.2 ∧ ∃ k < l + 1,
    s(e.1, e.2) = s(c (Fin.ofNat (l + 1) k), c (Fin.ofNat (l + 1) (k + 1)))

/-- The closed sequences of length at most `g` with as many possible edges as vertices. -/
noncomputable def cycs (r n g : ℕ) : Finset (Σ l : ℕ, (Fin (l + 1) → Fin r × Fin n)) :=
  (range g).sigma fun l => univ.filter fun c => l + 1 ≤ (cycSlots l c).card

theorem mean_cycs_le {D : ℕ → ℕ → ℝ} {M : ℝ} (hO : CondO r D) (hn : 0 < n) (hM0 : 0 ≤ M)
    (hM : ∀ i j, i < j → j < r → D i j ≤ M) (hMn : M ≤ n) (g : ℕ) :
    ∑ a ∈ cycs r n g, ∏ e ∈ cycSlots a.1 a.2, pr r n D e ≤ ∑ l ∈ range g, (r * M) ^ (l + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cycs
  rw [sum_sigma]
  refine sum_le_sum fun l _ => ?_
  have hterm : ∀ c ∈ univ.filter (fun c : Fin (l + 1) → Fin r × Fin n =>
      l + 1 ≤ (cycSlots l c).card), ∏ e ∈ cycSlots l c, pr r n D e ≤ (M / n) ^ (l + 1) := by
    intro c hc
    calc ∏ e ∈ cycSlots l c, pr r n D e ≤ ∏ e ∈ cycSlots l c, (M / n) :=
          prod_le_prod₀ (fun e _ => pr_nonneg hO e) fun e _ => pr_le hM0 hM e
      _ = (M / n) ^ (cycSlots l c).card := prod_const _
      _ ≤ (M / n) ^ (l + 1) := pow_le_pow_of_le_one (by positivity)
          (div_le_one_of_le₀ hMn hn0.le) (mem_filter.1 hc).2
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter (fun c : Fin (l + 1) → Fin r × Fin n =>
      l + 1 ≤ (cycSlots l c).card)).card : ℝ) ≤ (r * n) ^ (l + 1) := by
    have : (univ.filter (fun c : Fin (l + 1) → Fin r × Fin n =>
        l + 1 ≤ (cycSlots l c).card)).card ≤ (r * n) ^ (l + 1) := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]
  congr 1
  field_simp

/-- A cycle of `gr S` of length less than `g` is recorded by a member of `cycs`. -/
theorem cycle_mem (g : ℕ) (S : Finset ((Fin r × Fin n) × (Fin r × Fin n))) (v : Fin r × Fin n)
    (w : (gr S).Walk v v) (hw : w.IsCycle) (hg : w.length < g) :
    ∃ a ∈ (cycs r n g).filter (fun a => cycSlots a.1 a.2 ⊆ S), a.2 0 ∈ w.support := by
  obtain ⟨l, hl⟩ : ∃ l, w.length = l + 1 := ⟨w.length - 1, by have := hw.three_le_length; omega⟩
  let c : Fin (l + 1) → Fin r × Fin n := fun k => w.getVert k
  have hc : ∀ k ≤ l + 1, c (Fin.ofNat (l + 1) k) = w.getVert k := by
    intro k hk
    rcases hk.lt_or_eq with h | rfl
    · simp [c, Nat.mod_eq_of_lt h]
    · have h1 : w.getVert (l + 1) = v := by rw [← hl]; exact w.getVert_length
      simp [c, h1]
  have hsub : cycSlots l c ⊆ S := by
    rintro ⟨u, u'⟩ he
    obtain ⟨_, hlt, k, hk, hs⟩ := mem_filter.1 he
    rw [hc k hk.le, hc (k + 1) hk] at hs
    have hadj : (gr S).Adj u u' := by
      rw [← SimpleGraph.mem_edgeSet, hs, SimpleGraph.mem_edgeSet]
      exact w.adj_getVert_succ (by omega)
    rcases hadj with h | h
    · exact h.2
    · exact absurd h.1 (by dsimp only at hlt; omega)
  have hcard : l + 1 ≤ (cycSlots l c).card := by
    have h1 : w.edges.toFinset ⊆ (cycSlots l c).image fun e => s(e.1, e.2) := by
      intro e
      induction e using Sym2.ind with
      | _ u u' =>
      intro he
      rw [List.mem_toFinset] at he
      have hadj : (gr S).Adj u u' := w.adj_of_mem_edges he
      rw [← SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Subgraph.mem_edgeSet,
        SimpleGraph.Walk.toSubgraph_adj_iff] at he
      obtain ⟨k, hs, hk⟩ := he
      rw [hl] at hk
      rw [← hc k hk.le, ← hc (k + 1) hk] at hs
      rw [mem_image]
      rcases hadj with h | h
      · exact ⟨(u, u'), mem_filter.2 ⟨mem_univ _, h.1, k, hk, hs.symm⟩, rfl⟩
      · exact ⟨(u', u), mem_filter.2 ⟨mem_univ _, h.1, k, hk, Sym2.eq_swap.trans hs.symm⟩,
          Sym2.eq_swap⟩
    have h2 := (card_le_card h1).trans card_image_le
    rwa [List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges, hl] at h2
  refine ⟨⟨l, c⟩, mem_filter.2 ⟨mem_sigma.2 ⟨mem_range.2 (show l < g by omega),
    mem_filter.2 ⟨mem_univ _, hcard⟩⟩, hsub⟩, ?_⟩
  simp [c]

/-- Lemma 2 of `proof.md`, in the form used in Section 4: for all large `n` there is a graph `H` on
`r` independent blocks of size `n` that satisfies (L), (S), (N), with a set `Z` of at most `√n`
vertices that meets every cycle of length less than `g`. (`Z` takes one vertex from each of the at
most `√n` short cycles.)

Each edge between `V_i` and `V_j` is taken independently with probability `D_ij / n`. The proof
follows Section 3 of `proof.md`, with the exponential-moment bound `Pr_card_le` in place of (3). -/
theorem lemma2 (r g : ℕ) (hr : 2 ≤ r) (_hg : 4 ≤ g) (D : ℕ → ℕ → ℝ) (hO : CondO r D) :
    ∀ᶠ n : ℕ in atTop, ∃ H : SimpleGraph (Fin r × Fin n),
      BlocksIndep H ∧ CondL H D ∧ CondS H D ∧ CondN H D ∧
      ∃ Z : Finset (Fin r × Fin n), (Z.card : ℝ) ≤ √(n : ℝ) ∧
        ∀ (v : Fin r × Fin n) (w : H.Walk v v), w.IsCycle → w.length < g → ∃ z ∈ Z, z ∈ w.support := by
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ i j, i < j → j < r → D i j ≤ M := by
    refine ⟨1 + ∑ i ∈ range r, ∑ j ∈ range r, |D i j|, ?_, ?_⟩
    · have : 0 ≤ ∑ i ∈ range r, ∑ j ∈ range r, |D i j| := by positivity
      linarith
    · intro i j hij hj
      have h1 := single_le_sum (f := fun i => ∑ j ∈ range r, |D i j|)
        (fun i _ => by positivity) (mem_range.2 (hij.trans hj))
      have h2 := single_le_sum (f := fun j => |D i j|) (fun j _ => abs_nonneg _) (mem_range.2 hj)
      have h3 := le_abs_self (D i j)
      linarith
  have hM0 : 0 < M := by linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun n : ℕ => (r : ℝ) ^ 2 * Real.exp (-n)) atTop (nhds 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcast).const_mul ((r : ℝ) ^ 2)
    simpa using this
  have t2 : Tendsto (fun n : ℕ => (r : ℝ) ^ 3 * Real.exp (-(n * M ^ (-(1 / 4) : ℝ)))) atTop
      (nhds 0) := by
    have h := hcast.atTop_mul_const (show 0 < M ^ (-(1 / 4) : ℝ) by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul ((r : ℝ) ^ 3)
    simpa using this
  have t3 : Tendsto (fun n : ℕ => (∑ l ∈ range g, (r * M) ^ (l + 1)) / √(n : ℝ)) atTop
      (nhds 0) :=
    (Real.tendsto_sqrt_atTop.comp hcast).const_div_atTop _
  filter_upwards [eventually_gt_atTop 0, hcast.eventually_ge_atTop M,
    t1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    t2.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    t3.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn hMn h1 h2 h3
  have hp := pr_mem (n := n) hO hM0.le hM hMn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨S, hL, hS, hN, hZ⟩ := exists_good hp (fun S => ¬ CondL (gr S) D)
    (fun S => ¬ CondS (gr S) D) (fun S => ¬ CondN (gr S) D)
    (fun S => √(n : ℝ) < ((cycs r n g).filter fun a => cycSlots a.1 a.2 ⊆ S).card)
    ((Pr_condL hO hn hp).trans_lt h1)
    ((Pr_condS hO hn (by omega) hp).trans_lt (by norm_num))
    ((Pr_condN hO hn hM hp).trans_lt h2)
    (((Pr_count_le hp _ _ hs).trans (div_le_div_of_nonneg_right
      (mean_cycs_le hO hn hM0.le hM hMn g) hs.le)).trans_lt h3)
  refine ⟨gr S, gr_indep S, not_not.1 hL, not_not.1 hS, not_not.1 hN,
    ((cycs r n g).filter fun a => cycSlots a.1 a.2 ⊆ S).image (fun a => a.2 0), ?_, ?_⟩
  · exact (Nat.cast_le.2 card_image_le).trans (not_lt.1 hZ)
  · intro v w hw hlt
    obtain ⟨a, ha, h⟩ := cycle_mem g S v w hw hlt
    exact ⟨_, mem_image_of_mem _ ha, h⟩

end Random

/-! ## Section 4: proof of the theorem -/

/-- Section 4, choice of the parameters: some `D` satisfies (O). -/
theorem exists_condO (r : ℕ) : ∃ D : ℕ → ℕ → ℝ, CondO r D := by
  refine ⟨fun i j => (100 * (r : ℝ) ^ 3) ^ (36 ^ (j * j + (j - i))), ?_, ?_⟩
  · intro i j hij hj
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ hr
    exact le_self_pow₀ (by linarith) (by positivity)
  · intro i j k l hij hj hkl hl h
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ hr
    have hlt : j * j + (j - i) + 1 ≤ l * l + (l - k) := by
      rcases h with h | ⟨rfl, h⟩
      · have : (j + 1) * (j + 1) ≤ l * l := Nat.mul_le_mul h h
        have h2 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
        omega
      · omega
    dsimp only
    rw [← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by norm_num) hlt)

/-- Section 4, *Independent sets*: an independent set of `H` has at most `2n` vertices. -/
theorem card_indep_le {H : SimpleGraph (Fin r × Fin n)} {D : ℕ → ℕ → ℝ} (hr : 0 < r)
    (hO : CondO r D) (hL : CondL H D) (J : Finset (Fin r × Fin n))
    (hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ H.Adj u v) : (J.card : ℝ) ≤ 2 * n := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hblk : ∀ v ∈ J, blk v ∈ range r := fun v _ => mem_range.2 v.1.isLt
  have hsum : (J.card : ℝ) = ∑ a ∈ range r, ((part blk J a).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise hblk, Nat.cast_sum]
    rfl
  have hle : ∀ a, ((part blk J a).card : ℝ) ≤ n := by
    intro a
    have : (part blk J a).card ≤ (univ : Finset (Fin n)).card := by
      refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      intro u hu v hv h
      have h1 := (mem_part.1 (mem_coe.1 hu)).2
      have h2 := (mem_part.1 (mem_coe.1 hv)).2
      exact Prod.ext (Fin.ext (h1.trans h2.symm)) h
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hs : ∀ a b, a < b → b < r → sThr n D a b ≤ n / r := by
    intro a b hab hb
    have h1 : (r : ℝ) ^ 3 ≤ D a b := by
      have := hO.1 a b hab hb
      have h3 : (0 : ℝ) < r ^ 3 := by positivity
      linarith
    unfold sThr
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    calc D a b ^ (-(1 / 3) : ℝ) ≤ ((r : ℝ) ^ 3) ^ (-(1 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      _ = (r : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_neg_one]; norm_num
  have huniq : ∀ a b, a < b → b < r → (n : ℝ) / r ≤ (part blk J a).card →
      (n : ℝ) / r ≤ (part blk J b).card → False := by
    intro a b hab hb ha hb'
    obtain ⟨u, hu, v, hv, huv⟩ := hL a b hab hb _ _ (fun u hu => (mem_part.1 hu).2)
      (fun u hu => (mem_part.1 hu).2) ((hs a b hab hb).trans ha) ((hs a b hab hb).trans hb')
    exact hJ u (mem_part.1 hu).1 v (mem_part.1 hv).1 huv
  have hnr : 0 ≤ (n : ℝ) / r := by positivity
  have hrn : (r : ℝ) * (n / r) = n := by field_simp
  -- all blocks except possibly `a₀` meet `J` in at most `n / r` vertices
  obtain ⟨a₀, h₀⟩ : ∃ a₀, ∀ a, a < r → a ≠ a₀ → ((part blk J a).card : ℝ) ≤ n / r := by
    by_cases h : ∃ a₀, a₀ < r ∧ (n : ℝ) / r ≤ (part blk J a₀).card
    · obtain ⟨a₀, har, ha⟩ := h
      refine ⟨a₀, fun a har' hne => ?_⟩
      by_contra hcon
      push Not at hcon
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact huniq a a₀ h har hcon.le ha
      · exact huniq a₀ a h har' ha hcon.le
    · push Not at h
      exact ⟨0, fun a ha _ => (h a ha).le⟩
  calc (J.card : ℝ) = ∑ a ∈ range r, ((part blk J a).card : ℝ) := hsum
    _ ≤ ∑ a ∈ range r, ((if a = a₀ then (n : ℝ) else 0) + n / r) := by
        refine sum_le_sum fun a ha => ?_
        split_ifs with h
        · linarith [hle a]
        · linarith [h₀ a (mem_range.1 ha) h]
    _ ≤ n + n := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hrn, sum_ite_eq']
        split_ifs <;> simp
    _ = 2 * n := by ring

/-- Section 4, the bound on `χ(G)`: with `r = 2d + 2` blocks, deleting at most `√n` vertices from `H`
leaves a graph of chromatic number at least `d`. -/
theorem le_chromaticNumber {d : ℕ} {H : SimpleGraph (Fin (2 * d + 2) × Fin n)} {D : ℕ → ℕ → ℝ}
    (hn : 0 < n) (hO : CondO (2 * d + 2) D) (hL : CondL H D)
    (Z : Finset (Fin (2 * d + 2) × Fin n)) (hZ : (Z.card : ℝ) ≤ √(n : ℝ)) :
    (d : ℕ∞) ≤ (H.induce {v | v ∉ Z}).chromaticNumber := by
  classical
  rw [SimpleGraph.le_chromaticNumber_iff_coloring]
  intro m C
  by_contra hmd
  push Not at hmd
  -- the colour classes, as independent sets of `H`
  let J : Fin m → Finset (Fin (2 * d + 2) × Fin n) := fun c =>
    univ.filter fun v => ∃ h : v ∉ Z, C ⟨v, h⟩ = c
  have hJ : ∀ c, ((J c).card : ℝ) ≤ 2 * n := by
    intro c
    refine card_indep_le (by omega) hO hL (J c) ?_
    intro u hu v hv huv
    obtain ⟨hu', hcu⟩ := (mem_filter.1 hu).2
    obtain ⟨hv', hcv⟩ := (mem_filter.1 hv).2
    exact C.valid (v := ⟨u, hu'⟩) (w := ⟨v, hv'⟩) huv (hcu.trans hcv.symm)
  have hcover : (univ : Finset (Fin (2 * d + 2) × Fin n)) ⊆ Z ∪ univ.biUnion J := by
    intro v _
    by_cases h : v ∈ Z
    · exact mem_union_left _ h
    · exact mem_union_right _
        (mem_biUnion.2 ⟨C ⟨v, h⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, h, rfl⟩⟩)
  have h1 : (2 * d + 2) * n ≤ Z.card + ∑ c, (J c).card := by
    have := (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    simpa [card_univ, Fintype.card_prod] using this
  have h2 : ((2 * d + 2) * n : ℝ) ≤ Z.card + ∑ c, ((J c).card : ℝ) := by exact_mod_cast h1
  have h3 : ∑ c, ((J c).card : ℝ) ≤ m * (2 * n) := by
    refine (sum_le_sum fun c _ => hJ c).trans ?_
    simp
  have h4 : (m : ℝ) ≤ d := by exact_mod_cast hmd.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h6 : (m : ℝ) * (2 * n) ≤ d * (2 * n) := mul_le_mul_of_nonneg_right h4 (by linarith)
  linarith

end Concrete

/-- **Erdős problem 1111, the anticomplete-pair constant 4.** For all `d ≥ 1` and `g ≥ 4` there is a
finite graph `G` with chromatic number at least `d` and girth at least `g` such that every
anticomplete pair `A, B` in `G` satisfies `min (χ(A)) (χ(B)) ≤ 4`.

`χ(A)` is the chromatic number of the induced subgraph `G.induce A`. Girth is `SimpleGraph.egirth`,
which is `⊤` for a graph without cycles; `SimpleGraph.girth` is `0` for such a graph, so it would
not express "girth at least `g`" there. -/
theorem erdos_1111 (d g : ℕ) (hd : 1 ≤ d) (hg : 4 ≤ g) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (d : ℕ∞) ≤ G.chromaticNumber ∧ (g : ℕ∞) ≤ G.egirth ∧
      ∀ A B : Set V, Anticomplete G A B →
        min (G.induce A).chromaticNumber (G.induce B).chromaticNumber ≤ 4 := by
  classical
  obtain ⟨D, hO⟩ := exists_condO (2 * d + 2)
  obtain ⟨n, ⟨H, hB, hL, hS, hN, Z, hZ, hcyc⟩, hn⟩ :=
    ((lemma2 (2 * d + 2) g (by omega) hg D hO).and (eventually_gt_atTop 0)).exists
  refine ⟨{v // v ∉ Z}, inferInstance, H.induce {v | v ∉ Z},
    le_chromaticNumber hn hO hL Z hZ, ?_, ?_⟩
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    have hlt' : w.length < g := by exact_mod_cast not_le.1 hlt
    let φ := SimpleGraph.Embedding.induce (G := H) {v | v ∉ Z}
    obtain ⟨z, hzZ, hz⟩ := hcyc _ (w.map φ.toHom) (hw.map φ.injective) (by simpa using hlt')
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨z', _, rfl⟩ := hz
    exact z'.2 hzZ
  · intro A B hAB
    have lift : ∀ C : Set {v // v ∉ Z},
        (∃ f : Fin (2 * d + 2) × Fin n → Fin 4, ∀ u ∈ C.toFinset.image Subtype.val,
          ∀ v ∈ C.toFinset.image Subtype.val, H.Adj u v → f u ≠ f v) →
        ((H.induce {v | v ∉ Z}).induce C).chromaticNumber ≤ 4 := by
      rintro C ⟨f, hf⟩
      refine SimpleGraph.Colorable.chromaticNumber_le (n := 4)
        ⟨SimpleGraph.Coloring.mk (fun v => f v.1.1) ?_⟩
      intro u v huv
      exact hf _ (mem_image.2 ⟨u.1, Set.mem_toFinset.2 u.2, rfl⟩) _
        (mem_image.2 ⟨v.1, Set.mem_toFinset.2 v.2, rfl⟩) huv
    have := lemma1 hn hB hO hL hS hN (A.toFinset.image Subtype.val) (B.toFinset.image Subtype.val) (by
      intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
      obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
      exact hAB.2 u' (Set.mem_toFinset.1 hu') v' (Set.mem_toFinset.1 hv') huv)
    rcases this with h | h
    · exact (min_le_left _ _).trans (lift A h)
    · exact (min_le_right _ _).trans (lift B h)

end Erdos1111
