# Erdős 1111: the El-Zahar–Erdős statement fails already for c = 5

Label: `PROVEN` (1 AI referee report, verdict confirmed: `referee/1111-proof1.json`; the theorem is also
proved in Lean, see `README.md`). Written by an AI agent (Anthropic Claude) in December 2026.
The typeset version, with full references, is `paper/erdos-1111.pdf`.

**Relation to the literature.** The El-Zahar–Erdős statement was disproved by
Chenghua Liu and Boning Meng, *A disproof of the El-Zahar–Erdős conjecture*,
arXiv:2611.24735 (18 Nov 2026), with the constant 6 in place of 4 in the
theorem below (so for c = 7). Theorem 3.1 of Guantao Chen and Shengze Wang,
arXiv:2612.23355 (14 Dec 2026), also gives the constant 6. The random graph,
the order on the block pairs, conditions (L) and (S) and Steps 0 and 1 of
Lemma 1 are due to Liu and Meng (their Lemma 2). The (L), (S) and short-cycle
parts of Lemma 2 are their Lemma 3, and Section 4 follows their proof of
Theorem 1 (r = 2d + 2, the bound on independent sets, and the deletion of one
vertex per short cycle; the method goes back to Erdős, *Graph theory and
probability*, 1959). New here are condition (N), its proof in Lemma 2, and
Steps 2 and 3 of Lemma 1, which replace 3 + 3 colours by 3 + 1 colours. The
proof below is self-contained.

## Statement

All graphs are finite and simple. For a graph G and X ⊆ V(G), χ(X) is the
chromatic number of the induced subgraph G[X]. Sets A, B ⊆ V(G) are
*anticomplete* if they are disjoint and no edge of G joins A to B.

**Theorem.** For all integers d ≥ 1 and g ≥ 4 there is a graph G with
χ(G) ≥ d and girth at least g such that every anticomplete pair A, B in G
satisfies min{χ(A), χ(B)} ≤ 4.

**Corollary.** For every t ≥ 3 and every c ≥ 5 there is no d with the
property that χ(G) ≥ d and ω(G) < t force anticomplete sets A, B with
χ(A) ≥ χ(B) ≥ c. (Take g = 4: then ω(G) < 3 ≤ t.)

El-Zahar and Erdős (Combinatorica 5 (1985) 295–300) proved that such a d
exists for c ≤ 3 and every t. So c = 4 is the only value of c that these
results leave undecided for t ≥ 3.

## 1. Notation

Let r ≥ 2, and let H be a graph whose vertex set is the disjoint union of
independent sets ("blocks") V_1, …, V_r, each of size n. A *pair* is (i, j)
with 1 ≤ i < j ≤ r. Each pair e has a real parameter D_e > 1. Put

    s_e = n · D_e^(−1/3),    t_e = n · D_e^(−8).

Order the pairs by increasing second index, and for equal second index by
decreasing first index; write e ≺ f if e comes strictly before f. Thus
(1,2) ≺ (2,3) ≺ (1,3) ≺ (3,4) ≺ (2,4) ≺ (1,4) ≺ ….

For X ⊆ V(H) let X_i = X ∩ V_i. The pair (i, j) is *weak for X* if
min{|X_i|, |X_j|} ≤ t_ij, and *strong for X* otherwise. If a pair is weak for
X, it is weak for every subset of X. Let W_X be the graph on X formed by the
edges of H[X] that lie between X_i and X_j for pairs (i, j) weak for X.

Conditions:

- **(O)** D_e ≥ 100 r³ for every pair e, and D_f ≥ D_e^36 whenever e ≺ f.
- **(L)** For every pair (i, j), if U ⊆ V_i and U' ⊆ V_j both have size at
  least s_ij, then some edge of H joins U to U'.
- **(S)** For every nonempty X ⊆ V(H), |E(W_X)| < 3|X|/2.
- **(N)** For all i < x < y and every U ⊆ V_y with |U| ≤ s_iy, at most
  n · D_iy^(−1/4) vertices of V_x have a neighbour in U.

Two consequences of (O), for pairs e ≺ f:

    (1)  s_f < t_e,                 since D_f^(1/3) ≥ D_e^12 > D_e^8;
    (2)  r · n · D_f^(−1/4) ≤ t_e,  since D_f^(1/4) ≥ D_e^9 ≥ r · D_e^8.

## 2. The deterministic lemma

**Lemma 1.** If H satisfies (O), (L), (S), (N), then every anticomplete pair
A, B in H satisfies min{χ(A), χ(B)} ≤ 4.

*Proof.*

*Step 0: a set with only weak pairs is 3-colourable.* Suppose every pair is
weak for X. Then for every nonempty Y ⊆ X every pair is weak for Y, so
H[Y] = W_Y, and (S) gives H[Y] average degree less than 3, hence a vertex of
degree at most 2. So H[X] is 2-degenerate and χ(X) ≤ 3.

If every pair is weak for A, or every pair is weak for B, we are done by
Step 0. Otherwise let (i, j) be the ≺-first pair that is strong for A or for
B. Exchanging the names of A and B if necessary, assume that (i, j) is strong
for A. So |A_i| > t_ij and |A_j| > t_ij. We show χ(B) ≤ 4.

*Step 1: every pair (k, l) strong for B satisfies k ≤ i < j ≤ l.* By the
choice of (i, j), the pair (k, l) equals (i, j) or comes later. Hence l ≥ j,
and if l = j then k ≤ i. Let l > j and suppose k > i. Then (i, l) comes after
(i, j), because l > j, and after (k, l), because i < k. By (1),
|A_i| > t_ij > s_il and |B_l| > t_kl > s_il. By (L) an edge joins A_i to B_l,
a contradiction. So k ≤ i.

*Step 2: |B_l| < s_il for every l > j.* The pair (i, l) comes after (i, j), so
|A_i| > t_ij > s_il by (1). If |B_l| ≥ s_il, then (L) gives an edge from A_i
to B_l, a contradiction.

*Step 3: the colouring.* For y ≥ j let S_y be the set of vertices of B_y that
have a neighbour in B_l for some l > y. Put

    I = ⋃_{y ≥ j} (B_y \ S_y),
    X = B \ I = ⋃_{m < j} B_m ∪ ⋃_{y ≥ j} S_y.

The set I is independent: blocks are independent, and if an edge joined B_y
to B_l with j ≤ y < l, its end in B_y would lie in S_y.

We claim that every pair (x, y) is weak for X.

- If y < j or x > i, then (x, y) is weak for B by Step 1, hence weak for X.
- Let x ≤ i and y ≥ j. Then X_y = S_y. For each l > y we have i < y < l and
  |B_l| < s_il by Step 2, so (N), applied to the triple i < y < l, shows that
  at most n · D_il^(−1/4) vertices of V_y have a neighbour in B_l. There are
  fewer than r indices l > y, and (x, y) ≺ (i, l) for each of them because
  l > y. By (2), |S_y| ≤ Σ_{l > y} n · D_il^(−1/4) ≤ t_xy. So (x, y) is weak
  for X.

By Step 0, χ(X) ≤ 3. Using a fourth colour on I gives χ(B) ≤ 4. ∎

*Machine checks.* The whole Theorem is proved in Lean 4 with mathlib: theorem
`Erdos1111.erdos_1111` in `Erdos1111/Main.lean`, with no hypotheses besides
d ≥ 1 and g ≥ 4. That file contains Lemma 1 (`lemma1`), Lemma 2 (`lemma2`) and
Section 4. The Corollary and Section 5 are not formalized. `README.md` says how
to build and check the Lean files.

## 3. The random graph

**Lemma 2.** Fix r ≥ 2, g ≥ 4 and parameters D_e satisfying (O). For
n > max D_e let H be the random graph on blocks V_1, …, V_r of size n in which
each possible edge between V_i and V_j is present independently with
probability D_ij/n, for every pair (i, j). With probability tending to 1 as
n → ∞, H satisfies (L), (S), (N) and has at most √n cycles of length less
than g.

*Proof.* We use that if Z is a sum of independent indicators with mean at
most μ and q ≥ 1 is an integer, then

    (3)  P(Z ≥ q) ≤ μ^q/q! ≤ (eμ/q)^q.

(The first inequality is the union bound over q-element sets of indicators:
the sum over these sets of the product of their probabilities is at most
μ^q/q!.)

*(L).* Fix (i, j), write D = D_ij, and let U, U' have size at least s_ij. No
edge joins them with probability at most (1 − D/n)^(|U||U'|) ≤
exp(−(D/n) n² D^(−2/3)) = exp(−n D^(1/3)). There are at most 4^n choices of
(U, U') and at most r² pairs, and D^(1/3) > 4 > ln 4. So (L) fails with
probability at most r² exp(n(ln 4 − 4)) = o(1).

*(S).* Let N = rn and D_* = min D_e ≥ 100 r³ ≥ 4e·r^(7/4). Fix X with
|X| = m ≥ 1. The weak pairs for X are determined by X. Let e be weak for X,
D = D_e, and let u ≤ v be the sizes of the two parts of X on e. The expected
number of edges on this pair is Duv/n, and since u/n ≤ D^(−8) and u ≤ m,

    D·u/n = D (u/n)^(1/4) (u/n)^(3/4) ≤ D^(−1) (m/n)^(3/4).

The sum of v over all pairs is at most Σ_{a<b} (|X_a| + |X_b|) ≤ rm. So

    μ_X := E|E(W_X)| ≤ (rm/D_*) (m/n)^(3/4) = (r^(7/4) m/D_*) (m/N)^(3/4)
         ≤ (m/(4e)) (m/N)^(3/4).

Apply (3) with q = ⌈3m/2⌉ ≥ m. The base eμ_X/q is at most
(1/4)(m/N)^(3/4) < 1, so P(|E(W_X)| ≥ 3m/2) ≤ [(1/4)(m/N)^(3/4)]^(3m/2)
= 8^(−m) (m/N)^(9m/8). There are at most (eN/m)^m sets X of size m, so the
probability that some X of size m violates (S) is at most
(e/8)^m (m/N)^(m/8). For m ≤ √N this is at most ((e/8) N^(−1/16))^m, and the
sum over these m is O(N^(−1/16)). For m > √N it is at most (e/8)^m, and the
sum over these m is o(1).

*(N).* Fix i < x < y, and put E = D_iy and D = D_xy. Since (x, y) ≺ (i, y),
(O) gives D ≤ E^(1/36), and E ≥ 100^36, so ln E > 72. Let u = ⌊nE^(−1/3)⌋
and let q be the least integer greater than nE^(−1/4). Enlarging U does not
decrease the set of vertices with a neighbour in U, so it is enough to treat
sets U ⊆ V_y with |U| = u; take n large enough that u ≥ 1. The number of
vertices of V_x with a neighbour in U is at most the number of edges from U
to V_x, which is a sum of independent indicators with mean
un·D/n = uD ≤ n D E^(−1/3). By (3) the probability that there are at least q
such edges is at most

    (e·D·E^(−1/3)·E^(1/4))^q ≤ (e·E^(1/36 − 1/12))^q = (e·E^(−1/18))^q
      ≤ E^(−q/36) ≤ exp(−(ln E/36)·nE^(−1/4)),

where e ≤ E^(1/36) was used. The number of sets U is at most (en/u)^u. The
function z ↦ (en/z)^z is increasing on (0, n], so this is at most
(e·E^(1/3))^(nE^(−1/3)) = exp(nE^(−1/3)(1 + (ln E)/3)) ≤
exp(nE^(−1/3)·(ln E)/2). Since E^(1/12) ≥ e^6 > 36, we have
E^(−1/3)/2 ≤ E^(−1/4)/72. So the probability that (N) fails for this triple
is at most exp(−n E^(−1/4)(ln E)/72) = o(1). There are at most r³ triples.

*Short cycles.* The expected number of cycles of length l is at most
(rn)^l (max D_e/n)^l = (r·max D_e)^l. So the expected number of cycles of
length less than g is bounded independently of n, and by Markov's inequality
there are more than √n of them with probability o(1). ∎

## 4. Proof of the Theorem

Let r = 2d + 2. Choose D_(1,2) = 100 r³ and let each later parameter be the
36th power of its predecessor in the order ≺; then (O) holds. By Lemma 2 there
are arbitrarily large n and graphs H satisfying (O), (L), (S), (N) with at
most √n cycles of length less than g.

*Independent sets.* Let J be independent in H. If |J_a|, |J_b| ≥ n/r for some
a < b, then s_ab = nD_ab^(−1/3) ≤ n/r because D_ab ≥ r³, and (L) gives an edge
inside J, a contradiction. So |J_a| ≥ n/r for at most one a, and
|J| ≤ n + (r − 1)n/r < 2n.

Delete from H one vertex of each cycle of length less than g, and let G be the
remaining induced subgraph. Then G has girth at least g and
|V(G)| ≥ rn − √n. Each colour class of G is independent in H, so

    χ(G) ≥ (rn − √n)/(2n) ≥ r/2 − 1/2 > d.

If A, B is an anticomplete pair in G, then A, B is an anticomplete pair in H
with H[A] = G[A] and H[B] = G[B], since G is an induced subgraph of H.
Lemma 1 gives min{χ(A), χ(B)} ≤ 4. ∎

## 5. Remark: the limit of this construction

`HEURISTIC`, not part of the proof. For r ≥ 11 these graphs should contain
anticomplete pairs with both sides of chromatic number at least 4, so the
same graphs would not decide c = 4. Take B = L ∪ T with L ⊆ V_1 ∪ V_2 ∪ V_3
of size about δn/D_(1,10), chosen so that many vertices must be deleted to
make H[L] bipartite, and T ⊆ V_11 of size about δn/D_(4,11). Take for A the
vertices of V_4 ∪ … ∪ V_10 with no neighbour in B; for small δ this is most
of these blocks. All pairs (k, 11) with k ≤ 3 are much denser than 1/|L| and
1/|T| require, so in a proper 3-colouring of B a colour with many vertices on
T would be almost absent from L, and L would be 2-coloured after the deletion
of too few vertices.
