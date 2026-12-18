# Track: one-axis-row fiber-offset theory (stratum 15 axis cases; strata 1, 8, 9, 10; general n)

18 Dec 2026 (multi-agent theory pass; adversarially verified, see the final section). Scripts are in
`scripts/mas/axis_fiber/` (`x1axis_proof.py` also in `scripts/stratum15_bb/`). Tags: [P], [P+C] (with rerun command), [Num], [Conj].
Conventions: STATUS §0, STRATUM15 §1 (relabelled frame coordinates, Γ = ℤ⁴ + ℤ(0,⅓,⅓,⅓) + ℤ(½,0,0,½),
rows 2–4 ≥ 0 of sum 2, supp X₁ ∩ supp X₄ = ∅, det Λ = |det X|/6).

## 0. Summary

| statement | tag |
|---|---|
| Lemma F (one axis vector ⇒ twisted product Λ = {(ℓ(w)+2k, w)}, admissible ⇔ ‖w‖+δ₂(ℓ(w)) ≥ 2), any n | [P] |
| Lemma P (pair inequality ‖w‖+‖w+u‖ ≥ 2+δ₂(ℓ(u)); = 3 when (±1,u) ∈ Λ) | [P] |
| **Stratum 15, X₁-axis case: det Λ ≥ 89/108 = 0.8241 > D*** (six vectors D₂, D₃, D₄, A₋, α₋, β₋) | [P+C] |
| X₁-axis case: exact admissible lattice of the stratum, det (928−79√79)/243 = 0.929352, 13 pairs; the numerical minimum of the case | [P+C] / [Num] |
| **Stratum 15, X₄-axis case: the minimum is NOT 8/9.** An exact admissible lattice of the stratum has det **22/25 = 0.88**, with 13 minimal pairs. It is a strict local minimum (positive multipliers, active rank 16) | [P+C] |
| X₄-axis case: 22/25 is the numerical minimum (110 restarts) | [Num] |
| Axis constant c₄ := min det over admissible Λ ⊂ ℝ⁴ containing 2e₁: candidate (8506−379√379)/1323 = 0.852349, exactly admissible, 14 pairs, lies in strata 9/10/11 | [P+C] (lattice) / [Num] (minimality) |
| c₃ = 3/2 > 38/27 (Minkowski's octahedron value): no critical octahedron lattice contains an axis vector | [Num] (+ exact lattice [P+C]) |
| 3-dim "pair relaxation" (L ∋ u, ‖u‖=1, ‖w‖ ≥ 1, ‖w‖+‖w+u‖ ≥ 3) has min 2·det L ≈ 0.85183 > D* | [Num] |
| One-axis-row cases of strata 8, 9, 10: numerical minima 8/9, c₄, c₄ | [Num] |

## 1. Lemma F: one axis vector, any dimension [P]

**Lemma F.** Let Λ ⊂ ℝⁿ be a lattice with ‖v‖₁ ≥ 2 for all v ∈ Λ∖0, and suppose 2e₁ ∈ Λ. Let π drop the first
coordinate. Then
1. Λ ∩ ℝe₁ = 2ℤe₁;
2. L := π(Λ) is a lattice of rank n−1, and det Λ = 2 det L;
3. there is a linear form ℓ on ℝ^{n−1} with Λ = {(ℓ(w) + 2k, w) : w ∈ L, k ∈ ℤ}, where ℓ is unique modulo
   linear forms with values in 2ℤ on L;
4. Λ is admissible ⇔ ‖w‖₁ + δ₂(ℓ(w)) ≥ 2 for all w ∈ L∖0, where δ₂(t) = dist(t, 2ℤ) ∈ [0,1].

*Proof.* (1) te₁ ∈ Λ with 0 < |t| < 2 would have norm < 2. So 2e₁ is primitive. Extend it to a basis 2e₁, b₂, …, bₙ.
Then π(b₂), …, π(bₙ) is a basis of L = π(Λ) (the kernel of π on Λ is 2ℤe₁). The determinant factorises over
the orthogonal projection: det Λ = 2 det L. Define ℓ on the basis π(b_i) by ℓ(π(b_i)) = (b_i)₁ and extend
linearly; then every v ∈ Λ is (ℓ(π v) + 2k, π v). (4) The fibre of Λ over w consists of the vectors
(ℓ(w) + 2k, w), with norms |ℓ(w) + 2k| + ‖w‖, whose minimum over k is δ₂(ℓ(w)) + ‖w‖. ∎

In frame language: if a frame row is an axis row X_i = 2e_m (necessarily Γ ∩ ℝe_i = ℤe_i, by Thm 6.1's
Γ ∩ {‖c‖ < 1} = 0), then L = Γ' X' with Γ' the projection of Γ that drops c_i and X' the other rows without
coordinate m. ℓ is read off a *linear* lift c' ↦ c_i(c'), when one exists. For stratum 15 with X₁ = 2e₁:
c₁ = c₄ − c₂ is a linear lift (c₄ − c₂ ≡ b/2 mod 1 on the coset of (0,a/3,a/3,a/3+b/2)). Hence
ℓ(c'M) = (p−2)c₂ + q c₃ + 2c₄.

**Lemma P (pair inequality) [P].** In the setting of Lemma F, for w, u ∈ L with w ≠ 0 and w + u ≠ 0,

    ‖w‖ + ‖w + u‖ ≥ 2 + δ₂(ℓ(u)).

If (±1, u) ∈ Λ (so ℓ(u) ≡ 1 mod 2), this reads ‖w‖ + ‖w+u‖ ≥ 3.

*Proof.* Add the two inequalities of Lemma F(4), and use δ₂(t) + δ₂(t+θ) ≤ 2 − δ₂(θ). Write δ₂(t) = 1 − δ′(t)
with δ′(t) = dist(t, 1+2ℤ). Two points of 1+2ℤ differ by an element of 2ℤ, so δ₂(θ) ≤ δ′(t) + δ′(t+θ). ∎

*Where (±1,u) ∈ Λ occurs.* Two frame rows with disjoint supports, X_i = 2e_m axis and X_j with X_j(m) = 0, and
(½,½) ∈ Γ_{ij} (strata 1, 8, 9, 10, 15) give (X_i + X_j)/2 = (1, X_j′/2). The near-shell vectors are exactly
pair constraints. Stratum 15, X₄ = 2e₄: u = x/2 and A_ε is the pair condition for w = ±(P₂+P₃)/3.

Remarks.
* Lemma P is the averaging step of COORDINATE_SECTIONS §3 (δ₂(t) + δ₂(t+1) = 1) without a second axis row.
  With u of offset 2/N (N even), the N-window sums of ‖w + ju‖ are ≥ 3N/2 in the same way,
  *provided w + ju ≠ 0 throughout the window* (verifier correction: with a 0 term the sum can be ≈ 3N/2 − 2).
* Lemma F(4) is exact. The "pair relaxation" (Lemma P with offset 1, plus ‖w‖ ≥ 1) is a pure (n−1)-dim
  lattice condition that no longer involves ℓ. For n = 4 it loses only ≈ 0.06 % (0.85183 against 0.85235, §5).

## 2. Stratum 15, X₁-axis case (|S₄| = 3): det Λ ≥ 89/108 [P+C]

Set-up (STRATUM15 §4d). X₁ = 2e₁ (WLOG by c₁ ↦ −c₁ and an ambient permutation). Rows 2, 3, 4 are
(p, A), (q, B), (0, C) with A, B, C ∈ ℝ³_{≥0} on the coordinates {2,3,4}, |A| = 2−p, |B| = 2−q, |C| = 2, p, q ≥ 0.
M = [A; B; C], |det X| = 2|det M|, and **det Λ = |det M|/3**. The target D* needs |det M| ≥ 3D* = 2.42466.

**Constraints used [P]** (per-coordinate form of ‖cX‖₁ ≥ 2; equivalence checked exactly on 3 000 random
rational frames by `x1axis_proof.py`, `check_identities`). Only these six vectors of Γ are used:

    (D₄)  Σ_k min(A+B, 2C) ≤ 1                       c = (0, ⅓, ⅓, −⅔)
    (D₂)  min(q,2p) + Σ_k min(B+C, 2A) ≤ 1            c = (0, −⅔, ⅓, ⅓)
    (D₃)  min(p,2q) + Σ_k min(A+C, 2B) ≤ 1            c = (0, ⅓, −⅔, ⅓)
    (A₋)  2(p+q) + Σ_k min(2(A+B), C) ≤ 2             c = (−½, ⅓, ⅓, −⅙)
    (α₋)  4p + Σ_k min(4A+C, 2B) ≤ 4                  c = (−½, ⅔, −⅓, ⅙)
    (β₋)  4q + Σ_k min(4B+C, 2A) ≤ 4                  c = (−½, −⅓, ⅔, ⅙)

**Step 0.** (A₋) gives p + q ≤ 1.

**Step 1 (dominance) [P].** For a row R ∈ {A, B, C} let S be the sum of the other two, β_R its budget
(1 − min(q,2p), 1 − min(p,2q), 1 for A, B, C), and dom(R) = {k : R_k > S_k}. The sets dom(R) are pairwise
disjoint: R_k > S_k forces R′_k < R_k ≤ S′_k for R′ ≠ R.
*If dom(R) = ∅*, every term min(S_k, 2R_k) is ≥ R_k, so |R| ≤ β_R. For C this says 2 ≤ 1, impossible. For A it gives
p ≥ 1, so p = 1 and q = 0 by Step 0. Then (A₋) and (α₋) have zero cost, which makes the supports of A, B, C pairwise
disjoint. M is then a monomial matrix with entries 1, 2, 2, so |det M| = 4. B is symmetric.
*Otherwise* each dom(R) is a single coordinate k_R, and these are distinct. Relabel the ambient coordinates
2, 3, 4 so that k_A, k_B, k_C = 2, 3, 4. Write d_R = R(k_R), e_{RR′} = R(k_{R′}), ℓ_R = Σ_{R′≠R} e_{RR′} (leak) and
i_R = Σ_{R′≠R} e_{R′R} (inflow). Off k_R we have R_k ≤ S_k, so the D-constraint of R gives

    ℓ_R + i_R ≤ β_R,   hence   d_C = 2 − ℓ_C ≥ 1 + i_C ≥ 2 max(i_C, e_{AC}, e_{BC}).       (F1)

**Step 2 (resolving the minima) [P].** By (F1) and dominance, every min at k_C takes its "main" branch, and so
do the D₂, A₋, α₋ terms at k_A and the D₃, A₋, β₋ terms at k_B. Three terms at k_A remain:
T₁ = min(d_A + e_BA, 2e_CA) in D₄, T₂ = min(d_A + e_CA, 2e_BA) in D₃, T₃ = min(4e_BA + e_CA, 2d_A) in β₋.
*Claim: if any of T₁, T₂, T₃ takes its non-main branch, then p > ½.* By (F1), d_A ≥ 1 − p + e_BA + e_CA.
* T₂ non-main: then D₃ ≥ d_A + e_CA. With D₃ ≤ 1 this gives e_BA ≤ p, while 2e_BA > d_A + e_CA gives e_BA > 1 − p.
* T₁: the same argument, with D₄.
* T₃: 4e_BA + e_CA > 2d_A gives e_BA > 1 − p. If T₂ is main, then e_BA ≤ ½ by D₃. Otherwise use the T₂ case.

The three terms at k_B behave in the same way with q. Since p + q ≤ 1, there are three cases:
* Case I, p, q ≤ ½: everything is resolved;
* Case II, p > ½: only T₁, T₂, T₃ are undecided (8 branch polytopes, each with its branch condition);
* Case III, q > ½: the mirror of II under (A, p, α) ↔ (B, q, β), which preserves the constraint set.

In every branch the feasible set lies in an explicit polytope P in z = (p, q, e_AB, e_AC, e_BA, e_BC, e_CA, e_CB).
The polytope also carries the closed dominance inequalities d_R ≥ i_R. The terms min(q,2p) and min(p,2q) are
dropped.

**Step 3 (determinant) [P].**
det M = d_A d_B d_C + e_AB e_BC e_CA + e_AC e_BA e_CB − d_A e_BC e_CB − d_B e_AC e_CA − d_C e_AB e_BA. Each
d ≤ 2 and 2xy ≤ (x+y)²/2, so

    det M ≥ d_A d_B d_C − ½[(e_AB+e_BA)² + (e_AC+e_CA)² + (e_BC+e_CB)²].

On P, (d_A d_B d_C)^{1/3} is concave (a geometric mean of nonnegative affine functions), so its minimum is
attained at a vertex. The bracket is convex, so its maximum is attained at a vertex.

**Step 4 (exact vertex computation) [P+C].** `python3 x1axis_proof.py` (≈ 1 min). It enumerates all 8-subsets
of the integer-scaled constraint rows: a float screen, with |det| < ½ meaning singular for integer matrices, then an
exact Fraction solve and an exact feasibility check. Results:

| polytope | vertices | min Πd | max ½Σ(·)² | bound |
|---|---|---|---|---|
| Case I | 129 | 49/18 | 1/4 | 89/36 |
| II (main,main,main) | 66 | 49/18 | 1/4 | 89/36 |
| II (a,a,b) | 2 | 45/16 | 1/4 | 41/16 |
| II (a,b,·), (b,a,a) | 1 each | 3 | 5/32 | 91/32 |
| II (b,a,b), (b,b,·) | empty | | | |

**Theorem X1 [P+C].** In stratum 15, every admissible realization with X₁ an axis row has
|det M| ≥ 89/36, i.e. **det Λ ≥ 89/108 = 0.82407 > 81/100 > D***. Equivalently, the X₁-axis case (|S₄| = 3) of
STRATUM15 §4d is excluded. The proof uses only the six vectors listed above.

[Num] The six constraints in Case I alone give min det M = 2.78806 (`mainconf.py`), the true value. The
decoupled bound gives 89/36 = 2.47; tighter vertex bookkeeping would give ≈ 2.78.

**The minimum of the case [P+C]/[Num].** `s15_x1axis.py 2 7 60` (SLP, all 53 vectors of norm ≤ 2, full λ₁
checked) ends at 0.92935 in every run, apart from a second local minimum 15/16. Fixing the tight set
(D₂, D₃, D₄, A₋, an α-type vector, and the kink vector (½,−1,0,½)) gives a one-parameter family:

    X₁ = 2e₁, P₂ = (p, 5p/3, 1−4p/3, 1−4p/3), P₃ = (0, 2p−1, 3−2p, 0), P₄ = (0, 10p/3−2, 2−8p/3, 2−2p/3).

Here det X = −(4/3)(2p³ − 13p² + 15p − 9). Its critical point is p = (13−√79)/6, with
**det Λ = (928 − 79√79)/243 = 0.9293524…**. `check_irr.py` checks exactly (in ℚ(√79), with the rigorous box): the
lattice is admissible with 13 minimal pairs, every quadruple has |det| ≤ 1 in frame coordinates, so X is a
max-det frame of stratum 15 [P+C]. That it is the minimum of the case is [Num].

## 3. Stratum 15, X₄-axis case (|S₄| = 1): the minimum is 22/25, not 8/9

STRATUM15 §4d lists "0.889 (= 8/9, the §3 axis frame)" as the best value in this case. **That is wrong**
[P+C]. The frame

    X₁ = (−3/5, 6/5, 1/5, 0),  X₂ = (11/10, 3/5, 1/5, 1/10),  X₃ = (2/5, 0, 8/5, 0),  X₄ = (0, 0, 0, 2)

has the following properties (`check_cand.py`, `kkt_exact.py`, exact):
* Λ = ΓX is admissible, with λ₁ = 2 and **13 minimal pairs**: the 4 rows, 3 shell vectors, A_±, D₂, D₃, α_±;
* **det Λ = 22/25 = 0.88**;
* every quadruple of minimal vectors has |det| ≤ 1 in frame coordinates, so X is a max-det frame of stratum 15;
* it is a **strict local minimum on stratum 15**. The gradient of |det| equals Σλ_i a_i plus a combination of the
  equality rows, with λ = (31/25, 34/25, 9/25, 9/25, 9/25, 6/5, 42/25, 48/25, 12/25, 9/25, 24/25), all
  positive. Here a_i runs over the two sign constraints P₃(2), P₃(4) ≥ 0 and the 9 tight vectors (no kinks). The
  active rows have rank 16. Near X*, x has full support on {1,2,3}, so disjointness pins P₄ = 2e₄ locally.

[Num] `s15_x4axis.py 2 {0,5} {30,80}` (110 SLP restarts over all sign patterns of x, all vectors of norm ≤ 2,
full λ₁ checked) gives at best 22/25. The other local minima are 8/9, 0.9125 and 0.944.
So the stratum-15 table should read: X₁-axis excluded, ≥ 89/108 [P+C] (min 0.92935 [Num]); X₄-axis min
22/25 [Num], with a margin of 8.9 % over D*; core case 544/625.

*Status of a proof.* Open. The X₁-axis method does not transfer directly. x = X₁ carries signs, and det N = x·(a×b)
(N = [x; a; b] on coordinates {1,2,3}, det Λ = |det N|/3) has first-order cross terms ±x_i a_t b_j of both signs.
At 22/25 the beneficial ones (x on a's main coordinate with the opposite sign) are essential: dropping them
gives 2.02 < 3D*. A proof has to keep the signs of x. The fibre picture (§1) gives the right geometry. L₀ = ℤa + ℤ(a+b)/3
is a planar lattice, u = x/2 satisfies ‖u‖ = 1, and ‖u − v‖ ≥ 3 − ‖v‖ for v ∈ L₀∖0 (Lemma P). Then
|det N| = 2|u·(a×b)| is twice the height of u over the plane of L₀ times |a×b|. A cancellation-budget lemma for u
against (a+b)/3 and (2a−b)/3 (the A_± and α_± pair constraints) is the natural next step.

## 4. The axis constant c_n (general dimension)

Define c_n := inf{det Λ : Λ ⊂ ℝⁿ admissible for 2C_n, 2e₁ ∈ Λ} (attained, by Mahler compactness). By Lemma F,
c_n = 2·inf det L over pairs (L, ℓ) satisfying F(4).

* n = 2: c₂ = 2 = D_pack(2), since D₂ = {u+v even} contains (2,0).
* n = 3 [Num]: c₃ = 3/2. 40 SLP restarts (`axislat.py 3 …`) give 1.5 every time, on a one-parameter family. The
  exact lattice ⟨(2,0,0), (3/2,½,−1), (−5/2,−1,½)⟩ is admissible with det 3/2 and 8 minimal pairs [P+C].
  Minkowski's octahedron value is 38/27 = 1.407 < 3/2. So **the critical lattices of the octahedron contain no
  axis vector** [Num], with a margin of 6.6 %.
* n = 4 [Num]: c₄ ≈ 0.8523488 > D* (margin 5.46 %). 70 restarts (`axislat.py 4 s 25`, with dynamic constraints
  from all vectors of norm ≤ 2.6) give 0.852349 as the best value, reached repeatedly. Its 14 minimal pairs make
  the optimum a one-parameter family a = 1 − 2b:

      Λ = ⟨(2,0,0,0), (1−b, b−a, b, 1−b+a), (2a, 1, a−b, b), (b, −b, a, −1)⟩,
      det = 8506/1323 − 379√379/1323 at b = (√379 − 1)/42.

  Exactly admissible, with 14 minimal pairs (`check_irr.py`) [P+C]. Its max-det frames have index 4 and lie in
  strata 9, 10 and 11 (`which_stratum.py`). The one-axis-row case of strata 9 and 10 attains it
  (`axis_stratum.py 9|10 0 60`) [Num].
* The pair relaxation (§1) in dimension 3, with ‖u‖ = 1 (`axislat2.py relax 0 20`): 2·min det L ≈ 0.85183. With
  a vector (1,u) ∈ Λ imposed (`axislat2.py full`), the full axis problem still gives 0.852349 [Num].

**Conjecture A_n [Conj].** For n ≥ 3, c_n > D_pack(n): no critical lattice of C_n contains an axis vector
(±2e_i). For n = 4 this is a consequence of Theorem Z with uniqueness: Λ_ζ contains no axis vector, the set of
axis lattices is closed, and its minimum would otherwise be a copy of Λ_ζ. So A₄ is not a route to Z. Proved
independently, though, it would remove every frame with an axis row from all strata at once.

## 5. Strata 1, 8, 9, 10 (rows 3, 4 support-disjoint, (½,½) ∈ Γ₃₄)

Disjoint supports on 4 coordinates have sizes (1,1), (1,2), (1,3) or (2,2). The pattern (1,1) gives det ≥ 1
(COORDINATE_SECTIONS Cor 2). The one-axis-row patterns (1,2) and (1,3) are exactly the setting of Lemmas F and P,
with u = X_j′/2 and offset 1. Numerical minima of the one-axis-row case (`axis_stratum.py SID 0 60 3`, X₄ = 2e₄,
X₃(4) = 0, other entries free, every sign pattern, all vectors of norm ≤ 2, full λ₁ checked) [Num]:

| stratum | one-axis-row min | margin over D* |
|---|---|---|
| 1 (p = 2) | ≈ 0.867 (1+3), 0.922 (1+2), from STATUS's pair probe; my SLP is degenerate here (too few short vectors) | 7 % |
| 8 | 8/9 | 10 % |
| 9 | c₄ = 0.852349 | 5.5 % |
| 10 | c₄ = 0.852349 | 5.5 % |
| 15 | X₁-axis: excluded [P+C]; X₄-axis: 22/25 | 8.9 % |

So the one-axis-row cases of strata 9 and 10 contain the global axis optimum, and an exclusion needs the full
5.5 % accuracy of c₄. The X₁ method fits strata with a common facet (rows ≥ 0 after sign changes: 4, 15, 17,
30). In those strata the dominance step (Step 1) and the vertex bound (Steps 3–4) apply once an axis row fixes
the remaining 3×3 block.

## 6. What this removes (computation)

* Stratum 15: of the three support cases |S₄| ∈ {1, 2, 3}, **|S₄| = 3 is now excluded [P+C]**. The remaining
  work is |S₄| = 1 (X₄ axis; one free 3×3 block plus x; numerical min 22/25) and the core |S₄| = 2. Any stratum-15
  search may impose |S₄| ≤ 2, i.e. X₁ has at most 2 nonzero entries outside S₄. Once X₄-axis is also closed, it
  may impose the exact zero pattern X₁ = (∗,∗,0,0), X₄ = (0,0,∗,∗): 4 forced zeros, 12 free frame entries instead of
  16, and the sign pattern of rows 1 and 4 cut to 2² · 2² choices. There is no Knuth estimate for stratum 15 yet
  (Stage A > 64 000 sets). I expect the zero pattern to cut the number of sets at least as much as the frame-swap
  rule did for stratum 11, but have not measured it.
* Strata 9, 10: no saving from axis arguments at the 5 % level. Their axis-row realizations reach c₄, so B1 has
  to cover them, or a sharp proof of c₄ > D* is needed.
* Methodological: the six-vector, dominance, vertex-bound template (§2) is a complete, LP-free and fast (1 min)
  proof scheme for any 3×3 nonnegative block with D-type overlap constraints. It is the same block structure as
  stratum 30's main configuration. Here the facet rows are the block and the axis row fixes the rest.

## 7. Files

* `x1axis_proof.py`: Theorem X1 certificate (identities plus exact vertex enumeration), about 1 min.
* `check_cand.py`: the 22/25 lattice (exact short vectors, max-det frame).
* `kkt.py`, `kkt_exact.py`: strict-local-min certificate of 22/25.
* `check_irr.py`, `exact_quad.py`: exact admissibility in ℚ(√D) for the X₁-axis optimum and the c₄ lattice.
* `which_stratum.py`: strata of the max-det frames of the c₄ lattice.
* `slp.py`: inner-linearised SLP minimiser of |det| over frame families. `s15_x1axis.py`, `s15_x4axis.py`,
  `axis_stratum.py`, `axislat.py`, `axislat2.py`: the numerics. `exact1.py`, `axex.py`: exact families.
* `mainconf.py`, `mainconf2.py`, `safe.py`, `branches.py`: exploration of the X1 linearisation.

## Adversarial verification (18 Dec 2026)

An independent verifier agent tried to refute every claim above, with its own code (paths below are the
original scratch locations; the scripts that matter were copied to `scripts/mas/` and `scripts/stratum15_bb/`).
Where it disagrees, its correction is authoritative and has been applied in the text where marked.

**Overall.** I checked all seven claims. Five are verified, one is verified with a bug in its certificate script, and one sub-claim is refuted with a fix.

**Theorem X1** (stratum 15, X1-axis case, det ≥ 89/108) survives adversarial testing and is correctly tagged [P+C].
- I checked the dominance step and the branch resolution by hand. Failure of any of the five unbranched mins at k_B forces q > 1/2, and the k_C mins always hold.
- About 18 000 feasible exact rational frames all fall inside the encoded polytopes. They come from 200 000 random samples and from hill-climbs toward the minimum, including the p > 1/2 and q > 1/2 regions.
- An independent SLSQP/LP check reproduces the vertex extremes: 49/18, 45/16 and 3, with corrections 1/4 and 5/32.
- So any stratum-15 computation can assume |S4| ≤ 2.

**Lemma F and Lemma P** are correct as proved. One wording point: "(½,½) ∈ Γ_ij" must mean ½(e_i+e_j) ∈ Γ itself. The residues in `data/strata.json` confirm this for strata 1, 8, 9, 10 and 15.

**Exact lattices**: all reruns reproduce the claimed values (`check_irr.py`, `check_cand.py`, `which_stratum.py`, plus my own check of the c3 lattice):
- the X1-axis case at 0.92935;
- the 22/25 lattice in the X4-axis case;
- the c4 candidate, whose max-det frames lie in strata {9, 10, 11};
- c3 = 3/2.

**Bug in the 22/25 certificate.** `kkt.py` and `kkt_exact.py` build the facet-row equality for X3 with sign(0) = 0 on its zero entries, so the row is (1,0,1,0) instead of (1,1,1,1). The printed λ therefore certifies a cone that is too small. With the corrected row a positive certificate still exists (`adv_kkt.py`): the sign multipliers become 3/5 and 18/25, and the active rank is still 16. So the strict-local-minimum claim stands, but the published λ must be replaced.

**Refuted:** the n-dimensional window-sum statement fails when some w + ju = 0 in the window, for example w = 0. It needs the hypothesis that every term in the window is nonzero.

**Computation savings:** the claimed saving (|S4| = 3 removed from stratum 15) is sound; no case or lattice is dropped. The remaining savings are correctly presented as unmeasured or conditional.

Files are in scratch::
- axis-fiber-verify.md (notes)
- adv_x1.py
- adv_x1b.py
- adv_x1c.py
- adv_kkt.py

* **VERIFIED** — Lemma F (one axis vector, any n): Λ∩Re1 = 2Ze1, det Λ = 2 det L, Λ = {(ℓ(w)+2k, w)}, admissible iff ||w||_1 + δ_2(ℓ(w)) ≥ 2 on L∖0; stratum-15 lift ℓ = (p−2)c2 + q c3 + 2c4.
  - *Reason:* Every step checks. If te1 ∈ Λ with t ∉ 2Z, reducing mod 2e1 gives 0<|t'|<2, a short vector. 2e1 is primitive, so it extends to a basis. The π(b_i) are independent: a dependence would put a combination of the b_i in Re1. Expanding along the first row gives det = 2 det L. The fibre minimum is δ_2(ℓ(w)). I checked the stratum-15 lift on the generators: c1 ≡ c4 − c2 mod Z holds for e2, e4, (0,1/3,1/3,1/3) and (1/2,0,0,1/2). So the first coordinate is (p−2)c2 + q c3 + 2c4 + 2k.
* **VERIFIED** — Lemma P (pair inequality): ||w|| + ||w+u|| ≥ 2 + δ_2(ℓ(u)) for w, w+u ≠ 0, which gives 3 when (±1,u) ∈ Λ; this occurs in strata 1, 8, 9, 10, 15.
  - *Reason:* δ_2 + δ' = 1, where δ' is the distance to 1+2Z. The nearest odd points to t and t+θ differ by an element of 2Z, so δ_2(θ) ≤ δ'(t) + δ'(t+θ). Adding the two fibre inequalities proves the lemma. data/strata.json confirms the pure residue ½(e_i+e_j): (0,0,½,½) in strata 1, 9, 10 and 15, and both pairs in 8. So (X_i+X_j)/2 = (1, X_j'/2) ∈ Λ when X_i is an axis row and X_j is support-disjoint from it.
  - *Fix:* State that 'Γ_ij ∋ (½,½)' means ½(e_i+e_j) ∈ Γ itself, not that it lies in the projection of Γ. If it only lies in the projection, the vector's first coordinate need not be an odd integer.
* **VERIFIED** — Theorem X1: in stratum 15, every admissible realization with X1 an axis row (|S4| = 3) has det Λ ≥ 89/108 > 81/100 > D*.
  - *Reason:* I reran x1axis_proof.py: 'identities OK' and worst LB 89/36, with the same per-case numbers as claimed. I checked the hand steps.
(a) The dom sets are pairwise disjoint. dom(C) empty contradicts D4; dom(A) empty forces p=1, q=0, and then A− and α− force disjoint supports and det M = 4.
(b) The unbranched mins at k_C hold because d_C ≥ 1 + i_C (D4 terms ≥ eCA, eCB).
(c) The five unbranched mins at k_B (D2 twice, D3, D4, α−) fail only if q > ½: d_B ≥ 1 − q + i_B from D3, and failure plus the D2/D4 bound gives d_B ≤ 1 < 2 − 2q. Case II therefore needs only the three k_A branches, and Case III is the mirror.
(d) det M ≥ Πd − ½Σ(e_ij+e_ji)² holds because the cubic cross terms are ≥ 0, d ≤ 2 and 2xy ≤ (x+y)²/2. Dominance gives d ≥ 0, so Πd^{1/3} is concave and the vertex argument is valid.
I also tested this adversarially (scripts in the same directory). adv_x1.py: 200 000 random exact rational frames gave 5 997 that satisfy the six true constraints; all were covered by the encoded polytopes (directly or mirrored). adv_x1b.py: rational hill-climbs toward the minimum, including the p > ½ and q > ½ regions, visited about 12 000 feasible frames; all were covered and none had dom empty. adv_x1c.py: independent SLSQP and LP runs reproduce min Πd = 49/18, 45/16, 3 and max correction 1/4, 5/32 per case, and the same three branches are infeasible. The six c-vectors lie in Γ. No max-det assumption is used. The [P+C] tag is correct.
* **VERIFIED** — The X1-axis case attains (928−79√79)/243 = 0.92935 (exact admissible, 13 pairs, max-det frame); this is the case minimum [Num].
  - *Reason:* I reran check_irr.py. It finds the lattice admissible with 13 pairs and max quadruple det 1 in frame coordinates, i.e. the frame is max-det. The det is as claimed. The coefficient box q_j ≤ R·max_i|(Y⁻¹)_ij| is rigorous. The rows are nonnegative, P4 vanishes on coordinate 1, and p ≈ 0.685 (Case II). The value 2.788 is consistent with the Theorem X1 bound of 2.472 and with my hill-climb best of 2.823. Minimality is correctly tagged [Num].
* **VERIFIED** — X4-axis correction: the frame X1=(−3/5,6/5,1/5,0), X2=(11/10,3/5,1/5,1/10), X3=(2/5,0,8/5,0), X4=2e4 gives an admissible stratum-15 lattice with det 22/25 and 13 pairs; it is a strict local minimum, by an exact KKT ce…
  - *Reason:* check_cand.py confirms λ1 = 2, 13 pairs, det 22/25 and max quadruple det 1. The B matrix generates the stratum-15 Γ (order 6). 22/25 < 8/9 corrects a [Num] table entry (STRATUM15 §4d), not a [P] result.
kkt_exact.py and kkt.py have a bug. The facet-row equality for X3 uses sign(X_ik), which is 0 on the zero entries (2,1) and (2,3). The row becomes (1,0,1,0) instead of the true Σ X3 = 2 row (1,1,1,1). So the cone certified is smaller than the true feasible cone: it misses moving mass into the zero entries.
I recomputed with the corrected row (adv_kkt.py). A positive certificate still exists. The sign multipliers become 3/5 and 18/25. The other multipliers are, for example, 57/25, 219/125, 156/125, 6/5, 42/25, 48/25, 12/25, 9/25, 24/25. The rank is 16 and there are no kinks. The conclusion stands, but the printed λ certificate is not valid as stated.
  - *Fix:* In kkt.py and kkt_exact.py, give a zero entry of a facet row its sign-constraint sign s (here +1) in the row-norm equality, not sign(0) = 0. Then republish λ = (3/5, 18/25, 57/25, 219/125, 156/125, 6/5, 42/25, 48/25, 12/25, 9/25, 24/25), or any positive solution of the corrected system.
* **VERIFIED** — c4 ≈ 0.852349 [Num]; candidate (8506−379√379)/1323 is exactly admissible with 14 pairs and has index-4 max-det frames in strata 9, 10 and 11; c3 = 3/2 via <(2,0,0),(3/2,1/2,−1),(−5/2,−1,1/2)>; c2 = 2.
  - *Reason:* check_irr.py: the c4 lattice is admissible, has 14 pairs and the stated det. which_stratum.py, rerun, gives strata {9, 10, 11}. I checked the c3 lattice independently with a rigorous box: det 3/2, no short vector, 16 minimal vectors. The lower bounds c3 ≥ 38/27 and c2 ≥ 2 are critical determinants; c2 = 2 is attained, for example by <(2,0),(1,1)>, so c2 = 2 is [P]. Minimality for c3 and c4 is correctly [Num]. Note that the candidate lies in stratum 11 with det above D*, which is consistent with the stratum-11 search.
* **REFUTED** — General n: the reduction and the pair inequality hold verbatim; for u with offset 2/N (N even), every N-window of ||w+ju|| sums to ≥ 3N/2.
  - *Reason:* The reduction and Lemma P do hold in every dimension. The window-sum statement is false as stated, because Lemma P needs both points nonzero. Take w = 0 (or any w ∈ Zu with w + ju = 0 in the window). The window then contains a 0 term, and the term paired with it is only ≥ 1 (= 2 − δ_2(1)). The window sum can be about 3N/2 − 2, below the bound. The pairing argument is otherwise correct: (N/2)ℓ(u) ≡ 1 mod 2 for N even.
  - *Fix:* Add the hypothesis w + ju ≠ 0 for every j in the window (for example w ∉ Qu ∩ L). Then the bound ≥ 3N/2 follows by pairing j with j + N/2 via Lemma P.
