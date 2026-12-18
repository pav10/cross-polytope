# Stratum 15: common facet plus a disjoint pair

18 December 2026. §§1–3 are proved [P] (finite facts checked exactly by `verify/verify_stratum15.py`, gate G9);
§4 is numerical [Num]; §5 is the plan. Conventions as in `THEORY_REVIEW.md` and `COMMON_FACET.md`: Γ ⊇ ℤ⁴ of
index p, frame rows X_i of ℓ¹ norm 2, Λ = ΓX admissible (nonzero vectors of ℓ¹ norm ≥ 2). Nothing here uses
local optimality or the max-det property of the frame, so every bound covers every admissible realization.

**Status.** The axis case is settled: det ≥ 8/9, and this is attained [P+C]. The general case is open. An exact
admissible lattice of the stratum has det 544/625 = 0.8704 [P+C] (§4b). It is a strict local minimum, certified by 9
vectors of norm ≤ 5/3 (§4c, [P+C]), and no search found anything lower [Num]. It is 7.7 % above D*. The vectors
that constrain the problem are classified in §2b [P].

## 1. Set-up [P]

`data/strata.json` gives p = 6 and Γ = ℤ⁴ + ℤ(0,0,½,½) + ℤ(⅓,⅓,0,⅓). Relabel the frame coordinates
(3,1,2,4) → (1,2,3,4), which is a signed permutation of frame coordinates (STATUS §0). Then

    Γ = ℤ⁴ + ℤ(0,⅓,⅓,⅓) + ℤ(½,0,0,½),

which is stratum 17's group with its order-2 generator (½,0,½,½) replaced by (½,0,0,½). Both c₁ ↦ −c₁ and the
swap c₂ ↔ c₃ preserve Γ. So X₁ ↦ −X₁ and X₂ ↔ X₃ are frame symmetries. Row 4 is special.

*Unit shell.* The vectors of frame norm 1 other than ±eᵢ are (0,⅓,⅓,⅓) and (½,0,0,±½). By the forced-shell
lemma (THEORY_REVIEW §2, equality in the triangle inequality):
* rows 2, 3, 4 lie on one closed facet (COMMON_FACET §1). After ambient sign changes,
  **X₂, X₃, X₄ ≥ 0 entrywise, each with coordinate sum 2**;
* ‖X₁ ± X₄‖₁ = 4 for both signs, so **X₁ and X₄ have disjoint supports**. Write S₄ = supp X₄; then x := X₁
  vanishes on S₄.

Put Pᵣ = Xᵣ (r = 2, 3, 4) and Q = P₂ + P₃. Then det Λ = |det X|/6, and the target 81/100 is |det X| ≥ 4.86.

## 2. Short vectors and their per-coordinate form [P]

Vectors of Γ of frame norm ≤ 2, up to sign and without ±eᵢ. The cancellation budget is 2‖c‖₁ − 2 (COMMON_FACET §2).

| norm | budget | count | vectors |
|---|---|---|---|
| 1 | 0 | 3 | (0,⅓,⅓,⅓), (½,0,0,±½) |
| 4/3 | ⅔ | 5 | **A_ε = (ε½, ⅓, ⅓, −⅙)**, ε = ±1; **D_r** = ⅓·(sum of the other two facet rows) − ⅔·row r |
| 5/3 | 4/3 | 7 | (0,⅓,−⅔,−⅔), (0,⅔,−⅓,⅔), (0,⅔,⅔,−⅓); (½,−⅔,⅓,−⅙), (½,⅔,−⅓,⅙), (½,−⅓,⅔,⅙), (½,⅓,−⅔,−⅙) |
| 2 | 2 | 38 | c₁ = 0: 13; c₁ = ½: 14; c₁ = 1: 8; c₁ = 3/2: 2; c₁ = 2: 1 |

*Near-shell vectors A_ε.* 6A_εX = 3εx + 2Q − P₄. Admissibility, in the per-coordinate form of COMMON_FACET §3c,
reads Σ_k min(Pos_k, Neg_k) ≤ 2. Since x = 0 on S₄, the cost at k is
* min(2Q_k, P₄(k)) for k ∈ S₄;
* min(2Q_k, 3|x_k|) for k ∉ S₄ with εx_k < 0;
* 0 otherwise.

So

    (A_ε)   Σ_{k∈S₄} min(2Q_k, P₄(k)) + Σ_{k: εx_k<0} min(2Q_k, 3|x_k|) ≤ 2.                      (1)

Adding the two signs gives **2Σ_{S₄} min(2Q, P₄) + Σ_k min(2Q_k, 3|x_k|) ≤ 4**. Since Σ_k 3|x_k| = 6, this means
**Σ_k (3|x_k| − 2Q_k)⁺ ≥ 2**: X₁ must put weight where rows 2 and 3 are light. This is the analogue of
COMMON_FACET's column sums (Lemma 17.1).

*Row vectors D_r.* 3D_rX = P_a + P_b − 2P_r ({a,b,r} = {2,3,4}) gives Σ_k min(P_a(k) + P_b(k), 2P_r(k)) ≤ 1.
Hence every pair of facet rows has overlap Σ_k min(P_a(k), P_b(k)) ≤ 1. Stratum 30 had ½.

### 2b. Which vectors constrain what [P]

**Lemma 2.1 (facet functional).** Let σ = (1,1,1,1). Then σ·P_r = 2 for r = 2, 3, 4, so for every c ∈ Γ

    ‖cX‖₁ ≥ |σ·cX| = |c₁ σ·x + 2(c₂ + c₃ + c₄)|.

So a vector with c₁ = 0 and |c₂ + c₃ + c₄| ≥ 1 gives no constraint.

Consequences for the vectors of norm ≤ 2 (`verify/verify_stratum15.py`, `check_catalogue`):
* **Facet rows alone.** The only vectors with c₁ = 0 not made automatic by Lemma 2.1 are the three D_r (norm 4/3)
  and the three differences P_a − P_b (norm 2). The differences give overlap ≤ 1, which D_r already implies
  (min(P_b + P_c, 2P_a) ≥ min(P_b, P_a) entrywise). So, **up to norm 2, the facet rows alone are constrained only
  by the three D_r.** In particular the four vectors of norm 5/3 with c₁ = 0 give nothing.
* **Automatic by disjointness.** c = (c₁, 0, 0, c₄) has ‖cX‖₁ = 2|c₁| + 2|c₄|. This covers (½,0,0,±½),
  (½,0,0,±3/2), (1,0,0,±1), (3/2,0,0,±½) and (2,0,0,0).
* **Norm 5/3 with c₁ ≠ 0.** Up to sign these are α_ε and β_ε (ε = ±1), with 6α_εX = 3εx + 4P₂ − 2P₃ + P₄ and
  β the same with P₂ ↔ P₃. The cancellation budget is 4 (row mass 14 plus 6 from x, against 12):

      (α_ε)  Σ_k min(4P₂(k) + P₄(k) + 3(εx_k)⁺, 2P₃(k) + 3(εx_k)⁻) ≤ 4,                      (2)

  and (β_ε) the same with P₂ ↔ P₃.
* **x against one facet row.** (1, ±1, 0, 0) and (1, 0, ±1, 0) give Σ_k min((∓x_k)⁺, P_r(k)) ≤ 1 for r = 2, 3.
  So x⁺ and x⁻ each overlap each of P₂, P₃ by at most 1.

So the problem has 12 parameters: x (3, since ‖x‖₁ = 2 and x = 0 on S₄) and P₂, P₃, P₄ (3 each). The
constraints are the three D_r on P alone, plus the inequalities that couple x to P: (1), (2), and the norm-2
inequalities.

## 3. The axis case: det ≥ 8/9, sharp [P] / [P+C]

Suppose X₂, X₃, X₄ are axis rows 2e_{k₂}, 2e_{k₃}, 2e_{k₄}; they are positive by §1. Let t be the fourth
coordinate, y_r = x(k_r) and ξ = x_t. Then y₄ = 0 by disjointness, |y₂| + |y₃| + |ξ| = 2, and
|det X| = 8|ξ|. Put u = y₂/2, v = y₃/2 ∈ [−1, 1]. Then

    A_εX = (εu + ⅔, εv + ⅔, −⅓, εξ/2)   on (k₂, k₃, k₄, t).

Its norm is ≥ 2 iff |εu + ⅔| + |εv + ⅔| ≥ ⅔ + |u| + |v|, using |ξ|/2 = 1 − |u| − |v|.
* If u, v ≥ 0 (or both ≤ 0), the A_ε with ε = −1 (resp. +1) gives |⅔ − |u|| + |⅔ − |v|| ≥ ⅔ + |u| + |v|.
  This forces |u| + |v| ≤ ⅓ when both are ≤ ⅔, and is impossible otherwise.
* If u ≥ 0 ≥ v = −s (the reverse is symmetric), A₊ reads (u + ⅔) + |⅔ − s| ≥ ⅔ + u + s, i.e. s ≤ ⅓, and A₋ reads
  |⅔ − u| + (s + ⅔) ≥ ⅔ + u + s, i.e. u ≤ ⅓. So u + s ≤ ⅔.

So |y₂| + |y₃| ≤ 4/3 and |ξ| ≥ ⅔. **In the axis case |det X| ≥ 16/3, i.e. det Λ ≥ 8/9.** Equality holds at
X₁ = (⅔, −⅔, 0, ±⅔), X₂ = 2e₁, X₃ = 2e₂, X₄ = 2e₃. That lattice is admissible, with λ₁ = 2, 16 minimal pairs
and det 8/9, by the exact short-vector test [P+C]. Only the two vectors A_ε are used. (The verifier also
rechecks |y₂| + |y₃| ≤ 4/3 on an exact grid.)

Corollary 2 of COORDINATE_SECTIONS covers the sub-case with X₁ and X₄ both axis rows, det ≥ 1. Here, though,
it is the facet rows that are axis rows.

## 4. Numerics [Num]

*Full admissibility* (`scripts/probe_stratum15.py`, original labelling, Nelder–Mead with λ₁ penalty): best
det 0.960 after a few restarts.

*Relaxed searches* (`scripts/probe_stratum15_relax.py BOUND`). These impose only ‖cX‖₁ ≥ 2 for the c with
‖c‖₁ ≤ BOUND, together with the facet signs. In each case the true λ₁ of the minimiser was checked afterwards.

| BOUND | vectors | best relaxed det | true λ₁ of the minimiser |
|---|---|---|---|
| 4/3, 3/2 | 8 | 0.40 | 0.70 (degenerate frame) |
| 5/3 | 15 | **0.885** | 2.000 (admissible) |
| 2 | 53 | 0.9065 | 2.000 (admissible) |

So vectors of norm 5/3 are needed, and they appear to suffice. The best frame, det 0.885:

    X₁ ≈ (1.568, −0.432, 0, 0),  X₂ ≈ (0.051, 0.070, 1.872, 0.007),
    X₃ ≈ (0.542, 1.018, 0.311, 0.128),  X₄ ≈ (0, 0, 0.432, 1.568).

X₁ and X₄ mirror each other on disjoint supports. X₂ is near an axis row, and X₃ is split between X₁'s two
coordinates. As in stratum 17, the low configurations are not near-axis: one facet row splits, and that is
what takes the minimum below the axis value 8/9.

### 4b. The exact candidate 544/625 [P+C]

The 0.885 frame has 9 tight pairs plus 3 within 3·10⁻⁴ of 2. Imposing those 12 contacts, the zero pattern and
the facet signs leaves a 3-parameter affine family. Det has no real critical point on it (the two critical
points are complex, value −14/27 ± 8√2 i/27). Minimising det on the family under full λ₁ (Nelder–Mead) runs to
the boundary X₂₁ = X₂₄ = 0, at the rational frame

    X₁ = (8/5, −2/5, 0, 0),  X₂ = (0, 1/5, 9/5, 0),  X₃ = (3/5, 1, 1/5, 1/5),  X₄ = (0, 0, 2/5, 8/5).

Exactly (`verify/verify_stratum15.py`, by `exact_short_vectors`):
* Λ = ΓX is admissible, λ₁ = 2, with **14 minimal pairs**: the 4 frame rows; the 3 norm-1 shell vectors
  (½,0,0,±½) and (0,⅓,⅓,⅓); 5 vectors of norm 4/3: (½,⅓,⅓,−⅙), (−½,⅓,⅓,−⅙), (0,−⅓,⅔,−⅓), (0,⅔,−⅓,−⅓)
  and (0,⅓,⅓,−⅔); 1 vector of norm 5/3, (½,⅓,−⅔,−⅙); and 1 of norm 2, (−½,0,1,−½);
* det Λ = |det X|/6 = **544/625 = 0.8704**;
* every quadruple of minimal vectors has |det| ≤ 1 in frame coordinates, so X is a max-det frame and Λ lies in
  stratum 15.

So inf(stratum 15) ≤ 544/625.

### 4c. 544/625 is a strict local minimum, certified by nine vectors [P+C]

Near the candidate frame X*, the stratum's constraints are linear:
* the forced zeros: x = 0 on S₄ = {3,4}, and P₄ = 0 off S₄;
* P₂ ≥ 0 at its two zero entries;
* the row norms, with the signs fixed;
* the 9 vectors of norm ≤ 5/3 that are tight at X*: the 3 shell vectors, all 5 of norm 4/3 (A_±, D₂, D₃, D₄) and
  β₋ = (½,⅓,−⅔,−⅙).

None of the 9 has a zero coordinate in cX*, so near X* each constraint ‖cX‖₁ ≥ 2 is a single linear inequality.
Write g = sgn(det X*)·∇det(X*), the gradient of |det|. Exactly:
* g = Σ λ_i a_i + (a combination of the equality rows), with every λ_i > 0 (rational, listed in
  `check_local_min`);
* the active rows have rank 16.

So g·d > 0 for every nonzero feasible direction d. Since det is a polynomial, this gives |det(X* + d)| > |det X*|
for all small feasible d ≠ 0.

**Proposition 4.1 [P+C].** X* is a strict local minimum of |det X| among all frames satisfying only these
9 constraints, the facet signs and the forced zeros. A fortiori it is a strict local minimum on stratum 15.
`verify/verify_stratum15.py`, `check_local_min`.

Two remarks:
* [Num] The single norm-5/3 vector is needed. Without β₋ the float LP over the same cone has a descent
  direction (value −3.24 against the box). A local Nelder–Mead under the norm-≤4/3 constraints alone then
  reaches det 0.866, at a frame with λ₁ = 1.83, which is not admissible.
* The norm-2 contact (−½,0,1,−½) is not needed locally.

Proposition 4.1 is local. Whether 544/625 is the global minimum of the stratum is open.

## 4d. Towards the global bound: case split and a determinant expansion

**Case split [P].** X₁ and X₄ have disjoint supports (§1), so |S₄| ∈ {1, 2, 3}:
* |S₄| = 3: X₁ = ±2e_t is an axis row (WLOG X₁ = 2e₁, by c₁ ↦ −c₁ and a coordinate permutation). Then
  |det X| = 2·det M, where M is the 3×3 block of rows 2–4 on S₄;
* |S₄| = 1: X₄ = 2e_m is an axis row;
* |S₄| = 2: X₁ and X₄ live on complementary coordinate pairs, say {1,2} and {3,4}. This is the core case, and it
  contains the candidate 544/625.

In both axis cases the coordinate section of the axis row is 2ℤe (its Γ-coefficients are forced as in
COORDINATE_SECTIONS §1). So they are exactly the "one axis row" fiber-offset problems named in COORDINATE_SECTIONS
§6. In the core case, ‖(u, v)‖₁ = max(|u + v|, |u − v|) on each pair turns the ℓ¹ norm into ℓ∞ ⊕₁ ℓ∞ in rotated
coordinates (s, r | s′, r′). In those coordinates X₁ = (s_x, r_x | 0, 0) with max(|s_x|, |r_x|) = 2,
X₄ = (0, 0 | 2, r₄), and the facet rows satisfy s + s′ = 2, |r| ≤ s, |r′| ≤ s′.

**Margins per case [Num]** (Nelder–Mead with all constraints of norm ≤ 2, 25–50 restarts, λ₁ checked):

| case | best det found | admissible | margin over D* |
|---|---|---|---|
| X₁ axis (|S₄| = 3) | (928 − 79√79)/243 = 0.92935 (AXIS_FIBER; exact admissible, 13 pairs, max-det) | yes | 15 % |
| X₄ axis (|S₄| = 1) | 22/25 = 0.88 (AXIS_FIBER; corrects the earlier 8/9 entry) | yes | 8.9 % |
| core (|S₄| = 2) | 544/625 = 0.8704 (§4b–4c) | yes | 7.7 % |

**Laplacian expansion [P].** Let M be any nonnegative 3×3 matrix with row sums s_i, and choose any diagonal
(a permutation). Write d_i for the diagonal entries, e_ij ≥ 0 for the others, and ℓ_i = s_i − d_i for the leaks.
Then M = diag(s) − ℒ, where ℒ has zero row sums and off-diagonal entries −e_ij. Expanding det(diag(s) − ℒ) over
principal minors,

    det M = s₂s₃s₄ − Σ_i ℓ_i ∏_{j≠i} s_j + Σ_i s_i (ℓ_jℓ_k − e_jk e_kj),     {i, j, k} = {2, 3, 4},       (3)

with det ℒ = 0. Each bracket is ≥ 0, since ℓ_j ≥ e_jk and ℓ_k ≥ e_kj. So
det M ≥ s₂s₃s₄ − Σ_i ℓ_i ∏_{j≠i} s_j. This is the identity behind COMMON_FACET §3b(b), for unequal row sums.

[Num] In the X₁-axis case the first-order bound alone is **not** enough. Its minimum over the case, with the
best diagonal, is ≈ 0.78 (as det Λ, i.e. 2·bound/6), against a true det ≈ 0.93 at the same frame. So a proof must
keep the second-order terms of (3), or bound the leaks more tightly than the overlap constraints do.

**What a hand proof of the X₁-axis case needs.** Constraints, in the case's own coordinates
(p = P₂(1), q = P₃(1)):
* A₋ gives 2(p + q) + Σ_{k≥2} min(2Q_k, P₄(k)) ≤ 2;
* the D_r give O₂₄ + O₃₄ ≤ 1, O₂₃ + O₂₄ ≤ 1 − min(q, 2p) and O₂₃ + O₃₄ ≤ 1 − min(p, 2q), where O_ab is the
  overlap on {2,3,4};
* α_± and β_± (§2b (2)) give the remaining coupling.

The steps are:
1. a main-coordinate lemma: distinct main coordinates for P₂, P₃, P₄ on {2,3,4};
2. a leak budget from these inequalities;
3. (3) with its second-order terms.

At the best frame found the rows are (0.04, 1.82, 0.14, 0.00), (0.59, 0.24, 1.02, 0.16) and (0, 0.39, 0.03, 1.58).
P₃ loses 0.59 to X₁'s coordinate, and the leaks onto the other rows' main coordinates are 0.14–0.39.

## 5. Plan (superseded by §6: stratum 15 is excluded)

The plan below is kept for the record; §6 settles the stratum by a certified box branch-and-bound instead.

The programme of COMMON_FACET §3c / §4:

0. **Target vector set.** §4c shows that 3 shell + 5 norm-4/3 vectors + the orbit of β₋ under c₁ ↦ −c₁,
   c₂ ↔ c₃ (i.e. α_±, β_±, Lemma 2b (2)) hold the minimum locally. The global proof should use exactly these,
   plus the x-against-row inequalities if needed.
1. **Structure** [P]. From (1) and the norm-5/3 vectors, show that each facet row has a main coordinate with
   entry > ½, on distinct coordinates, and bound X₁ on them. Then bound the leaks. The column-sum form
   Σ(3|x| − 2Q)⁺ ≥ 2 and the S₄/S₁ disjointness should replace stratum 30's "X₁ small on row coordinates".
2. **Exact-structure MILP** [Num] over the norm-≤5/3 vectors, as for stratum 17. Its purpose is to find the
   extremal leak patterns and to confirm 544/625 as the minimum. Its 14 contacts (§4b) are the target structure.
3. **Linearization and the determinant lemma**: the analogue of the Lemma in COMMON_FACET §3b, with failure
   branches certified exactly, aiming at |det X| ≥ 4.86. The margin is ≈ 7.7 % (0.8704 vs 0.8082), less than
   stratum 30's but more than stratum 17's.
4. If (3) is hard, use the max-det frame condition. Every 4 independent minimal vectors have |det| ≤ |det X|.
   It excludes degenerate frames, which the relaxed searches (BOUND ≤ 3/2) exploit.

Stratum 17 (COMMON_FACET §4) shares the group's order-3 part and the facet. A structure lemma proved here should
transfer, which would settle both strata with one programme.

## 6. Stratum 15 is excluded [P+C] (18 December 2026)

**Theorem 15.** Every admissible realization Λ = ΓX of stratum 15 has |det X| > 486/100, so
det Λ = |det X|/6 > 81/100 > D*. Stratum 15 is excluded.

Full account: `docs/STRATUM15_BB.md` (§1–4); code `scripts/stratum15_bb/`; rerun `bash scripts/stratum15_bb/run_cert.sh`
(≈ 10 CPU-min build + ≈ 60 CPU-min exact checks; results in `results/stratum15_bb/`).

*Proof outline.*
1. The case split of §4d (|S₄| ∈ {1, 2, 3}) [P] and the symmetries of §1 (c₁ ↦ −c₁, X₂ ↔ X₃, coordinate
   permutations preserving the facet and S₄) reduce to five 8-parameter boxes:
   * core with x₂ ≥ 0 and core with x₂ ≤ 0;
   * X₁ axis;
   * X₄ axis with the sign patterns (+++) and (++−) of X₁.
2. With each frame row affine on a fixed face of 2C₄, det X is multilinear in the parameters (STRATUM15_BB Lemma 1.2).
   So its range over a box is its vertex range.
3. ‖cX‖₁ ≥ 2 is imposed for:
   * the 9 vectors A±, D₂, D₃, D₄, α±, β± in the core case (norm ≤ 5/3);
   * the 39 non-automatic vectors of norm ≤ 2 in the axis cases.
4. Each leaf of a bisection tree carries one of four certificates, each a short lemma checked in exact `Fraction`s:
   * `vdet`: the vertex dets all exceed 4.86 in absolute value, with the same sign;
   * `vinf`: one vector is short on the whole box;
   * `lpinf`: a rational Farkas combination of the sign-fixed relaxation rows proves the leaf infeasible;
   * `lpdet`: a tangent-plane bound with a multilinear remainder, plus the relaxation rows, gives |det| > 4.86.

   An exact replay of the bisection rule shows that the leaves tile each root box.
5. Totals over the 5 cases: 317 775 leaves, 0 failures. An independent verifier re-checked every leaf with its own
   X(v), its own determinant, its own relaxation rows and its own Γ membership (from `data/strata.json`), and
   replayed the cover with an exact volume sum (`scripts/stratum15_bb/indep15.py`).

*Reproduced in the repository* (18 Dec 2026, `run_cert.sh`, 26 min on 4 cores): identical leaf counts for all 5 cases.
Both exact checkers report 0 failures on all 317 775 leaves, and both cover replays pass, the independent one with an
exact volume sum. Logs: `results/stratum15_bb/*.log`.

*What it does not use:* local optimality, the max-det frame property, any vector of norm > 2.

*Negative controls* [Num]:
* the leaves containing the 544/625 candidate pass at TH = 4.86 and fail at TH = 5.3 > 3264/625;
* runs at thresholds above the known case minima do not terminate.

*Related results.*
* AXIS_FIBER Theorem X1 [P+C] gives a separate, human-readable proof of the X₁-axis case: det Λ ≥ 89/108
  (`scripts/stratum15_bb/x1axis_proof.py`, 1 min).
* STRATUM15_BB Lemma 2.1 [P]: P₂(J) + P₃(J) ≤ 5/2 on the pair J carrying P₄.
* STRATUM15_BB Lemma 1.1 [P]: the core-case determinant is a 2×2 wedge.

*Numerical picture* [Num]: 544/625 is the minimum of the core case, so the stratum's infimum is 544/625. The
exclusion does not depend on this.

*Method for other strata.* The same engine applies to stratum 17, which has 12 parameters and 3 sign patterns. A
Knuth estimate puts it at about 1.6·10⁷ nodes, roughly 15–20 CPU-h, uncertain by a factor of about 3. This is a
[Num] forecast: termination needs the relaxed minimum under the 27 vectors to exceed 4.86 (STRATUM15_BB §5).
