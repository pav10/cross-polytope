# Strata 17 and 30: structure, necessary conditions; stratum 30 excluded

9–10 November 2026. §§1–4 are proved [P]; §5 is numerical [Num]; §6 is the plan. **Stratum 30 is excluded
(§3c, det ≥ 196/225 > 81/100).** Stratum 17 is excluded by §8. Conventions as in `THEORY_REVIEW.md` (Γ ⊇ ℤ⁴ of index p,
frame rows X_i of ℓ¹ norm 2, Λ = ΓX admissible).

## 1. Common facet and the coset structure [P]

Both strata contain the unit-shell vector (0,⅓,⅓,⅓). By equality in the triangle inequality, rows 2, 3 and 4
lie on one closed facet σ (FACET_LAYERS §2 argument). After coordinate sign changes σ = (1,1,1,1), so
**X_2, X_3, X_4 ≥ 0 entrywise, each with coordinate sum 2.** Row X_1 is arbitrary with ‖X_1‖₁ = 2. Put
c = (X_2+X_3+X_4)/3 (a contact on the facet), a_i = X_i − c, and

    Λ'' = Λ ∩ V,  V = span(X_2, X_3, X_4),  Λ'' = ℤc ⊕ Λ''_0,  Λ''_0 = ℤa_2 + ℤa_3  (σ·Λ''_0 = 0),

because Γ ∩ {c_1 = 0} = ℤ³ + ℤ(⅓,⅓,⅓) on rows 2–4 in both strata. Then Λ = Λ'' + ℤh with

* stratum 17 (p = 6, Γ = ℤ⁴ + ℤ(0,⅓,⅓,⅓) + ℤ(½,0,½,½)): h ≡ ½X_1 + ½a_2 (mod Λ''; h = (½,0,½,½)X), and X_1 ≡ 2h;
* stratum 30 (p = 9, Γ = ℤ⁴ + ℤ(⅓,1/9,4/9,7/9)): h = (⅓,1/9,4/9,7/9)X = ⅓X_1 + ⅓(a_4 − a_2) + (4/3)c, and
  X_1 ≡ 3h (mod Λ'').

If N ∈ ℝ⁴ is the vector of signed 3×3 minors of the rows X_2, X_3, X_4 (a normal of V), then

    det Λ = det_V(Λ'') · dist₂(h, V) = |N·h|/3 = d_V(h)·‖N‖_∞/3,                      (1)

where d_V is the ℓ¹ distance to V. This uses det_V(Λ'') = ‖N‖₂/3 and the fact that the ℓ¹ distance to the
hyperplane N^⊥ is |N·x|/‖N‖_∞.

## 2. The cancellation-budget lemma [P]

For c ∈ Γ put C(c) = Σ_i |c_i|·‖X_i‖₁ − ‖cX‖₁ ≥ 0 (the cancellation of the triangle inequality). Coordinatewise,
C(c) = 2 Σ_k min(P_k, N_k), where P_k and N_k are the totals of the positive and negative terms c_i X_ik.
**Admissibility gives C(c) ≤ 2‖c‖₁ − 2.** For ‖c‖₁ = 1 this is the forced-shell lemma of THEORY_REVIEW §2
(no cancellation at all). For a *near-shell* vector, ‖c‖₁ = 1 + ε, the total cancellation is at most 2ε. The
inequality min(a+b, c+d) ≥ min(a,d) + min(b,c) (a, b, c, d ≥ 0) splits it into pairwise overlap budgets.

## 3. Consequences for stratum 30 [P]

Γ₃₀ has three near-shell cosets (up to sign) with unique minimal representatives of ℓ¹ norm 10/9:

    v = ⅓X_1 + (1/9)X_i + (4/9)X_j − (2/9)X_l,  (i,j,l) ∈ {(2,3,4), (4,2,3), (3,4,2)}.

Each has cancellation budget 2/9. With R_k = X_2k + X_3k + X_4k (so Σ_k R_k = 6), summing the three budgets and
splitting X_1 = A − B into positive and negative parts gives

    Σ_k min(3|X_1k|, 2R_k) ≤ 3,                                                            (2)
    Σ_k min(X_ik + 4X_jk, 2X_lk) ≤ 1   for each cyclic (i,j,l).                            (3)

In particular (3) gives pairwise overlaps O_ab = Σ_k min(X_ak, X_bk) ≤ ½ for all pairs of rows among 2–4
(min(4x, 2y) ≥ 2 min(x, y)). Since a+b+c ≤ max + (sum of the pairwise minima) for nonnegative a, b, c, rows 2–4
then put total mass ≥ 6 − 3/2 = 4.5 on their dominant coordinates (Σ_k max_i X_ik ≥ 4.5). That alone allows
leakage up to ½ per row, which is too much for a diagonal-dominance determinant bound (1.5⁴ ≈ 5 < 9·0.81). So
the X_1 coupling (2) and the slicing family (5) must carry the rest.
So X_1 must largely avoid the coordinates carrying rows 2–4: each cyclic shift demands the opposite sign of X_1
on one row's support, so the three demands conflict. Rows 2–4 must also be nearly disjoint in a weighted sense.
(Layer special case: if σ·X_1 = −2 then σ·Λ = 2ℤ and det ≥ 5/6 by FACET_LAYERS.)

### 3a. Stratum 30 with rows 2–4 on the axes: det ≥ 8/9, sharp [P]

Suppose X_2, X_3, X_4 are axis rows 2e_{k_2}, 2e_{k_3}, 2e_{k_4} (distinct coordinates, positive by §1); let t be
the remaining coordinate, x = X_1, A_r = (x_{k_r})₊ and B_r = (x_{k_r})₋. For the shift (i,j,l),
vX = ⅓x + (2/9)e_{k_i} + (8/9)e_{k_j} − (4/9)e_{k_l}. Its total is 20/9, and ‖vX‖₁ ≥ 2 caps the cancellation:
min(B_i, 2/3) + min(B_j, 8/3) + min(A_l, 4/3) ≤ ⅓. Each cap exceeds ⅓, so this reads

    B_2 + B_3 + A_4 ≤ ⅓,   B_4 + B_2 + A_3 ≤ ⅓,   B_3 + B_4 + A_2 ≤ ⅓.

Summing: (A_2+A_3+A_4) + 2(B_2+B_3+B_4) ≤ 1. So X_1 carries mass ≤ 1 on the row coordinates, and |x_t| ≥ 1.
Since |det X| = 8|x_t|, **det Λ ≥ 8/9 > D***. Equality forces B_r = 0, A_r = ⅓ and |x_t| = 1, i.e.
X_1 = (⅓ on the row coordinates, ±1 at t). That lattice *is* admissible: with X_2 = 2e_3, X_3 = 2e_1,
X_4 = 2e_4, X_1 = (⅓, ∓1, ⅓, ⅓) the exact short-vector test gives λ₁ = 2 with 16 minimal pairs, and
det = 8/9 [P+C]. So in this case 8/9 is the exact minimum. The relaxed search (14 constraint vectors,
random starts) found nothing lower anywhere (best 0.912, at a frame with rows 2–4 within 0.012 of the axes)
[Num]. **Conjecture: every admissible realization of stratum 30 has det ≥ 8/9.** §3b–3c prove
det ≥ 196/225 = 0.871 for the whole stratum, which excludes it.

### 3b. Six short vectors; the main configuration has det ≥ 0.87 [P]

*The six vectors.* For each cyclic shift s = (i,j,l), Γ₃₀ contains v_s = ⅓e_1 + (1/9)e_i + (4/9)e_j − (2/9)e_l
(norm 10/9) and v'_s = v_s − e_j (norm 11/9). With x = X_1, P_r = X_r (r = 2, 3, 4) and
u_s = P_i + 4P_j − 2P_l, u'_s = P_i − 5P_j − 2P_l, admissibility gives

    (N_s)  ‖3x + u_s‖₁ ≥ 18,        (M_s)  ‖3x + u'_s‖₁ ≥ 18.                                   (6)

[Num] The three N_s alone are **not** enough. With only them, the minimum of |det X| drops to ≈ 7.31 (det ≈ 0.812,
at the threshold). The minimizer is a frame whose three facet rows leak 0.24, 0.48 and 0.44 onto X_1's main
coordinate, and it violates all three M_s. With all six, take the exact inner minimum over X_1 (a MILP for each
frame) and run Nelder–Mead over rows 2–4 from near-axis starts. Four runs end at 8.006–8.018, next to the axis.
The minimum also grows linearly along leakage directions: 9.44 for a 0.2 leak onto t, 9.12 for a 0.1 cross
leak, and over 6·10⁴ random leak patterns min (|det X| − 8)/L ≈ 1.6.

*Main configuration.* Label the coordinates k_2, k_3, k_4, t (distinct). Put d_r = P_r(k_r),
e_{r→r'} = P_r(k_{r'}), f_r = P_r(t), ℓ_r = 2 − d_r, L = Σℓ_r = E + F (E the cross leaks, F the leaks onto
t), y_r = x(k_r). Let M be the 3×3 block of rows 2–4 on columns k_2, k_3, k_4, and
C_r = det(M with column r replaced by (f_2, f_3, f_4)ᵀ). The frame is in the *main configuration with sign τ*
if, for every s, the sign vector of 3x + u_s on (k_i, k_j, k_l, t) is (+, +, −, τ) and that of 3x + u'_s is
(+, −, −, τ). Zero entries count as either sign.

If ε is the sign vector of z, then ‖z‖ = ε·z, and ε·x ≤ 2 − 2·(the mass of x where ε_k x_k < 0). So in the
main configuration with τ = + the six constraints (6) are equivalent to linear inequalities:

    q_l := 2d_l − e_{i→l} − 4e_{j→l} − 3   ≥ 3(y_l⁺ + y_i⁻ + y_j⁻ + x_t⁻),
    m_s := 5S_j + 2S_l − S_i − 12          ≥ 3(y_j⁺ + y_l⁺ + y_i⁻ + x_t⁻),   S_r = P_r(k_j) + P_r(k_l).

**Budget identity.** Σ_l q_l + Σ_s m_s = 9(1 − L) identically, for any rows of sum 2. Every unit of leakage
costs exactly 9: each cross leak has N-weight 1 or 4 and M-weight 6 or 3 (sum 7), plus 2 from its own row.
Summing the six inequalities gives 9Σ|y_r| + 18x_t⁻ ≤ 9(1 − L). With ‖x‖₁ = 2 this forces

    x_t ≥ 1 + L   and   L ≤ 1.                                                                 (7)

The axis case of §3a is L = 0.

**Determinant.** Schur's complement and Cramer give det X = −(x_t det M − Σ_r y_r C_r). Hence
|det X| ≥ x_t det M − (2 − x_t) max_r |C_r|, which increases in x_t, so by (7)

    |det X| ≥ (1 + L) det M − (1 − L) max_r |C_r|.

**Lemma.** If P ≥ 0, the rows have sum 2 and L ≤ 1, then (1 + L) det M − (1 − L)|C_r| ≥ 8 for each r.
*Proof.* Write the other two rows as b, c, with u = ℓ_b + ℓ_c and E_r = e_{r→b} + e_{r→c}.
(a) C_r ≥ 0. *Column trick:* if x ≥ 0 and Σx = 2, then det X = −2 det(M − 𝟙yᵀ). To see this, add all
columns to column t (it becomes (2, 2, 2, 2)ᵀ) and subtract row 1 from the others. Take
x = (1 − L)e_{k_r} + (1 + L)e_t. Then (1 + L) det M − (1 − L)C_r = 2 det M′ with M′ = M − (1 − L)𝟙e_rᵀ, whose
column r is (1 + u, −α, −β) with α = 1 − L − e_{b→r} and β = 1 − L − e_{c→r}. Expanding along column r,

    det M′ = (1 + u)(d_b d_c − e_{b→c}e_{c→b}) + e_{r→b}(α d_c − β e_{b→c}) + e_{r→c}(β d_b − α e_{c→b}).

Since e_{b→c} ≤ ℓ_b and e_{c→b} ≤ ℓ_c, the first term is ≥ (1 + u)(4 − 2u). Using 0 ≤ d_c ≤ 2 and β ≤ 1 − L,
αd_c − βe_{b→c} ≥ −2(e_{b→r} − (1 − L))⁺ − (1 − L)e_{b→c} ≥ −2ℓ_b; symmetrically, the other bracket is
≥ −2ℓ_c. So det M′ ≥ 4 + 2u(1 − u − E_r) ≥ 4, because E_r + u ≤ L ≤ 1.
(b) C_r < 0. Let D_r = det M^{(r)}, where M^{(r)} is M with the t-column added to column r; its rows sum to 2.
Since det M = D_r − C_r, the expression equals (1 + L)D_r − 2L C_r ≥ (1 + L)D_r. Write M^{(r)} = 2I − ℒ with ℒ a
Laplacian (zero row sums, off-diagonals ≤ 0). Then D_r = 8 − 4 tr ℒ + 2σ₂(ℒ) ≥ 8 − 4 tr ℒ, since the
principal 2×2 minors of ℒ are ≥ 0 and det ℒ = 0. Also tr ℒ = E_r + u ≤ L, so
(1 + L)D_r ≥ (1 + L)(8 − 4L) ≥ 8. ∎

So **in the main configuration with τ = +, |det X| ≥ 8, i.e. det Λ ≥ 8/9.** It is sharp at the axis
(§3a). The lemma needs only L ≤ 1, and the six constraints enter only through their sum (7).

*τ = −.* The linear forms become q⁻_l = −u_s(k_l) − u_s(t) − 3 ≥ 3(y_l⁺ + y_i⁻ + y_j⁻ + x_t⁺) and
m⁻_s = u′_s(k_i) = d_i − 5e_{j→i} − 2e_{l→i} ≥ 3(y_j⁺ + y_l⁺ + y_i⁻ + x_t⁺). They satisfy, identically,

    Σq⁻ + Σm⁻ = 9 − 9E − 6F,   2Σq⁻ − Σm⁻ = −9E₃ − 9F,   2Σm⁻ − Σq⁻ = 9 − 9E₆ + 3F,

where E₃ (E₆) is the cross leakage of N-weight 4 (1). The plain sum forces x_t < 0. Now |det X| =
|x_t| det M + Σ y_r C_r ≥ 2 det M − (det M + c⁻)ΣA − (det M + c⁺)ΣB, where A, B are the positive and negative
parts of y and c^± = max_r (C_r)^±. Weight the N's by α = (det M + 2c⁺ − c⁻)/9 and the M's by
β = (det M + 2c⁻ − c⁺)/9; then

    |det X| ≥ det M (1 + E + ⅔F) + c⁺(E₃ + F) − c⁻(1 − E₆ + ⅓F).

Crude bounds finish it:
* det M ≥ 8 − 4L (the row sums of M are 2 − f_a, so the Laplacian expansion does not apply directly: apply it to M + diag(f) and lower the diagonal one entry at a time, each step costing at most 4 f_a; paper Lemma C-block(1), 22 Dec 2026);
* c⁻ ≤ 2 f_max E (only the off-diagonal cofactors can make C_r negative);
* f_j ≤ ¼ (from q⁻_l ≥ 0) and 3E + 5F ≤ 3 (from Σq⁻ ≥ 0, since Σn ≥ E);
* α ≥ 0 and β ≥ 0, since det M ≥ 4, c⁺ ≤ 4F ≤ 12/5 and c⁻ ≤ 1/2 (the check α ≥ 0 was missing before 22 Dec 2026).

Together, |det X| ≥ min over that triangle of (8 − 4E − 4F)(1 + E + ⅔F) − 2 min(¼, F)E(1 + ⅓F) = 7.84 > 7.29,
attained at E = 0, F = 3/5. Numerically the displayed bound itself is ≥ 8 (68 000 feasible leak samples).
**So in the main configuration with τ = −, det Λ ≥ 0.871 > 81/100.**

*Is the main configuration forced?* The summed constraint alone, (S): Σ_k Φ(x_k, p_k) ≥ 108 with
Φ(ξ, p) = Σ over the six vectors of |3ξ + u(p)|, is far too weak: [Num] it admits |det X| ≈ 2. §3c uses the six
constraints individually and shows that every admissible frame is in a main configuration, apart from one
branch per shift, and that this branch is harmless.

### 3c. The configuration lemma; stratum 30 is excluded [P]

Only the six constraints (6), ‖x‖₁ = 2, and rows 2–4 ≥ 0 of sum 2 are used.

*Per-coordinate form.* At a coordinate k, let Pos_k and Neg_k be the positive and negative row parts of u_s(k)
(resp. u′_s(k)). Then |3x_k + u_k| = (Pos_k + 3x_k⁺) + (Neg_k + 3x_k⁻) − 2 min(Pos_k + 3x_k⁺, Neg_k + 3x_k⁻).
The row parts total 14 (resp. 16) and ‖3x‖₁ = 6, so (6) is equivalent to

    (N_s)  Σ_k min(P_i(k) + 4P_j(k) + 3x_k⁺, 2P_l(k) + 3x_k⁻) ≤ 1,
    (M_s)  Σ_k min(P_i(k) + 3x_k⁺, 5P_j(k) + 2P_l(k) + 3x_k⁻) ≤ 2.                               (8)

Call the k-th summand the *cost* of k. Costs are ≥ 0, and min(a + c, b + d) ≥ min(c, b) for a, d ≥ 0.

**Step 1 (structure).**
(a) *Overlaps.* Drop x in (N_s) and use min(P_i + 4P_j, 2P_l) ≥ 2 min(P_j, P_l). Every pair of facet rows then
has overlap Σ_k min(P_a(k), P_b(k)) ≤ ½, since the pairs (j, l) of the three shifts are all three pairs.
(b) *No flat row; labelling.* Suppose a row were (½, ½, ½, ½). Overlap ≤ ½ with it forces both other rows to
be axis rows 2e_k and 2e_m. Then the N_s with the flat row as l costs min(2, 1) + min(8, 1) = 2 > 1, which is
impossible. So every row has an entry > ½. By (a), these entries sit on different coordinates for different
rows. Let k_r be such a coordinate for row r and t the fourth coordinate. Then d_r > ½, and
e_{b→r} ≤ ½ (overlap with row r).
(c) *X_1 is small on the row coordinates.* At k_r, the N_s with l = r costs ≥ min(3x⁺(k_r), 2d_r), and
2d_r > 1. The N_s with j = r costs ≥ min(4d_r, 3x⁻(k_r)), and 4d_r > 2. Hence |y_r| ≤ ⅓ and **|x_t| ≥ 1**.
(d) **d_b > 1 for every facet row.** Let i, j be the other rows of the shift with l = b. That N_s costs at
least min(d_i, 2e_{b→i}) at k_i, at least 2e_{b→j} at k_j (since 4d_j > 2), and at least min(3x_t⁺, 2f_b) at t.
* If x_t > 0, then 3x_t ≥ 3 > 2f_b, so min(d_i, 2e_{b→i}) + 2e_{b→j} + 2f_b ≤ 1. If 2e_{b→i} ≤ d_i this gives
  ℓ_b ≤ ½. Otherwise d_i > ½ gives 2e_{b→j} + 2f_b < ½, so ℓ_b < ¾.
* If x_t < 0, the N_s with j = b costs ≥ min(4f_b, 3|x_t|) at t, with 3|x_t| ≥ 3, so f_b ≤ ¼. The same N_s
  as above gives e_{b→i} + e_{b→j} < ¾. So ℓ_b < 1.

**Step 2 (linearity).** Take a main coordinate k_b in a constraint where row b has coefficient c_b. If the
min in (8) took the side that contains row b, its cost would be ≥ |c_b| d_b. That is > 1 in every N_s and > 2
in the M_s with c_b ∈ {−5, −2}. So every cost at k_b takes the other side, which is the linear value of §3b,
with one exception: M_s at k_{i(s)}, where c_b = 1. Call that case a *failure* of s.
At t, the side containing 3|x_t| ≥ 3 would cost > 2. So the cost at t is Neg_t if x_t > 0 and Pos_t if
x_t < 0, again the linear value. So the linear forms of §3b hold, except that a failing M_s is replaced by its
true form. There the k_{i(s)} cost is d_i + 3A_i, and d_i + e_{i→j} + e_{i→l} = 2 − f_i, so it reads

    F_s:  3(A_2 + A_3 + A_4) + 5f_j + 2f_l ≤ f_i   if x_t > 0;        A_2 = A_3 = A_4 = 0   if x_t < 0.

Here A_r and B_r are the positive and negative parts of y_r.

**Step 3 (x_t > 0): |det X| ≥ 8.** Write N_r for the N_s with l = r. For each set of failing shifts, a
nonnegative rational combination of the valid inequalities gives Σ_r (A_r + B_r) + L ≤ 1. The combinations
are checked exactly in the verifier:
* no failure: all six inequalities, each with weight 1/9 (the budget identity);
* s fails and s′ does not, where s′ is the shift with l(s′) = i(s): weights 4/9 on N_{i(s)}, 2/9 on N_{j(s)},
  1/9 on N_{l(s)}, 1/9 on F_s and 1/9 on M_{s′};
* all three fail: 1/3 on each N_r and 1/18 on each F_s.
The map s ↦ s′ is a 3-cycle, so if some but not all shifts fail, some failing s has a non-failing s′. In
every case x_t = 2 − Σ|y_r| ≥ 1 + L, and the Lemma of §3b gives |det X| ≥ 8.

**Step 4 (x_t < 0): |det X| ≥ 196/25 [P+C]; by hand |det X| ≥ 37/5 [P]** (the 196/25 minimum is found by the verifier; the paper, Prop C-30, uses the cruder bound c⁻(1 + F/3) ≤ 3E/5, whose minimum 37/5 at E = 1, F = 0 is elementary; det Λ ≥ 37/45 > 81/100).
* *No failure.* This is the main configuration with τ = −, so §3b applies. The minimum of the crude bound
  there, over the triangle 3E + 5F ≤ 3, is exactly 196/25 = 7.84, at E = 0, F = 3/5 (checked exactly in
  the verifier).
* *Some failure.* Then A = 0 and y = −B. The linear N_r give 6b ≤ 3 − 2E − Σn − 5F with b = ΣB, hence
  3E + 5F ≤ 3 − 6b. Use det X = −(x_t det M − Σ y_r C_r), det M ≥ 8 − 4L and |C_r| ≤ 4F (all cofactors are
  ≤ 4 in absolute value). Then |det X| ≥ (2 − b)(8 − 4E − 4F) − 4bF. This is linear in (E, F); at the two
  outer vertices of the region it equals (2 − b)(4 + 8b) and (56 + 8b)/5, both ≥ 8 for 0 ≤ b ≤ ½.

**Theorem.** Every admissible realization of stratum 30 has |det X| ≥ 196/25, i.e.
**det Λ ≥ 196/225 = 0.871… > 81/100 > D*. Stratum 30 is excluded.** Its infimum lies in [196/225, 8/9]. 8/9 is
attained (§3a), and numerically the bound for x_t < 0 is ≥ 8 too, so the infimum is conjecturally 8/9.
Only the six vectors of norm ≤ 11/9 are used; the N_s alone already force Step 1.
(Numerical cross-checks, not part of the proof: an exact-structure MILP over all admissible frames reproduces
|y_r| ≤ ⅓, |x_t| ≥ 1, min d_b = 3/2 (x_t ≥ 0) and 5/4 (x_t ≤ 0). Without the facet hypotheses failures do
occur: for example X_3 = (½, 3/2, 0, 0) with x = 2e_t.)

Exact checks of the identities above are in `verify/verify_structural_exclusions.py`.

## 4. Consequences for stratum 17 [P]

The near-shell vectors are ½X_1 ± (⅓X_2 − ⅙X_3 − ⅙X_4), of frame norm 7/6 and budget ⅓ each. They give

    Σ_k min(3|X_1k|, R_k) ≤ 2,      Σ_k min(2X_2k, X_3k + X_4k) ≤ 1.                       (4)

The vectors ½(X_1 ± X_3 ∓ X_4) (frame norm 3/2, budget ½) add the weaker Σ_k min(X_3k, X_4k) ≤ 1.
(Layer special case: if σ·X_1 = 0 then σ·Λ = 2ℤ and det ≥ 5/6.)
*Axis case.* The same computation with rows 2–4 on the axes gives B_{k_2} + A_{k_3} + A_{k_4} ≤ ⅓ and
A_{k_2} + B_{k_3} + B_{k_4} ≤ ⅓, so |x_t| ≥ 4/3 and det Λ = 8|x_t|/6 ≥ 16/9. But the searches reach 0.968 [Num], so
stratum 17's low configurations are **not** near-axis. A relaxed random-start search (16 vectors, ‖c‖₁ ≤ 3/2)
found det 0.958 at a frame where one facet row is split, X_4 ≈ (1.12, 0.68, 0.20, 0), overlapping the main
coordinate of X_1 ≈ (0, 1.79, 0, 0.20); the other rows are near-axis [Num]. Stratum 17 needs its own case
analysis, organized by which facet row splits and where.

*Update, 10 November 2026 [Num] / [P].* Facts about Γ₁₇:
* c_1 ↦ −c_1 preserves Γ₁₇ (since (−½, 0, ½, ½) ≡ (½, 0, ½, ½)), so X_1 ↦ −X_1 is a frame symmetry and one
  may take x_t ≥ 0. Swapping rows 3 and 4 is another symmetry [P].
* **Vectors up to norm 2 matter.** On the family X_2 = 2e_3, X_3 = (1, 1, 0, 0), X_4 = 2e_4, the exact
  inner minimum over X_1 is 6.67 with vectors of norm ≤ 3/2 but 8.0 with norm ≤ 2.
* With all 45 vectors of norm ≤ 2, a penalty search reaches |det X| ≈ 5.71. Polishing with the exact inner
  MILP over X_1 gives **|det X| ≈ 5.671, det ≈ 0.945** (the target is 4.86, i.e. det 0.81).
* At that point X_1 ≈ 2e_t, and all three facet rows leak onto t: X_2 ≈ (0, 0.48, 0, 1.52),
  X_3 ≈ (1.50, 0.24, 0.25, 0), X_4 ≈ (0, 0.73, 1.25, 0), with t the second coordinate. Here
  |det X| = 2 det M (M the facet rows on their main coordinates).
* The binding constraints are the two norm-7/6 vectors, ½(−X_1 − X_3 + X_4), and the three row vectors of
  norm 4/3.

In per-coordinate form (§3c), with x_t = ξ ≥ 1 the t-column costs are:
* in A₊ (3x + 2P_2 − P_3 − P_4): f_3 + f_4;
* in A₋ (3x − 2P_2 + P_3 + P_4): 2f_2;
* in B(−,−) = x − P_3 − P_4: f_3 + f_4.
Each of these constraints has budget 1, so f_2 ≤ ½ and f_3 + f_4 ≤ 1. Stratum 17 is therefore the stratum-30
picture turned around: X_1 sits on the free coordinate, and the leaks onto it are capped. The analogue of
Lemma §3b must bound det M from below under these caps, with x_t = 2 − Σ|y_r| and |y_r| charged in A±.

*Labelling and structure for stratum 17 [Num] (exact-structure MILP over all 45 vectors of norm ≤ 2).* Take t as
the coordinate where X_1 is largest in absolute value; by the symmetry, x_t ≥ 0. Let k_r be row r's largest
coordinate other than t. This labelling is needed: rows 3 and 4 may put their maximum on t, for example
X_3 = (0, 1, 0, 1) with X_1 = (0, −1, 0, 1), det X = 8. With it, the MILP finds:
* x_t ≥ 1;
* d_2 ≥ 3/2, while d_3 and d_4 can be as low as ¾;
* f_2 ≤ ½, while f_3 and f_4 can reach 1;
* |y_2| ≤ ⅓, and y_3, y_4 ∈ [−1, ⅓], where y_r⁻ ≤ 2 − x_t.
Rows 3 and 4 can be *spread*. For example X_3 = (¼, ¾, ¼, ¾) occurs even with X_1 = 2e_t, with det X = 6.

*Reduced model and certificate [Num].* Linearize every per-coordinate cost (small side) in the norm-7/6
vectors A±, the four B(±, ±), the row vectors D_c and the ℤ⁴-vectors X_1 ± X_r. This mirrors §3b. As there,
|det X| ≥ 2 det M − Σ_r A_r(det M + C_r) − Σ_r B_r(det M − C_r) when x_t > 0.
* The model reproduces the polished minimum 5.6705 exactly.
* Each variable A_r, B_r has coefficient 3 in exactly one of A±. So weights max(D⁻_2, D⁺_3, D⁺_4)/3 on A₊ and
  max(D⁺_2, D⁻_3, D⁻_4)/3 on A₋ (D^±_r = det M ± C_r) give a dual certificate:
  |det X| ≥ Ψ₂ := 2 det M − λ₊σ₊ − λ₋σ₋, where σ± are the slacks of A± at y = 0.
* The symmetric choice (both weights max D/3) is too weak: it dips to 4.72.
* Over 2·10³ local searches, min Ψ₂ ≈ 5.25–5.31, against 4.86 needed. The low points have row 3 or row 4
  spread like (¼, ¾, ¼, ¾) over k_2, k_r, k_4, t, with X_1 ≈ 2e_t.
* There the exact inner minimum is 6.0, or the leak pattern is not admissible at all. So the reduced model is
  conservative where it was checked.

*First structure lemmas for stratum 17 [P].* Here A± and B(s, s′) are written in the per-coordinate form (8),
P_2 = X_2 and Q = X_3 + X_4.
* **Lemma 17.1 (column sums).**
  - A₊ + A₋ gives Σ_k [2 min(2P_2, Q) + min(3|x_k|, |2P_2 − Q|)] ≤ 2. Hence Σ_k min(3|x_k|, s_k) ≤ 2, where
    s_k = 2P_2(k) + Q(k) and Σ_k s_k = 8.
  - B(+,+) + B(−,−) gives Σ_k min(|x_k|, Q(k)) ≤ 2.
  - B(+,−) + B(−,+) gives Σ_k [2 min(P_3, P_4) + min(|x_k|, |P_3 − P_4|)] ≤ 2.
  - *Proof.* For a column with a = 2P_2 ≥ b = Q and x_k ≥ 0, the two A-terms are b and b + min(3x_k, a − b);
    the other cases are the same. Each B-pair is the same computation with |x_k| in place of 3|x_k|.
  - Consequently X_1 has total mass ≤ ⅔ on the "heavy" columns (s_k ≥ 3|x_k|). The "light" columns carry
    Σ s_k ≤ 2, i.e. at most a quarter of the weighted row mass, but at least 4/3 of X_1.
* **Lemma 17.2 (leaks onto t).** Let t be a coordinate with x_t ≥ 1 (x_t ≥ 0 by symmetry). Then f_2 ≤ ½ and
  f_3 + f_4 ≤ 1.
  - *Proof.* The cost of t is min(Q(t) + 3x_t, 2f_2) in A₋ and min(2f_2 + 3x_t, Q(t)) in A₊. Since 3x_t ≥ 3,
    each min is the leak term or exceeds the budget 1.
* **Resolved in §7: x_t ≥ 1 for t = argmax |x_k|** (tight: X_1 = (0, −1, 0, 1), X_3 = (0, 1, 0, 1)).
  - Lemma 17.1 reduces it to placing three facet rows on the at most two heavy columns. The overlap terms in
    Lemma 17.1 and the D_c then allow only a few patterns. One of them was checked by hand: row 2 on one
    heavy column, rows 3 and 4 shared between the other heavy column and light ones, contradicting the
    B-pair budget.

*What a proof of stratum 17 still needs.*
1. Done in §7, by hand, as in §3c Step 1: first x_t ≥ 1, then d_2 ≥ 3/2 and |y_2| ≤ ⅓.
2. The failure branches of the linearization. Given those facts they can occur only at the columns k_3 and k_4,
   in A± and the B's, because rows 3 and 4 may have main entries below 1.
3. A proof that Ψ₂ ≥ 4.86 (about 8% margin) on the leak polytope. Its row-vector terms min(f_a + f_b, 2f_c)
   split it into finitely many pieces.

## 5. Calibration and the slicing family [Num] / [P]

*Slicing family [P].* For every m ∈ Γ* (m·Γ ⊆ ℤ), w = X⁻¹m lies in Λ*, so by THEORY 8.1

    det Λ ≥ vol₃(C_4 ∩ w^⊥) / ‖w‖₂.                                                        (5)

FACET_LAYERS is the case w = σ/2. At the axis frame X = 2I of stratum 30, m = (−1,−1,1,0) ∈ Γ₃₀* gives
w = m/2 and exactly 1.0 (s(1110) = √3/2, ‖w‖₂ = √3/2).

*[Num].* Constrained searches (`scripts/probe_common_facet.py`; basin hopping from the best points) give det
≈ 0.968 for stratum 17 (best point with 7 minimal pairs, not yet a local minimum) and ≈ 1.03 for stratum 30
(7 pairs). At the best stratum-30 frame, which is near-axis (diagonal 1.68–1.84, leakage ≤ 0.32 per row), (5) with
m = (−1,−1,1,0) gives ≈ 0.851 > 81/100 (Monte Carlo section volume).

## 6. Plan to finish the two exclusions

1. **Stratum 30: done (§3c).** Optional refinement: sharpen the x_t < 0 bound from 196/25 to 8, which would
   make 8/9 the exact infimum of the stratum.
2. The slicing route of the earlier plan is superseded for stratum 30: at the extremal lattice the best
   slicing bound is only ≈ 0.745.
3. **Stratum 17: same programme.** The stratum-30 proof has three parts: the per-coordinate form (8) of each
   short vector; a structure step (overlaps, then the main entries are large and X_1 is small on them); and the
   summed budget with exact certificates for the few non-linear branches. Steps for stratum 17:
   * find its short vectors (norm ≤ 3/2: ½X_1 ± (⅓X_2 − ⅙X_3 − ⅙X_4) and ½(X_1 ± X_3 ∓ X_4), §4);
   * check numerically which subset already forces |det X| ≥ 6·0.81 = 4.86;
   * look for the analogous budget identity in its low configuration (one facet row split);
   * then do the determinant algebra.

## 7. Stratum 17: a simultaneous choice of four main coordinates [P]

This resolves the labelling problem of §4, including ties. Use x = X₁,
P = X₂, R = X₃, S = X₄, Q = R+S and z = |x| coordinatewise. The last three
rows are nonnegative by the common facet, and all four rows have norm 2.

**Proposition.** Permute columns to t,i,j,k and negate x if necessary. Then

    x_t ≥ 1,   P_i ≥ 3/2,   R_j ≥ 3/4,   S_k ≥ 3/4,
    3 z_i ≤ 1,   Q_i + Q_t ≤ 1,   R_i,S_i ≤ 1/2,
    R_j ≥ S_j,   S_k ≥ R_k,   R_k + S_j + max(R_t,S_t) ≤ 1.

Only the vectors (3x ± (2P−Q))/6, (x ± (R−S))/2 and
(2U−V−W)/3 for permutations U,V,W of P,R,S are needed beyond the shell.
All are in the 27-vector relaxation. The proof uses the norm lower bound
2 for these vectors and works even on singular matrices.

**Budgets.** In an expression with nonnegative positive and negative parts
before cancellation, charge the smaller part in each column. Each of the
seven displayed tests has total charge ≤ 1 after clearing its denominator.
Call the first pair A, the second B and the last three D_U. The D_U charges
are min(2U,V+W). The two B charges together in a column are

    2 min(R,S) + min(z, |R−S|).

Split columns into I where 2P−Q > 3z, J where Q−2P > 3z, and L otherwise.
Write H = I ∪ J and use subscripts on sets for sums. In I the two A charges
are Q and Q+3z, in J they are 2P and 2P+3z, in L they are Q and 2P in
some order. This follows by taking the minima before cancellation. Thus

    2 Q_I + 4 P_J + 3 z_H + Q_L + 2 P_L ≤ 2.                  (17.1)

Equivalently the sum of (|2P−Q|−3z)₊ is at least 6, since Σ(2P+Q)=8.
Each sign of 2P−Q contributes at most 4, so I and J are both nonempty.
Also z_H ≤ 2/3, hence L is nonempty. Each column in L has Q ≤ 1.

**There is exactly one I column.** If there were two, J and L would be
singletons. At the J column Q ≥ 5/2 by (17.1) and Q_L ≤ 1. Say R ≥ S
there, interchanging R,S as needed. Then R ≥ 5/4, so D_S forces S ≤ 1/2.
Equality is necessary throughout, with R = 2, S = 1/2, Q_L = 1 and
Q_I = 1/2. The D_S budget is spent at J, while S_I = 1/2 and P is positive
throughout I, a contradiction. Write I = {i}. One A charge there is
Q_i+3z_i ≤ 1.

**One light column.** If L = {t}, then z_t ≥ 4/3. The A inequality charging
2P_t charges at least 2P on J, so P_i ≥ 3/2.

**Two light columns.** Here J = {j₀}. Call the larger of R,S there R,
temporarily. Put r = 2−R_{j₀}, s = S_{j₀} and h = z_H. Substitution of
Q_L = 2 + r − s − Q_i in (17.1) gives

    1 ≥ s ≥ r + Q_i + 4P_{j₀} + 2P_L + 3h.                  (17.2)

Indeed s ≤ 1 by the B sum. This proves P_i ≥ 3/2. If every z were below
1, the sum of the two deficits 1−z on L would be h. On L the B sum is at
least min(z,S) in each column, hence at least S_L − h in total since S ≤ 1
there. On J it is at least 2s. Therefore 2 ≥ 2s + 2 − s − S_i − h,
or s ≤ S_i + h. Comparison with (17.2) forces h = 0, impossible since the
two light z values would sum to 2. Thus some t in L has z_t ≥ 1.

**Labelling the other columns.** Negate x to make x_t positive. One A
inequality charges Q_t and at least Q_i. Also D_R and D_S at i force
R_i,S_i ≤ 1/2 since P_i ≥ 3/2. At t the two B charges are R_t and S_t
since z_t ≥ 1 ≥ Q_t. On the other two columns the sum of minima of R,S
is therefore at most 1−max(R_t,S_t). Each of the two rows has mass at
least 1 on those columns since Q_i+Q_t ≤ 1. Neither row can be strictly
smaller at both columns: this would force its mass there to equal 1 and
both t entries to vanish, contradicting its i entry ≤ 1/2. Label the
columns j,k with R_j ≥ S_j and S_k ≥ R_k. This proves the last inequality.

If R_j < 3/4 then S_k > 5/4 since Q_j+Q_k ≥ 3 and R_k+S_j ≤ 1.
The D_R charges at i and k therefore give R_i+R_k ≤ 1/2.
But R_j ≥ 1−R_k by Q_i+Q_t ≤ 1, and R_j ≥ 1−R_i by R_t+R_k ≤ 1.
These bounds imply R_j ≥ 3/4, a contradiction. Exchange R,S and j,k
for the other bound. ∎

**Computational consequence.** With the main entries eliminated using the
row sums, every other magnitude is ≤ 1. The three off-main P entries sum
to ≤ 1/2. The signs of x on i,j,k give six cases modulo the simultaneous
exchange of j,k and R,S. The bounds above are linear after replacing the
maximum by two inequalities. This restricts the domain for a new box proof.
Section 8 supplies the determinant estimate.

**Corollary (linear constraints on the two remaining columns).** In this
labelling

    R_k, S_j ≤ 1/2,       2R_k ≤ S_k,       2S_j ≤ R_j,
    2P_j ≤ Q_j,           2P_k ≤ Q_k,
    2R_i + 2R_k + S_j + P_j ≤ 1,      2S_i + 2S_j + R_k + P_k ≤ 1,
    Q_i + 2(P_j+P_k) + max(Q_t, 2P_t) ≤ 1.

Indeed S_k = 2−S_i−S_j−S_t ≥ 1/2+R_k by the B inequality. If R_k > 1/2
then both 2R_k and S_k+P_k exceed 1, violating D_R at k. Thus 2R_k ≤ S_k.
The symmetric statement follows by exchange. At j we have 2R_j ≥ 3/2 and
S_j+P_j ≤ 1, so the D_R charges at i,j,k are exactly 2R_i, S_j+P_j, 2R_k.
This gives the third line.

Also R_j ≥ 1−R_i+S_j by B, so Q_i+Q_j ≥ 1+S_i+2S_j.
If 2P_j > Q_j then j belongs to L since I = {i}. One A charge at j
is 2P_j and the same budget charges at least Q_i at i, impossible.
Exchange j,k for the other inequality. Both A budgets therefore charge
at least 2P on j,k. Their charges at t give the last line.

In particular the A charge at j can take the capped value Q_j only
when S_i = S_j = P_k = 0 and Q_i+Q_j = 1. The analogous cap at k
requires R_i = R_k = P_j = 0 and Q_i+Q_k = 1. Outside those explicit
boundary cases, j and k both lie in J. This locates the possible failures
of the A linearisation described in §4.

**Size of the new domain.** Compare row-simplex volumes before applying
the seven norm tests, in coordinates dropping one entry per row. The original
three sign chambers of STRATUM17_BB §1 have combined volume
(1/24 + 1/6 + 1/8)/2 = 1/6 in units of one product of four full row
simplices. The divisors account for sorting, the swap of the two equal-size
sign classes and the R,S exchange. A specified coordinate ≥ a in one row
leaves fraction (1−a/2)³ by translation and scaling. Across six new cases
the main-entry bounds alone give a ratio to the original volume of at most

    36 (1/2)³ (1/4)³ (5/8)⁶ = 140625/33554432 ≈ 0.004191.

Boundary ties have zero volume and are included in the inequalities.
This is a geometric estimate only. A node count depends on the subdivision
and pruning rules. The original three-case driver still uses its original
domain. G9 checks the seven vector memberships and the bounds on the
15/16 example in the new coordinates.

## 8. Stratum 17 excluded [P+C]

**Theorem.** Every admissible realization of stratum 17 has D > 9/10.
No maximum index condition is needed. The admissible frame below has
D = 15/16, so this does not establish the sharp constant.

Use §7 in column order t,i,j,k. Only four of its inequalities enter
the subdivision. For Y = NX/2, N = 2²³, the diagonal lower bounds
are N/2, 3N/4, 3N/8, 3N/8. Only the first row can have negative
entries. The negative positions among i,j,k have six patterns up to
the joint exchange of j,k and R,S. A zero accepts either sign.

Use the 26 numerator rows c generated by `verify/verify_stratum17.py`.
They are all rows in [−6,6]⁴ with c/6 ∈ Γ₁₇, 6 < ‖c‖₁ ≤ 12,
first nonzero entry positive, and either c₁ ≠ 0 or |Σ cᵢ| < 6.
Only necessity is used. In particular every test requires ‖cY‖₁ ≥ 6N.
Apply the mass bounds of PAIR_BOUNDS §§2–3 with budget (‖c‖₁−6)N/2
and terminal error at most 12 per column. At threshold T in hundredths,
the determinant test on interval [l,h] for det Y is

    1600 max(l,−h) > 6 T N⁴.

Indeed D = 16 |det Y|/(6 N⁴). All products are exact, with
1600·24 N⁴ < 2¹²⁷. The tests, the four initial bounds and the interval
determinant close every box at T = 90.

| Option for `python3 verify/verify_stratum17.py` | Threshold | Nodes | Log in results/ |
|---|---:|---:|---|
| default (G9) | 81/100 | 1,665,574 | stratum17.log |
| `--strong` | 9/10 | 44,174,054 | stratum17_strong.log |
| `--unlabelled` | 81/100 | 46,567,839 | stratum17_unlabelled.log |

The last replay drops §7 entirely. Negating the first row preserves
Γ₁₇, so arbitrary column permutations leave only zero, one or two
negative entries to consider. This checks the exclusion independently
of the main-coordinate argument, using the same arithmetic engine.
At the common threshold §7 reduces the node count by a factor of 28
to two significant figures.

As a negative control the driver checks the frame with rows
(8,0,0,0), (2,6,0,0), (1,0,6,1), (3,0,0,5) divided by four.
A basis consists of (x+R+S)/2, (P+R+S)/3, R, S by inclusion and
determinant. The exact short-vector check gives minimum two.
At T = 94 the box restricted to this point must remain unresolved.

**Second implementation.** PAIR_BOUNDS §3 describes it. All three rows of the table above (default,
`--strong`, `--unlabelled`) close, with node counts identical mask by mask. The control at T = 94 stays
unresolved.
This restriction is used only for the negative control. ∎
