# Track core15-17: stratum 15 (all three cases) and stratum 17

18 Dec 2026 (multi-agent theory pass; adversarially verified, see §7). The certificate scripts are in
`scripts/stratum15_bb/` (driver `run_cert.sh`); the float explorers and the stratum-17 code in `scripts/mas/core15_17/`.

## 0. Headline

**Stratum 15 is excluded [P+C]: every admissible realization has |det X| > 486/100, i.e. det Λ > 81/100 > D*.**
The proof is a certified box branch-and-bound over each of the three cases of STRATUM15 §4d (core |S₄| = 2,
X₁-axis |S₄| = 3, X₄-axis |S₄| = 1). Each case is 8-dimensional, and the float tree takes 1–3 minutes. Every
leaf is then re-checked in exact rational arithmetic, and the tiling of the domain is re-checked exactly.

| case | constraint vectors | leaves | float build | exact check | cover |
|---|---|---|---|---|---|
| core, x₂ ≥ 0 (s = +1) | 9 (norm ≤ 5/3) | 53 700 | 81 s | 0 failures (2×80 s) | True |
| core, x₂ ≤ 0 (s = −1) | 9 | 100 988 | 156 s | 0 failures (387 s) | True |
| X₁ axis | 39 (norm ≤ 2, non-automatic) | 50 503 | 68 s | 0 failures (400 s) | True |
| X₄ axis, x pattern (+++) | 39 | 29 791 | 38 s | 0 failures (299 s) | True |
| X₄ axis, x pattern (++−) | 39 | 83 293 | 182 s | 0 failures (2×480 s) | True |

This replaces all of stratum 15's Stage A (> 64 000 contact sets), B1, B2 and C, which by the stratum-11
yardstick would have been about 10⁹ nodes and thousands of CPU-hours. The cost is now about 15 CPU-minutes, exact
check included.

The same method applies verbatim to stratum 17. That case is 12-dimensional, and the Knuth estimate is a
cluster-sized job (§5).

## 1. Core case: the determinant is a 2×2 wedge [P]

Core case (STRATUM15 §4d): x = X₁ on I = {1,2}, p = P₄ on J = {3,4}, a = P₂ ≥ 0, b = P₃ ≥ 0 with coordinate
sums 2. For y, z ∈ ℝ² put y∧z = y₁z₂ − y₂z₁.

**Lemma 1.1 [P].** det X = ω_a π_b − ω_b π_a, where ω_r = x ∧ r_I and π_r = r_J ∧ p (with r_I, r_J the
restrictions of row r to I and J).

*Proof.* Laplace-expand along rows 1 and 4. Their 2×2 minors vanish unless the columns are {j, k} with j ∈ I and
k ∈ J, and then they equal ±x_j p_k. The complementary minor of rows 2 and 3 is on {j̄, k̄}, the other
column of I and of J. Collecting terms gives Σ_{j,k} ± x_j p_k (a_{j̄} b_{k̄} − b_{j̄} a_{k̄}), which is
(x∧a_I)(b_J∧p) − (x∧b_I)(a_J∧p). The global sign was checked numerically: −5.2224 at the candidate, equal to det X. ∎

At the candidate X* (544/625): ω_a = 8/25, ω_b = 46/25, π_a = 72/25, π_b = 6/25, and
|det| = 46·72/625 − 8·6/625 = 3264/625.

*Rotated coordinates [P].* On a coordinate pair, ‖(u,v)‖₁ = max(|σ|, |ρ|) with σ = u + v and ρ = u − v, and
y∧z = (ρ_y σ_z − σ_y ρ_z)/2. For the facet rows σ is the mass on the pair and |ρ| ≤ σ. So
ω_r = (ρ_x m_r − σ_x ρ_r)/2, where m_r = mass of r on I. *x discordant* (x₁x₂ < 0 ⟺ |ρ_x| = 2) gives ρ_x·ω_r ≥ m_r(2 − |σ_x|) ≥ 0, so ω_a, ω_b have the sign of
x₁ − x₂; with the domain normalization x₁ > 0 > x₂ (verifier correction: the unnormalized form below is false, e.g.
x = (−8/5, 2/5), a = (0, 1/5, 9/5, 0) gives ω_a = −8/25) this reads
ω_r ≥ m_r(1 − |σ_x|/2) ≥ 0 for both facet rows. *x concordant* (|σ_x| = 2) allows either sign. The candidate is
discordant.

**Lemma 1.2 (multilinearity) [P].** Let every frame row be an affine function of its own block of parameters
(x = (2 − s·t, t, 0, 0) on {s·t ≥ 0}; a, b, p affine in their free entries). Then det X is a multilinear
polynomial in all the parameters: of degree ≤ 1 in each one. Hence on any box its maximum and minimum are
attained at vertices.

*Proof.* det is linear in each row, and each parameter enters exactly one row, affinely. A multilinear function
restricted to a line parallel to an axis is affine. So by induction on the dimension its extrema over a box sit at
vertices. ∎

The same holds in every stratum, whenever each frame row is parametrized affinely on a face of 2C₄ (facet rows on
the simplex face, X₁ on an orthant face). The X₁-axis and X₄-axis cases are of this form, and so is stratum 17
(12 parameters).

## 2. Structure facts

**Lemma 2.1 [P] (mass of the facet rows on the pair carrying P₄).** Suppose P₂, P₃, P₄ ≥ 0 have sum 2, satisfy the
three D_r inequalities Σ_k min(P_a(k) + P_b(k), 2P_r(k)) ≤ 1, and P₄ is supported on a 2-set J. Then
P₂(J) + P₃(J) ≤ 5/2, i.e. α + β ≥ 3/2. This is sharp: x = (0,−2,0,0), a = 2e₄, b = (¾,¾,¼,¼), p = 2e₃ satisfy
all nine core constraints.

*Proof.* Write a, b, p for the rows restricted to J = {3,4}, A = a(J), B = b(J), and suppose A + B > 5/2.
WLOG p₃ ≥ 1 ≥ p₄.
* (D₄) Since 2p₃ ≥ 2 > 1, min(a₃ + b₃, 2p₃) ≤ 1 forces a₃ + b₃ ≤ 1. Then a₄ + b₄ > 3/2 > 1, so the second term is
  2p₄ and 2p₄ ≤ 1 − a₃ − b₃. In particular p₃ ≥ 3/2.
* (D₂, D₃ at coordinate 3) min(b₃ + p₃, 2a₃) ≥ min(3/2, 2a₃). It is ≤ 1, so it equals 2a₃. Likewise the D₃ term
  is 2b₃.
* WLOG a₄ ≥ b₄, so a₄ > 3/4. D₃ at coordinate 4 gives min(a₄ + p₄, 2b₄) ≤ 1 − 2b₃.
  - If 2b₄ ≤ 1 − 2b₃, then B ≤ ½ and A + B ≤ 5/2, a contradiction.
  - Otherwise a₄ + p₄ ≤ 1 − 2b₃. D₂ at coordinate 4: 2a₄ > 3/2 > 1, so b₄ + p₄ ≤ 1 − 2a₃. Adding,
    A + B ≤ 2 − a₃ − b₃ − 2p₄ ≤ 2, a contradiction. ∎

**[Num] Exact-structure MILP** (`milp15.py`, `milpsub.py`; global for linear objectives). Normalize α ≤ β (swap
X₂, X₃). Over the 9 core vectors, and identically over norm ≤ 5/3:
* α ≤ 1, using A±, D₂, D₃, α±;
* β ≥ 3/2, using D₂, D₃, D₄, α±, β±;
* α + β ≤ 3, using A±, D₃, α±;
* α + β ≥ 3/2, using D₂, D₃, D₄ (Lemma 2.1).

So one facet row lives mostly on X₁'s pair and the other mostly on P₄'s pair. Every optimum value is a simple
rational, so hand proofs in the style of COMMON_FACET §3c Step 1 should exist. They are no longer needed for
stratum 15.

## 3. Global numerics for the core case [Num]

* Exhaustive grid (`grid15.py`): (a, b) on the step-⅕ simplex grid (41 041 pairs), with (x, p) on a step-1/50 grid.
  The constraints separate: ‖cX‖ = f_c(x) + g_c(p). With all 53 vectors of norm ≤ 2 the grid minimum is exactly
  0.8704. It is the same with the 9 vectors of norm ≤ 5/3. With norm ≤ 4/3 the grid reaches 0 (degenerate).
* SLP polishing (`slp15.py`, `slp15b.py`; a trust-region LP on the sign-fixed linearization) from all 1 237
  feasible grid pairs, under 53 and under 9 vectors, plus 300 random-objective MILP vertices (`rand15.py`).
  Every run ends at ≥ 0.8704, and every minimizer has λ₁ = 2. Local minima (det Λ): 0.8704 (= 544/625, the most
  frequent), 0.875 (= 7/8), 0.9357, 0.9375, 0.944, 0.9537, 0.963, 1.0.
* So **544/625 is numerically the minimum of the core case, and the 9 vectors suffice** (A±, D₂, D₃, D₄, α±, β±).
* The candidate is a vertex of the sign-linearized polytope. In the frame labelling x → col 1, b = P₃ → col 2,
  a = P₂ → col 3, p → col 4, the 8 active forms are A₊, A₋, D₂, D₃, D₄, β₋ and the two zeros a₁ = a₄ = 0.
  The linear forms are:
  - A₊: p₃ + 2(a₄ + b₄) + 3|x₂| ≤ 2
  - A₋: p₃ + 2(a₄ + b₄) + 2(a₁ + b₁) ≤ 2
  - D₄: 2p₃ + a₄ + b₄ ≤ 1
  - D_a: 2(a₁ + a₂ + a₄) + b₃ + p₃ ≤ 1
  - D_b: a₁ + a₂ + 2(b₃ + b₄) ≤ 1
  - β₋: 4b₁ + 2a₂ + 4b₃ + p₃ + 2a₄ ≤ 4

  All six are tight at X*. This is the stratum-30 "main configuration" picture, if one wanted a hand proof.

## 4. Certified box branch-and-bound: stratum 15 excluded [P+C]

### 4.1 Domains (all normalizations by the symmetries of STRATUM15 §1)
* **core**: v = (t, a₁, a₂, a₃, b₁, b₂, b₃, p₃).
  - x = (2 − |t|, t, 0, 0), |t| ≤ 1, giving x₁ ≥ |x₂| (swap cols 1, 2 and c₁ ↦ −c₁). Two roots: t ≥ 0 and t ≤ 0.
  - a = (a₁, a₂, a₃, 2 − Σ), b likewise; p = (0, 0, p₃, 2 − p₃) with p₃ ≤ 1 (swap cols 3, 4).
  - a₁ + a₂ ≤ b₁ + b₂ (swap X₂, X₃).
  - The domain contains every |S₄| = 2 frame, and also the frames with |S₄| = 1 and supp x ⊆ {1,2}.
* **X₁ axis**: X₁ = 2e₁ (c₁ ↦ −c₁, permute columns); P₄ = (0, p₂, p₃, p₄), sorted p₂ ≥ p₃ ≥ p₄ (columns 2–4);
  a₁ ≤ b₁ (X₂ ↔ X₃); v = (a₁, a₂, a₃, b₁, b₂, b₃, p₂, p₃).
* **X₄ axis**: P₄ = 2e₄. x = σ ⊙ (u₁, u₂, 2 − u₁ − u₂, 0) with σ ∈ {(+++), (++−)}: up to permutations of columns
  1–3 and negation, these are the only sign patterns. Sorted u₁ ≥ u₂ (≥ u₃ for +++); a₁ ≤ b₁;
  v = (u₁, u₂, a₁, a₂, a₃, b₁, b₂, b₃).
* The case split |S₄| ∈ {1, 2, 3} is STRATUM15 §4d [P].
* Each normalization fixes a different component (x / column order / row order), so they can be imposed
  together. The constraint set used is a fixed list of vectors of Γ. Admissibility of the normalized frame implies
  all of them, so no invariance of the list is needed.
* Constraint vectors:
  - core: the 9 named vectors A± = (±½, ⅓, ⅓, −⅙), D₂, D₃, D₄, α± = (±½, ⅔, −⅓, ⅙), β± = (±½, −⅓, ⅔, ⅙).
    Their membership in Γ is checked against `verify_stratum15.vectors`.
  - axis cases: all 39 vectors of norm ≤ 2 not made automatic by Lemma 2.1 of STRATUM15 (c₁ = 0, |c₂ + c₃ + c₄| ≥ 1).

### 4.2 Leaf certificates (each one is a short lemma) [P]
Let B = [lo, hi] be a box, f = det X(v), and F_c(v) = ‖cX(v)‖₁ = Σ_k |L_{c,k}(v)|, with L_{c,k} affine.
* **vdet.** By Lemma 1.2, min_B f and max_B f are the vertex values. If all 2⁸ vertex values are > TH (or all are
  < −TH), then |det| > TH on B.
* **vinf.** max_B |L| = max(|L(lo-side)|, |L(hi-side)|) is exact for affine L. If Σ_k max_B |L_{c,k}| < 2 for
  some c, no point of B is admissible.
* **Relaxed polyhedron.** For v ∈ B, replace each |L_{c,k}| by s·L_{c,k} if L has constant sign s on B, and
  otherwise by its constant bound max_B |L|. This gives a linear inequality ρ_c·v ≥ 2 − κ_c that every admissible
  v ∈ B satisfies. Together with the simplex and symmetry inequalities this is Av ≤ b.
* **lpinf.** If y ≥ 0 (rational) satisfies min_B (Aᵀy)·v − y·b > 0, then Av ≤ b has no solution in B. The min of
  a linear function over a box is exact.
* **lpdet.** For any rational g, h(v) = f(v) − f(c) − g·(v − c) is multilinear. So R = max over vertices |h| bounds
  |h| on B, and f(v) ≥ f(c) + g·(v − c) − R. For y ≥ 0, min_{Av≤b, v∈B} g·v ≥ min_B (g + Aᵀy)·v − y·b. If the
  resulting bound is > TH, then det > TH on the admissible part of B. Mirror this with −g for det < −TH.
* **Cover.** The checker replays the bisection rule exactly: split the widest normalized side at its midpoint,
  lowest index on ties. It confirms that the stored leaves are exactly the leaves of that tree, so they tile the
  root box.

Phase 1 (float: numpy + HiGHS via highspy) only proposes leaves, duals y and slopes g. Phase 2 checks every
inequality above in `fractions.Fraction` with dyadic box endpoints; a float result never decides. TH = 486/100.

### 4.3 Results [P+C]
* core, s = +1: 107 399 nodes / 53 700 leaves (lpinf 46 501, lpdet 4 443, vinf 2 514, vdet 242); exact: 0 failures;
  cover True.
* core, s = −1: 201 975 nodes / 100 988 leaves (lpinf 84 710, lpdet 11 826, vinf 3 693, vdet 759); exact:
  0 failures; cover True.
* X₁ axis: 101 005 nodes / 50 503 leaves; exact 0 failures; cover True.
* X₄ axis (+++): 59 581 nodes / 29 791 leaves; exact 0 failures; cover True.
* X₄ axis (++−): 166 585 nodes / 83 293 leaves; exact 0 failures; cover True.

**Theorem 15 [P+C].** Every admissible realization of stratum 15 has |det X| > 4.86, i.e. det Λ > 0.81 > D*.
Stratum 15 is excluded.
In the core case only the 9 vectors of norm ≤ 5/3 are used.

### 4.4 Validation on known answers [Num]
* Run above the known minima, the B&B must get stuck. It does: core at TH = 5.3 (> 3264/625 = 5.2224), and
  X₄ (++−) at 5.4 (> 16/3, the 8/9 axis frame) and X₁ axis at 5.7 (> 6·0.930) all time out, the last two with
  85–90k unresolved boxes centred on frames of det ≈ 5.41 and 5.68.
* Core concordant at TH = 5.4 (below its numerical minimum 6·0.9375 = 5.625) completes.
* The candidate 544/625 lies in the domain of root s = −1 (t = −2/5) and is never cut.

### 4.5 Rerun
```
bash scripts/stratum15_bb/run_cert.sh     # everything below, output in results/stratum15_bb/
# or by hand, from results/stratum15_bb/ with S=scripts/stratum15_bb:
python3 bbcert15.py 1 build 1400; python3 bbcert15.py 1 check 0 1; python3 bbcert15.py 1 cover      # same for -1
python3 cert15axis.py x1 0 build; python3 cert15axis.py x1 0 check 0 1; python3 cert15axis.py x1 0 cover
python3 cert15axis.py x4 0 ...;   python3 cert15axis.py x4 1 ...
```
Float exploration: `bblp15.py s TH tlimit`, `bb15axis.py case 2 run tlimit pattern TH`, validation `c15_val.py`.

### 4.6 What the proof relies on (audit list)
* STRATUM15 §1 (facet; supp X₁ ∩ supp X₄ = ∅), §4d (case split) and the symmetries (c₁ ↦ −c₁, X₂ ↔ X₃,
  ambient permutations preserving the facet and S₄). All are [P] in the repository.
* The 9 / 39 vectors lie in Γ. This is checked against `verify_stratum15.vectors`, and the axis lists are generated
  from Γ's residues.
* Sanity checks inside the domains:
  - the 8/9 axis frame of STRATUM15 §3 is the point v = (⅔, ⅔, 0, 0, 2, 2, 0, 0) of the X₄ (++−) domain,
    with |det| = 16/3 and all 39 norms ≥ 2 (exact);
  - 544/625 is the point t = −2/5 of the core s = −1 domain.
* Not used: local optimality, max-det frame, any vector of norm > 2.

## 5. Stratum 17 by the same method

Γ₁₇ = ℤ⁴ + ℤ(0,⅓,⅓,⅓) + ℤ(½,0,½,½) (`data/strata.json` id 17, residues/6). Up to norm 3/2 there are 11
non-automatic vectors, and 27 up to norm 2.

Domain: X₁ = σ ⊙ u with σ ∈ {(++++), (+++−), (++−−)}. Up to S₄ on columns and X₁ ↦ −X₁ these are all the
patterns. Sorting gives:
* u₁ ≥ u₂ ≥ u₃ ≥ u₄ for (++++);
* u₁ ≥ u₂ ≥ u₃ for (+++−);
* u₁ ≥ u₂, u₃ ≥ u₄ and u₁ + u₂ ≥ u₃ + u₄ for (++−−).

Add X₃(1) ≤ X₄(1) (frame swap of rows 3 and 4). This gives 12 parameters, and det is multilinear (Lemma 1.2). Code:
`bb17.py pattern bound knuth|run`.

Knuth estimates (11 vectors, 200 probes; heavy-tailed):
* pattern (++++): mean 2.8·10⁶ nodes, median 2.7·10⁵;
* pattern (+++−): mean 1.4·10⁷ nodes, median 2.7·10⁵.

At about 300–600 nodes/s per core (4 096 vertices plus one LP per node) that is roughly 1–15 CPU-hours per pattern,
so cluster-sized but small: 3 patterns as a job array, plus the exact check. With 27 vectors: §5.1.
The margin is larger than in stratum 15: the best frame known has det ≈ 0.945, so |det X| ≈ 5.67 against 4.86. *(Correction, STRATEGY_REVIEW §1.2: descent with 41 vectors of norm ≤ 2 finds relaxed det 15/16 = 0.9375, attained by an exact admissible lattice; the margin is 15.7 %.)*

*Pilot, 19 Dec 2026: `docs/STRATUM17_BB.md` (driver `scripts/stratum17_bb/s17.py`). The Knuth figures below are
too low: a sweep over 192 sub-boxes gives 6.4·10⁷ nodes, and the real trees ran 1–2.5× over their Knuth means.*

### 5.1 Measurements (27 vectors of norm ≤ 2; 150 Knuth probes each; heavy-tailed)
| pattern | mean | median | max probe |
|---|---|---|---|
| (++++) | 2.7·10⁶ | 3.9·10⁵ | 7.6·10⁷ |
| (+++−) | 4.3·10⁶ | 1.9·10⁵ | 1.4·10⁸ |
| (++−−) | 8.8·10⁶ | 1.8·10⁵ | 6.0·10⁸ |

* The 27 vectors prune better than the 11 (pattern (+++−): 1.4·10⁷ with 11).
* Measured rate: 81 695 nodes in 330 s with the machine at load ≈ 22 on 4 cores, so ≳ 250 nodes/s per process.
  The first 8·10⁴ nodes were all infeasibility prunes.
* Total ≈ 1.6·10⁷ nodes ≈ 15–20 CPU-hours (Knuth, uncertain by a factor ~3). As a job array (split the root
  into 2⁶ sub-boxes per pattern) it is a few wall-clock hours on Pavlo's cluster.
* The exact replay costs about 3× the float build per leaf (the lpdet leaves dominate: 4 096 exact vertex dets
  each). Replace the vertex R with the row-expansion bound of §6 to make it cheap.
* Recommendation: run it. It would settle stratum 17 without Stage A / B1 (no Knuth estimate exists for that route).

### 5.2 What transfers from stratum 15 to 17 (structural, [P])
* Both strata share the order-3 part (0,⅓,⅓,⅓). So rows 2–4 lie on the facet σ = (1,1,1,1), and the three
  facet-row vectors D_r of norm 4/3 (Σ_k min(P_a + P_b, 2P_r) ≤ 1) are present in both.
* Lemma 2.1 (mass ≤ 5/2 on a pair carrying a row) holds verbatim in 17 whenever one facet row is supported on two
  coordinates. It uses only the D_r.
* Stratum 17 has no disjoint pair, since its order-2 vector (½,0,½,½) has norm 3/2, not 1. So the wedge
  factorization (Lemma 1.1) does not transfer. Lemma 1.2 (multilinearity) and the whole certified B&B do.

## 6. Lessons for C_n, n ≥ 5 (understanding)
1. **Multilinear structure.**
   - Once the sign pattern (face of the ℓ¹ sphere) of each frame row is fixed, the frame is a product of simplices.
     det X is multilinear in the face coordinates, and ‖cX‖₁ is piecewise affine in them.
   - So for any n, the exact range of det over a parameter box is its vertex range. Admissibility relaxes per box
     to linear inequalities, by sign-fixing the coordinates of cX that keep a constant sign.
   - The tangent-plane remainder of a multilinear function is again multilinear, which gives an exact remainder
     bound.
   - For stratum 15 this turns a > 64 000-contact-set enumeration into about 3·10⁵ boxes.
2. **Scaling.** Vertex enumeration costs 2^{dim} = 2^{n(n−1)} (n = 5: 2²⁰). The remedy is the row expansion:
   - det(X_c + H) = Σ_{S ⊆ rows} det(X_c with rows in S replaced by H_r). The remainder after first order is the
     sum over |S| ≥ 2: 2ⁿ − n − 1 terms.
   - Each term is bounded by a Hadamard-type product of row perturbation sizes.
   - This is polynomial per box in the number of parameters and exponential only in n. Not yet implemented.
3. **Which vectors matter.**
   - In the core of stratum 15, exactly the vectors of norm ≤ 5/3 that couple X₁ with the facet rows are needed
     (norm ≤ 4/3 collapses to det 0). The facet rows alone are constrained only by the D_r (STRATUM15 §2b).
   - Expect the same in dimension n: the shell forces a facet, the norm 1 + 1/(p/2) layer couples, and the next
     layer is needed to stop degeneration.
4. **Disjoint supports factor the determinant.**
   - If two frame rows have complementary supports of sizes k and n − k, Laplace expansion along them makes det a
     sum of products of k×k and (n − k)×(n − k) minors.
   - For k = 2 it is a 2×2 wedge of 2-vectors ω, π (Lemma 1.1). On a coordinate pair the ℓ¹ norm is a rotated
     ℓ∞ norm.
   - In higher dimensions this should cut the "pair lemma" strata (1, 8, 9, 10, 15 here) to block problems.
5. **Margins.**
   - Stratum 15: core min 0.8704 (7.7 % over D*), X₄ axis 8/9, X₁ axis ≈ 0.93. Stratum 17: ≈ 0.945.
   - Box B&B cost grows roughly like margin^(−dim); at a 7.7 % margin in 8 dimensions it is 10⁵ boxes.
   - For n = 5 one should first find the per-stratum relaxed minimum numerically (grid + SLP + random MILP
     vertices, §3). Only strata with a margin of more than about 5 % are candidates for this route.

## 7. Adversarial verification (18 Dec 2026)

An independent verifier agent tried to refute every claim above, with its own code (paths below are the
original scratch locations; the scripts that matter were copied to `scripts/mas/` and `scripts/stratum15_bb/`).
Where it disagrees, its correction is authoritative and has been applied in the text where marked.

**Overall.** Theorem 15 survived every attack: all 318 275 leaves pass an independent exact re-check. Stratum 15 can be recorded as excluded [P+C], conditional only on the STRATUM15 §1/§4d set-up, which is [P] in the repo. I re-derived that set-up and found no hole.

What I checked independently (own code in scratch:adv1517/, summary in scratch:adv-core15-17.md):
- **Gamma and vectors.** I rebuilt Gamma from data/strata.json id 15 with the relabelling (3,1,2,4)->(1,2,3,4). It matches. All 9 core vectors and all 39 axis vectors lie in Gamma. Dropping vectors is only a relaxation, so a smaller list is always sound.
- **Exact re-check of every leaf.** I wrote my own X(v) parametrizations from the stated domains, my own Bareiss determinant, my own sign-fixed relaxation rows and my own normalization inequalities. Leaf certificates were re-checked in Fractions for ALL leaves of all 5 cases: core+ 53 700, core- 100 988, X1 axis 50 503, X4(+++) 29 791, X4(++-) 83 293. Result: 0 failures.
- **Cover.** An independent bisection replay plus an exact volume sum confirms that the leaves tile each root box, for all 5 cases.
- **Negative control.** The two leaves containing the 544/625 candidate pass at TH = 4.86 and fail at TH = 5.3 (5.3 > 3264/625).
- **Certificate logic.** The derivations of vdet, vinf, lpinf and lpdet are correct. Any y >= 0 combination of valid rows is a valid proof, so a misaligned dual vector can only cause failures, never false passes.
- **Domains.** Every normalization comes from a symmetry of Gamma (c1 -> -c1, c2 <-> c3, column permutations preserving the facet and S4), and the three normalizations of each case are compatible. The root boxes contain the domains, and the case split |S4| = 1, 2, 3 is exhaustive.

Only defect found: the last sentence of Lemma 1.1 is false without the domain normalization.

Stratum 17 remains an estimate only. Its Knuth numbers are heavy-tailed: a single probe reached 6e8. It assumes, but nobody has checked, that the 27-vector relaxed minimum in that 12-dimensional domain is above 4.86.

Savings:
- **Stratum 15: sound.** It is removed (13 -> 12 strata remaining) at about 1 CPU-hour of float plus exact work. No leaf, case or lattice was silently dropped.
- **Stratum 17: unproven.** The about 1.6e7 nodes are an uncertain forecast, not a result.

Before recording in STATUS: port bbcert15.py / cert15axis.py / bbcertgen.py, plus my indep.py as a second checker, into verify/ as a gate. Fix the statement of Lemma 1.1.

* **VERIFIED** — Theorem 15 [P+C]: every admissible realization of stratum 15 has |det X| > 486/100, so det Lambda > 81/100 > D*.
  - *Reason:* **Set-up.** I re-checked the set-up from STRATUM15 §1:
- Gamma matches data/strata.json id 15 after relabelling.
- The shell vector (0,1/3,1/3,1/3) forces rows 2-4 onto one facet.
- (1/2,0,0,±1/2) forces supp X1 ∩ supp X4 = ∅, so |S4| ∈ {1,2,3} is exhaustive.
- c1 -> -c1 and c2 <-> c3 preserve Gamma. The column permutations used keep the facet and S4.
- The normalizations of each case are compatible: core x1 >= |x2|, p3 <= 1, a1+a2 <= b1+b2; X1 axis X1 = 2e1, p sorted, a1 <= b1; X4 axis patterns +++ and ++- sorted, a1 <= b1.
- The root boxes contain the domains.

**Certificates.** The derivations of vdet, vinf, lpinf and lpdet are correct:
- a multilinear function attains its extremes at box vertices;
- the sign-fixed relaxation is valid;
- a y >= 0 combination of valid inequalities gives a valid lower bound.

**Independent exact replay** (adv1517/indep.py: own X(v), own Bareiss det, own rows, own Gamma membership test):
- every one of the 318 275 leaves passes, 0 failures;
- an independent cover replay plus an exact volume sum gives True for all 5 roots;
- negative control: the leaves containing 544/625 pass at TH = 4.86 and fail at TH = 5.3.

**Notes.**
- The core code's det_exact is -det X (wedge order). This is harmless for |det|.
- The proof uses only the shell vectors (for the structure) and the listed vectors. It uses no optimality.

**Rerun:** `cd adv1517; python3 indep.py {core1|core-1|x1|x40|x41} 0` (cover); `python3 indep.py CASE -2 {0|1}` (all leaves, two halves).
  - *Fix:* Before STATUS records it: add a verify/ gate that replays the certificates. Ideally include the independent checker adv1517/indep.py, since its exact check of all leaves takes about 5 CPU-minutes per case.
* **REFUTED** — Lemma 1.1 (core-case determinant): det X = ω_a π_b − ω_b π_a; rotated form ω_r = (ρ_x m_r − σ_x ρ_r)/2; if x is discordant (x1 x2 < 0) then ω_a, ω_b >= 0.
  - *Reason:* **Correct parts.**
- The determinant identity is correct. I checked it symbolically in sympy (adv1517/sym.py): det X = ω_a π_b − ω_b π_a identically.
- The rotated formula and ‖(u,v)‖₁ = max(|σ|, |ρ|) are correct.

**False part.** The last sentence fails without a normalization.
- Counterexample: x = (−8/5, 2/5) (discordant, ρ_x = −2) with a = (0, 1/5, 9/5, 0). Then ω_a = x1 a2 − x2 a1 = −8/25 < 0.
- In general a discordant x gives ρ_x ω_r >= m_r(2 − |σ_x|) >= 0. So ω_a and ω_b have the sign of x1 − x2.
- They are >= 0 only when x1 > 0 > x2. That case is the domain normalization x1 >= |x2|, which is used at the candidate.

Theorem 15 does not depend on this sentence.
  - *Fix:* Restate the last sentence: "If x is discordant, then ρ_x·ω_r >= m_r(2 − |σ_x|) >= 0 for r = a, b. In particular ω_a, ω_b >= 0 when x1 > 0 > x2." The determinant identity and the rotated formula stand as [P].
* **VERIFIED** — Lemma 2.1: if P2, P3, P4 >= 0 with sum 2 satisfy the three D_r inequalities and P4 is supported on a 2-set J, then P2(J) + P3(J) <= 5/2; sharp at x = (0,−2,0,0), a = 2e4, b = (3/4,3/4,1/4,1/4), p = 2e3.
  - *Reason:* **The D_r form.** 3D_rX = P_a + P_b − 2P_r. Its ℓ1 norm must be >= 6, and the total mass is 8, so Σ min <= 1.

**Each proof step checks:**
- D4 at coordinate 3 forces a3 + b3 <= 1, then 2p4 <= 1 − a3 − b3, so p3 >= 3/2.
- D2 and D3 at coordinate 3 must equal 2a3 and 2b3.
- WLOG a4 >= b4 (D2 and D3 are symmetric in a, b).
- Branch 2b4 <= 1 − 2b3 gives B <= 1/2. The other branch, added to D2 at coordinate 4, gives A + B <= 2.

**Sharpness.** In exact arithmetic (adv1517/l21.py) the example satisfies all 9 core vectors, with norms 2, 5/2, 5/2, 2, 5/2, 3, 5/2, 2, 3, and A + B = 5/2.
* **VERIFIED** — [Num] Exact-structure MILP under the 9 core vectors with α <= β: α <= 1, β >= 3/2, 3/2 <= α + β <= 3, with the listed minimal subsets.
  - *Reason:* I wrote my own scipy MILP (adv1517/mymilp.py), with big-M sign binaries per coordinate per vector, over both roots t >= 0 and t <= 0. It reproduces:
- max α = 1;
- min β = 3/2;
- max α + β = 3;
- min α + β = 3/2.

The minimal subsets were not re-derived. The tag [Num] is correct: float MILP, no certificate.
  - *Fix:* Keep it as [Num]. The item α + β >= 3/2 is already [P] (Lemma 2.1).
* **UNCLEAR** — [Num] 544/625 is the global minimum of det Lambda in the core case; the 9 vectors of norm <= 5/3 reach it; with norm <= 4/3 alone the relaxed minimum is 0.
  - *Reason:* This is numerical evidence only, and I cannot settle it.
- My independent penalty Nelder-Mead search (800 random starts under the 9 vectors, adv1517/ls9.py) found nothing below it: best 0.8806 >= 0.8704.
- The certified bound is > 0.81 only, so this is not a proof of the minimum.
- I did not rerun the norm <= 4/3 collapse.

The tag [Num] is appropriate.
  - *Fix:* Keep [Num]. To certify the sharp value, run the same certified B&B at a threshold just below 3264/625, excluding a small box around X*, and combine it with STRATUM15 Prop 4.1.
* **UNCLEAR** — [Num] Stratum 17 by the same certified B&B: 12 parameters, 3 sign patterns, 27 non-automatic vectors; Knuth estimate about 1.6e7 nodes, about 15-20 CPU-hours.
  - *Reason:* **What checks out.**
- The domain set-up looks right. Gamma_17 matches strata.json. c1 -> -c1 and c3 <-> c4 preserve Gamma_17. The patterns ++++, +++-, ++-- cover all cases up to S4 and negation. The sorting, u1+u2 >= u3+u4 and X3(1) <= X4(1) are compatible.
- Dropping the automatic vectors is a sound relaxation.

**What is unsupported.**
- *Termination is not established.* The run ends only if the relaxed minimum of |det X| under these 27 vectors, on this domain, is > 4.86. Only random-start numerics support that: COMMON_FACET reports a relaxed 0.958 with 16 vectors and 0.945 with 45.
- *The node count is unreliable.* The Knuth estimates are heavy-tailed: one probe reached 6.0e8 and another 1.3e9 with 11 vectors. The 150-probe means are not reliable; a factor of about 3 is optimistic.
- *The time is uncalibrated.* The measured run of 81 695 nodes made no det-based prunes at all (lpdet = vdet = 0), so the rate on the deeper det-pruned part of the tree is unknown. The exact replay cost (4 096 vertex dets per lpdet leaf) is not measured.
  - *Fix:* State it as a [Num] forecast. Before the cluster run:
- certify termination plausibility with a relaxed-minimum search under exactly the 27 vectors on the 12-dimensional domain;
- run a pilot sub-box to completion to calibrate nodes and rate;
- reuse the generic exact checker plus an independent replay, as was done for stratum 15.
* **VERIFIED** — Transfer principle [P]: with each frame row's face fixed, det is multilinear in face coordinates, ‖cX‖₁ is piecewise affine, the tangent-plane remainder is multilinear, so the box/LP certificates work for any n; the r…
  - *Reason:* The arguments are correct:
- det is linear in each row, and each row is affine in its own face coordinates.
- f − f(c) − g·(v − c) is multilinear, so its absolute value is maximized at a vertex.
- The row expansion follows from multilinearity in rows.
- Each term is bounded by a product of Euclidean row norms (Hadamard).
- The count of terms with |S| >= 2 is 2^n − n − 1.

Caveat: this is a method statement. Its cost in n >= 5 (row-face enumeration, the margin needed) is unproven, and the scalable remainder bound is not implemented.
  - *Fix:* Optional: say explicitly that the rows outside the facet need an enumeration of sign patterns, modulo the symmetries of Gamma, as in stratum 15's 2 and stratum 17's 3 patterns.
