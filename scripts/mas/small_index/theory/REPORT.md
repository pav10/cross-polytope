# Small-index lemma: theory track (28 Dec 2026)

Directory `scripts/mas/small_index/theory/`. Conventions as in STATUS §0, with 4 replaced by n:
* Λ = ℤⁿY admissible (‖v‖₁ ≥ 2 on Λ∖0, λ₁ = 2), Min(Λ) its minimal vectors, "pairs" = minimal pairs;
* X a max-det frame, Γ = ΛX⁻¹ ⊇ ℤⁿ, p = [Γ : ℤⁿ].

Tags:
* [P] proved here;
* [P+C] proved with an exact computation (rerun command given);
* [Num] numerical evidence only; [Conj] open;
* [Cite] literature, with (u) when not checked against the source.

Every [P+C] accept/reject decision below was made in exact rational arithmetic (`fractions`, sympy rationals,
`cp4.exact`, `cp4.lattice.exact_short_vectors` with the rigorous coefficient box). Floats were used only to search
(MILP, LP, sampling, descent, Newton) or to choose a rational centre point.

## 0. Summary (read this)

1. **The conjecture as a statement about local minima is FALSE in n = 5** [P+C]. Two strict local minima of det
   among admissible lattices in ℝ⁵ have max-det index **p = 6**:
   * det = 0.4062324340702093972144916… (22 pairs, contact rank 22, unique max-det frame, stratum 37);
   * det = 0.4123739865423532324768533… (23 pairs, contact rank 22, unique max-det frame, stratum 39).

   They are 4.0 % and 5.6 % above the Cools–Govaert bound 781/2000. Each comes with an exact second-order
   certificate (`cert_n5_p6.py 26` and `cert_n5_p6.py 1`, §5).
   * Hence SI_loc(5, c) needs c ≥ 6.
   * A threshold form SI_thr(5, 4, T) can only hold for T < 0.40623244.
   * The useful form, SI_crit(5, 4) ("the critical lattice has p ≤ 4", which cuts 913 → 22 strata), is still open.
     But it cannot be proved by local first- or second-order reasoning. Any proof must use the determinant level
     globally, with a margin of at most 4 %.
2. **No dimension-free small-index lemma exists** [P + Cite]. New Theorem CB (§2): every local minimum satisfies
   p(Λ)·det Λ ≥ √(n!)·(2/n)ⁿ. With Minkowski–Hlawka, every critical lattice has
   p ≥ 2ζ(n)(n!)^{3/2}/(2n)ⁿ. This is > 4 for n ≥ 73 and tends to ∞ super-exponentially.
3. **No first-order argument can prove p ≤ 4 in n = 4** [P+C].
   * The axis lattice 2Γ₁₈ (det 8/9, p = 18 = p_max(4)) satisfies perfection (THEORY Thm 5.1) and eutaxy (Thm 5.2)
     for every one of its 65 536 facet choices.
   * Yet it is not a local minimum: an exact second-order deformation lowers det to 0.885263… < 8/9.
   * So routes (a) eutaxy in frame coordinates, (b) the hull volume and (c) Δ-modular counting, which use only
     first-order data and the max-det frame, cannot work. In n = 4 they can give at best p ≤ 18.
4. **p is an invariant of Λ** [P] (Lemma 1.1). It is the largest |n-minor| of the contact vectors in any basis.
   So "some max-det frame" and "every max-det frame" are the same statement. Exact data [P+C], all with p ≤ 4:

   | lattice | p | max-det frames | stratum |
   |---|---|---|---|
   | 38/27 (n = 3) | 2 | 1 | — |
   | Λ_ζ | 4 | 1 | 11 |
   | circulant 781/2000 | 3 | 90 | 7 (all 90) |
   | hd_best5 near-contacts | 4 | 11 | 17, 18, 20 |

   The exact hd_best5_exact.json lattice has only **one** minimal pair: the rounding destroyed its contacts.
5. **n = 3 is vacuous** (p_max(3) = 4) [P+C]. In n = 4, SI_loc(4, 4) is open:
   * all 39 axis lattices are certified non-minima [P+C];
   * descent from 74 random starts (47 of them in strata with p ≥ 5) ends only at points with p ≤ 4 [Num]. All 68
     end points with ≥ 10 pairs have p ∈ {2, 3, 4}.
6. **Practical conclusion for the n = 5 programme.** The small-index lemma is not a cheap uniform tool in n = 5:
   * strata 37 and 39 (p = 6) contain strict local minima only 4–6 % above the target;
   * a stratum exclusion there needs a realization-wide bound sharp to about 4 %.

   Recommendation: do not invest in a general proof of SI for n = 5. Treat p = 5, 6 strata like any other strata.
   Use Theorem CB-type inequalities only as asymptotic statements. §7 lists precisely stated open items.

## 1. Statement of the conjecture

Definitions (dimension-free):
* Λ is a **local minimum** if a neighbourhood N of a basis Y has det Λ′ ≥ det Λ for every admissible Λ′ = ℤⁿY′
  with Y′ ∈ N. It is **strict** if moreover det Λ′ > det Λ for every such Λ′ ≠ Λ. A **critical lattice** is a global
  minimum.
* For Λ with spanning Min(Λ) (local minima have this property; THEORY Thm 4.2, whose proof is dimension-free):
  **p(Λ) := max{|det(v₁..vₙ)| : vᵢ ∈ Min(Λ)} / det Λ.**

**Lemma 1.1 [P].** p(Λ) is a positive integer, equal to [Λ : ℤⁿX] for every max-det frame X, and equal to
max |det Q_T| over the integer coefficient matrices Q_T of n minimal vectors in any basis of Λ.
*Proof.* det V_T = det Q_T · det Y, and the maximum is attained exactly at the max-det frames. ∎

Only the *stratum* (the class of Γ) depends on the choice of max-det frame. The circulant's 90 frames all lie in one
stratum; the hd_best5 near-optimum's 11 frames lie in three.

Formulations (c a constant, T a determinant threshold):
* **SI_loc(n, c):** every local minimum has p ≤ c.
* **SI_crit(n, c):** every critical lattice has p ≤ c.
* **SI_thr(n, c, T):** every admissible Λ with spanning Min(Λ) and p(Λ) > c has det Λ > T.

SI_loc ⇒ SI_crit, and SI_thr(n, c, T) with T ≥ D_n ⇒ SI_crit(n, c). The pipeline needs SI_crit. The only
realistic route to SI_crit is SI_thr(5, 4, 781/2000), a realization-wide statement on the 891 strata with p ≥ 5.

Status:

| n | SI_loc | SI_crit | note |
|---|---|---|---|
| 3 | true for c = 4, trivially [P+C] (p_max = 4) | p = 2 for Minkowski's lattice [P+C] | uniqueness of the n = 3 critical lattice: [Cite] Minkowski 1904 (u) |
| 4 | **open** for c = 4; evidence §6 | c = 4 follows from Theorem Z (FINAL_CELLS) | not an independent route |
| 5 | **false for c = 4, 5** [P+C] (§5) | open | margin to the p = 6 minima: 4.0 % |
| ≥ 73 | false | false for c = 4 [P + Cite] (§2) | any fixed c fails for large n |

## 2. Theorem CB: a lower bound for p at a local minimum; asymptotic failure

**Theorem CB [P].** Let Λ ⊂ ℝⁿ be a local minimum of det among admissible lattices. Put
M = p(Λ)·det Λ = max |det V_T| over n-sets T of minimal vectors. Then

    M ≥ √(n!)·(2/n)ⁿ,   i.e.   p(Λ) ≥ √(n!)·(2/n)ⁿ / det Λ.

*Proof.* Fix supporting facets σ_q ∈ {±1}ⁿ (σ_q·v_q = 2). By THEORY Thm 5.2 (dimension-free),
Σ_q λ_q σ_qᵀv_q = Iₙ with λ ≥ 0 and Σλ_q = n/2. Let A have rows σ_q, B rows v_q, D = diag(λ), so AᵀDB = I.
Put A′ = D^{1/2}A and B′ = D^{1/2}B. Cauchy–Binet and Cauchy–Schwarz give

    1 = det(A′ᵀB′) = Σ_T det A′_T det B′_T ≤ (det A′ᵀA′)^{1/2} (det B′ᵀB′)^{1/2}.

* A′ᵀA′ = Σλ_qσ_qσ_qᵀ is positive semidefinite with every diagonal entry Σλ_q = n/2, so by Hadamard
  det A′ᵀA′ ≤ (n/2)ⁿ.
* det B′ᵀB′ = Σ_T (∏_{q∈T}λ_q) det(V_T)² ≤ M²·e_n(λ) ≤ M²(n/2)ⁿ/n!.

So 1 ≤ M(n/2)ⁿ/√(n!). ∎

**Corollary CB [P + Cite].** D_n = 2ⁿ/(n!·δ_L(C_n)). By Minkowski–Hlawka, δ_L(K) ≥ ζ(n)/2^{n−1} for centrally
symmetric convex K [Cite: Minkowski–Hlawka; Gruber–Lekkerkerker, *Geometry of Numbers*]. So every critical lattice has

    p_crit(n) ≥ (n!)^{3/2}·δ_L(C_n)/nⁿ ≥ f(n) := 2ζ(n)(n!)^{3/2}/(2n)ⁿ,
    log f(n) = ½ n log n − n(log 2 + 3/2) + O(log n).

`python3 asymptotic.py` (mpmath, 50 digits) gives:
* f(n) > 1 from n = 70, > 4 from **n = 73**, > 64 from n = 78, > 10⁶ from n = 96;
* with Ball's δ_L ≥ 2(n−1)ζ(n)/2ⁿ [Cite (u): K. Ball, IMRN 1992] the thresholds are 59, 63, 69 and 88.

So **SI_crit(n, 4) is false for every n ≥ 73**, and no constant works in all dimensions.

Small n:
* The bound is useless here: it evaluates to 0.516 (38/27), 0.379 (ζ) and 0.287 (circulant).
* It is consistent with p ≤ 2ⁿ/D_n = n!·δ_L, since √(n!) ≤ nⁿ.

Euclidean analogy: an orthogonal frame of minimal vectors of E₈ has index 16 = γ₈⁴, the maximum. So "optimal ⇒
small index" is not a principle of extremal lattices.

**Remark (route (a) gives only lower bounds) [P].** In frame coordinates the eutaxy identity reads
X⁻¹ = Σλ_q σ_qᵀc_q with c_q in the Cramer box. Hence every entry satisfies |(X⁻¹)_{ij}| ≤ Σλ = n/2. Cauchy–Binet
and Hadamard bound |det(Σλσᵀc)| from *above*, i.e. |det X| = p·det Λ from *below*. An upper bound on p needs a
*lower* bound on |det Σλσᵀc|, and first-order data cannot supply one: at 2Γ₁₈, X⁻¹ = I/2 (§4).

## 3. Exact data on known lattices [P+C]

`python3 frames.py` writes `frames_out.json`. It needs s3/s4/s5.json from `python3 strata_n.py n Pmax sN.json`, a copy
of higher_dim's script; n = 5 takes ≈ 100 s. Minors are exact integers. Strata ids use strata_n's canonical form; the
n = 4 ids coincide with data/strata.json (ζ → 11, as in STATUS §1.7).

| lattice | n | pairs | p | # max-det frames | strata of the frames | minor distribution |
|---|---|---|---|---|---|---|
| circ(3,−2,1), det 38/27 | 3 | 7 | 2 | 1 | {2} | 0:6, 1:28, 2:1 |
| Λ_ζ (data/zeta.json) | 4 | 15 | 4 | 1 | {11} | 0:420, 1:831, 2:104, 3:9, 4:1 |
| circ(−1,−4,4,5,6), 781/2000 | 5 | 25 | 3 | 90 | {7: 90} | 0:23 997, 1:25 872, 2:3 171, 3:90 |
| hd_best5_exact, exact minimal set | 5 | 1 | — | — | — | min = 2000071/10⁶ |
| hd_best5_exact, near-contacts (rel. 2·10⁻⁴) | 5 | 23 | 4 | 11 | {17: 2, 18: 7, 20: 2} | 0:15 209, 1:16 103, 2:2 165, 3:161, 4:11 |
| new p = 6 minimum A (§5) | 5 | 22 | 6 | 1 | {37} | 0:11 704, 1:12 836, 2:1 657, 3:105, 4:30, 5:1, 6:1 |
| new p = 6 minimum B (§5) | 5 | 23 | 6 | 1 | {39} | 0:14 087, 1:16 162, 2:2 955, 3:343, 4:91, 5:10, 6:1 |

In the hd_best5 near-contact row the arithmetic is exact on the integer vectors, but the choice of those vectors is
a float decision.

## 4. Axis lattices and the first-order obstruction [P+C]

For a stratum Γ the axis lattice 2Γ is admissible, with det 2ⁿ/p and max-det index p: every contact has ℓ¹ norm 2,
so |det| ≤ 2ⁿ.

`localmin.py` provides two tools.
* A float MILP for a first-order descent direction over the non-convex first-order cone
  {φ_q(H) ≥ 0}, φ_q(H) = Σ_{v_j≠0} sgn(v_j)(qH)_j + Σ_{v_j=0}|(qH)_j|, with one binary per zero coordinate.
* An exact certificate: a rational Y + tH that is admissible with smaller |det|.

Results:
* **n = 3 and n = 4** (`python3 axis_test.py 3`, `python3 axis_test.py 4`; seconds): all 6 and 35 of the 39 axis
  lattices are certified non-minima. The other four are first-order stationary: strata 34 (D₄⁺, 20 pairs), 36 and 37
  (p = 16), and 38 (p = 18).
* `python3 second_order.py 4 S 6` for S = 34, 36, 37: second-order search on the critical cone, exact certificates.
  **Strata 34, 36 and 37 are not local minima.** For D₄⁺ the certificate is t = 1/4, det 0.98269 < 1.
* `python3 second_order_axis18.py`: **2Γ₁₈ is not a local minimum.** At t = 1/16 the lattice is admissible
  (λ₁ = 2 exactly) with det = 1069227172700567143151860998041/1207807321971160226473810329600 = 0.885263… < 8/9.
* `python3 first_order_axis18.py` (≈ 1 min): **2Γ₁₈ satisfies both first-order necessary conditions for all 65 536
  facet choices.**
  * Eutaxy: g = Σ ¼·ℓ_q over the 8 contacts without zero coordinates, whose functionals do not depend on σ;
    Σλ = 2 = n/2.
  * Perfection: E_σ ∩ Y·Sym₄ = 0, i.e. the 16 × 10 matrix has rank 10. Rank modulo 2⁶¹−1 is a lower bound for the
    rank over ℚ, and every choice reached 10.
  * `python3 vertex_cert.py axis4_18 2`: at every nonsingular choice the multipliers are exactly 0 on the 8
    zero-coordinate contacts (the 4 frame rows 2eᵢ and 4 one-zero contacts); 41 512 choices are singular. Its strictly
    eutactic part has maximal minor 2, against p = 18.
* **n = 5** (`axis_test.py 5 5 10`, then `recert_n5.py`; all 891 strata with p ≥ 5):
  * 489 strata have an exact non-minimality certificate;
  * 348 more have fewer than 15 pairs, so they are not local minima by Thm 5.1, which needs |S| ≥ n(n+1)/2 = 15 [P];
  * `recert_n5.py` re-certifies 53 of the 54 strata with ≥ 15 pairs (after the sign fix of §8);
  * stratum 890 (p = 48, det 2/3, 30 pairs) is first-order stationary and no second-order descent was found
    (10 facet choices, 2·10⁵ samples) [Num]: undecided.
  * So **890 of the 891 n = 5 axis lattices with p ≥ 5 are not local minima** [P+C / P].

**Consequence (first-order obstruction).** Suppose an argument uses only (i) the max-det frame structure (Cramer box,
minors ≤ 1, Γ ∩ {‖c‖₁ < 1} = 0), (ii) perfection and (iii) eutaxy, for every facet choice. It cannot prove
p ≤ 17 in n = 4. The three routes fail concretely at 2Γ₁₈:
* route (a): X⁻¹ = I/2;
* route (b): conv(±S) is the cross-polytope (all frame-coordinate contacts have ℓ¹ norm 1), so Cor A.2 gives only
  p ≤ 24;
* route (c): |S| = 16 ≥ 10 with Δ = 18.

The descent at 2Γ₁₈ is one-sided: it releases the zero-multiplier contacts. **The two-sided second-order test
(RANK_ONE Lemma 6, THEORY_REVIEW §5) is vacuous there**, since E_σ = 0 at every nonsingular choice. This matters for
the per-leaf certificate track: the second-order test should be applied on the critical cone
{ℓ_q = 0 if λ_q > 0, φ_q ≥ 0 if λ_q = 0}, not only on the two-sided tangent space.

## 5. Strict local minima with p = 6 in ℝ⁵ [P+C]

Both lattices were found by descent (`explore.py 5 1500 7`, records 26 and 1 of `explore_n5_s7.jsonl`) and then
certified exactly: `python3 cert_n5_p6.py 26` and `python3 cert_n5_p6.py 1` (≈ 2 min each; logs
`cert_n5_rec26.log`, `cert_n5_p6.log`; data `cert_n5_rec26.json`, `cert_n5_rec1.json`). Neither has a contact with a
zero coordinate, so near the lattice the admissible set is one polyhedron
P = {Y : s_q·(qY) ≥ 2}, with A = {s_q·(qY) = 2} affine of dimension 25 − rank = 3. The certificate checks:
1. **Isolated minimum on A.** Let f = |det| on A, a quintic with rational coefficients, and a_r a 50-digit rational
   point.
   * H_r − I/10 is positive definite (exact leading minors).
   * A coefficient bound K on the third derivatives gives ‖Hess f − H_r‖_F ≤ Kρ ≤ 1/20 on B(a_r, ρ), ρ = 10⁻³⁰.
   * |∇f(a_r)| < ρ/20.

   So f is strongly convex on B and has a unique critical point a*, a strict minimum of f|_A with Hessian ≻ I/20.
2. **Admissibility.**
   * At Y_r exactly 22 (resp. 23) pairs have norm ≤ 201/100. All have norm exactly 2, with the recorded signs, and
     min |coordinate| is 0.043 (resp. 0.011).
   * |Y* − Y_r| ≤ 4·10⁻²⁹, which moves norms by ≤ 5·10⁻²⁶, so Y* has the same contacts and no other vector of
     norm ≤ 2.
   * With THEORY Lemma 5.0, the admissible set near Y* is P.
3. **Strict complementarity.**
   * Minimum A (rank 22 = |S|): the multipliers λ of Y^{-T} = Σλ_q q^T s_q are unique, min 0.0236 at Y_r.
   * Minimum B (rank 22 < 23): λ(τ) is a 1-parameter family; at τ = 0.1507, min λ = 0.00533.
   * In both cases Σλ = 2.5 = n/2, and the change from Y_r to Y* is ≤ 2·10⁻²⁴ (explicit Lipschitz bound of Y⁻¹).
     So all multipliers are > 0 at Y*.
4. **Second-order sufficiency.** All multipliers are positive, so the critical cone is dir A, where the Hessian of
   |det| is positive definite. Hence Y* is a strict local minimum of |det| on P [Cite: second-order sufficient
   conditions for linear constraints, e.g. Nocedal–Wright, *Numerical Optimization*, Thm 12.6], i.e. among admissible
   lattices.
5. **Index.** p = max |5-minor| of the integer contact vectors = **6** (exact), with a unique max-det frame:
   stratum 37 (A) and 39 (B) of `s5.json`.

| | det (± 10⁻²⁸) | pairs | rank | p | stratum | above 781/2000 |
|---|---|---|---|---|---|---|
| A | 0.4062324340702093972144916 | 22 | 22 | 6 | 37 | 4.03 % |
| B | 0.4123739865423532324768533 | 23 | 22 | 6 | 39 | 5.60 % |

Both lie above the circulant (0.3905) and A lies above hd_best5 (0.40575), so neither is a new record. The exact
value of det is an algebraic number, the critical value of the quintic on A; only a 25-digit enclosure is printed.

## 6. Where local minima live [Num]

`explore.py n seconds seed [noise]` runs sequential polyhedral descent (the validated descent5 step) from 2Γ + noise,
with Γ uniform over all strata. It records det, the contacts, the generic contact rank, and p (exact integer minors of
the float contacts). End points with fewer than n(n+1)/2 pairs are stalls: not local minima by Thm 5.1.

* **n = 3** (`explore.py 3 200 3`, 510 runs):
  * 455 runs end at 38/27 (7 pairs, p = 2) and 30 at det 3/2 with 6 pairs (p = 1, the A₃ star).
  * 25 runs end at det 3/2 with 7 pairs, rank 6, **p = 3**. `n3_flat.py` snaps this point exactly to
    Y = [[7/4, 0, −1/4], [5/4, 1, 1/4], [9/4, 1/2, 3/4]]: admissible, det 3/2, 7 pairs, p = 3 [P+C]. It lies on a
    2-parameter flat of constant det inside its 3-dimensional contact family, where det = 2(u² + u + 1). The MILP
    finds no first-order descent and sampling finds no second-order descent [Num].
  * So, numerically, local minima can have a larger index than the optimum, even in n = 3.
* **n = 4** (`explore.py 4 1800 1`, `explore.py 4 900 2 0.1` (stopped early to stay within 2 cores),
  `explore.py 4 720 3 0.1`; 74 runs in all, 47 of them starting in strata with p ≥ 5):
  * all 68 end points with ≥ 10 pairs have p ∈ {2, 3, 4} (counts 1, 42, 25);
  * dets found: 0.80822 (ζ, p = 4), 0.81212, 0.81230, 0.81371, 0.81474 (p = 4), 0.81495, 0.81884, 0.82227, 0.84051,
    0.84126, 0.84667, 0.84788, 0.87148 and 0.89988;
  * of the 33 seed-1 runs, 25 started in strata with p ≥ 5 and all ended with p ≤ 4.
* **n = 5** (`explore.py 5 1500 7`, 29 runs, 12 with ≥ 15 pairs). End points: 0.405922 (p 3), **0.406232 (p 6)**,
  0.407513 (p 4), 0.409571 (p 4), 0.410391 (p 3), 0.410739 (p 4), 0.412186 (p 4), **0.412374 (p 6)**, 0.414769 (p 4),
  0.417003 (p 4), 0.417118 (p 3), 0.47317 (p 4). The two p = 6 points are the certified minima of §5. No run
  re-found the circulant: descent from random starts is a poor global optimiser in n = 5.

## 7. Proof routes: what is proved, what fails, the open sub-lemmas

| route | outcome |
|---|---|
| (a) eutaxy in frame coordinates, p = 1/(det Λ·\|det Σλσᵀc\|) | gives only *lower* bounds on p; the sharp form is Theorem CB (§2) [P]. An upper bound is impossible from first-order data (2Γ₁₈, §4) [P+C]. |
| (b) Cor A.2 + hull volume | same obstruction: at 2Γ₁₈ the hull is the cross-polytope, p = 18 [P+C]. |
| (c) Δ-modular matroids (Heller-type, Lee–Paat–Stallknecht–Xu (u)) | S is p-modular and |S| ≥ n(n+1)/2, but 2Γ₁₈ has |S| = 16, Δ = 18. In high n, Theorem CB forces Δ → ∞, so counting cannot give a fixed bound. |
| (d) local moves (det-decreasing deformations for p ≥ 5) | works for every axis lattice in n = 3, 4 and for the n = 5 axis lattices checked [P+C], but **cannot** prove SI in n = 5, where strict local minima with p = 6 exist [P+C]. In n = 4 it is the only route still alive (SI_loc(4, 4) open). |

Precisely stated open items, in order of value:

1. **[Conj] SI_crit(5, 4)**: every critical lattice of C₅ has p ≤ 4. Evidence: the best known lattices have p = 3
   (circulant) and p = 4 (hd_best5). Margin: local minima with p = 6 exist at det 0.406232. A proof must be global, so
   it amounts to SI_thr(5, 4, 781/2000), i.e. a realization-wide bound > 781/2000 on each of the 891 strata with p ≥ 5,
   sharp to 4 % on stratum 37.
2. **[Conj] SI_loc(4, 4)**: every local minimum in ℝ⁴ has p ≤ 4. The most tractable sub-lemma is the second-order
   statement **SL(4)**: *every admissible Λ ⊂ ℝ⁴ that satisfies perfection and eutaxy for every facet choice and has
   p(Λ) ≥ 5 admits, for some facet choice σ, a direction H in the critical cone
   C_σ = {H : ℓ_{q,σ}(H) ≥ 0 ∀q, tr(Y⁻¹H) = 0} with tr((Y⁻¹H)²) > 0.* SL(4) ⇒ SI_loc(4, 4), since Y + tH ∈ P_σ is
   admissible for small t and det falls at second order. 2Γ₁₈ shows that SL needs the one-sided cone. Value: it would
   give an n = 4 small-index theorem independent of Theorem Z, and a mechanism to test in n = 5 on p ≥ 7 strata.
3. **[Conj] c_loc(5) = 6**, where c_loc(n) = max p over local minima. Known: c_loc(5) ≥ 6 [P+C], c_loc(4) ≥ 4,
   3 ≤ c_loc(3) ≤ 4 (the lower bound needs the det-3/2 point to be a local minimum, [Num]). An upper bound c_loc(5) ≤ 6
   would cut n = 5 to the strata with p ≤ 6 (1+4+3+14+5+15 = 42 strata) by a local argument.
4. **Theorem CB improvements** (low value for n = 5): replace Hadamard and e_n(λ) ≤ (n/2)ⁿ/n! by bounds using
   |S| ≤ 3ⁿ − 1 and the Cramer box; this would move the asymptotic threshold n = 73 down, not to n = 5.

## 8. What failed, measured

* **Sign bug, found and fixed.** The first-order objective was written as sign(det)·tr(Y⁻¹H), but
  d log|det(Y + tH)| = tr(Y⁻¹H) for either sign. It affected only lattices with det Y < 0, i.e. the LLL-reduced n = 5
  axis bases.
  * Exact certificates are unaffected (they check |det| exactly).
  * 401 n = 5 MILP "descents" had failed exact rounding because of it; 348 of these are excluded anyway by
    |S| < 15. The 54 with ≥ 15 pairs were rerun after the fix (`recert_n5.py`).
  * The n = 3/4 axis bases (HNF, det > 0), the vertex certificate cases (det > 0) and the descent scripts were not
    affected.
* hd_best5_exact.json is unusable as a contact structure (one minimal pair; the rounding broke the ties).
* The first exact perfection loop (Fraction rank of 65 536 matrices of size 16×10, rebuilt from Fraction products)
  ran > 5 min; precomputing integer rows and taking the rank modulo a prime took 1 min.
* The vertex certificate (rank n² for every facet choice, all μ > 0) fails at 2Γ₁₈: μ = 0 on 8 contacts, and 41 512
  of 65 536 choices are singular. This is correct, since 2Γ₁₈ is not a local minimum.
* Snapping a descent end point to the nearest rational point of its contact family lost contacts when the family's
  det is not constant (n = 3). The exact critical point of det on the family is needed (`n3_flat.py`,
  `cert_n5_p6.py`).
* Descent never found the circulant 781/2000 in 29 runs in n = 5. Random-start descent says little about where the
  global minimum lives in n = 5.

recert_n5 final count: 53 of 54 certified (`recert_n5.log`, `recert_n5_part1.log`, `recert_n5.json`); the 54th is
stratum 890, which is first-order stationary.

## 9. Files

| file | purpose |
|---|---|
| `strata_n.py`, `s3.json`, `s4.json`, `s5.json` | strata (copy of higher_dim's enumerator; n = 5: `python3 strata_n.py 5 120 s5.json`, 100 s) |
| `frames.py` → `frames_out.json` | §3: exact p, all max-det frames, their strata |
| `asymptotic.py` | §2: thresholds of Corollary CB |
| `localmin.py` | first-order MILP (search) and exact descent certificate |
| `axis_test.py n pmin [tl] [--resume]` → `axis_test_n{n}.json` | §4: axis lattices |
| `second_order.py n sid`, `second_order_axis18.py` | second-order search with exact certificates |
| `first_order_axis18.py`, `vertex_cert.py` | exact first-order data of 2Γ₁₈; vertex certificate (circulant: PASS) |
| `recert_n5.py` → `recert_n5.json` | n = 5 re-certification after the sign fix |
| `explore.py` → `explore_n{n}_s{seed}.jsonl` | §6: descent from random starts |
| `n3_det32.py`, `n3_flat.py` | n = 3 point det 3/2, p = 3 |
| `n5_p6.py`, `cert_n5_p6.py REC` → `cert_n5_rec{REC}.json` | §5: the p = 6 strict local minima in ℝ⁵ |

Compute used: ≈ 2.5 CPU-hours (descent runs 1.2 h, n = 5 axis MILPs 0.6 h, the rest under 0.7 h), at most 2 cores
except for about 5 minutes with 3.
