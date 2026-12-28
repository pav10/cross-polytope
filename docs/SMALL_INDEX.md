# SMALL_INDEX.md — the small-index lemma and local leaf certificates (n ≥ 5)

28 Dec 2026. Multi-agent pass: four tracks, each checked by an independent adversarial verifier with its own code.
Files: `scripts/mas/small_index/{theory,numerics,localcert,n5triage}/` (each has REPORT.md and verify/VERIFY.md).
Tags as in STATUS. Where a verifier corrected a track, the corrected statement is given here.

## 0. Summary

* **The local small-index lemma is false in n = 5 [P+C].** It says that every strict local minimum of det among
  admissible lattices has max-det index p ≤ 4. The numerics track certified **107 strict local minima with p ≥ 5**
  (65 with p = 5, 32 with p = 6, 9 with p = 7, 1 with p = 8). The theory track found two more with p = 6, by
  separate code. The simplest is a rational vertex with p = 7:
  * Y = M/79, det 1262325564/79⁵ ≈ 0.4102;
  * 26 minimal pairs, contact rank 25;
  * 3 max-det frames, in strata 45 and 47.

  The verifier proved it with independent code (`numerics/verify/indep_vertex.py`).
* **The global form is open.** It says that the critical lattice of C₅ has p ≤ 4. The best p ≥ 5 local minimum
  found has det 0.40221668, 3.0 % above the circulant's 781/2000 (p = 3) [Num]. So the 913 → 22 reduction needs a
  stratum-wide determinant bound that is sharp to about 3 %. A local first- or second-order argument cannot give it.
* **No dimension-free constant works (Theorem CB) [P + Cite Minkowski–Hlawka].** Every local minimum satisfies
  p·det Λ ≥ √(n!)·(2/n)ⁿ. Hence the critical lattice has p ≥ 2ζ(n)(n!)^{3/2}/(2n)ⁿ, which exceeds 4 from n = 73
  and tends to infinity. For n ≤ 10 the bound is below 1 and says nothing.
* **In n = 4 first-order conditions cannot bound p [P+C].** The axis lattice 2Γ₁₈ (det 8/9, p = 18 = p_max(4)) is
  perfect and eutactic for all 65 536 facet choices. An exact second-order direction lowers |det| like
  8/9 − (17/162)t², so it is not a local minimum. Eutaxy in frame coordinates, hull volume and Δ-modular counting
  therefore give nothing better than p ≤ 18 in n = 4.
* **The local form in n = 4 is open [Num].** 1 671 descents found no local minimum with p ≥ 5; 697 of them were
  seeded in strata 14, 15 and 17. This no longer matters for Theorem Z, since those strata are excluded.
* **A local leaf certificate is built and sound on n = 4 [P] logic, [P+C] on the tested leaves.** It is an exact
  cover of a leaf's cell by rational boxes, each closed by one of seven tests. It agrees with B2 on every leaf
  tested and, above D*, isolates ζ with no eliminant. At n = 5 it does not close leaves of dim 7–10 in 240 s.
* **n = 5 with the lemma is still far out of reach [Num, order of magnitude].** No existing structural lemma
  excludes any of the 22 strata with p ≤ 4 at T = 781/2000. A generic Stage A estimates about 4·10¹⁰ nodes and at
  least 7.6·10⁶ contact sets up to symmetry. B1 is estimated at 10⁸–10¹⁰ nodes per contact set.

## 1. Facts about p [P], [P+C]

* **p is a lattice invariant [P].** For every basis, p equals the largest |n-minor| of the minimal vectors in that
  basis divided by det Λ, since det V_T = det Q_T · det Y. All max-det frames have the same p; only their strata
  can differ.
* **Exact data [P+C]** (`theory/frames.py`, verified by `theory/verify/v_frames.py`):

  | lattice | p | max-det frames | strata |
  |---|---|---|---|
  | Minkowski's 38/27 lattice (n = 3) | 2 | 1 | |
  | Λ_ζ (n = 4) | 4 | 1 | 11 |
  | circ(−1,−4,4,5,6) (n = 5, det 781/2000) | 3 | 90 | all in 7 |

  For the circulant, 25 minimal pairs, no zero coordinates and det X = −2343/2000 at frame rows (0,1,11,16,17);
  `localcert/verify/v_circulant.py` gives an independent exact check.
* **`hd_best5_exact.json` has no usable contact structure.** Its exact minimum is 2000071/10⁶ with one minimal pair,
  because rounding broke the contacts. Its 23 near-contacts give p = 4 with 11 frames: 7 in stratum 18, 2 in 17
  and 2 in 20 [Num].
* **n = 3 is vacuous**, since p_max(3) = 4.
* **The n = 3 points of det 3/2 [P+C].** These are degenerate KKT points with strictly positive multipliers, at
  p = 1 and p = 3. They lie on a 2-dimensional flat of constant det, and det on the face is 2(y₄² + y₄ + 1). They are
  apparently non-strict local minima [Num]. So local minima can have a larger index than the optimum.

## 2. Theorem CB [P + Cite]

At a local minimum, eutaxy gives X⁻¹ = Σ λ_q σ_qᵀ c_q with Σλ = n/2. Cauchy–Binet, Cauchy–Schwarz, Hadamard (the
diagonal is n/2) and e_n(λ) ≤ e₁(λ)ⁿ/n! give p · det Λ ≥ √(n!)·(2/n)ⁿ. Proof: `scripts/mas/small_index/theory/REPORT.md`
§2, checked line by line by the verifier.

* D_n = 2ⁿ/(n!·δ_L) and Minkowski–Hlawka δ_L ≥ ζ(n)/2ⁿ⁻¹ give the lower bound on p for the critical lattice.
* It exceeds 4 for n ≥ 73 (5 from 78, and so on; `theory/asymptotic.py`). With Ball's lattice bound, from n = 59 on.
* Consequence for the asymptotic picture: the index of the critical lattice of Cₙ tends to infinity.

## 3. Local minima with large index

### n = 5 [P+C]

`numerics/certify.py` uses exact face solving and an interval Krawczyk test around the critical point. On the whole
box it checks:
* contact signs;
* admissibility, via `exact_short_vectors`;
* strictly positive KKT multipliers on every linear piece;
* a positive definite face Hessian.

It passes the known answers 38/27, ζ and the circulant, and fails a negative control (ζ with one contact dropped).

Results:
* 905 descents gave 325 distinct minima, 323 of them certified.
* The 107 certified minima with p ≥ 5 have their frames in 8 of the 891 strata with p ≥ 5: s5.json ids 26 (63
  minima), 37 (29), 39 (8), 47 (7), 25 (5), 45 (5), 38 (2) and 79 (1).
* Best det by p [Num]:

  | p | best det |
  |---|---|
  | 3 | 781/2000 (circulant) |
  | 4 | 0.40178013 certified; 0.40069084 uncertified |
  | 5 | 0.40221668 |

* Random-start descent never re-found the circulant in the theory track's 29 runs. The search is not exhaustive:
  73 of the 107 minima were found only once.

### Axis lattices 2Γ [P+C]

None is a local minimum, in n = 3 (6 strata), n = 4 (39) and n = 5 (all 891 with p ≥ 5).

The theory track used finite-t deformations, which are not proofs. The verifier replaced them with exact local
certificates, which are what this section relies on:
* first order: φ_q(H) ≥ 0 for every minimal q and tr(Y⁻¹H) < 0;
* second order: φ_q(H) ≥ 0, tr M = 0 and tr M² > 0.

Scripts: `theory/verify/v_axis_first.py` and `v_axis_second.py`. Strata with fewer than 15 pairs fall to THEORY
Thm 5.1. Stratum 890 (p = 48) has tr M² = 161/12.

### The obstruction 2Γ₁₈ in n = 4 [P+C]

* `theory/first_order_axis18.py`: perfection holds (rank 10 mod a prime, for every facet choice), and eutaxy holds
  with λ = 1/4 on its 8 full-support contacts.
* `numerics/verify/p18_exact.py`: |det(Y* + tD)| = 8/9 − (17/162)t² − (2/81)t³ + (13/1458)t⁴ along an exact
  admissible direction.
* RANK_ONE Lemma 6 is vacuous here: the two-sided tangent space E_σ is 0 at every nonsingular facet choice. At the
  41 512 singular choices, Q = tr M² is negative definite on E_σ [Num].
* Hence a second-order test must run on the **one-sided critical cone** (contacts with zero multiplier as
  inequalities), not only on E_σ.

## 4. Local leaf certificate (`scripts/mas/small_index/localcert/lc.py`)

**Statement.** If every box of a rational cover of a B1 leaf's cell closes, the leaf holds no critical frame with
|det X| < T. This holds for the critical frames of a complete B1, so it is conditional on B1 completeness. Soundness
is in REPORT §2 [P], reviewed line by line.

**The seven tests:**
1. cell rows;
2. window;
3. gradient sign;
4. second-order (Hessian);
5. adjugate eutaxy: ν = |det X|λ solves Σ ν_q τ_qᵀq = sign(det X)·adj X with Σν = (n/2)|det X|;
6. Krawczyk exclusion with interval-Newton contraction;
7. the McCormick eutaxy LP.

Test 5 is new and needs no inverse.

**n = 4 results [P+C].** Each was checked by an independent replay checker (`localcert/verify/replay.py`: sympy
Taylor enclosures, a different dual LP, its own Krawczyk, exact tiling).
* On ζ's set (G6S, 15 leaves) and on set 200 (9 leaves), every leaf closes at T = 4(D* − 10⁻⁴).
* At T = 4(D* + 10⁻⁴), all leaves close except one box in each of the two ζ leaves. Each such box holds exactly one
  critical point, with |det|/4 within 10⁻³¹ of D*. This is a local equality classification with no eliminant.
  Identifying that point with Λ_ζ exactly in ℚ(ζ) is still open.
* 16 synthetic leaves of dim 3–6 all close, in 0.5–37 s and 17–1 179 boxes. msolve B2 is clear on all of them; one
  dim-6 leaf takes 164–350 s in msolve.
* There is no comparison yet on real stratum-11 leaves of dim 4–6: their pickles are on the cluster.

**n = 5 [Num].** In 240 s the plain cover closes these fractions of a leaf's volume:

| leaf dim | 7 | 8 | 9 | 10 |
|---|---|---|---|---|
| volume closed | 23 % | 1.4 % | 7.2 % | 0.007 % |

At dim 8 a full cover would need roughly 10⁵ boxes (extrapolated). The bottleneck is where the gradient is small
and det is far from the window boundary.

**Constant to fix before any n ≥ 5 port.** `faces.eutaxy_residual` and `exact_b1.eutaxy_certificate` hard-code
Σλ = 2, which is n/2 only for n = 4. Ported unchanged, they wrongly exclude the eutactic circulant, whose
multipliers are all positive (minimum 1717/23430) and sum to 5/2. This is not a bug for n = 4.

## 5. n = 5 triage under the lemma (`scripts/mas/small_index/n5triage/`)

**The 22 strata with p ≤ 4 [P+C].**
* By index: 1, 4, 3 and 14 strata for p = 1, 2, 3, 4. They are s5.json ids 0–21, checked by an independent
  subgroup brute force.
* By type: 11 empty shell, 8 pairs only, 3 common facet. None decomposes into blocks.

**No existing lemma excludes any of them at T = 781/2000 [P+C]:**
* every one is a single block, so the block rule is vacuous;
* facet layers give at most 35/96 and the axis pair 19/54;
* coordinate sections force an axis row only in strata 8 and 9, and give at most max(D*/8, 19/54, 1/4).

**Generic Stage A** (`n5triage/`). It reproduces n = 4 stratum 11 exactly: 1 469 sets and 168 523 nodes, with
identical kill statistics. Both implementations use float hull tests. In n = 5 [Num, heavy-tailed]:
* strata 1–21 together: about 4·10¹⁰ nodes, 1.7·10⁹ raw sets and at least 7.6·10⁶ canonical sets;
* stratum 4 is complete: 9 443 nodes and one canonical set of size 15;
* the frame-swap rule removes 2–150 pool candidates per stratum;
* interior kills are up to about 11 % per stratum; the volume rule never fires (hull volumes about 1–2 against
  limits of 8–32);
* Stage A never uses T.

**Generic B1 prototype [Num].** It overestimates the repo's B1 on ζ's set by 3–8×, measured over three seeds. In
n = 5:

| contact set | estimated B1 nodes |
|---|---|
| the circulant's own set | 8.9·10⁷ (median of probes 6.8·10⁴) |
| stratum 3 | 2.2·10⁹ |
| stratum 4 | 1.1·10¹⁰ |

The circulant's face datum survives every prefix LP and ends as a dim-0 leaf. With at least 10⁶ canonical sets at
about 2 CPU-h each (the stratum-11 rate), B1 alone would need more than 10⁶ CPU-h. These are orders of magnitude,
not bounds.

## 6. What this changes, and next steps

> **Update 28 Dec 2026:** step 1 below was attempted (docs/N5_BOUNDS.md). 370 of the 891 strata with p ≥ 5 are
> excluded at 781/2000 [P+C]. 517 connected strata (including the 8 local-minimum strata) and 4 of pattern 1+4 remain open.

1. **Restate the target globally.** For n = 5: every admissible lattice whose max-det frame lies in a stratum with
   p ≥ 5 has det > 781/2000. This is a stratum-wide bound and must be sharp to about 3 % on strata 25, 26, 37, 39,
   45, 47, 38 and 79, which carry local minima.
   * Box branch-and-bound or a relaxation per stratum, as for n = 4 strata 8, 9, 10 and 17.
   * More descent, aimed at p ≥ 5 minima below 0.40.
2. **Local certificates.**
   * The second-order test must use the one-sided critical cone (2Γ₁₈).
   * Run the cover on the reduced family (RANK_ONE Thm 4) and on the adjugate-eutaxy zero set, the measured n = 5
     bottleneck.
   * Generalise the eutaxy constant to n/2.
   * On the cluster, test on stratum 11's 1 388 msolve-window leaves of dim 4–6.
3. **Make Stage A use T**, for example with a lower bound on |det X| for a partial S by the stochastic determinant
   inequality (HIGHER_DIM §1.11), and find a sharper admissibility bound on vol conv(±S).
4. **[Conj] An analogue of STRATUM0 Theorem 0 at higher index for |S| = n(n+1)/2.** Theorem 0 uses the A_n structure
   forced by index one plus a cut-metric argument, not the count alone, so the analogue needs a split condition.
   Test it first on stratum 4's unique set.
