# Adversarial verification of the numerics track (28 Dec 2026)

Directory: `scripts/mas/small_index/numerics/verify/`. Every decisive check below uses new code in this directory.
None of it imports `certify.py`, `sidescent.py`, `strata_n.py` or `cp4`. The exception is the rerun of the track's
own gates, which is labelled as such. Tags: [P], [P+C], [Num], [Conj]. Compute used: about 1.2 CPU-h on 1 core.

## Summary

| # | claim (short) | verdict |
|---|---|---|
| 1 | local small-index lemma false in n=5; 107 certified p>=5 minima (65/32/9/1) | VERIFIED |
| 2 | rational vertex Y=M/79, p=7, strict local min | VERIFIED (fully independent exact proof) |
| 3 | certify.py gates (38/27, zeta, circulant, negative control) | VERIFIED (rerun: ALL PASS) |
| 4 | best det per p in n=5 | VERIFIED (data match; [Num] as tagged) |
| 5 | p distributions over 905 runs / 325 minima, 323 certified | VERIFIED |
| 6 | frames of the 107 minima lie in strata 25,26,37,38,39,45,47,79; 63 in stratum 26 | VERIFIED (independent canonical form) |
| 7 | n=4: no p>=5 minimum in 1671 descents; 10 certified minima | VERIFIED in substance, run counts wrong (660 should be 697) |
| 8 | n=4 point 8/9, p=18 is degenerate and not a local minimum | VERIFIED, and upgraded to an exact proof |
| 9 | n=3: 38/27 only minimum; the 11 det-3/2 stalls are "not a KKT point" | REFUTED (second part): det 3/2 is an exact KKT point with positive multipliers |
| 10 | high-index starts do not prefer low-index ends (34/131, 20/74, 58/242, 127/458) | VERIFIED |
| 11 | perturbations of the 0.40221668 and 0.40772730 minima never lower det | VERIFIED ([Num]) |

## Claim 2: the rational p = 7 vertex (fully independent) [P+C]

Rerun: `python3 indep_vertex.py` (about 20 s). Only sympy and numpy, exact integers and rationals.

* det M = -1262325564, so det Y = 1262325564/79^5 = 0.41023803...
* Short vectors. q = (qM)M^{-1} gives |q_i| <= 158 · max_j |(M^{-1})_{ji}|. The bounds are (1,1,2,1,1). The whole
  box is enumerated: min ||qM||_1 = 158, so lambda_1 = 2. There are exactly 26 pairs at norm 2 and none shorter.
* One zero coordinate (contact (0,1,2,-1,-1), coordinate 4), so there are 2 linear pieces. Near Y* each piece is a
  polyhedral subset of the admissible set, and the admissible set is their union.
* Each piece: the 26 normals q^T s have rank 25 (= n^2) and a 1-dimensional left kernel. The gradient of |det| is a
  positive multiple of M^{-T}. Exact solution lambda = lambda_0 + t k: the set of t with all lambda_q > 0 is the open
  interval (20576849/24930929889, 4924193/5540206642), which is nonempty for both pieces. At its midpoint the residual
  is exactly 0, and min lambda = 1729459/99723719556 > 0.
* Hand argument [P]: B has full column rank, so B d >= 0 and d != 0 give B d != 0, hence g·d = lambda·Bd > 0. So
  det increases at first order in every feasible direction of each piece, and Y* is a strict local minimum.
  Non-contact vectors have norm > 2 (there are none in the box below 158/79 except the 26 pairs), so they stay
  > 2 nearby.
* p = 7 with 3 frames (all C(26,5) subsets, exact dets).
* Stratum labels 45 and 47 were checked by the independent canonical form (claim 6).
* A first run of this script had a sign error (the gradient of |det| was multiplied by sign(det)). After the fix it
  agrees with certify.py, which uses sg·cofactor = |det|·Y^{-T}, the correct form.

## Claims 1, 3, 5, 6: certify.py and the 107 examples

**Line-by-line review of `certify.py`.** I found no soundness gap. Details:

* (b) Admissibility bound: beta = max row sum of Yc^{-1} gives ||q||_1 <= beta·||qYc||_1. The condition
  n·eps·beta·(2+w) < w/2 makes every vector outside radius 2+w keep norm > 2 + w/2 on the box. Correct.
* (c) Multipliers: lam = P g with P = (Ab Ab^T)^{-1} Ab. This equals the true multiplier at t* because g(t*) is in
  rowspace(B_u). That holds because the tool requires ker(B_u) to lie in the face directions (else
  `piece_kernel_larger`) and t* is critical on the face. Adding a rational left-kernel combination keeps a valid
  multiplier. Interval positivity at t* follows.
* (d) Second order: with all multipliers > 0 the critical cone is ker(B_u). The mixed second derivative
  sum_{i != k} det(row i -> A_i, row k -> B_k) is correct. PD of Hc - mu I plus ||H(t*) - Hc||_F < mu gives PD.
* Krawczyk is the standard form. Rounding is outward at 2^-160.
* Pieces: ||qY||_1 >= 2 is the union over sign choices on zero coordinates. Each piece is linear. Correct.
* Minor: the `contact_mismatch` test has odd logic but is not needed for soundness. Soundness rests on (b).
* Minor: zero coordinates are detected by |v| < 1e-6. A tiny nonzero coordinate would be forced to 0 on the face.
  The certificate is then about a slightly different exact point, still a valid strict local minimum.

**Reruns of the track's own tools (not independent):**

* `known_answers.py`: ALL PASS (38/27; zeta, 15 pairs, rank 13, p=4, 1 frame; circulant 781/2000, rank 25, p=3,
  90 frames; negative control `adm_fail`).
* `examples.py` → `verify/examples_rerun.json`: 107 written, every assertion passed. Agreement with
  `results/examples_p_ge5.json` is exact (p, det, frame_strata). Counts: {5:65, 6:32, 7:9, 8:1}.

**Independent checks of all 107** (`indep_examples.py`, log `indep_examples.log`):

* Exact p and frame count from the stored contacts.
* The stratum of each max-det frame, by brute-force canonical form: the minimum over all 3840 signed permutations of
  the sorted residue set of Gamma/Z^5, matched against s5.json. The p = 5..8 strata of s5.json are pairwise
  inequivalent under this form.
* [Num] Own box enumeration at the stored Y: lambda_1 = 2 to 1e-15, and the minimal vectors equal the stored contacts.
* [Num] Own float LP: there is a strictly positive multiplier on every piece.

Result: **ALL OK** for all 107. The counts are p {5:65, 6:32, 7:9, 8:1} and strata {26:63, 37:29, 39:8, 47:7, 25:5, 45:5,
38:2, 79:1}. These are identical to the claimed `frame_strata` per example, entry by entry. Six of the examples have
zero coordinates; each of their pieces has a positive float multiplier. Run time was about 55 min on 1 core, mostly
sympy determinants.

**Claim 5.** Recounted from the raw jsonl files: 905 runs (123+325+213+234+6+4); the end-p distribution is
{3:95, 4:571, 5:145, 6:83, 7:10, 8:1}. In sum5.json: 325 groups {3:24, 4:193, 5:66, 6:32, 7:9, 8:1}. 323 are
CERTIFIED; the two exceptions are 0.40069084 (p=4) and 0.40517727 (p=5), both `piece_kernel_larger`. Grouping by
(det to 1e-8, pairs, rank, p) is [Num].

**Claim 6.** s5.json has 913 strata, 22 with p <= 4 and 891 with p >= 5. The independent stratum counts are
{26: 63, 37: 29, 39: 8, 47: 7, 25: 5, 45: 5, 38: 2, 79: 1} minima.

## Claim 4 [Num]: matches sum5.json

The best det per p is 0.3905, 0.40069084 (uncertified), 0.40221668, 0.40623243, 0.4077273 and 0.41329654. The best
certified p = 4 is 0.40178013. All match. The "+x %" figures are correct relative to 0.3905.

## Claim 7: n = 4

* Raw files: r4_random 529, r4_strata 430, r4_s14 223, r4_s15 213, **r4_s17 261**, t4 15. The total is 1671.
* **Count error.** The claim says 660 seeded in strata 14/15/17, and REPORT.md says 224 for stratum 17. The actual
  numbers are 697 and 261. Equivalently, 529 + 430 + 660 = 1619 ≠ 1671. sum4.json has 544 random (529 + 15 test).
* The substance holds:
  * the only p >= 5 end points are the two det-8/9, p=18 runs (one from stratum 14, one from strata mode);
  * s15 and s17 ended at p in {2,3,4};
  * s14 ended there except for one run.
* sum4.json: 10 CERTIFIED groups, with p in {2,3,4}. The p = 4 groups are 0.80822 (D*), 0.86442585 and 0.87148088.
* **Side observation.** sidescent.py labels the p=18 end points `strict_num`, but they are not local minima (claim
  8). So the descent's float `strict_num` label is unreliable at degenerate points. The certified claims do not
  depend on it.

## Claim 8: the n = 4 det-8/9, p = 18 point. Upgraded to [P+C]

Rerun: `python3 p18_exact.py` (about 3 min; it includes p18_point / p18_second / p18_cone).

* Y* = (1/3)[[-1,-1,3,-1],[2,2,0,2],[-1,-3,1,1],[1,-1,1,-3]], det 8/9, exact.
* Box enumeration: lambda_1 = 2 with 16 pairs, which equal the stored contacts. There are 16 zero coordinates. No
  other vector has norm <= 7/3.
* Float scan of the 2^16 pieces: 41512 singular, all with g ⟂ ker B_u; 24024 nonsingular, each with exactly 8 zero
  multipliers. There are no negative multipliers. This reproduces the claimed 41,512 / 24,024. No singular piece has
  negative curvature of H on ker B_u.
* On the critical cone of the zero-multiplier pieces, the form d^T H d takes negative values, down to about -0.23
  for unit d.
* **Exact certificate** for piece u = (1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,-1,1,1):
  * the exact multipliers are >= 0, with zeros at contacts {2,4,6,7,9,11,12,15};
  * a rational direction D has B_u D >= 0 and g·D = 0;
  * exactly, |det(Y*+tD)| = 8/9 - (17/162) t^2 - (2/81) t^3 + (13/1458) t^4.
* Y*+tD lies in P_u for all t >= 0, and the other vectors stay > 2 for small t. So det < 8/9 at admissible points
  arbitrarily close to Y*, and Y* is not a local minimum [P+C].
* The claimed constants c ≈ 34–41 come from unkept scratch runs with a different normalisation. They were not
  reproduced and are not needed.

## Claim 9: n = 3. The det-3/2 part is REFUTED

* Counts confirmed: 627/638 at 38/27 (p=2), and 11 at det 3/2 (p=1), with statuses 8 `kkt_degenerate` and
  3 `not_kkt`.
* Float LP (`n3_half.py`): **all 11** stalled points have strictly positive multipliers, with max-min between 0.088
  and 0.215. The face Hessian eigenvalues are (0, 0, 1). Random perturbations never lower det.
* Exact (`n3_half_exact.py`):
  * The face of these 6 contacts is 3-dimensional, and det on it is exactly 2(y4^2 + y4 + 1). This is minimised at
    y4 = -1/2 with value 3/2, independently of the other two face parameters (a 2-dimensional flat).
  * At the rational point Y = [[-1,-1/2,1/2],[1/2,-1/2,-1],[37/32,-7/64,47/64]]: det = 3/2, lambda_1 = 2 by exact box
    enumeration, and there are 6 contact pairs (the same as the run).
  * The normals have rank 6, so the multipliers are unique: (29/128, 1/2, 1/2, 27/128, 1/2, 5/16), all > 0. The
    residual is exactly 0.
* So these are **KKT points with strictly positive multipliers**. The report's "not a KKT point" is false.
  certify.py's failure is a singular Newton system, caused by the flat of critical points, not by a KKT failure.
* Hand sketch [P, not written out in full]:
  * Split D = D_face + D_perp. On the face det >= 3/2 exactly.
  * The first-order term g·D_perp = lambda·B D_perp >= c|D_perp| dominates the cross terms.
  * So det >= 3/2 near Y*: a **non-strict local minimum with p = 1**.
* This is not a counterexample to "p <= 4", but the REPORT's §4 n=3 text should be corrected.

## Claim 10 [Num]: recounted from the jsonl start_p fields

Ends with p >= 5: 34/131 (seed p >= 17), 20/74 (p = 8–16), 58/242 (p = 5–7) and 127/458 (random). 13 runs ended
above their seed's p. All match.

## Claim 11 [Num]

My own perturbation test (`indep_perturb.py`) uses my own enumeration and no LLL. Over 200 directions per t, the
min (det' - det)/t is >= 0.35 for 0.40221668, >= 0.60 for 0.40772730 and >= 0.55 for 0.41329654. The float face
Hessians are PD: (0.25, 0.28, 0.41), (0.19) and (0.14, 0.38). This agrees with the claim. Random directions only
test first order (generic directions leave the face), so the real evidence is the certificate.

## What should change in REPORT.md (for the lead)

1. §3/§4 n=4: the stratum-17 run count is 261, not 224 (seeded total 697, not 660).
2. §4 n=3: the det-3/2 points are KKT points with strictly positive multipliers on a 2-dimensional flat of constant
   det. They are apparently non-strict local minima with p = 1, not "not a KKT point".
3. §4 n=4: the 8/9 saddle claim can be tagged [P+C] (`verify/p18_exact.py`).
4. Note that the `strict_num` label of sidescent.py was wrong at the p=18 point.
