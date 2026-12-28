# n5bounds / engine: a dimension-generic certified box branch-and-bound (n = 4 gates, n = 5 pilots)

28 Dec 2026. Track "engine" of the n = 5 determinant-bounds effort. Everything is in
`scripts/mas/n5bounds/engine/` (run all commands from that directory). Tags as in STATUS: [P] proved by hand,
[P+C] proved by an exact computation with the checker and rerun command given, [Num], [Conj], [Cite].
Conventions: STATUS §0 with 4 replaced by n. The frame X is n×n with rows of ℓ¹ norm 2. Γ ⊇ ℤⁿ has index p.
Λ = ΓX is admissible (‖v‖₁ ≥ 2 on Λ∖0), and det Λ = |det X|/p. T := 781/2000 (the Cools–Govaert circulant, p = 3).

## 0. Headline

* **Engine.** `bbn.py` (producer) and `check.py` (an independent exact checker) form a dimension-generic port of the
  certified box branch-and-bound of strata 8/15. It works for any n and any stratum. Its parts:
  * case reduction by the forced unit shell, with full ambient and frame symmetry;
  * vertex and row-Hadamard determinant bounds;
  * fixed-list and adaptive (box-centre short vector) admissibility cuts;
  * LP certificates (Farkas, tangent plane);
  * a Minkowski cut;
  * an exact cover replay.
* **Gate 1 (n = 4) passes [P+C].** The engine reproduces Theorem 8 at 81/25 and Theorem 15 at 486/100, with every
  leaf checked in exact arithmetic. Both negative controls stall as they must (stratum 8 at 17/5, stratum 15 at 5.3).
* **Gate 2 (n = 5) passes [P+C].** Two local boxes were tested, each of half-width h/N:
  * around the circulant frame (stratum 7, p = 3);
  * around the best certified p ≥ 5 local minimum (det 0.40221668, stratum 25, p = 5).

  Each box closes at 0.99·|det X₀|, with an exact check. It does not close at 1.00 or at 1.01·|det X₀|.
* **New n = 5 exclusions [P+C].** Of the 117 remaining p ≥ 5 strata with d ≤ 5, **77 are excluded at |det X| > p·T with an exact check (CHECK PASS)**. 39 more are closed by the producer but not yet checked: the compute budget ran out ([Num] until `checkall.sh d5` passes). Stratum 55 has 3 of 17 cases open at the 60 s cap. §5.1 has the lists.
* **Scaling [Num].** Cost depends on effective dimension d, the number of free frame parameters after forced
  supports:
  * d ≤ 5: seconds to minutes per stratum;
  * d = 10: Knuth-estimated at about 10⁶–10⁷ nodes per case, heavy-tailed;
  * d = 20 (the empty-shell strata, which include all eight strata that carry p ≥ 5 local minima): out of reach.
    Even a box of half-width 32/1024 around the circulant does not close in 60 s.

  §5 gives the per-class projection.

## 1. What the engine proves, and why it is sound

**Claim per stratum (when every case closes and `check.py` passes).** Every n×n matrix X with rows of ℓ¹ norm 2
and ΓX admissible has |det X| > p·T. In particular, an admissible lattice of det ≤ T has no frame in this stratum.
So its max-det frame does not lie here either, after scaling to λ₁ = 2, which lowers det and keeps frames and index.
The max-det property is not used.

**Case reduction [P].**
1. *Shell constraints.* Let c ∈ Γ with ‖c‖₁ = 1. Then ‖cX‖₁ ≤ Σ|c_i|·2 = 2, and admissibility forces equality.
   So in each column k, the numbers c_iX_ik (i ∈ supp c) have one weak sign (THEORY_REVIEW §2, dimension-free).
2. *Column patterns.* These constraints act column by column. So every column of the sign pattern
   M ∈ {−1,0,1}^{n×n} of X lies in the set U of allowed column vectors.
3. *Maximal columns suffice.* Every allowed column lies below a maximal one, obtained by filling zeros with signs.
   The closed face of a pattern contains the closed faces of every pattern below it. So it suffices to treat
   patterns whose columns are maximal elements of U and whose rows are nonzero.
4. *Symmetry.* Two symmetries preserve admissibility, the row norms and |det X|:
   * column signed permutations;
   * signed row permutations T with ΓT = Γ, acting by X ↦ TX, since Γ(TX) = ΓX.

   Cases are orbit representatives under both. A pattern up to column signed permutations is the multiset of its
   sign-normalised columns.
5. *Parametrisation.* Row i on the closed face F(T_i, s_i) is given by the absolute values of its first |T_i| − 1
   entries, as integers over N = 1024 in [0, 2N]. The domain is Σ ≤ 2N per row. The effective dimension is
   d = Σ(|T_i| − 1), and det X is affine in each parameter.

**Box certificates.** Each certificate implies that no admissible X with |det X| ≤ p·T lies in the box. All are
re-checked by `check.py` in Python integers and Fractions.

| kind | statement checked exactly |
|---|---|
| dom | the lower corners of one row's parameters sum to more than 2N |
| vdet | every vertex determinant has the same sign and |det| > pT (multi-affine, so extremes are at vertices) |
| mink | every vertex has |det X| < p·2ⁿ/n!; then det Λ < 2ⁿ/n!, which contradicts Minkowski's convex body theorem for {‖x‖₁ < 2} (volume 4ⁿ/n!) [Cite Minkowski] |
| tdet / tmink | row-Hadamard expansion at the centre c: det(X_c + Δ) = det X_c + ∇det·Δ + R, with |R| ≤ Π(R_i + r_i) − ΠR_i − Σ r_iΠ_{j≠i}R_j, where R_i = ‖X_c,i‖₂ and r_i = max ‖Δ_i‖₂ (square roots rounded up); a lower bound > pT, or an upper bound < the Minkowski bound |
| vinf | some c ∈ Γ∖0 has Σ_k max_box |(cX)_k| < 2 (each entry is affine) |
| vvec | some c ∈ Γ∖0 has ‖cX‖₁ < 2 at every vertex (convex, so the maximum is at a vertex) |
| lpinf | a nonnegative combination of relaxation rows and domain rows is infeasible on the box; each row is Σ_k u_k(v) ≥ 2, with u_k the secant upper bound of |(cX)_k| over its exact interval, or ±(cX)_k when the sign is fixed |
| lpdet | sgn·det ≥ m + g·(v − c), with m the exact vertex minimum of the multi-affine difference, plus an LP dual lower bound for g·v over the relaxation |
| lpdetH | the same with the Hadamard remainder and the exact gradient (used for d > 10) |

* *Cover.* Bisection is deterministic: the widest coordinate, lowest index first, at the integer midpoint. The
  checker replays it from the root box [0, 2N]^d and matches the stored leaves in DFS order. A box of width 1 that
  is not a leaf is a failure.
* *Case cover.* The checker recomputes everything from `data/strata.json` or `s5.json` with its own code:
  * the unit shell, by brute force over |a_k| ≤ p;
  * the maximal columns;
  * the Γ-automorphisms.

  It then verifies that every multiset of n normalised maximal columns with nonzero rows maps to a case under some
  automorphism, up to column operations.
* *Mutation tests* (`mutate.py`): a 5 % threshold raise, one dropped leaf and corrupted vectors each make the
  checker fail (stratum-8 run: 9, 1 and 11 failing cases).

Floats only choose tests and propose certificates. The LP duals are rounded to dyadics; any y ≥ 0 is valid.
The int64 vertex determinants in the producer are exact for N = 1024, since |det| < 5!·2⁵⁵ < 2⁶².

## 2. Gate 1: n = 4 [P+C]

| run | cases | nodes | build | leaves | exact check | result |
|---|---|---|---|---|---|---|
| stratum 8 at 81/25 | 11 (orbits; the doc's 112 use partial symmetry) | 4 599 | 2.3 s | 2 305 | 0.5 s, 0 failures | CHECK PASS |
| stratum 8 control at 17/5 | 11 | 5 611 | 2.7 s | – | – | 1 case reaches width 1 (must stall: 4·68/81 < 17/5) |
| stratum 15 at 486/100 | 5 (d = 8) | 215 715 | 226 s | 107 860 | 229 s wall on 2 jobs, 0 failures | CHECK PASS |
| stratum 15 control at 5.3 | 5 | 154 821 | 359 s | – | – | 2/5 cases reach width 1 (must stall: 6·544/625 = 5.22 < 5.3) |

Rerun:

    python3 run.py 4 8 81/25 --quiet --jobs 2 --out out/s8.pkl && python3 check.py out/s8.pkl
    python3 run.py 4 8 17/5 --quiet --jobs 2
    python3 run.py 4 15 486/100 --quiet --jobs 2 --out out/s15.pkl && python3 check.py out/s15.pkl --jobs 2   (~8 min)
    python3 run.py 4 15 53/10 --quiet --jobs 2 --tcap 200
    python3 mutate.py out/s8.pkl

The generic case reduction finds stratum 15's three cases of STRATUM15 §4d (five sign cases, all with d = 8).
It closes them with no stratum-specific algebra. The total of about 7.5 CPU-min, checking included, compares with
about 15 CPU-min for the original engine.

## 3. Gate 2: n = 5 local boxes [P+C for the closures; the non-closures are forced by soundness]

`local.py` maps a known frame X₀ into the s5.json representative of its stratum, by a signed row permutation T
with Γ_X T⁻¹ = G_sid. It then runs the engine on the box X₀ ± h/N in all d = 20 parameters, with vectors of norm
≤ 3. The circulant's contacts have frame-coordinate norms up to 8/3, so norm ≤ 2 is not enough: with B = 2 the
0.99 run fails at h = 8.

| frame | stratum, p | h | TH/|det X₀| | result |
|---|---|---|---|---|
| circulant circ(−1,−4,4,5,6), exact, |det X₀| = 3T | 7, 3 | 8 | 0.99 | closed, 459 nodes, 230 leaves (lpdetH); LOCAL CHECK PASS |
| | | 8 | 1.00 | not closed (cap 60 s) |
| | | 8 | 1.01 | reaches width 1 |
| | | 32 | 0.99 | not closed in 60 s (30 268 nodes) |
| best p ≥ 5 minimum (det 0.40221668, 22 pairs, face dim 3), float | 25, 5 | 4 | 0.99 | closed, 7 nodes; LOCAL CHECK PASS |
| | | 4 | 1.01 | reaches width 1 |
| | | 8 | 0.99 | not closed in 90 s |

Rerun: `python3 local.py circ 99/100 8 --B 3 --out out/loc_circ_99_h8.pkl && python3 check.py out/loc_circ_99_h8.pkl`,
and `python3 local.py min 0 99/100 4 --B 3 --out out/loc_min0_99_h4.pkl && python3 check.py out/loc_min0_99_h4.pkl`.
The stratum-25 minimum is a float point from `sum5.json`. The closed run certifies its box as given, and the box
contains the float point. The p ≥ 5 minimum's stratum is 25, not 26 (it is minimum #0 of `sum5.json`, p = 5).

The stratum-wide negative control on stratum 7 (d = 20) cannot close for size reasons alone, so it is not
informative. The local version above is the meaningful control: the engine stalls exactly at the circulant.

## 4. Triage of the n = 5 strata (`triage_bb.py`, exact, < 1 s)

* p ≥ 5: 891 strata. 213 are excluded by the block rule (HIGHER_DIM §1.5) at T = 781/2000 [P+C], rechecked here
  with D₁ = D₂ = 2, D₃ = 38/27, D₄ ≥ 2/3 and a strict test. **678 remain.**
* The effective dimension d is the maximum over support assignments compatible with the forced disjoint pairs.
  The remaining 678 by d:

  | d | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 13 | 14 | 15 | 20 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | strata | 23 | 16 | 78 | 10 | 2 | 23 | 31 | 102 | 3 | 11 | 10 | 109 | 260 |

* All eight strata that carry certified p ≥ 5 local minima have an empty shell and d = 20. These are 25, 26, 37,
  38, 39, 45, 47 and 79. So do all strata with p ∈ {5, 7, 11, 13}.

## 5. Results on n = 5

### 5.1 The d ≤ 5 class (117 strata): 77 [P+C], 39 closed but unchecked [Num], 1 open

Each run: `python3 run.py 5 SID pT --quiet --jobs 2 --adapt 20 --tcap 60 --out out/d5/sSID.pkl`, then
`python3 check.py out/d5/sSID.pkl --jobs 2`. The batches are `batch.sh list_dim5b.txt d5 --adapt 20 --tcap 60`
and `checkall.sh d5`, with logs in `logs/d5/`. The table is from `python3 summ.py d5`; TH = p·781/2000 in every row.

**[P+C], exact check passed (77 strata):** 48, 50, 53, 57, 64, 135, 139, 251, 254, 257, 258, 266, 269, 271, 272, 276, 278, 280, 281, 282, 283, 299, 300, 301, 306, 307, 309, 310, 323, 329, 333, 356, 376, 377, 379, 415, 423, 427, 438, 443, 517, 518, 520, 521, 522, 523, 524, 531, 533, 535, 537, 538, 539, 540, 542, 545, 547, 548, 567, 568, 569, 571, 574, 578, 581, 583, 589, 590, 602, 608, 609, 610, 619, 644, 652, 666, 678.

**Closed by the producer, check not yet run (39 strata, [Num]):** 89, 701, 708, 712, 728, 736, 737, 744, 754, 756, 763, 772, 775, 779, 780, 781, 787, 789, 793, 796, 797, 801, 803, 804, 805, 806, 807, 808, 829, 830, 831, 833, 834, 835, 836, 842, 843, 853, 859. Finish with `bash checkall.sh d5`, which skips the strata that passed. It takes about 40–90 s wall per stratum on 2 cores, so about 45 min in all.

**Open: stratum 55** (p = 8). Cases 11, 13 and 14 hit the 60 s cap with 230–259 adaptive vectors, which is a cap failure, not a width failure. Rerun: `python3 run.py 5 55 pT --quiet --jobs 2 --adapt 20 --tcap 600 --cases 11,13,14 --out out/d5/s55_part.pkl && python3 merge.py out/d5/s55.pkl out/d5/s55_part.pkl && python3 check.py out/d5/s55.pkl --jobs 2`.

In the table, check = None means not yet run. The s55 row reads FAIL only because its open cases are reported as such. Every checked case of s55 passed.

| stratum | p | dim | cases | closed | nodes | CPU s | TH = pT | exact check |
|---|---|---|---|---|---|---|---|---|
| 258 | 16 | 3 | 5 | 5 | 371 | 0.9 | 781/125 | PASS |
| 272 | 16 | 3 | 5 | 5 | 359 | 1.0 | 781/125 | PASS |
| 517 | 24 | 3 | 8 | 8 | 142 | 0.3 | 2343/250 | PASS |
| 518 | 24 | 3 | 8 | 8 | 226 | 0.9 | 2343/250 | PASS |
| 524 | 24 | 3 | 8 | 8 | 142 | 0.5 | 2343/250 | PASS |
| 531 | 24 | 3 | 8 | 8 | 226 | 0.8 | 2343/250 | PASS |
| 581 | 24 | 3 | 3 | 3 | 39 | 0.2 | 2343/250 | PASS |
| 583 | 24 | 3 | 3 | 3 | 35 | 0.2 | 2343/250 | PASS |
| 736 | 32 | 3 | 5 | 5 | 109 | 0.2 | 1562/125 | None |
| 763 | 32 | 3 | 5 | 5 | 91 | 0.3 | 1562/125 | None |
| 775 | 32 | 3 | 3 | 3 | 13 | 0.1 | 1562/125 | None |
| 780 | 32 | 3 | 3 | 3 | 39 | 0.2 | 1562/125 | None |
| 781 | 32 | 3 | 3 | 3 | 39 | 0.2 | 1562/125 | None |
| 804 | 32 | 3 | 4 | 4 | 28 | 0.2 | 1562/125 | None |
| 807 | 32 | 3 | 4 | 4 | 40 | 0.3 | 1562/125 | None |
| 808 | 32 | 3 | 4 | 4 | 32 | 0.3 | 1562/125 | None |
| 829 | 36 | 3 | 3 | 3 | 25 | 0.1 | 7029/500 | None |
| 831 | 36 | 3 | 3 | 3 | 25 | 0.2 | 7029/500 | None |
| 833 | 36 | 3 | 3 | 3 | 23 | 0.1 | 7029/500 | None |
| 835 | 36 | 3 | 4 | 4 | 24 | 0.1 | 7029/500 | None |
| 836 | 36 | 3 | 3 | 3 | 25 | 0.2 | 7029/500 | None |
| 842 | 36 | 3 | 3 | 3 | 25 | 0.2 | 7029/500 | None |
| 843 | 36 | 3 | 3 | 3 | 25 | 0.2 | 7029/500 | None |
| 257 | 16 | 4 | 16 | 16 | 1694 | 4.6 | 781/125 | PASS |
| 356 | 18 | 4 | 7 | 7 | 497 | 1.2 | 7029/1000 | PASS |
| 522 | 24 | 4 | 7 | 7 | 471 | 1.3 | 2343/250 | PASS |
| 537 | 24 | 4 | 14 | 14 | 966 | 3.7 | 2343/250 | PASS |
| 578 | 24 | 4 | 10 | 10 | 292 | 0.8 | 2343/250 | PASS |
| 609 | 24 | 4 | 6 | 6 | 36 | 0.1 | 2343/250 | PASS |
| 619 | 25 | 4 | 4 | 4 | 30 | 0.1 | 781/80 | PASS |
| 652 | 27 | 4 | 6 | 6 | 60 | 0.1 | 21087/2000 | PASS |
| 701 | 30 | 4 | 10 | 10 | 136 | 0.5 | 2343/200 | running |
| 708 | 30 | 4 | 6 | 6 | 60 | 0.2 | 2343/200 | None |
| 712 | 30 | 4 | 3 | 3 | 127 | 0.7 | 2343/200 | None |
| 787 | 32 | 4 | 22 | 22 | 1390 | 4.3 | 1562/125 | None |
| 797 | 32 | 4 | 4 | 4 | 46 | 0.1 | 1562/125 | None |
| 801 | 32 | 4 | 4 | 4 | 46 | 0.1 | 1562/125 | None |
| 806 | 32 | 4 | 6 | 6 | 40 | 0.1 | 1562/125 | None |
| 859 | 36 | 4 | 6 | 6 | 36 | 0.0 | 7029/500 | None |
| 48 | 8 | 5 | 2 | 2 | 5714 | 12.4 | 781/250 | PASS |
| 50 | 8 | 5 | 23 | 23 | 16735 | 36.9 | 781/250 | PASS |
| 53 | 8 | 5 | 7 | 7 | 29899 | 98.0 | 781/250 | PASS |
| 55 | 8 | 5 | 17 | 14 | 71520 | 423.1 | 781/250 | FAIL |
| 57 | 8 | 5 | 89 | 89 | 110909 | 379.0 | 781/250 | PASS |
| 64 | 8 | 5 | 6 | 6 | 28122 | 72.9 | 781/250 | PASS |
| 89 | 9 | 5 | 4 | 4 | 15748 | 34.5 | 7029/2000 | None |
| 135 | 12 | 5 | 15 | 15 | 42337 | 97.7 | 2343/500 | PASS |
| 139 | 12 | 5 | 30 | 30 | 85392 | 227.9 | 2343/500 | PASS |
| 251 | 16 | 5 | 3 | 3 | 6471 | 14.3 | 781/125 | PASS |
| 254 | 16 | 5 | 3 | 3 | 1027 | 2.6 | 781/125 | PASS |
| 266 | 16 | 5 | 6 | 6 | 11866 | 32.1 | 781/125 | PASS |
| 269 | 16 | 5 | 17 | 17 | 7907 | 23.7 | 781/125 | PASS |
| 271 | 16 | 5 | 12 | 12 | 5398 | 16.4 | 781/125 | PASS |
| 276 | 16 | 5 | 17 | 17 | 8819 | 26.6 | 781/125 | PASS |
| 278 | 16 | 5 | 17 | 17 | 6915 | 20.0 | 781/125 | PASS |
| 280 | 16 | 5 | 30 | 30 | 13258 | 40.3 | 781/125 | PASS |
| 281 | 16 | 5 | 30 | 30 | 6072 | 19.0 | 781/125 | PASS |
| 282 | 16 | 5 | 30 | 30 | 13052 | 39.3 | 781/125 | PASS |
| 283 | 16 | 5 | 140 | 140 | 20992 | 51.5 | 781/125 | PASS |
| 299 | 16 | 5 | 256 | 256 | 45090 | 132.7 | 781/125 | PASS |
| 300 | 16 | 5 | 9 | 9 | 19929 | 55.2 | 781/125 | PASS |
| 301 | 16 | 5 | 27 | 27 | 9641 | 28.5 | 781/125 | PASS |
| 306 | 16 | 5 | 6 | 6 | 3156 | 9.9 | 781/125 | PASS |
| 307 | 16 | 5 | 6 | 6 | 2754 | 7.9 | 781/125 | PASS |
| 309 | 16 | 5 | 18 | 18 | 5214 | 17.4 | 781/125 | PASS |
| 310 | 16 | 5 | 9 | 9 | 5277 | 16.1 | 781/125 | PASS |
| 323 | 16 | 5 | 4 | 4 | 64 | 0.2 | 781/125 | PASS |
| 329 | 16 | 5 | 4 | 4 | 450 | 0.9 | 781/125 | PASS |
| 333 | 16 | 5 | 12 | 12 | 28912 | 67.3 | 781/125 | PASS |
| 376 | 18 | 5 | 4 | 4 | 10572 | 28.5 | 7029/1000 | PASS |
| 377 | 18 | 5 | 14 | 14 | 2668 | 8.5 | 7029/1000 | PASS |
| 379 | 18 | 5 | 4 | 4 | 1198 | 3.4 | 7029/1000 | PASS |
| 415 | 20 | 5 | 14 | 14 | 1348 | 3.7 | 781/100 | PASS |
| 423 | 20 | 5 | 28 | 28 | 2602 | 7.7 | 781/100 | PASS |
| 427 | 20 | 5 | 4 | 4 | 90 | 0.3 | 781/100 | PASS |
| 438 | 20 | 5 | 4 | 4 | 98 | 0.3 | 781/100 | PASS |
| 443 | 20 | 5 | 6 | 6 | 428 | 1.3 | 781/100 | PASS |
| 520 | 24 | 5 | 30 | 30 | 4674 | 14.9 | 2343/250 | PASS |
| 521 | 24 | 5 | 15 | 15 | 2405 | 7.9 | 2343/250 | PASS |
| 523 | 24 | 5 | 1 | 1 | 165 | 0.2 | 2343/250 | PASS |
| 533 | 24 | 5 | 48 | 48 | 7140 | 25.4 | 2343/250 | PASS |
| 535 | 24 | 5 | 48 | 48 | 7198 | 23.6 | 2343/250 | PASS |
| 538 | 24 | 5 | 30 | 30 | 4980 | 16.5 | 2343/250 | PASS |
| 539 | 24 | 5 | 30 | 30 | 4522 | 13.7 | 2343/250 | PASS |
| 540 | 24 | 5 | 7 | 7 | 1605 | 5.2 | 2343/250 | PASS |
| 542 | 24 | 5 | 2 | 2 | 370 | 1.3 | 2343/250 | PASS |
| 545 | 24 | 5 | 4 | 4 | 338 | 1.1 | 2343/250 | PASS |
| 547 | 24 | 5 | 20 | 20 | 2828 | 8.0 | 2343/250 | PASS |
| 548 | 24 | 5 | 5 | 5 | 905 | 2.5 | 2343/250 | PASS |
| 567 | 24 | 5 | 6 | 6 | 186 | 0.7 | 2343/250 | PASS |
| 568 | 24 | 5 | 2 | 2 | 512 | 1.7 | 2343/250 | PASS |
| 569 | 24 | 5 | 7 | 7 | 1967 | 6.1 | 2343/250 | PASS |
| 571 | 24 | 5 | 1 | 1 | 197 | 0.4 | 2343/250 | PASS |
| 574 | 24 | 5 | 19 | 19 | 1697 | 5.1 | 2343/250 | PASS |
| 589 | 24 | 5 | 6 | 6 | 194 | 0.6 | 2343/250 | PASS |
| 590 | 24 | 5 | 4 | 4 | 176 | 0.4 | 2343/250 | PASS |
| 602 | 24 | 5 | 2 | 2 | 536 | 1.8 | 2343/250 | PASS |
| 608 | 24 | 5 | 4 | 4 | 1024 | 3.1 | 2343/250 | PASS |
| 610 | 24 | 5 | 1 | 1 | 185 | 0.4 | 2343/250 | PASS |
| 644 | 27 | 5 | 2 | 2 | 242 | 0.8 | 21087/2000 | PASS |
| 666 | 28 | 5 | 6 | 6 | 204 | 0.7 | 5467/500 | PASS |
| 678 | 28 | 5 | 6 | 6 | 266 | 1.0 | 5467/500 | PASS |
| 728 | 32 | 5 | 6 | 6 | 756 | 2.9 | 1562/125 | None |
| 737 | 32 | 5 | 4 | 4 | 72 | 0.1 | 1562/125 | None |
| 744 | 32 | 5 | 9 | 9 | 1279 | 4.3 | 1562/125 | None |
| 754 | 32 | 5 | 60 | 60 | 3540 | 10.9 | 1562/125 | None |
| 756 | 32 | 5 | 60 | 60 | 3682 | 11.7 | 1562/125 | None |
| 772 | 32 | 5 | 4 | 4 | 78 | 0.2 | 1562/125 | None |
| 779 | 32 | 5 | 24 | 24 | 2746 | 9.0 | 1562/125 | None |
| 789 | 32 | 5 | 4 | 4 | 80 | 0.2 | 1562/125 | None |
| 793 | 32 | 5 | 6 | 6 | 120 | 0.4 | 1562/125 | None |
| 796 | 32 | 5 | 4 | 4 | 68 | 0.2 | 1562/125 | None |
| 803 | 32 | 5 | 48 | 48 | 5230 | 16.6 | 1562/125 | None |
| 805 | 32 | 5 | 4 | 4 | 308 | 1.2 | 1562/125 | None |
| 830 | 36 | 5 | 30 | 30 | 1634 | 5.4 | 7029/500 | None |
| 834 | 36 | 5 | 60 | 60 | 3374 | 10.9 | 7029/500 | None |
| 853 | 36 | 5 | 7 | 7 | 701 | 2.3 | 7029/500 | None |
strata built: 117; fully closed: 116; checked PASS: 77; total nodes 723858, CPU 2303 s

### 5.2 Larger d: cost projection [Num]

Knuth estimates (`knuth.py`; random dives, estimate 2^(L+1) − 1; [Num], heavy-tailed):

| stratum, case | d | TH | probes | mean | median | max | ms/test |
|---|---|---|---|---|---|---|---|
| 51, case 0 of 28 | 10 | 781/250 | 400 | 3.2·10⁶ | 511 | 1.1·10⁹ | 5.3 |
| 262, case 0 of 6 | 2 | 781/125 | 400 | 1 | 1 | 1 | 0.1 |

Rerun: `python3 knuth.py 5 51 pT 0 400 --tcap 45`.

* *Projection for stratum 51 (d = 10).* Suppose all 28 cases cost like case 0. Then a run needs about 10⁸ nodes at about 5 ms per node, which is about 140 CPU-h, plus a checker run of similar cost. The single 1.1·10⁹ probe dominates the mean, so the uncertainty is at least an order of magnitude either way.
* *The d = 6–10 class (168 strata, 102 of them with d = 10).* This gives of order 10³–10⁴ CPU-h with the present engine. Before any cluster run, it needs the improvements of §7.1 and more than one probed stratum.
* *d ≥ 12 (393 strata).* No projection; §6 explains why.

Only these two probes were run in the resumed session, for budget reasons (§9).

## 6. What failed or needed fixing (measured)

* *Long vectors.* In near-degenerate frames, admissibility needs vectors far beyond norm 2. In stratum 48 both
  cases reached width 1 with the fixed list, at B = 2 and at B = 3 (658 vectors). The adaptive cut closes both:
  2 327 and 3 377 nodes.
  * The adaptive cut takes the short vectors of ΓX at the box centre, by enumerating the coefficient box
    |c_i| ≤ 2·max_k|(X⁻¹)_ki|.
  * Its enumeration cap had to rise from 2·10⁵ to 3·10⁶ points (stratum 53, cases 5 and 6).
* *Degenerate frames.* Without the Minkowski cut, boxes with |det X| ≈ 2.0 < p·4/15 = 2.13 (p = 8) could not be
  closed: their short vectors are long.
* *Time cap.* Stratum 55 has 3 cases at the 60 s cap (cap, not width failure). Its vector list grows to about 250
  adaptive vectors, at 6 ms/node. Stratum 55 is still open after the resume. The rerun was skipped for budget reasons, and the command is in §5.1.
* *d = 20 is out of reach.* §3 shows that the box of half-width 32/1024 around the circulant does not close in
  60 s. The stratum box is about 60 times wider in each of 20 parameters.

## 7. Next steps

1. Extend to the d = 6–10 strata (168 strata) on the cluster with this exact pipeline. The projected cost is in
   §5.2. Before spending it:
   * add sign-branching of undetermined columns (relaxation rows become exact);
   * reuse LP bases (warm start);
   * prune the vector list per box. The cost per node grows with the adaptive list.
2. The empty-shell strata (260 with d = 20, including all eight with local minima) and d = 15 (109) need a
   different idea: a contact-set (Stage A) argument, or theory exclusions. The box engine cannot do them.
3. Merge the case reduction with the structural lemmas of the other tracks: common facet plus the stochastic
   inequality as an extra certificate kind, and block coupling. Each extra kind needs only a checker clause.
4. Integration: `check.py` is self-contained. A gate could run `check.py` on the stored d ≤ 5 pickles (the pickles in `out/d5/`) or regenerate them (about 45 CPU-min).

## 8. Files

| file | role |
|---|---|
| `bbn.py` | producer: strata, shell, maximal columns, automorphisms, cases, box tests, adaptive cuts, solve |
| `run.py` | driver for one stratum (all cases, Pool), writes a pickle with leaves and certificates |
| `check.py` | independent exact checker: case cover, cover replay, every certificate |
| `local.py` | local gate around a known frame (circulant, sum5.json minima) |
| `knuth.py` | Knuth tree-size estimate for one case |
| `triage_bb.py`, `triage_bb.json` | shell, disjoint pairs, effective dimension and block bound for the 913 strata |
| `mutate.py` | mutation tests of the checker |
| `batch.sh`, `checkall.sh`, `merge.py`, `summ.py` | batch driver, batch checker, case merge, summary table |
| `out/`, `logs/` | pickles (not for commit; regenerate) and logs |

## 9. Provenance and budget

Most of this track was inherited from the run cut off by the usage limit (28 Dec, 10:25–11:45):
* all code;
* gates 1 and 2;
* the triage;
* all 117 d ≤ 5 builds;
* the checks of 64 strata.

The resumed session found no detached job still running. It did three things:
* re-ran `checkall.sh d5`, which added 13 passing strata: 583, 589, 590, 602, 608, 609, 610, 619, 64, 644, 652, 666 and 678;
* stopped that checker deliberately at the compute budget;
* ran the two Knuth probes.

The total compute of the track is about 3 CPU-h, at the budget. That is why the 39 remaining checks, the stratum-55 rerun and wider Knuth sampling were not done. Their commands are above.

The block-rule count at T = 781/2000 is 213, against 208 at T = 0.40576. This is consistent, since T is smaller here.
