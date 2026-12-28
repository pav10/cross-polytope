# n = 5 triage of the strata with p ≥ 5 (track `n5bounds/triage`)

28 Dec 2026. Target: every admissible Λ ⊂ ℝ⁵ whose max-det frame X lies in a stratum Γ = ΛX⁻¹ of index p ≥ 5 has
det Λ > T = 781/2000 (Cools–Govaert circulant, p = 3). Equivalently, |det X|/p > T on every such stratum.

**Resume note.** The previous run of this track was cut off by a usage limit and then the machine rebooted, so no
job of it was still running (`ps`, uptime 0 at resume). **Inherited, reused unchanged:** `common.py`, `strata_info.py`,
`relax.py`, `triage_run.py`, `analyze.py`, `gate4.py`, `probe5.py`, `radius.py`, `results/info4.json`,
`results/info5.json` (exact structure), `results/gate4.{json,log}` (n = 4 gate) and the first 512 of 678 strata in
`results/triage5.jsonl` (log `results/triage5.log`). **Done in this run:** the remaining 166 strata (p = 24–42,
log `results/triage5_resume.log`), the exact witnesses (`analyze.py --witness`), `block_cond.py`, `locmin_seed.py`,
`radius.py` on the 8 local-minimum strata, `summary.py`, and this report.

Tags as in STATUS: [P] proof, [P+C] proof plus exact computation with a rerun command, [Num] floating-point
numerics (not a proof), [Conj], [Cite].

## 0. Summary

* **Exact block rule at T = 781/2000 [P+C]:** it excludes **213** of the 891 strata with p ≥ 5. The earlier count at
  T = 0.40576 was 208, so this agrees: a lower T excludes more. **678** strata remain. Conditional on Theorem Z
  (D₄ ≥ 0.80822), it excludes **5 more**: 257, 295, 338, 460 and 576, all 1+4 blocks with bound 40411/100000.
* **Fixed-list relaxations [Num, upper estimates of the relaxation minimum].** The classes of the 678 are:
  * **(b) 636** strata clear T by ≥ 2 % in the estimate;
  * **(c) 0** clear T by less than 2 %;
  * **(d) 8** have a nondegenerate relaxation value below T;
  * **(e) 34** are degenerate: a singular or near-singular frame satisfies L₃.

  Every stratum in (d) or (e) has p ≤ 10. For p ≥ 11 every remaining stratum is in (b). For p ≥ 26 the margin is
  ≥ 22 %.
* **Exact witnesses [P+C].** For **40** of the 42 strata in (d) and (e), an exact rational frame with rows exactly of
  ℓ₁-norm 2 satisfies all of L₃ exactly. In 30 of these the frame has det 0. So **no fixed-list relaxation with
  r ≤ 3 can prove the target on those strata.** Strata 78 and 95 in (d), and none in (e), have no exact witness
  (rounding failed). For them the claim "below T" is [Num].
* **The 8 strata with certified local minima** (25, 26, 37, 38, 39, 45, 47, 79) all have empty shell, so the
  effective dimension is the full **20**. Five of them are in (d) or (e). The other three (45, 47, 79) clear T at
  r = 3 by only 4.4–4.7 %, and they fail at r = 5/2 (45, 47) or r = 2 (79). §4 has the table.
* **Cheapest box branch-and-bound candidates:** 123 class-(b) strata with effective dimension ≤ 6. All have
  margin ≥ 12 %, and 116 of them clear T already with L₂. They are mostly block strata (63) and common-facet strata
  (58) with p ≥ 16. The hard part of the target is not there. It is the **~300 low-p (p ≤ 15) strata with effective
  dimension 15–20 and margins of 2–25 %, plus the 42 in (d) and (e)**.

## 1. Methods

### 1.1 Structure (exact) — `strata_info.py`, inherited

For each s5.json stratum, `strata_info.py` computes:
* the forced shell (Γ-vectors with ‖c‖₁ = 1 and support ≥ 2; exact integers mod p);
* the row graph of disjoint supports (THEORY_REVIEW §2) and its blocks;
* the block bound ∏ p_a D_{d_a}/p (HIGHER_DIM §1.5) as an exact Fraction, with D₁ = D₂ = 2, D₃ = 38/27 [Cite
  Minkowski] and D₄ ≥ 2/3 [P];
* the allowed column sign patterns (no cancellation on any shell vector);
* the **effective dimension**: the maximum, over choices of n allowed column patterns covering every row, of the
  total support minus n (one ℓ₁ = 2 equation per row).

The effective dimension is an upper bound on the dimension of one frame cell after the forced-shell reduction. It
does **not** use common-facet layers, frame swap or contact information. On n = 4 it gives:
* 4 for stratum 8 (the 12 → 4 of STRATUM8);
* 8 for strata 9, 10 and 15;
* 12 for strata 17 and 11.

Rerun: `python3 strata_info.py 5` (about 100 s). The check of the block rule at three thresholds:

    python3 block_cond.py    ->  results/block_cond.json   (unconditional 213; with D_4 >= 80822/100000: 218)

### 1.2 Fixed-list relaxation [Num] — `relax.py`, inherited

The problem: minimise |det X|/p over X with rows ‖X_i‖₁ = 2, subject to ‖cX‖₁ ≥ 2 for every
c ∈ L_r = {c ∈ Γ : 0 < ‖c‖₁ ≤ r} other than the frame rows, for r = 2, 5/2, 3.
* L_r is enumerated exactly, in integers mod p. The box is complete: |t_i| ≤ ⌊r⌋ + 1.
* The solver is sequential LP with a trust region and an exact-penalty merit (HiGHS via `cp4.lp`).
* Starts: 10 per stratum for p ≤ 10 and 6 for p > 10 on L₃. Each minimiser seeds the smaller lists.

Each value returned is a feasible point, so it is an **upper estimate** of the relaxation minimum v_r, not a lower
bound.

### 1.3 Adaptive admissibility descent [Num] — inherited

The same SLP, but every lattice vector with ‖cX‖₁ < 2 (LLL plus enumeration) is added as a cut. The result is an
admissible lattice with a frame in the stratum, so it is an upper estimate of m(Γ) = inf |det X|/p. Since it is also
feasible for every list, it upper-bounds every v_r.

The reported value is v_r* = min(fixed-list value, adaptive value) and, for the 8 strata of §4, also the values
from the local-minimum seeds. **This is not sharp.** In 133 strata the fixed-list search ended above the adaptive
point. In strata 45 and 47 even the adaptive value (0.4091) was above the certified local minimum (0.4084 and 0.4077).
So the margins are optimistic, by a few percent where they are small.

### 1.4 Exact witnesses [P+C] — `analyze.py --witness`

For classes (d) and (e), the L₃ minimiser is rounded to rationals (limit_denominator(100), then 10⁻³, 10⁻⁶, 10⁻¹²).
Its rows are renormalised exactly to ℓ₁ = 2, and ‖cX‖₁ ≥ 2 is checked in Fractions for every c ∈ L₃. The exact
|det X|/p is computed in sympy. A passing witness proves v₃ ≤ that value < T, so the L₃ relaxation cannot prove the
bound. The same then holds for L₂ and L_{5/2}, which are subsets.

### 1.5 Gate on n = 4 (known answers) [Num] — `gate4.py`, inherited, `results/gate4.log`

| stratum (n = 4) | status in repo | v₂ | v_{5/2} | v₃ |
|---|---|---|---|---|
| 8 | excluded, box B&B (det > 81/100) | 0.8395 | 0.8395 | 0.8395 |
| 9 | mass B&B | 0.8388 | 0.8388 | 0.8388 |
| 10 | mass B&B | 0.8395 | 0.8395 | 0.8395 |
| 15 | excluded, box B&B (det > 81/100) | 0.8704 | 0.8704 | 0.8704 |
| 17 | box B&B | 0.9375 | 0.9375 | 0.9375 |
| 14 | open | 0.8689 | 0.8689 | 0.8689 |
| **11 (negative control, ζ)** | contains Λ_ζ | 0.7986 | 0.80822 = D* | 0.80822 = D* |
| 1, 2, 3, 0 | degenerate (DEAD_ENDS A18 for 1) | 0 | 0 | 0 |
| 4 | degenerate at r ≤ 5/2 (A18) | 0 | 0 | 0.6667 |
| 5 | | 0 | 0 | D* |

* The tool returns values above 81/100 on every stratum the repo excluded by box or mass B&B.
* It reaches D* exactly on ζ's stratum, the negative control.
* It reproduces the known degeneracies of strata 1 and 4.

This is a consistency check, not a proof that the values are the minima. The first gate run hit a
`LinAlgError: Singular matrix`; `slp` now stops on cond > 10¹².

## 2. Results: class counts [Num, except (a) which is P+C]

Class definitions:
* **(a)** excluded by the exact block rule [P+C];
* **(b)** v₃* ≥ 1.02 T;
* **(c)** T < v₃* < 1.02 T;
* **(d)** 10⁻⁶ ≤ v₃* ≤ T;
* **(e)** v₃* < 10⁻⁶ (degenerate).

| class | count |
|---|---|
| a | 213 |
| b | 636 |
| c | 0 |
| d | 8 |
| e | 34 |

Per p (p = 5 … 64):

| p | a | b | d | e | total |
|---|---|---|---|---|---|
| 5 | 0 | 0 | 0 | 5 | 5 |
| 6 | 0 | 2 | 4 | 9 | 15 |
| 7 | 0 | 3 | 1 | 2 | 6 |
| 8 | 1 | 24 | 1 | 15 | 41 |
| 9 | 0 | 9 | 2 | 2 | 13 |
| 10 | 1 | 21 | 0 | 1 | 23 |
| 11–15 | 7 | 119 | 0 | 0 | 126 |
| 16–20 | 31 | 187 | 0 | 0 | 218 |
| 21–25 | 29 | 132 | 0 | 0 | 161 |
| 26–32 | 78 | 109 | 0 | 0 | 187 |
| 33–42 | 42 | 30 | 0 | 0 | 72 |
| 48, 64 | 24 | 0 | 0 | 0 | 24 |

Full per-p rows: `results/summary5.md`. Full per-stratum table (corrected values): `results/table5_final.md`.

Class (b) by margin of v₃* over T:

| margin | strata | p range | effective dimensions |
|---|---|---|---|
| 2–5 % | 5 | 6–8 | 15 (1), 20 (4) |
| 5–10 % | 24 | 7–25 | 15 (7), 20 (17) |
| 10–25 % | 126 | 6–41 | mostly 10–20 |
| 25–50 % | 258 | 8–42 | 3–20 |
| ≥ 50 % | 223 | 10–39 | 3–20 |

* Effective dimension in (b): 3 (23), 4 (16), 5 (74), 6 (10), 7 (2), 8 (22), 9 (31), 10 (95), 12 (3), 13 (10),
  14 (9), 15 (102), 20 (239).
* Smallest list that clears T in (b): L₂ in 554 strata, L_{5/2} in 53, L₃ in 29.
* Minimum margin by p: 6: 2.1 %, 7: 4.4 %, 8: 3.4 %, 9: 5.9 %, 10: 5.7 %, 11–15: 6.6–9.3 %, 16–24: 9.5–23 %,
  25: 8.3 % (stratum 629), 26–42: ≥ 22 %.

The narrowest (b) strata, with margin < 10 %, are listed as (id, p, eff dim, margin, r_clear): (36, 6, 20, 2.1 %, 3),
(70, 8, 15, 3.4 %, 3), (47, 7, 20, 4.4 %, 3), (45, 7, 20, 4.4 %, 3), (79, 8, 20, 4.7 %, 5/2), (71, 8, 15, 5.5 %, 5/2),
(109, 10, 15, 5.7 %, 5/2), (96, 9, 20, 5.9 %, 3), (87, 8, 20, 6.1 %, 5/2), (116, 10, 20, 6.4 %, 3), (81, 8, 20, 6.5 %, 3),
(203, 13, 20, 6.6 %, 5/2), (117, 10, 20, 6.6 %, 5/2), (77, 8, 20, 7.2 %, 2), (69, 8, 15, 7.3 %, 3), (94, 9, 20, 7.5 %, 5/2),
(68, 8, 15, 7.6 %, 5/2), (134, 11, 20, 7.7 %, 5/2), (133, 11, 20, 7.8 %, 2), (92, 9, 20, 7.9 %, 5/2), (185, 12, 20, 8.2 %, 5/2),
(75, 8, 15, 8.2 %, 2), (221, 14, 20, 8.3 %, 5/2), (629, 25, 20, 8.3 %, 2), (163, 12, 15, 9.2 %, 2), (246, 15, 20, 9.3 %, 2),
(107, 10, 15, 9.5 %, 5/2), (463, 20, 20, 9.5 %, 2), (43, 7, 20, 9.6 %, 5/2).

Because the estimates are upper estimates (§1.3), some of these may in truth be in (c) or (d).

## 3. Classes (d) and (e): the strata where L₃ cannot work

In the table, "v₃ exact" is |det X|/p of an exact L₃-feasible rational frame [P+C]; "adaptive" is the admissible
upper estimate of m(Γ) [Num].

| id | p | type | eff dim | class | v₃ exact | adaptive |
|---|---|---|---|---|---|---|
| 22 | 5 | facet≥3 | 20 | e | 0 | 0.4598 |
| 23 | 5 | empty | 20 | e | 0 | 0.4288 |
| 24 | 5 | facet≥3 | 20 | e | 0 | 0.4826 |
| 25 | 5 | empty | 20 | e | 0 | 0.4068 (local min 0.40222) |
| 26 | 5 | empty | 20 | e | 0 | 0.4092 (local min 0.40421) |
| 27 | 6 | facet≥3 | 15 | e | 0 | 0.4558 |
| 28 | 6 | facet≥3 | 15 | e | 0 | 0.4364 |
| 29 | 6 | facet≥3 | 15 | d | 5/16 | 0.4531 |
| 30 | 6 | pairs | 15 | e | 0 | 0.4296 |
| 31 | 6 | pairs | 15 | e | 0 | 0.4192 |
| 32 | 6 | facet≥3 | 20 | e | 3.7·10⁻⁷ (exact rational) | 0.4486 |
| 33 | 6 | facet≥3 | 13 | e | 0 | 0.4847 |
| 34 | 6 | facet≥3 | 20 | e | 3.6·10⁻⁷ | 0.4118 |
| 35 | 6 | facet≥3 | 20 | e | 1.6·10⁻³ | 0.4129 |
| 37 | 6 | empty | 20 | d | 12329/40000 | 0.4120 (local min 0.40623) |
| 38 | 6 | empty | 20 | e | 0 | 0.4128 (local min 0.41232) |
| 39 | 6 | empty | 20 | d | 47/243 | 0.4079 (local min 0.41074) |
| 40 | 6 | empty | 20 | d | 10098/29791 | 0.4306 |
| 42 | 7 | facet≥3 | 20 | e | 0 | 0.4618 |
| 44 | 7 | facet≥3 | 20 | e | 0 | 0.4809 |
| 46 | 7 | empty | 20 | d | 920101/3694084 | 0.4536 |
| 48 | 8 | pairs | 5 | e | 1/2000 | 0.6250 |
| 51 | 8 | pairs | 10 | e | 0 | 0.4906 |
| 53 | 8 | facet≥3 | 5 | e | 0 | 0.5556 |
| 54 | 8 | facet≥3 | 8 | e | 0 | 0.5000 |
| 59 | 8 | facet≥3 | 10 | e | 0 | 0.4894 |
| 60 | 8 | facet≥3 | 10 | e | 0 | 0.4711 |
| 61 | 8 | facet≥3 | 10 | e | 0 | 0.4891 |
| 62 | 8 | facet≥3 | 10 | e | 0 | 0.4487 |
| 64 | 8 | facet≥3 | 5 | e | 0 | 0.5556 |
| 65 | 8 | pairs | 10 | e | 0 | 0.4568 |
| 66 | 8 | pairs | 10 | e | 0 | 0.4766 |
| 73 | 8 | pairs | 15 | e | 0 | 0.4375 |
| 76 | 8 | pairs | 15 | e | 0 | 0.4263 |
| 78 | 8 | empty | 20 | d | (no exact witness; float 0.3298) | 0.4753 |
| 82 | 8 | facet≥3 | 10 | e | 0 | 0.4691 |
| 88 | 8 | empty | 20 | e | 0 | 0.4557 |
| 89 | 9 | facet≥3 | 5 | e | 0 | 0.5926 |
| 90 | 9 | facet≥3 | 20 | d | 28/81 | 0.4375 |
| 95 | 9 | facet≥3 | 20 | d | (no exact witness; float 0.3327) | 0.4346 |
| 99 | 9 | empty | 20 | e | 0 | 0.4096 |
| 121 | 10 | empty | 20 | e | 0 | 0.4518 |

* **[P+C]** For the 40 rows with an exact entry, the L₃ relaxation value is below T. In particular, no relaxation by
  a fixed list with r ≤ 3 proves the target on these strata. Rerun: `python3 analyze.py --witness` (about 2 min);
  output in `results/analyze.log` and the `witness` field of `results/classes5.json`.
* **[Num]** Several strata in (e) have small effective dimension: 48, 53, 64 and 89 have 5. Their admissible
  estimates are far above T: 0.625, 0.556, 0.556 and 0.593. So the degeneracy is an artefact of the short list, not
  of the stratum. Larger r, or adaptive cuts as in a box B&B (the n = 4 strata 1 and 4 of DEAD_ENDS A18 behave the
  same way), are the natural fix there.

## 4. The 8 strata with certified p ≥ 5 local minima

`locmin_seed.py` treats the three lowest-det certified minima touching each of these strata (taken from
`small_index/numerics/results/examples_p_ge5.json`). For each it:
1. takes a max-det frame;
2. maps it into the stored s5.json coordinates by an exact signed permutation of the residue group, found by
   searching all 3 840;
3. checks that the mapped frame satisfies L₃ (minimum norm 2.0 every time, as it must);
4. runs the SLP from it on each list.

`radius.py` (3 random starts per radius) tests r = 7/2, 4, …. The v_r* below already include the seeds. All values
are [Num] upper estimates; "local min" is [P+C] from SMALL_INDEX §3.

| id | p | type | eff dim | class | v₂* | v_{5/2}* | v₃* | local min (best) | radius test |
|---|---|---|---|---|---|---|---|---|---|
| 25 | 5 | empty | 20 | e | 0 | 0 | 0 (exact) | 0.40222 | v_{7/2} ≤ 0.2456 < T |
| 26 | 5 | empty | 20 | e | 0 | 0 | 0 (exact) | 0.40421 | v_{7/2}: 0.4130 found (> local min: search miss) |
| 37 | 6 | empty | 20 | d | 0 | 0 | 0.3082 (exact 12329/40000) | 0.40623 | v_{7/2} ≤ 0.3459 < T |
| 38 | 6 | empty | 20 | e | 0 | 0 | 0 (exact) | 0.41232 | v_{7/2} ≈ 0 (degenerate); v₄: 0.4078 found |
| 39 | 6 | empty | 20 | d | 0 | 0 | 0.1934 (exact 47/243) | 0.41074 | v_{7/2}: 0.4103 found |
| 45 | 7 | empty | 20 | b (4.4 %) | 0 | 0.3642 | 0.4078 | 0.40841 | v_{7/2}: 0.4257 found (search miss) |
| 47 | 7 | empty | 20 | b (4.4 %) | 0 | 0.3615 | 0.4077 | 0.40773 | v_{7/2}: 0.4175 found (search miss) |
| 79 | 8 | empty | 20 | b (4.7 %) | 0 | 0.4087 | 0.4087 | 0.41330 | v_{7/2}: 0.4379 found (search miss) |

**Reading [Num].** Every one of the 8 has effective dimension 20: the shell is empty, so nothing is forced. Each has
an admissible point within 3–6 % of T, so any stratum-wide bound must be sharp to that level there. Fixed lists are
degenerate or below T up to r = 3 in five of them. In 45 and 47 the L₃ value is only 4.4 % above T and L_{5/2} is
below T. Seeded from the local minima, the L₃ relaxation descends below the minima: 39 from 0.4107 to 0.4079, and
37 from 0.4062 to 0.4027. So L₃ is strictly weaker than admissibility there, but still above T for 39 and 45–79 in
this estimate.

Rerun: `python3 locmin_seed.py 3` (about 12 min, one core) and
`python3 radius.py results/radius_loc.json 25,26,37,39,47,45,38,79 3` (about 1 min).

## 5. B&B candidates, ranked (class b; by effective dimension, then margin)

These are the first 40 rows of `results/summary5.md` (§ "Class b ranked"). A summary:

| rank | strata | p | type | eff dim | margin v₃* | smallest r |
|---|---|---|---|---|---|---|
| 1–23 | 775, 829, 831, 833, 842, 843, 836, 517, 835, 780, 781, 807, 581, 804, 808, 524, 583, 518, 531, 258, 763, 272, 736 | 16–36 | blocks 3+1+1 | 3 | +28 % … +92 % | 2 |
| 24–39 | 609, 652, 619, 859, 712, 701, 257, 708, 522, 356, 537, 578, 797, 801, … | 16–36 | blocks 2+2+1 / 4+1 | 4 | +44 % … +113 % | 2 |
| next 74 | (see summary5.md / table5_final.md) | ≥ 10 | mostly facet≥3 and blocks | 5 | ≥ 12 % | 2 (most) |

* All 123 class-(b) strata with effective dimension ≤ 6 have margin ≥ 12 %, and 116 of them clear T with L₂ alone.
  By the n = 4 experience (stratum 8: 4 parameters; stratum 15: 8 parameters), these should be cheap for the
  certified box B&B [Num, extrapolation]. Five class-(b) strata (257, 295, 338, 460, 576) are even excluded by the
  block rule conditional on Theorem Z.
* The 10 strata with effective dimension 6–7 and the 22 + 31 + 95 with dimension 8–10 (margins ≥ 12 %) are the
  medium tier, comparable to n = 4 strata 9, 10 and 15.
* The 102 + 239 class-(b) strata with effective dimension 15–20 hold every narrow margin (all 29 below 10 %). Box
  B&B in 15–20 dimensions with a 2–10 % margin is far beyond the n = 4 engine, whose strata had 4–12
  parameters and margins of 3.5–16 % over 81/100 in this relaxation (§1.5) [Num, order of magnitude].

## 6. What failed or is weak (measured)

* **Search quality.** The fixed-list SLP is not a reliable minimiser.
  * In 133 of 678 strata it ended above the adaptive admissible point, which is feasible for the list too.
  * In 45 and 47 both searches ended above the certified local minima.
  * In 26, 45, 47 and 79 the radius test's 3 starts at r = 7/2 ended above the local minima.

  So small margins (< 10 %) are not trustworthy as estimates of the relaxation minimum. The large margins
  (≥ 25 %, 481 strata) are much less sensitive.
* **No lower bounds.** Nothing here proves v_r > T on any stratum. That is the B&B's job.
* **Effective dimension is coarse.** It uses only shell sign patterns. Common-facet layers, frame swap and contact
  data would reduce it further, as the stochastic determinant inequality did for n = 4 stratum 15. For the 239
  empty-shell-like strata of dimension 20 there is nothing to reduce with these rules.
* **Two (d) strata (78, 95) have no exact witness.** Rationalising at denominators up to 10¹² broke a constraint.
* **Budget.**
  * This run: about 0.9 CPU-h (the 166 strata 0.65 CPU-h on 2 cores, locmin_seed 0.2, the rest small).
  * The inherited run, from its logs: about 2.8 CPU-h.
  * The total is therefore about 3.7 CPU-h, somewhat over the 3 CPU-h nominal budget, because the inherited part
    had already used most of it. Nothing more was launched once the triage was complete.

## 7. Next steps

1. **Box B&B on the 123 strata with dimension ≤ 6**, with L₂ (adaptive cuts only where L₂ stalls). Start with the
   23 strata of type 3+1+1 at dimension 3. These would be a cheap and convincing first batch: 123 of 678. First
   validate on n = 4 stratum 8 with its negative control, as the STRATUM8 engine was.
2. **A coupled block rule for the 98 block strata in (b).** The exact block bound uses only ∏ p_a D_{d_a}/p. All
   block strata left have p ≥ 16 and margins ≥ 28 %, which suggests that an exact bound using the residue coupling
   (the frame is block-diagonal up to the forced supports) may exclude them without a B&B [Conj].
3. **Low-p strata (p ≤ 15, ~150 strata, dimension 15–20)** need contact-set or adaptive-cut methods, not fixed lists.
   Strata 25, 26, 37, 38 and 39 (p = 5, 6) are the hardest: degenerate or below T to r ≥ 7/2, with admissible
   points 3–5 % above T.
4. **Sharpen the estimates where they matter.** Run more starts on the 29 narrowest (b) strata and on the 42 in (d)
   and (e), seeded from all known local minima (the r5 runs of `small_index/numerics`). This would correct the
   (b)/(c)/(d) boundary before any B&B is planned.
5. **Larger radius for the (e) strata of dimension 5–10** (48, 53, 54, 64, 89, 51, 59–62, 65, 66, 82). Their
   admissible estimates are ≥ 0.45, so an L_r with r ≈ 4, or adaptive cuts, should make them (b) candidates.

## 8. Files

* Code (this directory):
  * `common.py`: exact structure;
  * `strata_info.py`, `block_cond.py`: exact;
  * `relax.py`, `triage_run.py`, `radius.py`, `locmin_seed.py`: [Num];
  * `analyze.py`: classes and exact witnesses;
  * `summary.py`: final tables;
  * `gate4.py`, `probe5.py`.
* Results (`results/`):
  * `info5.json`, `block_cond.json`;
  * `triage5.jsonl` (678 strata) with `triage5.log` and `triage5_resume.log`;
  * `classes5.json` (with witnesses), `summary5.json`, `summary5.md`, `table5_final.md` (supersedes `table5.md`);
  * `locmin_seed.{json,log}`, `radius_loc.{json,log}`, `gate4.{json,log}`.
* Rerun order:

      python3 strata_info.py 5; python3 block_cond.py
      setsid nohup python3 -u triage_run.py results/triage5.jsonl 8 10 2 4500 > results/triage5.log 2>&1 < /dev/null &   (resumable)
      python3 analyze.py --witness; python3 locmin_seed.py 3; python3 summary.py
