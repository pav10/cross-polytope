# Adversarial verification of the n = 5 triage track (`scripts/mas/n5bounds/triage/`)

28 Dec 2026. Fresh verifier run. No earlier verifier output was in this directory, so nothing here is inherited.
No detached job of this track was running at start; the python jobs seen in `ps` (blocklp.py, table.py) belong to
other tracks (engine, minmap) and were left alone. Compute used: about 5 CPU-minutes, one core.

Independent code written here, reading only `s5.json`, `data/strata.json` and the triage's stored float output:
* `vblock.py`: my own shell enumeration, disjoint-support graph, blocks, p_a and the exact block bound. It also
  checks that every `residues` list is a group of order p. Output: `vblock.json`.
* `vwit.py`: my own L_3 enumeration, my own Fraction determinant. It rebuilds each witness frame from the stored
  float minimiser by the rounding named in `classes5.json`, then checks it exactly. Output: `vwit.json`.
* `vsum.py`: recounts every [Num] count from `summary5.json`, and recomputes the effective dimension of all 678
  strata with my own code (brute force over column supports).
* `vwit_r.py`: the exact rounding check for the r < 3 claims on strata 45, 47 and 79.

## Verdicts

| # | claim (short) | tag claimed | verdict |
|---|---|---|---|
| 1 | block rule: 213 / 678 at 781/2000; 208 at 0.40576; 180 at 1/2 | [P+C] | VERIFIED |
| 2 | under Theorem Z: 257, 295, 338, 460, 576 also excluded | [P+C] cond. Z | VERIFIED |
| 3 | classes b 636, c 0, d 8, e 34; d/e have p ≤ 10 | [Num] | VERIFIED |
| 4 | 40 exact L_3 witnesses below T, 30 with det 0; none for 78, 95 | [P+C] | VERIFIED |
| 5 | the 8 local-minimum strata: dim 20, classes, exact values, margins | [Num]/[P+C] | VERIFIED (one table slip) |
| 6 | 123 cheap (b) strata of dim ≤ 6; the 23 of dim 3 | [Num] | VERIFIED |
| 7 | the 29 (b) strata with margin < 10 % have dim 15 or 20 | [Num] | VERIFIED |
| 8 | n = 4 gate | [Num] | VERIFIED (weak gate) |
| 9 | 133 search misses; 45 and 47 above the local minima | [Num] | VERIFIED |

### 1. Block rule [P+C] — VERIFIED

`python3 vblock.py` (0.5 s):
* T = 781/2000: 213 excluded, all with p ≥ 5 (0 with p < 5). 891 − 213 = 678.
* T = 1268/3125: 208.
* T = 1/2: 180 with the strict test. With ≥ it would be 196, so HIGHER_DIM's 180 is the strict count.
* The rule is sound. Shell c (‖c‖₁ = 1) gives equality in the triangle inequality, column by column. So c_i c_j > 0
  and d_i d_j < 0 force disjoint row supports. Blocks are the components of the complement graph, and X is
  block-diagonal up to permuting columns. Γ ∩ ℝ^{I_a} has index p_a, and its image is admissible in dimension d_a,
  so |det X_a| ≥ p_a D_{d_a}.
* The constants are unconditional: D₁ = D₂ = 2, D₃ = 38/27 [Cite Minkowski] and D₄ ≥ vol C₄ = 2/3.
* The excluded set is identical to the triage's class (a).
* No excluded stratum carries a certified local minimum: all 8 local-minimum strata have an empty shell and one block
  (bound 0).
* Known answer: the same code on n = 4 at 81/100 excludes exactly the 16 strata
  {18, 20–24, 26, 27, 29, 32–38} (THEORY_REVIEW's 15 plus 18).

### 2. Conditional on Theorem Z — VERIFIED

With D₄ = 80822/100000 (< D*), `vblock.py` finds exactly 257, 295, 338 (p = 16), 460 (p = 20) and 576 (p = 24). All
are 1+4 with bound 40411/100000 > 781/2000. The tag "conditional on Theorem Z" is correct: only the lower bound
D₄ ≥ D* is used.

### 3. Class counts [Num] — VERIFIED

`python3 vsum.py`:
* `summary5.json` and `classes5.json` both give b 636, d 8, e 34 and no c.
* Recomputing the class from min(v₃, adaptive) with the stated thresholds gives no mismatch.
* The 42 (d)/(e) strata have max p = 10, and no p ≥ 11 stratum is outside (b).
* `triage5.jsonl` has exactly the 678 unexcluded ids, no duplicates.

The classes are upper-estimate classes. Since v₃* is only an upper estimate, a (b) stratum may truly be (c) or (d).
The track says so.

### 4. Exact witnesses [P+C] — VERIFIED

`python3 vwit.py` (2 s). For all 40 strata:
* my own L_3 sizes equal the stored ones;
* every row has ℓ₁ exactly 2;
* min over c ∈ L_3 of ‖cX‖₁ is exactly 2;
* |det X|/p < T, and it equals the stored value in every case.

Of the 40, 30 have det 0; 32, 34, 35 and 48 have tiny positive values; 29, 37, 39, 40, 46 and 90 have the listed
fractions. 78 and 95 have no witness. The conclusion is correct for every r ≤ 3, since L_r ⊆ L_3.

Caveat on scope: this shows the r ≤ 3 list relaxation *with the row equalities only* fails. A relaxation that
added further constraints (sign or cell rows, common-facet layers) is not covered.

### 5. The 8 local-minimum strata — VERIFIED, with one slip in REPORT §4

* All 8 have an empty shell (`vblock.py`), so the effective dimension is 25 − 5 = 20. My own effective-dimension
  code agrees.
* 25, 26 and 38 are (e). 37 and 39 are (d), with exact values 12329/40000 and 47/243 (checked in claim 4).
* Margins at r = 3, from `summary5.json`: 45 is 4.43 % (v₃* = 0.40780), 47 is 4.41 % (0.40773, the local-minimum det
  itself), 79 is 4.66 %.
* "Falls below T at a smaller r":
  * **47 at r = 5/2 and 79 at r = 2: now [P+C].** My exact rounding of the stored fixed-list frames gives
    L_{5/2}- and L₂-feasible frames with det 0. So does 45 at r = 2.
  * **45 at r = 5/2: only [Num].** The value 0.3642 comes from a seeded run; its frame is not stored. The stored
    fixed-list frame has 0.4010 > T.
* **Slip.** REPORT §4 lists v_{5/2}* = 0.3615 for stratum 47, but `summary5.json` has v_{5/2} ≈ 3·10⁻¹⁵
  (degenerate, exact det-0 witness above). The conclusion "below T" is unaffected.
* Minor slip in REPORT §2: the smallest r that clears T in (b) is L₂ in 554, L_{5/2} in 52 and L₃ in 30, not 53/29.
  Stratum 45 moved to r = 3 after the seeds.
* I did not re-derive the exact signed-permutation map of the local minima into s5.json coordinates; I relied on
  `locmin_seed.json`. Its start frames have L₃ minimum 2.0 in floats.

### 6. Cheap B&B candidates [Num] — VERIFIED

* 123 (b) strata have effective dimension ≤ 6. The minimum margin is 12.04 %. 116 clear T at r = 2: both
  v₂* > T and r_clear = 2.
* Effective dimension 3: 23 strata, all (b), all 3+1+1, p 16–36, margins 28.0–92.1 %.
* The effective dimension recomputes identically for all 678 strata.
* "Cheapest" is an extrapolation from n = 4 [Num, heuristic], as tagged.

### 7. Narrow (b) strata [Num] — VERIFIED

There are 29 with margin < 10 %, p from 6 to 25, effective dimension 20 (21 strata) or 15 (8). The list matches
REPORT §2 entry by entry.

### 8. n = 4 gate [Num] — VERIFIED as reproducible; the gate is weak

* `gate4.py … 24` reruns deterministically and reproduces `gate4.log` value for value:
  * 8: 0.8395 = 68/81, the exact stratum-8 lattice of STRATUM8;
  * 9: 0.83875 = D₉ (STATUS);
  * 10: 0.8395;
  * 15: 0.8704 = 544/625;
  * 17: 0.9375 = 15/16;
  * 11: D* at r = 3 and 0.79861 at r = 2;
  * 1, 2, 3, 0: 0; 4: 0 at r ≤ 5/2 and 2/3 at r = 3.
* Status in the repo: 9, 10 and 17 are excluded by the mass and box B&B (STATUS; `EXCLUDED_REALIZATIONS`), so
  "excluded by branch-and-bound" holds.
* Weakness, measured: with the script's default K = 12 starts, two values change.
  * Stratum 9 at r = 3 returns 0.8704, 3.8 % above the attained 0.83875.
  * Stratum 11 at r = 5/2 returns 0.80787 < D*. So the REPORT §1.5 entry "v_{5/2}(11) = D*" is a search miss, and
    v_{5/2}(11) < D*.

  Logs: `gate4_rerun_K12.log`, `gate4_rerun_K24.log`. Values above 81/100 are upper estimates, so the gate shows
  consistency, not that these relaxations prove 81/100.

### 9. Search misses [Num] — VERIFIED

* 133 strata have vsearch₃ > adaptive + 10⁻⁹ (the same count at 10⁻⁶).
* Stratum 45: fixed-list 0.40969 and adaptive 0.40908, both above its local minimum 0.40841.
* Stratum 47: both 0.40908, above its local minimum 0.40773.
* The adaptive points are admissible in floats only, so "feasible for every list" is [Num].

## Incident (disclosure)

My first gate rerun (`python3 gate4.py`, run from the triage directory) overwrote the untracked file
`../results/gate4.json`, which is outside my directory. I then reran `gate4.py 11,8,15,17,9,10,14,1,2,3,4,5,0 24`,
which reproduces `gate4.log` exactly (the runs are deterministic). So `gate4.json` now holds that full K = 24 run. The
original JSON may have held only the strata after the logged crash. `gate4.log` is untouched. Copies of my runs are
here: `gate4_rerun_K12.{json,log}`, `gate4_rerun_K24.log`.

## Rerun

    cd scripts/mas/n5bounds/triage/verify
    python3 vblock.py; python3 vwit.py; python3 vwit_r.py; python3 vsum.py      # < 2 min total
