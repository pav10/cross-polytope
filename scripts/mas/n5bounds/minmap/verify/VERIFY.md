# Adversarial verification of the minmap track (28 Dec 2026)

Directory: `scripts/mas/n5bounds/minmap/verify/`. Nothing was inherited: this directory did not exist, and no minmap
job was running (checked with `ps`). Compute used: under 3 CPU-min, on 1 core.

Independent code written here:
* `vblocks.py`: the block rule (HIGHER_DIM §1.5), re-implemented from the text. It has its own shell enumeration,
  forced-disjoint test, components (union-find) and sub-index, and does not use common5. Runs in 0.3 s. It writes
  `vblocks.json`, the bP of every stratum.
* `vexact.py`: an exact re-check of every `exact_ok` row of `../results/minmap.json`. Its own parts:
  * the frame index p, from exact int64 Leibniz determinants over all 5-subsets of minimal vectors;
  * the residue group of Γ = Z^5 Q^{-1}, from an exact sympy inverse;
  * its own canonical form under all 3 840 signed permutations, with an assertion that no two s5.json strata of the
    same p collide;
  * the stratum lookup, which records *all* max-det frames.

  It also checks every max-det frame against the block bound bP: det ≥ bP must hold. Admissibility uses
  `cp4.lattice.exact_short_vectors`, the mandated rigorous tool. Run time is about 1.5 min; the log is `vexact.log`.
* The float claims were recounted with ad-hoc scripts run straight on `../results/*.jsonl`, `minmap.json`, and
  `small_index/numerics/results/examples_p_ge5.json`. The one-off scripts are not saved; the numbers are quoted below.

## Verdicts

1. **Block rule at T = 781/2000: 213 strata are excluded, all with p >= 5, which is 5 more than at 0.40576; 678 strata remain. VERIFIED.**
   * `vblocks.py` gives the same set: `matches minmap excluded_blocks.json: True`.
   * The 5 new strata are 432 and 465 (p = 20) and 870, 878 and 881 (p = 40). Each has bP = 2/5.
   * The threshold 0.40576 and the exact hd_best5 det give the same 208 strata.
   * I checked the proof by hand. The triangle inequality forces the shell: |c|_1 = 1 gives ‖cX‖ ≤ 2, and
     admissibility gives ≥ 2, so the c_i X_ik have the same sign in every coordinate. Hence the forced disjoint
     supports. Then |K_a| = |I_a| by rank. Finally det L = ∏ p_a det L_a / p, with det L_a >= D_{d_a}.
   * The constants: D_1 = D_2 = 2; D_3 = 38/27 is the Minkowski value [Cite], consistent with octahedron density
     18/19; D_4 >= vol C_4 = 2/3.
   * Tag: the rule is [P], given the Minkowski citation, and the count is [P+C].
   * The rule is sound in the data too. All 615 exact lattices together have no max-det frame in a stratum with
     bP > det. In 12 of the 13 rows that lie in block-excluded strata, det = bP exactly, so the bound is sharp there.
     None of the 107 certified minima lies in a block-excluded stratum below its bP.
2. **615 exact admissible rational lattices, each with p >= 5, a max-det frame in its stratum, and the stored det; all > 781/2000. VERIFIED [P+C].**
   * `vexact.py` reports `rows 615 verified 615`, `all > T: True`, no block-rule violations, and no duplicate strata.
   * The minimum is stratum 25, det 0.40221668306 (margin +3.000 %).
   * The 39-row has det 1358/3375. Its max-det frames are 6 in stratum 37 and 3 in stratum 39, as reported.
   * Rerun: `python3 vexact.py` (after `python3 vblocks.py`).
   * Caveat: these are upper bounds on the stratum infima only. They are not lower bounds.
3. **No p >= 5 end point below T among 1 514 end points; the minimum is 0.40221668 (stratum 25), 3.00 % above T. VERIFIED [Num].**
   * The files hold 1 514 records in total. Only 1 471 of them have a det; the other 43 are analysis errors and have no
     det. So "among 1 514" means among 1 471 usable points.
   * The minimum over p >= 5 is 0.4022166830572648.
   * The only points below T are free-hopping end points at det 0.3905 with p = 3, stratum 7, which is the circulant.
     This is a sound positive control.
4. **Margins. VERIFIED [Num]; the exact values are [P+C] by item 2.**
   * No margin is below 2 %.
   * The rows with margin below 5 % are 25 (3.000 %), 26 (3.013 %), 37 (3.015 %), 39 (3.040 %), 47 (4.412 %),
     79 (4.430 %) and 45 (4.586 %). All are of type empty, with p in 5–8.
   * Wording: "no stratum has a margin below 2 %" holds only for the *found* points. It says nothing about the true
     stratum infima, which may be lower. The tag [Num] is right, but the sentence should say "no point found".
   * 54 rows have an exact det that is lower than best_det. The gaps are below 1e-6 and come from rounding, and no
     ranking changes.
5. **Basin hopping lowered strata 26, 37, 39, 38 and 79; "the new points collapse onto ≈0.4022". REFUTED as worded (minor).**
   * The improvements are real. Each line gives the stratum, its old best, its new best, and the mode that found it:
     * 26: 0.40421 → 0.40227 (hop)
     * 37: 0.40623 → 0.40227 (hop)
     * 39: 0.41074 → 0.40237 (hop)
     * 38: 0.41232 → 0.41115 (hop)
     * 79: 0.41330 → 0.40780 (hopfree)
   * Only 26, 37 and 39 reach the 0.4022 level. Stratum 38 stays at 0.4111 and 79 at 0.4078.
   * 79 was improved by *free* hopping, not by hopping inside the stratum.
   * "None goes below 0.40221668" is true.
6. **Distribution over p. VERIFIED [Num].**
   * Spearman ρ = 0.483 over the 606 non-excluded rows. Over all 619 rows it is 0.482.
   * Stratum 629: 1322/3125 = 0.42304, exact. The p = 41 stratum is 887, at 251625/524288 = 0.47994.
   * The largest p with a margin below 5 % is 8. The largest p with a margin below 8 % is 11.
7. **72 unreached strata, including 22 and 24; 41 seeded, and all left to a larger p. VERIFIED [Num].**
   * 44 of the unreached strata were seeds.
   * Every record of strata 399, 469 and 824 errored, which leaves 41 with usable descents.
   * All 41 ended with p_true > p(Γ). There are 0 exceptions, and 10 records errored.
8. **n = 4 validation. VERIFIED [Num], with remarks.**
   * Stratum 11: 6 of 20 descents end at 0.8082200009 = D*, in final stratum 11. The REPORT's "14 strict hits of 20"
     is wrong. 6 hit D*; the remaining end points are at 0.8408 and above.
   * The quoted bests 0.8395 (8), 0.8704 (15), 0.8388 (9), 0.8395 (10), 0.8704 (14) and 0.9375 (17) are per *final*
     max-det stratum. Per seed stratum they differ; for example, seed 8 gives a best of 0.875.
   * No n = 4 record is below D*.
   * This gate is weak as a negative control. No admissible lattice can lie below D* if Theorem Z holds, so the gate
     tests only that the descent is sane and reaches ζ. It does not test the power of any exclusion.
9. **Records in block-excluded strata never go below bP: 49 records, 0 violations. VERIFIED [Num] (count wording).**
   * The 49 are record–stratum pairs from 44 distinct records. There are 0 violations.
   * The exact version of this check, item 1 above, is stronger: it covers all max-det frames of the 615 exact lattices.

No exclusion in this track removes a stratum that carries a certified minimum below its bound. The track excludes only
by the block rule, and item 1 checks it.
