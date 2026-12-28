# Adversarial verification of the n5bounds/theory track (28 Dec 2026)

Directory `scripts/mas/n5bounds/theory/verify/` (written only here). No earlier verify run existed, so nothing is
inherited. No detached job of the theory track was running at the start (`ps`).
Compute used: about 0.7 CPU-h on at most 2 cores.

## Tools written here (independent of the theory track's code)

| file | what it does | rerun |
|---|---|---|
| `rules_recheck.py` | my own implementation of the shell, the forced-disjoint blocks, R1 and R5 (own canonical form and own n = 4 lookup). It compares the result with `results/status_p5.json` | `python3 rules_recheck.py` (0.3 s) |
| `frames_check.py` | for all 325 n = 5 local minima in `small_index/numerics/results/sum5.json` (the Cools–Govaert lattice included), it enumerates **every** frame of 5 independent contacts, computes Γ = ℤ⁵C⁻¹ exactly (integer adjugate, checked), identifies the stratum by its own signed-permutation canonical form, and compares det with the bound the track claims for that stratum | `python3 frames_check.py` (~6 min) → `logs/frames_check.log` |
| `tamper.py` | 7 tampered versions of `certs/n4lp_28.json.gz`, each run through `check_blocklp.py` | `python3 tamper.py <scratch dir>` → `logs/tamper.log` |
| `fullsearch.py` | [Num] Powell penalty search over full 5×5 frames, **without** the block reduction | `python3 fullsearch.py SID,SID seed secs` → `logs/fullsearch_*.log` |

## Verdicts

### C1. All 41 R4 strata pass `check_blockbb.py` at T = 781/2000 [P+C]: VERIFIED
* The logs hold exactly one `CHECK PASS n=5 sid=… T=781/2000` line for each of the 41 sids.
* Every sid has a certificate in `certs/`.
* My own block computation gives the patterns 33 × (1,1,3) and 8 × (1,2,2).
* I reran `check_blocklp.py` (which also accepts R4 certificates) on `n5_609` and `n5_775`: PASS (`logs/replay.log`).
* Line-by-line reading of the checker found **one latent hole** (see C2). It is not exercised: I scanned all 64
  shipped certificates and none contains a zero constraint row.

### C2. R4′ is sound [P]: VERIFIED (proof), with a checker hole to fix
I checked the proof step by step.
* Singleton components are axis rows ±2e_k. The other components have disjoint supports of size exactly d_a, by
  rank, so X is block diagonal and ‖cX‖₁ = 2‖c_R‖₁ + Σ_a‖c_{B_a}X_a‖₁.
* The minimum over the axis lifts is 2·Lee(g_R), which gives (A).
* The symmetry steps (signed permutations of block coordinates, and negating frame row i when G is invariant) keep
  Γ and the isometry class.
* The secant is correct: at z = l, (u+l)l/(u−l) − 2ul/(u−l) = −l, and at z = u it gives u. Since |z| is convex,
  |z| ≤ chord, so r_j ≥ 0 is a valid relaxation.
* The structural rows are right (t_{d−2} ≥ last entry ⇔ Σt + t_{d−2} − 2S ≥ 0).
* The box maximum of a linear form is taken at the right corner.
* D leaves are correct: det is affine in each row, the vertex principle applies, and the comparison is strict.
  The coupling floor is valid because any lift choice may be used for the other blocks.
* I leaves are correct: Σ|linear| is convex, so its maximum is at product corners.
* S and P splits cover the parent box by two closed boxes.

**Hole (checker, not proof):** `check_blocklp.py` and `check_blockbb.py` validate a constraint row by "some residue g
with g_B ≡ c_B and 2p − 2·Lee(g_R) ≥ rhs". For c_B = 0 the residue g = 0 matches and allows rhs = 2p, but c = 0 is
not a lattice vector.
* `tamper.py` t4 shows this. Appending the row (0,…,0 | 2p) and making every leaf an I leaf on it gives
  **CHECK PASS** (`logs/tamper.log`).
* No shipped certificate contains such a row, so no claimed exclusion is affected.
* Fix: reject c_B = 0 unless rhs ≤ 0, or require g ≠ 0 with c_B ≠ 0. The theory track owns the checker, so I did not
  edit it.

### C3. Validation: n = 4 strata 28 / 31, negative control, tamper tests [P+C]: VERIFIED, with one correction
* Reran: `blocklp.py 4 28 1.1 --obbt` followed by `check_blocklp` gives PASS (434 leaves, 12 L). The shipped
  `n4lp_28` and `n4lp_31` certificates also PASS (`logs/pos28.log`, `logs/replay.log`).
* Negative control `blocklp.py 4 28 1.135 --obbt --tlim 90`: does not close (95.8 %, 322 unresolved, 12.7 s).
  * **Correction:** the candidates reported are |det X| ≈ **9.08 = p·T**, not ≈ 9.0 (`logs/neg28.log`).
  * They only show boxes whose det is just under the threshold. This run does not show the sharp value 9/8.
  * The control still does its job, since the engine does not close above the sharp value.
* Tamper tests (my own, saved):
  * T raised: FAIL;
  * multipliers zeroed: FAIL;
  * floor inflated: FAIL;
  * root dropped: FAIL;
  * negative multiplier: FAIL;
  * cut outside the box: FAIL;
  * **zero constraint: PASS** (the hole of C2).

### C4. 19 strata of pattern 2+3 (p ≥ 26) excluded by R4′ [P+C]: VERIFIED
* Each of the 19 sids has a `CHECK PASS … T=781/2000 … (L …)` line in `logs/lp23c_{a,b}.log`.
* `results/bb_23lp.jsonl` shows `closed` and `closed_fraction 1.0` for each.
* My own block computation gives the pattern (2,3) for all 19.
* I reran the replay of `n5lp_844`: PASS.
* No shipped certificate has a zero constraint row.
* [Num] Adversarial full-space search, without the block reduction, found nothing below T: lowest feasible det
  0.709 (630), 0.701 (703), 0.620 (844).
  * Caveat: this search is weak. On the known-answer stratum 25 it reached only 0.483, against the certified local
    minimum 0.4022.
  * So it is a sanity check, not evidence of sharpness.

### C5. Totals: 278 excluded (213/41/19/5), 613 open (580/22/11), none dependent on Theorem Z [P+C]: VERIFIED
* `rules_recheck.py` (own code) reproduces R1 = 213 and R5 = {257, 295, 338, 460, 576} with **zero mismatches**
  against `status_p5.json`.
* The R4/R4′ sids are exactly the 60 CHECK-PASS sids.
* The open set splits as 469 + 75 + 36 = 580 connected, 22 of 2+3 (all p ≤ 24), and 11 of 1+4.
* The constants used are D₁ = D₂ = 2, D₃ = 38/27 [Cite Minkowski], D₄ ≥ 2/3.
* R5 uses the n = 4 realization-wide bounds:
  * for n = 4 stratum 10, PAIR_BOUNDS (STATUS §3: "D > 81/100 for every realization of 9 and 10");
  * for 12, 13 and 16, **FACET_LAYERS** (det ≥ 5/6, STATUS "Facet-layer obstruction").
  * The track's table attributes 12, 13 and 16 to the "THEORY_REVIEW block rule". This is a minor misattribution;
    the bound 5/6 ≥ 81/100 is realization-wide.
  * None of these uses Theorem Z.

### C6. None of the 8 local-minimum strata is claimed [P+C]: VERIFIED (stronger form)
* `status_p5.json` marks 25, 26, 37, 38, 39, 45, 47 and 79 as `open` (type `empty`), and my R1/R5 recheck claims
  none of them.
* Stronger, and independent of the stratum-id mapping: `frames_check.py` enumerated all **4 743 974** frames of
  minimal vectors of all 325 n = 5 local minima, the CG lattice included.
  * **No frame lies in any stratum the track claims** (R1/R4/R4′/R5).
  * So there are 0 violations: no local minimum sits below a claimed bound, and the CG lattice (det = T) has no
    frame in an excluded stratum.
  * All 29 133 CG frames have p ≤ 4.

### C7. Forecast: 22 strata of 2+3 with p ≤ 24 close in 4–25 min each; 1+4 out of reach [Num]: see below
* `logs/probe_23_589.log`: 43.6 % in 90 s. `logs/probe_14_812.log`: 0.019 % in 90 s, with 4 103 unresolved boxes
  out of 4 876. Both match the claim.
* The 189 figure (16.6 % in 150 s) has no log.
* My rerun of 589 with `--tlim 900`: see the result appended below.

## Recommended fixes
1. Add to both checkers: a constraint with c_B = 0 is valid only if rhs ≤ 0 (or skip g = 0 when c_B = 0).
2. REPORT §4.3/§4.7: the negative-control candidates are at |det X| ≈ p·T = 9.08, not at 9.
3. REPORT §5: strata 12, 13 and 16 are excluded by FACET_LAYERS (det ≥ 5/6), not by the THEORY_REVIEW block rule.
4. Save the inline tamper test (or adopt `verify/tamper.py`).

## Appended: the 589 rerun [Num]
* Command: `python3 blocklp.py 5 589 781/2000 --obbt --tlim 900` (`logs/probe589_900.log`).
* Result: **closed** in 215 s (79 374 boxes, 0 unresolved, no candidates).
* This run wrote no certificate and was not replayed, so it is **not** an exclusion. Stratum 589 stays open until
  `./run_lp23c.sh` builds its certificate and `check_blocklp` replays it.
* It supports the 2+3 forecast: 3.6 min here, at or below the low end of 4–25 min.
* The forecast for the other 21 strata, and the claim that 1+4 is out of reach, remain [Num] and plausible.
  Verdict on C7: VERIFIED as a [Num] statement for 589 and 812, UNCLEAR for the 21 strata not run.
