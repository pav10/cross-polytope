# Adversarial verification of the n5bounds/engine track (28 Dec 2026)

All files of this check are in `scripts/mas/n5bounds/engine/verify/`. Commands run from `scripts/mas/n5bounds/engine/`.
No job of the old engine run was still running (the processes on the machine were other tracks: triage_run, minmap, blocklp).
Compute used: about 0.5 CPU-h on at most 2 cores.

## A. Line-by-line review of `check.py` (the decisive checker)

`check.py` does not import `bbn.py`. I found no soundness gap. The points I checked:
* *Stratum data.* It reloads Γ from `s5.json`. Every one of the 913 residue sets has exactly p elements, so it is the
  full group and not a generator list. I checked this myself.
* *Shell constraints.* It takes ‖c‖₁ = 1 by brute force over |a_k| ≤ p, which is complete. Weak-sign agreement per
  column is equality in the triangle inequality. Allowed columns are closed downward, so maximal columns suffice.
  The cover runs over multisets of n normalised maximal columns with nonzero rows, under Γ-automorphisms
  (c ↦ cT⁻¹, consistent with `rowact`) and column signed permutations (`colcanon`).
* *Parametrisation.* It uses N·X, with the last entry of each row equal to 2N − Σv, and root box [0, 2N]^d.
  Points outside the simplex are only extra, and `dom` removes them.
* *Certificates.* Each one is valid as coded:
  * `vdet`: multi-affine minimum at the vertices.
  * `mink`: vol{‖x‖₁ ≤ 2} = 4ⁿ/n!, so det Λ < 2ⁿ/n! gives a contradiction.
  * `vinf`, `vvec`.
  * `relax`: secant slope (h+l)/(h−l), intercept −2hl/(h−l).
  * Farkas combination with y, z ≥ 0 and dyadic rounding.
  * `lpdet`: det − g·(v−c) is multi-affine.
  * `tdet` / `lpdetH`: the exact gradient is right, and the |S| ≥ 2 remainder Π(R_i + r_i) − ΠR_i − Σ r_iΠ_{j≠i}R_j
    is right. r_i² ≥ Σh_j² + (Σh_j)² holds, and the square roots are rounded up.
* *Replay.* It is deterministic, closed boxes cover the parent, and a box of width 1 that is not a leaf fails.

Small inaccuracy: the docstring says it checks "the threshold equals the one claimed", but it only prints it. I
checked separately that all 77 pickles have TH = p·781/2000, the right sid, n and p, `local` unset, no `root`, every
case closed, and ncases matching. The 77 logs all contain `CASES-COVER True` and `CHECK PASS`.

## B. Reruns and independent tests

| test | result |
|---|---|
| n = 4 stratum 8 at 81/25, fresh build + check (`verify/gates.log`) | 11/11 closed, 4 599 nodes, CHECK PASS |
| stratum 8 control at 17/5 | case 9 fail_width (stalls) |
| `mutate.py` on the fresh s8 pickle | TH-raise, dropped leaf, corrupt vector: all CHECK FAIL (9/1/9 failing cases; REPORT says 9/1/11, immaterial) |
| stratum 15 at 486/100, re-check of the stored pickle (`verify/s15_recheck.log`) | CASES-COVER True, 107 860 leaves, CHECK PASS (190 s) |
| stratum 15 control | inherited log only (`logs/n4_s15_control.log`: 2 cases fail_width); not rerun |
| local circ 0.99 h8 + check | closed 459 nodes, LOCAL CHECK PASS |
| local circ 1.00 h8 | not closed (killed at 200 s); forced anyway since the box contains X₀ with \|det\| = TH |
| local min0 0.99 h4 + check / 1.01 h4 | closed 7 nodes, LOCAL CHECK PASS / fail_width. No box coordinate is clipped at 0 or 2N |
| local circ 0.99 h32, tcap 60 | cap at 43 286 nodes (REPORT: 30 268; load-dependent), not closed |
| fresh builds + checks of d5 strata 48, 258, 547 (`verify/recheck.log`) | all CHECK PASS |
| stored-pickle re-checks 57, 139, 299 | all CHECK PASS |
| own exact re-check (sympy det, own X(v)) of non-LP leaves of s258, s48 (`indep_leaves.py`) | 0 failures (40 + 823 leaves) |

### B.1 Negative controls with known frames (own code: `frames_in_strata.py`, `negctl_frames.py`, `leaf_of_frame.py`)

* **Local minima.** No certified local minimum of `sum5.json` has any frame (of any index) in one of the 116 closed
  d ≤ 5 strata, by enumeration of all n-subsets of contacts. These strata have p ≥ 8, more than any minimum's index.
  So the "automatic refutation" condition cannot occur. Every minimum also has det ≥ 0.3905 = T.
* **Restricted descents.** The minmap track's restricted descents have frames in 107 of the 116 strata. Their
  smallest det Λ is 0.4938 (stratum 376), which is above T. I found these frames myself from the contacts and
  identified their strata with my own canonical form. The lattices were re-verified admissible (float, coefficient
  box from Y⁻¹): 48, 53, 57, 258, 266, 376, 547, 736.
* **Negative controls.** I ran the engine at TH = 1.02·|det X_known| (`verify/negctl.log`). It did **not** close in any
  of the 7 strata tried (48, 53, 258, 266, 376, 547, 736), with 14 fail_width cases.
* **Landing test (strongest independent test).** Each known admissible frame was mapped by every Γ-automorphism and
  column signed permutation into every case of the stored pT pickle. It lands in 12–256 leaves per stratum. *Every*
  such leaf carries a determinant certificate (vdet/lpdet), and none carries an emptiness certificate
  (dom/vinf/vvec/lpinf/mink). So the case cover and the v ↔ X map agree with real admissible frames.

## C. Verdicts

1. Gate 1 [P+C]: VERIFIED. I reran s8 with its control and the s15 check. The s15 control was not rerun.
2. Gate 2 [P+C for closures]: VERIFIED as a statement about the stated boxes. The minimum is a float point and TH
   is 0.99·(rationalised float det). So it certifies the box as given, nothing about the exact minimum.
3. 77 strata [P+C]: VERIFIED. The tags are right, and the logic and the checker are sound on review. 6 of the
   strata were rechecked, 3 of them from fresh builds. The negative controls and the landing test pass. Caveat: the
   strata list `s5.json` (913 strata) itself is taken as given. Its completeness is another track's claim.
4. 39 closed, unchecked [Num]: VERIFIED as stated. `summary_d5.json` and the logs show every case closed and no
   check run. 701 shows a "running" check that never finished. The tag [Num] is right until `checkall.sh d5` passes.
5. Stratum 55 cases 11, 13, 14 at cap [Num]: VERIFIED (`logs/d5/s55.log`: status `cap` at 60–63 s, not
   fail_width). Known frame in s55: det Λ 0.5 (minmap), so the stratum is not contradicted.
6. Knuth stratum 51 [Num]: VERIFIED as arithmetic on the log. 28 × 3.24·10⁶ × 5.26 ms ≈ 132 CPU-h. The extrapolation
   from one case of one stratum to "per d = 10 stratum" is weak. The mean is dominated by one probe (1.07·10⁹/400 ≈
   2.7·10⁶ of the 3.24·10⁶), so it is more likely an underestimate. Also, the adaptive list persists across dives.
7. d = 20 out of reach [Num]: VERIFIED as a measurement, a judgement rather than a proof. The h = 32 box does not
   close (I reproduced this). The triage gives 260 d = 20 strata, and all 8 local-minimum strata have empty shell and
   d = 20. Nit: REPORT §6 says the stratum box is "about 60 times wider". Half-width 1024 vs 32 is 32×.
