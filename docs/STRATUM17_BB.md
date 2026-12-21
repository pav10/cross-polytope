# Stratum 17 by the certified box branch-and-bound — pilot

**Superseded by COMMON_FACET §§7–8.** The exact 26-test proof now
excludes stratum 17. Run `python3 verify/verify_stratum17.py` for the
81/100 bound or add `--strong` for 9/10. The original pilot follows.

19 December 2026. **Status: pilot [Num forecast]; certified sub-boxes [P+C] for 2.1 % of the domain; no result for the
stratum yet.** Route recommended by STRATEGY_REVIEW §2, step 1.1. Engine: `scripts/stratum15_bb/{bbgen,bbcertgen}.py`
(the one that proved Theorems 15 and 8), unchanged. Driver: `scripts/stratum17_bb/s17.py`.

## 1. Set-up [P] (STRATUM15_BB §5)
Γ₁₇ = ℤ⁴ + ℤ(0,⅓,⅓,⅓) + ℤ(½,0,½,½), p = 6; target |det X| > 486/100 (det Λ > 81/100). The unit-shell vector
(0,⅓,⅓,⅓) puts rows 2–4 on one facet: after ambient sign changes they are ≥ 0 with sum 2. X₁ = s ⊙ u with
s ∈ {(++++), (+++−), (++−−)} (column permutations and X₁ ↦ −X₁, a frame symmetry), u sorted inside each sign
class, and X₃(1) ≤ X₄(1) (frame swap c₃ ↔ c₄). 12 parameters per pattern; det is multilinear. Constraints: the 27
vectors of norm ≤ 2 that the facet functional does not make automatic. `s17.py vectors` checks the group against
`data/strata.json` and the two frame maps.

Relaxed minimum under these vectors: 15/16 = 0.9375 (|det X| = 45/8), attained by an exact admissible lattice
[Num minimum, STRATEGY_REVIEW §1.2]. So the B&B should terminate: margin 15.7 %.

## 2. Pilot (each sub-box = 1/64 of a pattern's root box, or 1/512 for K = 9)
| box | nodes | leaves | kinds | exact check | time (build + check) |
|---|---|---|---|---|---|
| (0,6,53) | 3 625 | 1 813 | lpinf, vinf | 0 failures, cover ✓ | 10 + 11 s |
| (2,6,46) | 2 489 | 1 245 | lpinf, vinf | 0 failures, cover ✓ | 7 + 8 s |
| (1,6,38) | 66 211 | 33 106 | lpinf, vinf | 0 failures, cover ✓ | 193 + 224 s |
| (2,6,37) | 214 687 | 107 344 | lpinf, vinf, 5 lpdet | 0 failures, cover ✓ | 628 + 635 s |
| (0,9,277) | 69 721 | 34 861 | lpinf, vinf | 0 failures, cover ✓ | 196 + 202 s |
| (0,9,278) | 37 005 | 18 503 | lpinf, vinf | 0 failures, cover ✓ | 105 + 108 s |
| (0,6,34) — holds the 15/16 lattice | > 3.85·10⁶ | — | — | timed out at 3 h | — |

* **Negative control.** Box (0,6,34) at |det X| > 57/10 (> 45/8) stalls on a box around a frame equivalent to the
  15/16 lattice, as it must (`results/stratum17_bb/control_p0_I34_th5.7.log`).
* **Speed** ≈ 340–360 nodes/s per core; the exact check costs about as much as the build.
* **The cost is infeasibility, not det.** Almost every leaf is lpinf/vinf: the work is proving the 27-vector
  relaxation empty on small boxes, not bounding det near the minimum.

## 3. Forecast [Num]
Knuth sweep over all 192 sub-boxes (60 probes each, `knuth_sweep.py`, `results/stratum17_bb/knuth_K6.json`):
sum of means 2.15·10⁷ / 2.29·10⁷ / 1.96·10⁷ nodes for patterns 0 / 1 / 2, total **6.4·10⁷** (STRATUM15_BB §5.1
had 1.6·10⁷ from 150 root probes). The heavy boxes are 32–34 and 0, 2 of every pattern (13 boxes above 10⁶).
On finished boxes the actual size was 1.0–2.5× the Knuth mean, and box (0,6,34) exceeded its 3.5·10⁶.

**Expected: ≈ 0.6–1.6·10⁸ nodes, 100–250 CPU-h including the exact check; a heavy tail could double it.**
As a 100-task array that is a few hours of wall time. STRATEGY_REVIEW's "15–20 CPU-h plus 3× replay" was low.

## 4. Running it (Pavlo's cluster)
```
python3 scripts/stratum17_bb/s17.py plan       # 277 boxes: 188 at K = 6, the 13 heavy ones as 8 children each
sbatch --array=0-99 scripts/stratum17_bb/slurm_s17.sbatch
python3 scripts/stratum17_bb/s17.py plan       # after the array: timed-out boxes -> 8 children
...                                            # resubmit until `s17.py status` prints STATUS done
```
One JSON per finished box in `results/stratum17_bb/run/` (upload that directory). A box whose exact check or cover
fails, or that stays unresolved at width 10⁻⁵, is listed as FAILED and is never split: it would mean the relaxed
minimum is below 4.86 somewhere, and must be looked at. Memory ≈ 1.3 KB per leaf (≤ 2 GB per box).

## 5. Possible speed-ups (not needed for the run)
* The leaves are infeasibility leaves, so a stronger relaxation (vectors of norm ≤ 5/2) should prune earlier; it
  needs its own Knuth check before use.
* Chord relaxation for sign-ambiguous coordinates (STRATEGY_REVIEW §1.5).
