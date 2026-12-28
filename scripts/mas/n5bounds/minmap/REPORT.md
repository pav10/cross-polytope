# n = 5 minimum map: the lowest determinant found per stratum of index p >= 5

Track: `scripts/mas/n5bounds/minmap` (28 Dec 2026). Target of the global small-index statement:
every admissible lattice in R^5 with a max-det frame in a stratum of index p >= 5 has det L > T = 781/2000
(the Cools–Govaert circulant, p = 3).

**Bottom line.**
* No lattice of index p >= 5 below T was found [Num]. The lowest determinant stays 0.40221668, in stratum 25
  (p = 5). That is 3.00 % above T. It is the certified local minimum already known from `small_index/numerics`.
* For 615 of the 891 strata with p >= 5 there is an exact admissible lattice with p >= 5 and a max-det frame in
  the stratum. Its exact rational det is an upper bound [P+C] for the stratum minimum. Every one of these bounds is
  above T.
* No stratum has a margin below 2 %. Seven strata have a margin below 5 %: 25, 26, 37, 39, 47, 79 and 45. Their
  margins run from 3.00 % to 4.59 %. All seven have block type "empty" and p <= 8.
* Over p the best det trends upward (Spearman 0.48 over 606 strata), but not monotonically.

Tags: [P] proof, [P+C] proof plus an exact computer check (the rerun command is given), [Num] numerical (float search),
[Conj] conjecture.

## 0. Inherited and new work

The previous run was cut off by a usage limit. No job of that run was still running (checked with `ps`).

**Inherited (sound, reused as is):**
* `minmap.py`, the descents:
  * restricted descent inside a fixed stratum Γ (frame rows kept on the l1-sphere, Γ X admissible);
  * basin hopping;
  * free hopping;
  * seeds from the axis, from circulant blends and from `hd_best5` blends.
* `exactify.py`: float end point → exact rational lattice on the same contact face → `exact_short_vectors`.
* `blocks_T.py`: the block rule at T = 781/2000.
* `table.py`.
* Runs, all results in `results/`:
  * n = 4 validation: `v4_s11`, `v4_excl`;
  * `r5_axis`: 3 600 s, 565 strata;
  * `r5_hop`: 3 100 s;
  * `r5_circ` and `r5_hd`: 450 s each.

**New in this run:**
* `run_c.sh`, three runs:
  * `r5_axis2`: the 93 strata that were never tried, 900 s;
  * `r5_axis3`: the 79 strata that were tried but not reached, REPS = 6 and σ = 0.3, 1 500 s;
  * `r5_hopfree`: free basin hopping, 600 s.
* `fallback.py`: exactification from the next records when the best record leaves its stratum.
* `summarize.py`: the table, the distribution over p and the consistency checks.
* `check_exact.py`: an independent exact checker that reads only the stored rational bases.
* The final `results/minmap.json`, `results/minmap_table.md` and `results/summary.json`.

Compute: about 2.1 CPU-h inherited and about 0.9 CPU-h new, on at most 2 cores.

## 1. Claims

| # | claim | tag | evidence / rerun |
|---|---|---|---|
| 1 | 213 of the 913 strata, all with p >= 5, satisfy det >= bP > 781/2000 by the block rule (HIGHER_DIM §1.5). This is 5 more than the 208 at T = 0.40576. So 891 − 213 = 678 strata with p >= 5 remain. | [P+C] | `python3 blocks_T.py` → `results/excluded_blocks.json`, `strata_info.json` (exact Fractions, `common5.block_bounds`) |
| 2 | Per stratum s in `results/minmap.json` with `exact_ok` (615 rows), an exact rational basis Y_exact is stored. Its lattice is admissible (min ‖·‖₁ = 2, all short vectors exact) and has p >= 5. A max-det frame of it lies in s, and \|det\| = exact_det. Hence inf{det L : max-det frame of L in s} <= exact_det. | [P+C] | `python3 check_exact.py` (86 s): `CHECKED 615 rows` (log `logs/check_exact.log`) |
| 3 | All 615 exact upper bounds are > T. The lowest is stratum 25, 0.402216683…, margin +3.00 %. | [P+C] (the values); "nothing lower exists" is only [Num] | `check_exact.py` asserts > 781/2000 on each row |
| 4 | No p >= 5 point below T was found in any descent. This covers 1 514 end points over all modes (1 471 usable records, plus the 107 certified minima). | [Num] | `python3 summarize.py`: `any < T: False` |
| 5 | The basin hopping inside strata found lower points than the 107 certified free minima in strata 26, 37, 39, 38 and 79 (table in §3). All are above 0.4022. | [Num] floats; the exact values are [P+C] by claim 2 | `summarize.py` part (b) |
| 6 | Consistency check: no record with a max-det frame in a block-excluded stratum has det < bP. There are 49 such records. | [Num] check of claim 1 | `summarize.py` part (a): 0 violations |
| 7 | 72 of the 678 non-excluded strata with p >= 5 were never reached as a max-det stratum (list in §4). 41 of them were seeds of restricted descents, and every descent left the stratum, that is, ended with a larger frame index p_true > p(Γ). | [Num] | `results/summary.json` "unreached" |
| 8 | Trend over p: the minimum of the best det rises from 0.4022 (p = 5, 6) to >= 0.50 for p >= 22, with exceptions: p = 25 (stratum 629, 0.42304) and p = 41 (0.47994). Spearman ρ(p, best det) = 0.48. | [Num] | §5 |
| 9 | n = 4 validation, a known answer. The same restricted descent in n = 4 (`NDIM=4`): stratum 11 reaches Λ_ζ, det 0.80822000090354 = D* (14 strict hits of 20). Strata 8 and 15, excluded by box B&B [P+C], give best det 0.8395 and 0.8704 > D*. Strata 9, 10, 14 and 17 give 0.8388, 0.8395, 0.8704 and 0.9375 > D*. | [Num] | `results/v4_s11.jsonl`, `v4_excl.jsonl` (seeds 1, 2; `NDIM=4 SIDS=… python3 -u minmap.py axis SEED TLIM OUT`) |

What the [P+C] in claim 2 means and does not mean:
* It is an upper bound on each stratum minimum.
* It is not a lower bound.
* It certifies nothing about the global statement except that the statement cannot be proved with a threshold above
  these values. A stratum-wide bound for stratum s must lie between T and the exact_det of s.

## 2. The low-margin strata (margin < 12 %)

Full table, 619 rows: `results/minmap_table.md`. The margin is best det / T − 1. The source column `numerics` is the
107 certified free minima of `small_index/numerics`. Status: `strict_num` is a numerically strict KKT local minimum of
the free problem. `not_kkt` is a restricted end point; it is not a free local minimum, and usually lies on the boundary
of the stratum region, where a second frame ties.

| stratum | p | type | best det [Num] | margin | hits | exact UB [P+C] | source | status |
|---|---|---|---|---|---|---|---|---|
| 25 | 5 | empty | 0.40221668 | +3.00 % | 46 | 0.40221668 | numerics | certified local min |
| 26 | 5 | empty | 0.40226726 | +3.01 % | 352 | 0.40226726 | r5_hop | not_kkt |
| 37 | 6 | empty | 0.40227418 | +3.02 % | 183 | 0.40227418 | r5_hop | not_kkt |
| 39 | 6 | empty | 0.40237037 | +3.04 % | 77 | 1358/3375 | r5_hop | strict_num (frames tie in 37 and 39) |
| 47 | 7 | empty | 0.40772730 | +4.41 % | 57 | 0.40772730 | r5_hop | strict_num |
| 79 | 8 | empty | 0.40780106 | +4.43 % | 14 | 0.40780106 | r5_hopfree | strict_num |
| 45 | 7 | empty | 0.40840989 | +4.59 % | 28 | 0.40840989 | r5_hop | strict_num |
| 38 | 6 | empty | 0.41114854 | +5.29 % | 39 | 2036089/4952198 | r5_hop | not_kkt |
| 81 | 8 | empty | 0.41593919 | +6.51 % | 10 | 0.41593919 | r5_axis | not_kkt |
| 134 | 11 | empty | 0.41702524 | +6.79 % | 1 | 0.41702524 | r5_axis | not_kkt |
| 133 | 11 | empty | 0.42108155 | +7.83 % | 3 | 0.42108155 | r5_axis | not_kkt |
| 99 | 9 | empty | 0.42202493 | +8.07 % | 6 | 0.42202493 | r5_axis | not_kkt |
| 629 | 25 | facet>=3 | 0.42304000 | +8.33 % | 1 | 1322/3125 | r5_axis | strict_num |
| 246 | 15 | empty | 0.42635341 | +9.18 % | 2 | 0.42635341 | r5_axis | not_kkt |
| 96 | 9 | facet>=3 | 0.42874809 | +9.79 % | 4 | 0.42874809 | r5_circ | not_kkt |
| 203 | 13 | empty | 0.42942636 | +9.97 % | 4 | 0.42942636 | r5_circ | not_kkt |
| 92 | 9 | facet>=3 | 0.43092270 | +10.35 % | 2 | 0.43092270 | r5_axis | not_kkt |
| 149 | 12 | facet>=3 | 0.43103185 | +10.38 % | 4 | 0.43103185 | r5_axis3 | not_kkt |
| 221 | 14 | empty | 0.43148905 | +10.50 % | 3 | 0.43148905 | r5_axis | not_kkt |
| 116, 111, 118 | 10 | empty / facet>=3 | 0.43344914 | +11.00 % | 4 / 1 / 2 | 0.43344907 | r5_axis | not_kkt |
| 237 | 15 | facet>=3 | 0.43407978 | +11.16 % | 2 | 0.43407978 | r5_axis | not_kkt |
| 69, 75 | 8 | pairs-only | 0.43447828 | +11.26 % | 8 / 7 | 0.43447828 | r5_axis | not_kkt |
| 184 | 12 | empty | 0.43689118 | +11.88 % | 5 | 0.43689118 | r5_hd | not_kkt |
| 34, 35 | 6 | facet>=3 | 0.43726034 | +11.97 % | 4 / 2 | 0.43726034 | r5_axis | not_kkt |

Flags:
* **< 2 %: none.**
* **< 5 %: 25, 26, 37, 39, 47, 79, 45.** These are the strata where a stratum-wide bound has to be sharp to 3–5 %.

Strata 26, 37 and 39 come within 0.04 % of stratum 25's 0.40221668. Their best points lie where frames of several
strata tie: for example the 39-point has 6 max-det frames in 37 and 3 in 39. So the four strata 25, 26, 37 and 39 are
best treated together by one engine.

**Two determinants per stratum (useful for a relaxation engine).** A box B&B or mass relaxation usually drops the
condition that the frame be *max-det*. What it bounds is then the infimum over lattices that merely *contain* a frame
of Γ as minimal vectors. That infimum is estimated from above by the restricted descents started in Γ, whatever
stratum they end in (`start_best` in `results/minmap.json`; 561 strata). Lowest values [Num]:

| stratum | 26 | 37 | 25 | 47 | 39 | 45 | 79 | 38 | 81 | 134 |
|---|---|---|---|---|---|---|---|---|---|---|
| start_best | 0.40227 | 0.40266 | 0.40414 | 0.40773 | 0.40786 | 0.40841 | 0.41169 | 0.41220 | 0.41594 | 0.41703 |

Such a lattice has max-det index >= p(Γ) >= 5. So the relaxed infimum is still >= the global p >= 5 infimum, which is
conjecturally > T [Conj]. The relaxation therefore loses nothing in principle. In practice the margins it must beat
are these.

## 3. Basin hopping against the 107 certified minima (aim 1)

| stratum | p | lowest of the 107 certified free minima | this track |
|---|---|---|---|
| 25 | 5 | 0.40221668 | 0.40221668 (re-found by hopfree) |
| 26 | 5 | 0.40421258 | 0.40226726 |
| 37 | 6 | 0.40623243 | 0.40227418 |
| 39 | 6 | 0.41074284 | 0.40237037 (exact 1358/3375) |
| 38 | 6 | 0.41231584 | 0.41114854 |
| 79 | 8 | 0.41329654 | 0.40780106 |
| 47, 45 | 7 | 0.40772730, 0.40840989 | same |

The restricted hopping lowers the best value in 5 strata. The new points collapse onto the stratum-25 level
(≈ 0.4022). None goes below it, after:
* 442 restricted hops from the 107 minima;
* 118 free hops;
* 954 seeded descents near the axis, near the circulant and near `hd_best5`.

Neither do the circulant blends: all `circ` and `hd` end points of p >= 5 are >= 0.4287. The global form survives
this search [Num]. Nothing was refuted, so `certify.py` was not needed.

## 4. Unreached strata (72 of 678)

These have no upper bound from this track. By p (id, block type):

* p = 5: 22 (facet>=3), 24 (facet>=3).
* p = 6: 27, 28, 32, 33, 41 (facet>=3); 40 (empty).
* p = 7: 46 (empty).
* p = 8: 48, 73 (pairs-only); 54, 55, 59, 63, 64, 82, 84, 85 (facet>=3); 78 (empty).
* p = 9: 89, 90.
* p = 10: 115.
* p = 12: 135, 137, 142, 143, 150.
* p = 13: 197 (empty).
* p = 16: 251, 266, 283 (facet>=3); 258, 287 (blocks).
* p = 18: 399.
* p = 20: 427, 438.
* p = 21: 469.
* p = 24: 547, 551, 562, 567.
* p = 28: 660, 668, 669, 673, 674, 675, 676, 680, 685, 694.
* p = 29: 696, 697.
* p = 30: 702, 705, 710, 713, 715.
* p = 32: 763, 775, 781, 805, 808.
* p = 33: 817, 819.
* p = 34: 824.
* p = 35: 827.
* p = 36: 831, 842, 859.
* p = 42: 888.

For the low-p ones (22, 24, 27–41, 46, the p = 8 group), up to 7 restricted descents from each always ended with a
larger frame index. Examples from `logs/r5_axis.log`:
* 22 → p = 9, stratum 101, det 0.4733;
* 24 → p = 6, strata 37/38/39, det 0.4977.

This suggests [Conj] that a lattice whose *max-det* frame lies in one of these strata has det well above its
start_best. Any lower bound for them must still be proved; the search proves nothing about them.

## 5. Distribution of the best det over p (aim 3)

Columns:
* #rem: strata with p >= 5 that are not block-excluded;
* #reached: strata with a best det;
* min / median / max: of the best det over the reached strata.

| p | #rem | #reached | min | median | max |
|---|---|---|---|---|---|
| 5 | 5 | 3 | 0.402217 | 0.402267 | 0.497298 |
| 6 | 15 | 9 | 0.402274 | 0.437260 | 0.507963 |
| 7 | 6 | 5 | 0.407727 | 0.474588 | 0.531019 |
| 8 | 40 | 29 | 0.407801 | 0.500000 | 1.000000 |
| 9 | 13 | 11 | 0.422025 | 0.479837 | 0.534029 |
| 10 | 22 | 21 | 0.433449 | 0.500000 | 0.725926 |
| 11 | 10 | 10 | 0.417025 | 0.529321 | 0.742188 |
| 12 | 53 | 48 | 0.431032 | 0.537480 | 0.937888 |
| 13 | 10 | 9 | 0.429426 | 0.517809 | 0.543831 |
| 14 | 26 | 26 | 0.431489 | 0.561663 | 0.934673 |
| 15 | 20 | 20 | 0.426353 | 0.518518 | 0.716146 |
| 16 | 73 | 68 | 0.454153 | 0.588542 | 0.937500 |
| 17 | 10 | 10 | 0.459296 | 0.556567 | 0.781751 |
| 18 | 42 | 41 | 0.446714 | 0.570611 | 0.753025 |
| 19 | 11 | 11 | 0.453855 | 0.584102 | 0.723452 |
| 20 | 51 | 49 | 0.438697 | 0.596659 | 0.925926 |
| 21 | 17 | 16 | 0.463427 | 0.586675 | 0.782211 |
| 22 | 22 | 22 | 0.501861 | 0.594316 | 0.750000 |
| 23 | 8 | 8 | 0.486772 | 0.611201 | 0.760870 |
| 24 | 74 | 71 | 0.470400 | 0.611111 | 1.000000 |
| 25 | 11 | 11 | 0.423040 | 0.575112 | 0.720000 |
| 26 | 14 | 14 | 0.511094 | 0.607975 | 0.807692 |
| 27 | 12 | 12 | 0.508188 | 0.664065 | 0.812159 |
| 28 | 28 | 18 | 0.501715 | 0.620667 | 0.665449 |
| 29 | 3 | 1 | 0.615986 | – | – |
| 30 | 19 | 14 | 0.532373 | 0.673451 | 0.816667 |
| 31 | 6 | 6 | 0.586416 | 0.672744 | 0.731832 |
| 32 | 27 | 26 | 0.500000 | 0.603368 | 1.000000 |
| 33 | 5 | 3 | 0.692618 | 0.727630 | 0.758437 |
| 34 | 4 | 3 | 0.648895 | 0.775087 | 0.775087 |
| 35 | 2 | 1 | 0.646449 | – | – |
| 36 | 13 | 11 | 0.518519 | 0.632905 | 0.687407 |
| 37–42 | 1–2 each | 6 of 7 | 0.479937 (p = 41) … 0.653061 | | |

Strata with p in {40, 48, 64} are reached as extra frames of lattices found here, but are block-excluded. They are not
counted in #rem, and their dets are above bP (check (a)).

**Trend [Num].**
* The median rises roughly monotonically: about 0.44–0.50 at p = 5–10, about 0.55–0.60 at p = 14–24, and about
  0.62–0.77 at p >= 26.
* The minimum is not monotone. The low outliers are 629 (p = 25, 0.42304, a strict local minimum) and the p = 41
  stratum (0.47994).
* All margins below 5 % have p <= 8. All below 8 % have p <= 11.
* The 2 % to 3 % band would have to come from a stratum this search missed.

## 6. What failed or is open (measured)

* **Four strata with only a float bound:** 112, 216, 383 and 607. Their best (and only) record exactifies to a lattice
  with extra minimal vectors. Its max-det frame moves to a larger stratum: 394, 248, 405 and 899 respectively, with
  p = 18, 15, 19 and 48. These float points are degenerate limits. `fallback.py`, with 3 denominators per record,
  fixed only stratum 113.
* **Search coverage:** 72 strata were not reached (§4). Restricted descents in the low-p unreached strata leave the
  stratum every time, after up to 7 tries with σ up to 0.3. The descent minimises det over lattices *containing* a
  Γ-frame. It does not keep the frame max-det, so it drifts out.
* **`not_kkt` status** of most rows: these are end points of the restricted problem (often on the boundary of a
  stratum region). They are exact upper bounds but not local minima. The stratum minimum may be lower. This is why
  the table is an upper map, not an estimate of the minimum.
* `analyse_error` / `polish_box` on 3–4 % of end points (an overflow in `sidescent.short` for ill-conditioned bases).
  These are dropped, and that is harmless for the upper bounds.

## 7. Next steps

1. **Engine priority:** one stratum-wide bound engine for {25, 26, 37, 39}. All have margin ≈ 3.0 % and are of type
   empty with p = 5–6, and their best points are shared. Then {47, 45, 79} at 4.4–4.6 %. Then 38, 81, 134, 133, 99
   and 629 at 5–8 %. Every other reached stratum has margin > 9 %, a comfortable target for coarse box B&B.
2. To verify an engine on these strata, use as the known answer the exact lattices in `results/minmap.json`
   (`Y_exact`). The engine's lower bound must not exceed `exact_det` (negative control).
3. **Unreached strata (72):** a descent that keeps the frame max-det (a penalty on any other 5-subset of contacts with
   larger |det|) would give upper bounds there. The 41 descents that drifted out give [Num] evidence that the
   relaxed infimum (start_best) is the operative target for relaxation engines.
4. Recheck 112, 216, 383 and 607 with the max-det-preserving descent.

## Files

* `minmap.py`: the descents (inherited).
* `exactify.py`: exact face rounding (inherited).
* `blocks_T.py`: the block rule at T (inherited).
* `table.py`: the table and exactification (inherited).
* `fallback.py`, `summarize.py`, `check_exact.py`, `run_c.sh`: new.
* `results/minmap.json`: rows, exact bases, start_best.
* `results/minmap_table.md`: the full table.
* `results/summary.json`: the unreached strata, the distribution, the flags.
* `results/r5_*.jsonl`: all end points.
* `logs/`: the run logs and the checker log.

Rerun of the derived results, in order (about 5 min):

```
python3 blocks_T.py && python3 table.py && python3 fallback.py && python3 summarize.py && python3 check_exact.py
```
