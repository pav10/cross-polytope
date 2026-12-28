# Adversarial verification of the n5triage track (28 Dec 2026)

Directory: `scripts/mas/small_index/n5triage/verify/`. Nothing outside this directory was changed. One file,
`../results/run5_4.json`, was overwritten by a rerun and then restored byte for byte from a copy taken first.
Compute: about 0.35 CPU-h, at most 2 processes at a time.

Files written here:
* `indep.py` → `indep.log`: my own independent code (pure Python integers and Fractions; no n5triage, strata_n.py
  or cp4 code). It covers the order ≤ 4 strata, their shells, types and stabilisers, the circulant (short vectors,
  det, frames, Γ) and the hd_best5 near-contact frames. `s5.json` is read only to map canonical forms to ids. 56 s.
* `calib_seed.py` → `calib_seed_{11,12}.log`: the n5triage B1 calibration rerun with two other seeds.
* `regen.log`: `strata_n.py 5 120` regenerated into the scratchpad; `validate4_rerun.log`: rerun of `validate4.py 11 2000`.

## Verdicts

### 1. 22 strata with p ≤ 4; byte-identical s5.json; types; no blocks [P+C]: VERIFIED
* `indep.py` brute-forces every subgroup of (Q/Z)⁵ of order ≤ 4. It uses closures of pairs of elements of
  exponent dividing p, with the Lee condition that every nonzero element has weight ≥ |G|, and reduces modulo all
  3 840 signed permutations.
  * Result: 22 classes (1, 4, 3, 14).
  * The set of canonical forms equals the p ≤ 4 entries of s5.json, which are ids 0–21.
  * The 913 total also matches.
* The regenerated file is byte-identical to `strategy_review/frontD/s5.json` (`cmp`, rerun 209 s).
* My own shell and disjointness code gives the same classes as the report:
  * empty shell: 0, 2, 3, 4, 6, 7, 16, 17, 18, 20, 21;
  * pairs-only: 1, 8, 10–15;
  * facet ≥ 3: 5, 9, 19.
* Every one of the 22 has a single block, and the stabiliser orders agree with the table.
* Caveat: the stratum definition (the Lee criterion) is taken from strata_n.py / HIGHER_DIM §1.2. I did not
  re-derive it.

### 2. Block rule excludes none [P+C]: VERIFIED
All 22 are single blocks (independent connectivity check in `indep.log`). With a single block the bound is vacuous.

### 3. Facet layers, axis pair, coordinate sections exclude none; forced axis rows only in 8, 9 [P]: VERIFIED
* The disjointness graph has a triangle only in strata 8 and 9, by my own code.
* Three pairwise disjoint nonempty supports in 5 coordinates have sizes (1,1,k) or (1,2,2), so there is at least
  one axis row.
* I checked each bound line by line against COORDINATE_SECTIONS Lemma 1 (det Λ ≥ det Λ_T · D_{5−r} ·
  ((2−μ_T)/2)^{5−r}):
  * r = 1: Λ_T = 2ℤ, since Lee weight ≥ p forbids residues on one coordinate, and μ = 1, so the bound is
    2·D₄/16 ≤ D*/8 ≈ 0.101.
  * r = 2: D₂ (det 2, μ = 1) gives 2·(38/27)/8 = 19/54 ≈ 0.352.
  * Stratum 8, (1,1,1): 2Γ_T = D₃ (det 2). μ_ℓ¹ ≥ 3/2, attained at (½,½,½), so the bound is ≤ 2·2·(1/4)² = 1/4.
  * L₅ = 35/96 ≈ 0.365.
  * All are < T = 0.3905.
* The (1,2,2) subcase in strata 8 and 9 leaves only the r = 1 bound, so no exclusion is possible by this route.
* Tag [P] is correct. The claim is about the axis-row use of Lemma 1, not about every conceivable T.

### 4. Circulant: 25 pairs, det 781/2000, index 3, 90 frames, all in stratum 7 [P+C]: VERIFIED
I checked this independently with exact integer arithmetic and no float screen:
* det Y = 39 050. The rigorous coefficient box is [1]⁵. λ₁ = 20, with 25 minimal pairs.
* The scaled det is exactly 781/2000.
* Bareiss determinants of all C(25,5) subsets give max |det Q| = 3, attained by exactly 90 frames.
* Every frame's Γ = ℤ⁵Q⁻¹ canonicalises to stratum 7.
* Extra check [P+C]: no minimal vector has a zero coordinate, and the 25 facet equations σ_c·(aY′) = 2 have rank
  25 (sympy). So the circulant is a determined (dim-0) face datum, which agrees with claim 8's leaf.

### 5. hd_best5: 23 near-contacts, 11 index-4 frames (7/2/2 in 18/17/20); stratum 17 by frame swap [Num]: VERIFIED
* I confirmed this independently (exact enumeration, own box):
  * λ₁ = 2.000071 with 1 exact minimal pair;
  * 23 pairs within 10⁻⁴;
  * max |det| = 4, with 11 frames: {18: 7, 17: 2, 20: 2}.
* Rerun of `run5.py 17|18|20 --check-known`:
  * 2/2 frames pass in 17;
  * 0/6 and 0/2 pass in 18 and 20, failing the swap rule. Most of them also fail the "pool" test, which is the
    root swap exclusion.
* The report's "rule (c)" means the swap rule. The tag [Num] is right, because the contacts come from a float
  optimum.

### 6. Generic Stage A reproduces n = 4 stratum 11; Knuth estimate [P+C]: VERIFIED
* Rerun of `validate4.py 11 2000`: IDENTICAL SETS (1 469). The full run reproduced every counter: 168 523 nodes,
  dead_det 95 798, interior 9 497, excl_forced 8 136, swap 19 349, 17 872 leaves, 14 903 results.
* Knuth estimate: 167 556 ± 5 591 nodes and 14 887 raw sets.
* Caveats:
  * the agreement is exact, but both codes use float hull tests (search, not certificate);
  * the comparison itself uses cp4.contacts.canon_set;
  * [P+C] fits "same output as the reference", not "certified Stage A".

### 7. n = 5 Stage-A estimates and rule statistics [Num]: REFUTED (sub-claims)
* These parts are confirmed:
  * the totals (`summarize.py 1 2`: 4e10 nodes, 1.7e9 raw, 7.6e6 canonical lower estimate);
  * stratum 4 complete (rerun: 9 443 nodes, 16 raw sets, 1 canonical set of size 15);
  * |G_S| = 240 and every 5-minor ≤ 1 for that set (my own exact check);
  * volume never fires (0 in every results/est5_*.json).
* These parts are **false** according to the run's own JSON files (`results/est5_*.json`, `stats` and
  `frac_result_probes`):
  * "hull-interior accounts for at most 1 % of kills" (REPORT §3 also says "0–106 per stratum"). Measured
    interior kills: stratum 19 has 1 147 of 19 044 kills (6.0 %), stratum 21 has 1 153 of 10 652 (10.8 %),
    stratum 20 has 400 and stratum 16 has 304.
  * "80–92 % of probes end in a valid set". The measured range is 0.25 % (stratum 4), 17 % (3), 19 % (2), 58 %
    (6), 75 % (7), 77–80 % (1), and up to 100 % (8, 9, 10). REPORT §3's "6 000–43 000 det kills" is also wrong:
    stratum 4 has 35 and stratum 21 has 5 360.
* The qualitative message (the geometric rules are weak in n = 5) survives, because det and swap kills dominate.
  The numbers as stated do not.
* The raw/|stab| lower bound on the canonical count is valid by orbit–stabiliser, given the raw estimate. The raw
  estimates are heavy-tailed (se ≈ mean for strata 1, 9, 11, 13, 14, 17).

### 8. Generic B1 estimates in n = 5; calibration 8×; circulant accepted as dim-0 leaf [Num]: VERIFIED with caveats
* Every quoted number matches `results/batch_b1.log`, `calib_b1_n4.log` and `b1_full4.log`.
* Rerun of `b1_check_circ.py`: X is recovered, every prefix LP is feasible, the datum is determined after 25
  contacts, and it ends as a leaf.
* Caveats (measured):
  * the estimates use 21–76 probes and are extremely heavy-tailed. The circulant's median is 6.8e4 against a mean
    of 8.9e7, and in the calibration the median 2.6e4 is below the truth 55 613, which is below the mean 4.2e5;
  * **the 8× factor is not stable.** My reruns with seeds 11 and 12 (300 probes each) give 1.9e5 ± 0.3e5 and
    2.8e5 ± 0.5e5, i.e. factors 3.4× and 5.0×. The reported 8× is the high end;
  * the repo's own history (STATUS line 769) records a B1 Knuth estimate that was ≥ 3× too low on ζ. So the
    direction of the error is not known in general.

### 9. Conclusion: not cluster-feasible; B1 ≥ 1e13 nodes, 3 to 6+ orders beyond 1e4 CPU-h [Num]: UNCLEAR
* The qualitative conclusion is supported by an independent route. In n = 4 the stratum-11 B1 cost ≈ 3 000 CPU-h
  for 1 469 sets (about 2 CPU-h per set, CLAUDE.md). With ≥ 10⁶ canonical n = 5 sets (even after discounting the
  heavy-tailed stratum 17), n = 4 per-set cost alone gives ≥ 10⁶ CPU-h.
* The specific numbers are not established:
  * "at least 1e13 nodes" is not a lower bound. It multiplies a lower estimate of the set count by a per-set B1
    estimate from 21–76 heavy-tailed probes, divided by an unstable calibration factor.
  * Inside REPORT §5, ≥ 8e6 sets × ≥ 1e6 nodes × ~10 LPs/node × 1 ms is ≥ 8e13 LP-ms ≈ 2e7 CPU-h, not the
    "≥ 1e13 LP-ms ≈ 3e6 CPU-h" written there.
  * 3e6 CPU-h is 2.5 orders above 1e4, not "at least 3".
  * REPORT §0 says "4–6 orders", which is inconsistent with the claim's "3 to 6+".
  * The measured LP time is 4–20 ms, not 1 ms, which would raise the figure.
* Stage A at "1e3–1e5 CPU-h" rests on an assumed 10–30× compiled speed-up. The measured Python rate (520 nodes/s
  in stratum 4) gives 2e4–1e5 CPU-h.

### 10. Every |S| = 15 set can be excluded by a generalisation of Theorem 0 [Conj]: UNCLEAR
* Not refuted, and the tag is correct. But the motivation misdescribes Theorem 0. STRATUM0 does not use the count
  |S| = n(n+1)/2 alone. It uses THEORY 7.1 (index one ⇒ the A_n configuration: contacts are differences x_j − x_i
  of n+1 points pairwise at ℓ¹-distance 2) and a cut-metric count on that configuration. At index ≥ 2 that
  structure is absent. For example, stratum 4's unique set (the frame plus ten vectors ½(1,±1,±1,±1,±1)) has
  index 2, so it is not A₅.
* For H = abᵀ, the condition (c·a)(σ_c·b) = 0 for all c ∈ S means that S splits into a part of rank ≤ 4 in c and a
  part of rank ≤ 4 in σ_c. Rank-one matrices form a 9-dimensional projective variety, and V_exact has projective
  dimension 9 in P²⁴. So a generic 10-dimensional direction space meets the rank-one variety in an expected
  dimension of −6. Any such theorem must use special structure of the contact and facet data. It is not a
  counting consequence.

## Soundness gates
* Exactness: claims 1, 2 and 4 are decided exactly. For claim 4, n5triage's float screen (|det| of integer matrices
  with tolerance 0.5) is sound, and my exact Bareiss pass removes the caveat.
* No accept/reject decision for the campaign rests on this track. Everything in claims 5–9 is search output
  ([Num]), and the track tags it so, except for the misquoted statistics in claim 7.
