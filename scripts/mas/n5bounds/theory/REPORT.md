# n5bounds/theory: exact structural exclusions of n = 5 strata with p ≥ 5 at T = 781/2000

28 Dec 2026. Track "theory" of the n = 5 determinant-bound effort. Directory `scripts/mas/n5bounds/theory/`.
Tags as in STATUS: [P] proved here, [P+C] proved with an exact computation (rerun command given), [Cite],
[Num] search output (not a proof), [Conj].

**Provenance.** This track was run in two sessions. The first (cut off by a usage limit) produced R1–R5, the R4
runs and certificates up to stratum 807, and the text of §§1–5. The second session (marked *[2nd session]* below):
* finished the R4 certificate replays (strata 808–843 and the eight 1+2+2 strata; `logs/cert_rest_*.log`);
* added rule R4′, an LP extension of the R4 engine with exact Farkas leaves (`blocklp.py`, `check_blocklp.py`);
* closed and replayed 19 of the 41 strata of pattern 2+3 (§4.7);
* updated `summary.py` so that a B&B exclusion is counted only if its certificate passed the independent replay.
No detached job of the first session was still running at the resume (checked with `ps`).

Conventions as in HIGHER_DIM: a frame X has rows that are minimal vectors with ‖X_i‖₁ = 2. Γ = ΛX⁻¹ = ℤ⁵ + G has
index p. Λ = ΓX is admissible (‖v‖₁ ≥ 2 on Λ∖0) and det Λ = |det X|/p. Strata come from `s5.json` (913 orbits;
ids are positions in the file, the same file as `small_index/theory/s5.json`). The threshold is
**T = 781/2000** (the Cools–Govaert circulant, p = 3).

Every bound below is **realization-wide**: it holds for every admissible Λ with a frame of minimal vectors in the
stratum. It does not need the frame to be max-det. So it also holds for the max-det frames of the global
statement. Lower-dimensional constants used:
* D₁ = D₂ = 2 [P];
* D₃ = 38/27 [Cite Minkowski 1904];
* D₄ ≥ 2/3 [P, Minkowski];
* D₄ ≥ 80822/100000 only where marked "conditional on Theorem Z".

## 0. Answer

| | strata with p ≥ 5 |
|---|---|
| total | 891 |
| excluded by R1, the block rule (recheck at T) [P+C] | **213** |
| excluded by R4, the exact block reduction + exact B&B (new) [P+C] | **41** (33 of pattern 1+1+3, 8 of 1+2+2) |
| excluded by R4′, R4 + LP relaxation with exact Farkas leaves (new, 2nd session) [P+C] | **19** (2+3, all with p ≥ 26) |
| excluded by R5, induction through the n = 4 exclusions (new) [P / P+C via repo n = 4 results] | **5** (1+4) |
| **excluded in total, unconditionally** | **278** |
| open | **613**: 580 connected (469 common facet, 75 empty shell, 36 pairs only), 22 of pattern 2+3 (p ≤ 24), 11 of 1+4 |

* Before this track, 213 strata were excluded unconditionally at T, and 218 conditionally on Theorem Z.
* The five strata that were only conditional (257, 295, 338, 460, 576) are now unconditional, by R5.
* The 41 R4 strata and the 19 R4′ strata are new; no earlier rule excluded them, even conditionally.
* Every R4 and R4′ exclusion has a certificate (`certs/n5_<sid>.json.gz`, `certs/n5lp_<sid>.json.gz`) that passed
  an independent exact replay. `summary.py` counts a B&B exclusion only when its `CHECK PASS` line is in the logs.
* None of the exclusions is conditional on Theorem Z.
* **None of the 8 strata that carry certified local minima with p ≥ 5 (25, 26, 37, 38, 39, 45, 47, 79) is claimed by
  any rule.** All eight are connected (empty shell). Every rule here gives them bound 0, and `summary.py` asserts
  that they stay open.
* A cross-check is built in. Every realization-wide bound is ≤ 32/p, the det of the axis lattice 2Γ, which realizes
  every stratum. `r_blocks.py` and `r_facet.py` assert this.

Negative results (measured; §3, §4.5, §5.2):
* **R2** (axis rows with exact fiber weights) and **R3** (facet-overlap LP with the stochastic determinant
  inequality) are proved, but at T neither excludes any stratum that R1 leaves.
* R4 alone does not close the 2+3 strata in reasonable time. R4′ closes those with p ≥ 26 in 3–6 min each. The 22
  with p ≤ 24 are forecast at 4–25 min each and were not run, for lack of compute budget.
* The 1+4 strata are out of reach of this engine. On stratum 812, R4′ closed 0.02 % of the volume in 90 s.
* No rule here touches the 580 connected strata.

## 1. Rule R1: forced-shell blocks (recheck at T) [P+C]

**Statement** (THEORY_REVIEW §2, HIGHER_DIM §1.5): det Λ ≥ ∏_a p_a D_{d_a} / p, where the blocks are the components
of the "not forced disjoint" graph of the frame rows.

**Result at T = 781/2000.** Among the 891 strata with p ≥ 5:
* **213** are excluded unconditionally (D₄ ≥ 2/3);
* **218** are excluded conditionally on Theorem Z (D₄ ≥ 0.80822). The 5 extra strata are the 1+4 strata 257, 295,
  338, 460 and 576, with bound 0.40411.

This matches STRATEGY_REVIEW §4 (213 at the new threshold).

Rerun: `python3 r_blocks.py` (1 s; writes `r_blocks.json`).

## 2. Rule R2: axis rows with exact fiber weights [P] (no new exclusions)

**Lemma R2.** Suppose the forced shell makes row i disjoint from every other row.
* Then X_i = ±2e_k: the other four rows live in the complement of supp X_i, so |supp X_i| ≤ 1.
* Let R be the set of such axis rows. Let B_a be the other blocks, of size d_a, with blocks X_a.

For c ∈ Γ,

    ‖cX‖₁ = 2‖c_R‖₁ + Σ_a ‖c_{B_a} X_a‖₁ .

For a class y of block-a projections of residues that vanish on the other non-axis blocks, put

    w(y) = min Lee weight of g_R over the residues g in the fiber of y.

Then every lift of y has ‖yX_a‖₁ ≥ 2(1 − w(y)). Hence, for every subgroup H with w(H) := max_{h≠0} w(h) < 1,

    |det X_a| ≥ |H| (1 − w(H))^{d_a} D_{d_a},     det Λ = 2^{|R|} ∏_a |det X_a| / p .

*Proof.* (ℤ^{d_a} + H)X_a scaled by 1/(1 − w(H)) is admissible: integer lifts have norm ≥ 2, and the other lifts
have norm ≥ 2(1 − w(H)). Apply the definition of D_{d_a}. ∎

R2 is the coordinate-sections fiber-offset idea made exact: w is the exact fiber offset.

**Result.** It excludes **nothing new** at T. It raises some bounds, for example 1+1+3 at p = 20, 24 from
0.281 / 0.235 to 0.352. The ceiling is 0.352 = 19/54-type.

Why it stops there: classes of order 2 with w = ½ impose no constraint beyond admissibility of ℤ^dX_a (‖yX‖ ≥ 1 for
y ∈ ½ℤ^d follows from ‖2yX‖ ≥ 2). So any sharper bound must use the block's actual geometry, which is what R4 does.

Rerun: `python3 r_blocks.py` (R2 is in the same script; column `R2u`).

## 3. Rule R3: facet-overlap rule for full-support shell vectors [P] (no exclusions)

**Statement.**
* Let s ∈ Γ with ‖s‖₁ = 1 and full support. After sign changes, X = 2P with P ≥ 0 row-stochastic: all rows lie on
  one closed facet.
* Put ov(i,j) = Σ_k min(P_ik, P_jk).

For c ∈ Γ with mixed signs, admissibility is

    Σ_k min(pos_k, neg_k) ≤ (‖c‖₁ − 1)/2 ,

and min(Σa, Σb) ≥ Σ_M min(a_i, b_j) over any matching M gives the linear constraints

    Σ_{(i,j)∈M} min(|c_i|,|c_j|) ov(i,j) ≤ (‖c‖₁ − 1)/2 .                                        (B)

If every ov < 1/5, the row maxima sit in distinct columns π(i), and the leak of row i into column π(j) is at most
ov(i,j). The stochastic determinant inequality (HIGHER_DIM §1.11) then gives

    |det P| ≥ 1 − 2Σ_{i<j} ov(i,j),   det Λ ≥ 32(1 − 2U)/p,

with U = the LP maximum of Σ ov under (B). The LP values are certified by rationalised dual solutions.

**Result** over the 484 strata with a full-support shell vector (312 of them not excluded by R1):
* 0 exclusions;
* η < 1/5 holds in only 5 strata;
* the best U is 0.505 (stratum 864, p = 39), while exclusion needs U < (1 − pT/32)/2 ≈ 0.26.

The overlap relaxation loses too much: the matching bound and the factor min(|c_i|,|c_j|). The real obstruction is
the a priori step: proving P is near a permutation needs the exact non-convex constraints, i.e. a B&B (§7).

Rerun: `python3 r_facet.py` (104 s; `r_facet.json`, `r_facet.log`).

## 4. Rule R4: exact block reduction + exact branch-and-bound [P+C] (41 new exclusions)

### 4.1 Reduction [P]

Let the forced shell split the rows into axis rows R and blocks B_a. After a signed permutation of the ambient
coordinates, X is block diagonal and each axis row is 2e_k (as in R2). For c ∈ Γ the norm splits as in R2. So

    Λ admissible  ⇔  for every residue g and every lift c_B of its block part:
                     Σ_a ‖c_{B_a} X_a‖₁ ≥ 2 − 2·Lee(g_R),                                          (A)

since the minimum over axis lifts is 2·Lee(g_R), and the case c_B = 0 is the Lee criterion. Also
det Λ = 2^{|R|} ∏_a |det X_a| / p.

This turns a 20-parameter problem into one with Σ d_a(d_a − 1) parameters: 6 for 1+1+3, 4 for 1+2+2, 8 for 2+3 and
12 for 1+4.

### 4.2 Branch-and-bound (`blockbb.py`) [P]: soundness

**Parametrisation.** Each block row lies on a closed facet {ε·x = 2, ε_k x_k ≥ 0} of the ℓ¹ sphere of its block. It
is parametrised by its first d − 1 absolute values, in dyadic boxes; the last entry is 2 − Σ. The box image is a
superset of the facet part, which is enough for both tests below.

**Symmetry (each step an isometry or a change of frame of the same lattice in the same stratum):**
* signed permutations of each block's coordinates put the block's first row on the all-plus facet with
  nonincreasing entries;
* if G is invariant under negating frame coordinate i, X_i ↦ −X_i gives the same Λ, so ε_i[0] = +1.

**A box is closed by one of three tests (all exact, integer arithmetic):**
* **E**: a row box misses its facet simplex, or the first row cannot be nonincreasing.
* **D**: 2^{|R|} ∏_a b_a > pT, where b_a is the largest of three lower bounds for |det X_a| on the box:
  * the vertex principle (det is affine in each row, so its range over the product of the row images is attained at
    corners);
  * the R2 floor;
  * a coupling floor: Lemma R2 with w(h) increased by Σ_{b≠a} min over lifts of max_box‖c_b X_b‖/2. This is valid
    because (A) gives ‖yX_a‖ ≥ 2 − 2Lee − Σ_b‖c_bX_b‖.
* **I**: some constraint (A) from the finite list (block lifts of norm ≤ 3) has its exact maximum over the box below
  its right side. ‖z‖₁ = max_s s·z, and for fixed s the maximum is separable over rows and attained at row corners.

A run that closes every box proves that every admissible realization has det Λ > T. The centre-point candidate
check is a float heuristic that can only stop a run; it never closes a box.

### 4.3 Validation on known n = 4 answers [P+C]

| n = 4 stratum (data/strata.json) | known bound | run | result |
|---|---|---|---|
| 28 (2+2) | 9/8, sharp (BLOCK_COUPLING §2) | T = 11/10 | closes (4 148 boxes, 0.8 s); checker PASS |
| 28 | | T = 1.135 (negative control) | does not close; candidate with \|det X\| = 9, i.e. det 9/8 (sharp, attained) |
| 31 (2+2) | 10/9 (BLOCK_COUPLING §3) | T = 21/20 | closes (14 040 boxes); checker PASS |
| 18 (1+3) | 76/54 (block rule) | T = 1.3 | closes at the root by the R2 floor |

Rerun: `python3 blockbb.py 4 28 1.1 --cert certs/n4_28.json.gz && python3 check_blockbb.py certs/n4_28.json.gz`
(similarly `4 28 1.135`, `4 31 1.05`, `4 18 1.3`).

### 4.4 Independent checker (`check_blockbb.py`) [P+C]

It does not import `blockbb`. From the stratum file alone it recomputes:
* the forced shell and the blocks, and the root facet set (with the flip rule);
* the validity of every constraint used: some residue has that block part and a small enough axis Lee weight;
* the R2 floors, by its own subgroup enumeration through ≤ 3 generators;
* the coupling floors, by full corner enumeration.

It then replays the DFS split tree and checks every leaf exactly. For I leaves it takes the maximum over all
corner combinations of all rows.

Negative tests: raising T in the n = 4 stratum-28 certificate makes a D leaf fail; increasing a constraint's right
side is rejected as an invalid constraint.

### 4.5 Results at T = 781/2000

* **Pattern 1+2+2: all 8 open strata are closed**: 609, 619, 652, 708, 797, 801, 806 and 859, in under 1 s each.
  Certificate and checker PASS for all 8 (`certs/n5_<sid>.json.gz`).
* **Pattern 1+1+3: all 33 open strata are closed**, in 10–148 s each, 1 360 s in total. The strata are 258, 262,
  272, 287, 314, 315, 413, 418, 449, 450, 517, 518, 524, 531, 581, 583, 668, 736, 763, 775, 780, 781, 804, 807, 808,
  829, 831, 833, 835, 836, 837, 842 and 843. Per stratum: `results/bb_113.jsonl`.
  * Checker replays: see §4.6.
* **Pattern 2+3 (41 strata): not closed by R4.** 19 of them are closed by R4′ (§4.7).
  * Stratum 189 closed 10 % of its volume in 240 s; with the coupling floor, 5 % in 120 s. Extrapolated, that is
    ≥ 40 min per stratum.
  * [Num] Nelder–Mead on the reduced problem (A) (`probe_blocks.py`, 5 restarts per stratum,
    `logs/probe_rest.log`; 9.0 means no feasible point was found) finds feasible points in 35 of the 41 strata.
    The lowest det found per stratum lies between 0.614 (stratum 329) and 0.839 (343), far above T; for comparison,
    the earlier 12-restart runs gave 0.777 on 189 and 0.572 on 229.
  * So the cost comes from the 8-dimensional infeasible region (single-constraint I tests near intersections of
    constraint surfaces), not from a small margin.
* **Pattern 1+4**: 5 strata are closed by R5 (§5). The other 11 (12 parameters) were not attempted.
  * [Num] The same probe found feasible points in only 3 of the 16 strata (0.592 on 812, up to 0.677 on 338). This
    is consistent with R5's 0.405 on 338.

Rerun:
* B&B: `python3 -u run_blocks.py 1,1,3 300 results/bb_113.jsonl` and `... 1,2,2 300 results/bb_122.jsonl`.
* Certificates and replay: `./certs/run_all.sh` (from this directory).

### 4.6 Certificate status of the R4 strata [P+C]

**All 41 R4 strata have a certificate that passed `check_blockbb.py`.** The replays are in:
* `logs/cert_sample.log` (775, 413, 258);
* `logs/cert_all.log` (262 … 807; the first session was cut off after 807);
* `logs/cert_rest_a.log` and `logs/cert_rest_b.log` *[2nd session]*: 808, 829, 831, 833, 835, 836, 837, 842, 843
  and 609, 619, 652, 708, 797, 801, 806, 859.

Rerun: `./certs/run_rest.sh <sid>...` (it builds a missing certificate and replays it; from this directory).

### 4.7 Rule R4′: LP relaxation with exact Farkas leaves *[2nd session]* [P+C] (19 new exclusions)

**Statement.** R4′ is the B&B of §4.2 with two additions. Everything else is as in R4: the reduction (A), the roots,
the symmetry normalisation, and the E/I/D tests.

* **L leaves (closing test).** On a box, every frame entry is affine in the parameters t. So the column values
  z_{jk}(t) = (c_j X)_k of a constraint j are affine, with exact integer ranges [l, u] over the box.
  * On [l, u], |z| ≤ sec(z), where sec(z) is z if l ≥ 0, −z if u ≤ 0, and otherwise the secant through (l, −l) and
    (u, u).
  * Hence every admissible realization in the box satisfies the linear inequalities
    r_j(t) = Σ_k sec_{jk}(z_{jk}(t)) − rhs_j ≥ 0.
  * It also satisfies the structural rows: the last entry of each facet row is ≥ 0, and the first row of each block
    is nonincreasing (the normalisation of R4).
  * If multipliers m ≥ 0 give max_{t ∈ box} Σ_j m_j r_j(t) < 0, the box holds no admissible realization.
  * The multipliers come from a float LP (maximise σ subject to the normalised rows ≥ σ). They are stored as the
    exact dyadic values of the floats. The inequality is checked in exact rationals, by the producer before the
    token is written and again by the checker. A float never decides.
* **P cuts (splitting rule only).** A float LP bound-tightening step (`--obbt`: min and max of each parameter over
  the relaxation, HiGHS) proposes a split point c of one parameter, chosen so that one side is likely infeasible.
  * This only chooses where to split. Each child is decided by the exact tests like any other box, so soundness
    does not depend on it.
  * The certificate records the split as `P<a><i><k>,<c>,`.

*Proof of soundness.* Each L leaf is a Farkas-type certificate for a valid linear relaxation of (A) restricted to
the box. P and S splits cover the parent box by two closed boxes. The rest is §4.2. ∎

**Validation [P+C].**

| test | result |
|---|---|
| n = 4 stratum 28, T = 11/10 (`--obbt`) | closes in 852 boxes (R4: 4 148); `check_blocklp` PASS (12 L leaves) |
| n = 4 stratum 28, T = 1.135 (negative control) | does not close; candidates with \|det X\| ≈ 9.0, i.e. det 9/8, the known sharp value |
| n = 4 stratum 31, T = 21/20 | closes; PASS (10 L leaves) |
| `check_blocklp` on the R4 certificate `n4_28` | PASS (it also accepts R4 certificates) |
| tampered certificates | rejected: multipliers zeroed (L leaf fails), cut outside the box (bad cut), T raised (D leaf fails), negative multiplier |

**Independent checker** (`check_blocklp.py`). It is derived from `check_blockbb.py` and imports neither engine. It
builds its own secant rows and structural rows from the certificate's constraint list (each constraint is
re-validated against the stratum file). It also replays P cuts and checks that every LP record is used exactly
once.

**Results at T = 781/2000** (`results/bb_23lp.jsonl`; replays in `logs/lp23c_a.log`, `logs/lp23c_b.log`):

| stratum | p | boxes | secs | replay |
|---|---|---|---|---|
| 844 | 36 | 70 156 | 201 | PASS |
| 822 | 34 | 61 498 | 197 | PASS |
| 825 | 34 | 63 434 | 201 | PASS |
| 737, 772, 789, 793, 796 | 32 | 73 818 – 113 754 | 225 – 361 | PASS |
| 703 | 30 | 60 752 | 179 | PASS |
| 666, 673, 676, 678, 694 | 28 | 90 046 – 123 600 | 264 – 387 | PASS |
| 630, 631, 633, 637, 643 | 26 | 110 926 – 117 088 | 347 – 380 | PASS |

Each replay takes 15–35 s.

**Not run: the 22 strata with p ≤ 24.** Measured progress (rates are under 2-job contention):
* 589 (p = 24): 44 % of the volume in 90 s;
* 189 (p = 12): 16.6 % in 150 s;
* 637 (p = 26): 8 % in 60 s in the probe, and the full run closed in 371 s. So the early rate underestimates the
  final speed.

Forecast: 4–25 min per stratum, about 3–4 CPU-h for the 22. This exceeds this track's budget.
The [Num] probe minima of these strata (0.61–0.84, §4.5) are far above T, so no candidate below T is expected.

**1+4 (12 parameters, 4 096 roots).** On 812, R4′ closed 0.02 % of the volume in 90 s (`logs/probe_14_812.log`).
That is out of reach without new symmetry or a decoupled 4-block engine.

Rerun:
* `./run_lp23c.sh 600 <sid>...`: builds the certificate (`blocklp.py 5 SID 781/2000 --obbt --cert …`) and replays
  it (`check_blocklp.py`);
* validation: `python3 blocklp.py 4 28 1.1 --obbt --cert certs/n4lp_28.json.gz && python3 check_blocklp.py certs/n4lp_28.json.gz`.

## 5. Rule R5: induction through the n = 4 exclusions [P, given the repo's n = 4 results] (5 new)

**Lemma R5.** Let the pattern be 1+4, with 4-block B, and let H be a subgroup of G_B (the residues supported on B).
* L_H = (ℤ⁴ + H)X_B is a sublattice of Λ in the block's coordinate space, hence admissible in (ℝ⁴, ℓ¹).
* X_B is a frame of minimal vectors of L_H (rows of norm 2 = its minimum), in the n = 4 stratum s(H) of ℤ⁴ + H.
* If s(H) ∈ `cp4.strata.EXCLUDED_REALIZATIONS`, every admissible realization of s(H) has det ≥ 81/100. So
  |det X_B| ≥ |H|·81/100, and det Λ ≥ 2|H|·(81/100)/p.

The n = 4 stratum is identified by the canonical form of `strata_n.Sym(4)` against `data/strata.json`.

**Result.** R5 newly excludes **257, 295, 338, 460 and 576**, each with bound 81/200 > T.

| stratum | uses n = 4 stratum | proof of that n = 4 bound | tag of the n = 5 claim |
|---|---|---|---|
| 257 | 10 | PAIR_BOUNDS | [P+C] |
| 295 | 10 | PAIR_BOUNDS | [P+C] |
| 338 | 12 | THEORY_REVIEW block rule | [P] |
| 460 | 13 | THEORY_REVIEW block rule | [P] |
| 576 | 16 | THEORY_REVIEW block rule | [P] |

These were the five strata that R1 excluded only conditionally on Theorem Z.

Rerun: `python3 r_induct.py` (`r_induct.json`).

### 5.2 Variants that do not reach T

* **n = 3 analogue.** [Num] Realization-wide, n = 3 strata 1 and 3 (s3.json ids) have minimum ≈ 3/2, against
  38/27 for stratum 2. Using them for 3-blocks gains at most a factor 1.066, but 1+1+3 needed 1.11 over R2.
  (R4 closed those strata directly.)
* **Planar blocks.** n = 2 gives nothing: D₂ = 2 is sharp in both planar strata.

## 6. Per-stratum table

Counts by p (`python3 summary.py`, which writes `results/status_p5.json`, one record per stratum with type, pattern,
status, bounds, local-minimum flag and B&B statistics). R4 and R4′ count only strata whose certificate replay passed:

| p | strata | R1 | R4 | R4' | R5 | open |
|---|---|---|---|---|---|---|
| 5 | 5 | 0 | 0 | 0 | 0 | 5 |
| 6 | 15 | 0 | 0 | 0 | 0 | 15 |
| 7 | 6 | 0 | 0 | 0 | 0 | 6 |
| 8 | 41 | 1 | 0 | 0 | 0 | 40 |
| 9 | 13 | 0 | 0 | 0 | 0 | 13 |
| 10 | 23 | 1 | 0 | 0 | 0 | 22 |
| 11 | 10 | 0 | 0 | 0 | 0 | 10 |
| 12 | 59 | 6 | 0 | 0 | 0 | 53 |
| 13 | 10 | 0 | 0 | 0 | 0 | 10 |
| 14 | 27 | 1 | 0 | 0 | 0 | 26 |
| 15 | 20 | 0 | 0 | 0 | 0 | 20 |
| 16 | 95 | 22 | 6 | 0 | 3 | 64 |
| 17 | 10 | 0 | 0 | 0 | 0 | 10 |
| 18 | 45 | 3 | 0 | 0 | 0 | 42 |
| 19 | 11 | 0 | 0 | 0 | 0 | 11 |
| 20 | 57 | 6 | 4 | 0 | 1 | 46 |
| 21 | 17 | 0 | 0 | 0 | 0 | 17 |
| 22 | 22 | 0 | 0 | 0 | 0 | 22 |
| 23 | 8 | 0 | 0 | 0 | 0 | 8 |
| 24 | 103 | 29 | 7 | 0 | 1 | 66 |
| 25 | 11 | 0 | 1 | 0 | 0 | 10 |
| 26 | 14 | 0 | 0 | 5 | 0 | 9 |
| 27 | 12 | 0 | 1 | 0 | 0 | 11 |
| 28 | 40 | 12 | 1 | 5 | 0 | 22 |
| 29 | 3 | 0 | 0 | 0 | 0 | 3 |
| 30 | 20 | 1 | 1 | 1 | 0 | 17 |
| 31 | 6 | 0 | 0 | 0 | 0 | 6 |
| 32 | 92 | 65 | 11 | 5 | 0 | 11 |
| 33 | 5 | 0 | 0 | 0 | 0 | 5 |
| 34 | 4 | 0 | 0 | 2 | 0 | 2 |
| 35 | 2 | 0 | 0 | 0 | 0 | 2 |
| 36 | 33 | 20 | 9 | 1 | 0 | 3 |
| 37 | 1 | 0 | 0 | 0 | 0 | 1 |
| 38 | 2 | 0 | 0 | 0 | 0 | 2 |
| 39 | 1 | 0 | 0 | 0 | 0 | 1 |
| 40 | 22 | 22 | 0 | 0 | 0 | 0 |
| 41 | 1 | 0 | 0 | 0 | 0 | 1 |
| 42 | 1 | 0 | 0 | 0 | 0 | 1 |
| 48 | 23 | 23 | 0 | 0 | 0 | 0 |
| 64 | 1 | 1 | 0 | 0 | 0 | 0 |
| **total** | **891** | **213** | **41** | **19** | **5** | **613** |

All exclusions are unconditional. No stratum is excluded only conditionally on Theorem Z: the five that were (R1
with D₄ = D*) are excluded unconditionally by R5.

By type:

| type | R1 | R4 | R4′ | R5 | open |
|---|---|---|---|---|---|
| blocks | 213 | 41 | 19 | 5 | 33 (22 of 2+3, 11 of 1+4) |
| common facet | 0 | 0 | 0 | 0 | 469 |
| empty shell | 0 | 0 | 0 | 0 | 75 (incl. all 8 local-minimum strata) |
| pairs only | 0 | 0 | 0 | 0 | 36 |

Open block strata:
* 2+3 (all p ≤ 24): 189, 229, 323, 329, 341, 342, 343, 370, 399, 400, 427, 438, 443, 446, 467, 487, 489, 491, 505,
  589, 590, 614;
* 1+4: 356, 391, 522, 537, 578, 600, 701, 712, 787, 809, 812.

R4′-excluded (2+3): 630, 631, 633, 637, 643, 666, 673, 676, 678, 694, 703, 737, 772, 789, 793, 796, 822, 825, 844.

The 8 local-minimum strata (best det [Num]): 25 (0.40222), 26 (0.40421), 37 (0.40623), 47 (0.40773),
45 (0.40841), 39 (0.41074), 38 (0.41232), 79 (0.41330).
* All eight are open, and no rule here gives them a positive bound.
* `summary.py` asserts this; it would fail if any rule claimed one of them.

## 7. What failed, and why (measured)

* **R2 and R3** give no exclusions at T (§2, §3).
  * R2 is capped at about 0.352 by the order-2 classes.
  * R3's overlap relaxation gives U ≥ 0.505 where ≈ 0.26 is needed, and η < 1/5 holds in only 5 of 312 strata.
* **Planar-weighted coupling for 2+3** (`probe23.py`, [Num]): the static version of the coupling floor, minimised
  over planar shapes, stays ≤ 0.318 in every 2+3 stratum. It is a useful floor inside the B&B, but not a proof
  alone.
* **2+3 by plain R4**: too slow (§4.5): 10 % of stratum 189 in 240 s. The cause is infeasibility certification in
  8 dimensions.
  * *[2nd session]* R4′ (§4.7) fixes this for p ≥ 26.
  * The L test alone cuts the box count about 14-fold, but each box costs an LP, so the wall-clock rate barely
    changed (189: 8 % in 150 s).
  * The OBBT-chosen split points roughly double the rate (189: 16.6 % in 150 s).
  * Two variants were no better on 189 (75 s runs, 7.2 % and 8.7 %): repeated tightening of the remainder
    (`--retight`), and a lower cut threshold (`--cutfrac 0.03`).
* *[2nd session]* **Signed-permutation symmetry of G** for 2+3 is small. The automorphism group has order 4–12,
  only ±1 as pure signs, on the 12 strata checked. So it would gain at most a factor 2–6 over the existing
  normalisation. Not implemented.
* **1+4 by R4′**: 4 096 roots, 0.02 % in 90 s on 812. Out of reach.
* **Facet-layer, axis-pair and volume-type rules**: insufficient at n = 5, as HIGHER_DIM §1.7–1.8 already says (not
  re-run).
* **Index bound p ≤ 2ⁿ/D_n "refined by the forced shell"**: I found no form that gives a lower bound on det. Its only
  consequence for exclusion is that pT < 32 forces p ≤ 81, which is vacuous since p_max = 64. Not pursued further.

## 8. Next steps

1. **2+3, p ≤ 24 (22 strata).** Run `./run_lp23c.sh 1800 <sid>...` (forecast 3–4 CPU-h in total; 2 workers).
   * This is the cheapest remaining gain: 22 strata, for a margin of 1.5–2.1 by the [Num] minima.
   * A faster LP path would help: rows built once per facet combination, and highspy instead of scipy for the L
     test. The profile shows that row building takes about 20 % and the scipy overhead about 30 %.
2. **1+4 (11 strata)**: 12 parameters and 4 096 roots.
   * Decouple: the axis row enters (A) only through Lee weights. So this is a 4-dimensional problem with fiber
     offsets, i.e. the n = 4 box engines (STRATUM15_BB / STRATUM8) run with a modified constraint list.
   * R5 with the conditional constant gives nothing more (bounds ≤ 0.27).
3. **Connected strata (580)**: no structural rule here applies; they need the general engine (`../engine`).
   * R4′'s ingredients transfer directly: secant LP rows with Farkas leaves, OBBT-guided cuts, the exact corner
     maximum, and the vertex principle with floors.
   * The only change is that the frame is no longer block diagonal: 20 parameters.
4. **Local-minimum strata** (25, 26, 37, 38, 39, 45, 47, 79): any proof there must be sharp to ≤ 3 %. These need
   contact-set or local arguments, not stratum-wide floors.

## 8a. Compute used *[2nd session]*

About 1.6 CPU-h, on at most 2 cores:
* R4 replays: about 10 min;
* R4′ development and probes: about 20 min;
* 19 R4′ certificates: 5 800 s;
* their replays: about 8 min.

The first session's use is not logged precisely. From its logs it was about 1.3 CPU-h: R4 runs 1 360 s,
certificates and replays about 40 min, 2+3 attempts and probes about 15 min.

## 9. Files

| file | purpose |
|---|---|
| `n5common.py` | strata loader, shell, forced relations, blocks, constants, local-minimum list |
| `r_blocks.py` → `r_blocks.json` | R1 and R2 (exact) |
| `r_facet.py` → `r_facet.json`, `r_facet.log` | R3 (exact dual certificates) |
| `blockbb.py` | R4 exact B&B (dimension-generic; `--cert` writes a replayable certificate) |
| `check_blockbb.py` | independent exact replay checker for R4 certificates |
| `run_blocks.py` | R4 driver over a block pattern → `results/bb_<pattern>.jsonl` |
| `blocklp.py` | *[2nd session]* R4′: R4 + secant-LP Farkas leaves (`L`) + OBBT-guided cuts (`P`); `--obbt --cert` |
| `check_blocklp.py` | *[2nd session]* independent exact replay checker for R4′ (and R4) certificates |
| `run_lp23c.sh`, `run_lp23.sh`, `chain_wait.sh` | *[2nd session]* drivers: R4′ certificate + replay → `results/bb_23lp.jsonl` |
| `certs/` | certificates (`n4_*`, `n5_*` for R4; `n4lp_*`, `n5lp_*` for R4′), `run_sample.sh`, `run_all.sh`, `run_rest.sh` |
| `r_induct.py` → `r_induct.json` | R5 |
| `summary.py` → `results/status_p5.json` | per-stratum status and the tables above |
| `probe23.py`, `probe113.py`, `probe_blocks.py` | [Num] probes (search only) |
| `logs/` | run logs |
