# N5_BOUNDS — stratum-wide determinant bounds for n = 5 strata with p ≥ 5 (28 Dec 2026)

Multi-agent pass with four tracks, each followed by an independent adversarial verifier. Code, reports and the
verifiers' notes are in `scripts/mas/n5bounds/{triage,engine,theory,minmap}/` (REPORT.md and verify/VERIFY.md in
each). The combined table is `scripts/mas/n5bounds/exclusions_T.json`, written by `exclusions.py`.

**Target** (SMALL_INDEX §6.1, the global form of the small-index statement for n = 5). Every admissible lattice that
has a max-det frame in an n = 5 stratum with p ≥ 5 has det > T = 781/2000, the det of the circulant
circ(−1,−4,4,5,6) (stratum 7, p = 3). With it, the n = 5 problem reduces to the 22 strata with p ≤ 4.

The 913 strata are those of `scripts/mas/higher_dim/strata_n.py` (s5.json). All results below take that list as
complete, as HIGHER_DIM does.

## 0. Summary

| status at T = 781/2000 | strata with p ≥ 5 | tag |
|---|---|---|
| excluded | **370** | [P+C] (R1 alone: [P]) |
| open | 521 | — |
| total | 891 | |

* Of the 521 strata not excluded, 471 have an exact admissible lattice with det > T and a max-det frame in that
  stratum (an upper bound on the stratum minimum [P+C], §4). No lattice with p ≥ 5 below T was found [Num].
* No rule claims any of the 8 strata that carry certified p ≥ 5 local minima (25, 26, 37, 38, 39, 45, 47, 79); the
  script asserts it.
* All 8 have an empty shell and 20 free parameters, which puts them out of reach of both engines here. Their best
  known values are 3.0–4.6 % above T.
* The lowest lattice with p ≥ 5 is still the stratum-25 minimum, det 0.40221668, 3.00 % above T.

## 1. Exclusions (370, [P+C])

| rule | strata | engine | checker |
|---|---|---|---|
| R1 block rule (HIGHER_DIM §1.5) | 213 | exact Fractions | two independent implementations agree |
| R4 block box B&B | 41 | `theory/blockbb.py` | `theory/check_blockbb.py` |
| R4′ block B&B with LP leaves | 34 | `theory/blocklp.py` | `theory/check_blocklp.py` |
| R5 induction through n = 4 exclusions | 5 | `theory/r_induct.py` | — ([P] given the n = 4 results) |
| dimension-generic box B&B | 91 | `engine/bbn.py` | `engine/check.py` |

The union is 370: 14 strata are closed by both the block B&B (R4, R4′ or R5) and the generic engine, which
cross-checks two independent codes. Counts by rule in `exclusions_T.json`: R1 213, BB alone 77, R4 alone 30, R4′
alone 32, R5 alone 4, R4+BB 11, R4′+BB 2, R5+BB 1.

* **R1** [P + Cite]. An exact block decomposition forced by the shell (equality in the triangle inequality forces
  disjoint supports). det Λ = ∏(p_a det L_a)/p with D₁ = D₂ = 2, D₃ = 38/27 (Minkowski) and D₄ ≥ 2/3. It excludes
  213 strata at T (208 at T = 0.40576, 180 at 1/2, matching HIGHER_DIM §2.2). On n = 4 at 81/100 the same code
  excludes exactly the THEORY_REVIEW strata plus stratum 18.
* **R4, R4′** [P+C]. Box branch-and-bound over the free block parameters of patterns 1+1+3, 1+2+2 (R4) and 2+3 (R4′,
  all p ≥ 26).
  - R4′ leaves carry exact Farkas multipliers on secant relaxations of |z|. Split points come from float LP bound
    tightening, but each child is decided by exact tests.
  - Validation: R4′ closes n = 4 strata 28 (T = 11/10) and 31 (T = 21/20). The negative control (28 at T = 1.135)
    does not close.
  - Tampering: 7 kinds of tampered certificate (`theory/verify/tamper.py`) are all rejected.
* **R5** [P, given the repo's n = 4 results]. Pattern 1+4 with 4-block B. For a subgroup H of the residues supported
  on B, (ℤ⁴ + H)X_B is admissible in ℝ⁴ and X_B is a frame of its minimal vectors. If its n = 4 stratum is in
  `cp4.strata.EXCLUDED_REALIZATIONS`, then |det X_B| ≥ |H|·81/100. This gives 81/200 > T on 257, 295 (via n = 4
  stratum 10, PAIR_BOUNDS) and 338, 460, 576 (via n = 4 strata 12, 13, 16, FACET_LAYERS). These five were otherwise
  excluded only conditionally on Theorem Z (block rule with D₄ = D*).
* **Generic box B&B** [P+C]. A port of the STRATUM15/STRATUM8 engine to general n. It certifies that no frame X with
  rows of ℓ¹-norm 2, ΓX admissible and |det X| ≤ p·T exists. It covers the 77 strata with at most 5 free parameters
  whose exact check has passed.
  - Gates: it reproduces Theorem 8 (81/25) and Theorem 15 (486/100) on n = 4, with stalling negative controls.
  - Local boxes: boxes around the circulant and around the stratum-25 minimum close at 0.99·|det X₀| and not at
    1.01·|det X₀|.
  - Landing test: every known admissible frame lands only in determinant-certificate leaves.
  - Mutation tests fail as they must.

Checker fix after the verifier's report. `check_blockbb.py` and `check_blocklp.py` accepted a constraint row with
c_B = 0 and rhs ≤ 2p (the zero residue lifts it), which is not a valid row. No shipped certificate has such a row
(all 67 scanned). Both checkers now reject it, and the tamper test t4 fails as it must.

## 2. Second session (28 Dec 2026): the cheap remainder

* The generic engine had closed 39 more strata with d ≤ 5 whose exact check was stopped at the budget. 25 of them
  were already excluded by R4/R4′/R5. The other 14 (89, 701, 712, 728, 744, 754, 756, 779, 787, 803, 805, 830, 834,
  853) now pass `engine/check.py` (`engine/check14.sh`, 2–6 min each).
* R4′ with certificates closed all 15 open strata of pattern 2+3 (189, 229, 341, 342, 343, 370, 399, 400, 446, 467,
  487, 489, 491, 505, 614; p ≤ 24), each replayed by `check_blocklp.py` (logs `theory/logs/lp23d_*.log`). Times were
  6–25 min, except 229: 25 % in 1500 s, closed in 2961 s on a second run.

Stratum 55 (p = 8): 14 of 17 cases closed, and 3 are open at the 60 s cap.

## 3. Open (521) and why

| kind | count | obstruction |
|---|---|---|
| connected (no block structure) | 517 | no structural rule. The box engine costs ≈ 140 CPU-h per stratum at d = 10 (one Knuth probe, stratum 51; likely an underestimate) and is out of reach at d ≥ 12 |
| pattern 1+4 | 4 (391, 600, 809, 812) | the generic engine excluded 7 of the 11; R4′ (12 parameters) closed 0.02 % of stratum 812 in 90 s |
| of all 521: no sign pattern forced by the shell, d = 20 | 260 (incl. all 8 local-minimum strata) | a box of half-width 32/1024 around the circulant does not close in 60 s |

Free parameters (`engine/triage_bb.json`, an overcount: it ignores common-facet layers and contacts) of the 521
open strata: d ≤ 9: 27; d = 10: 102; d = 12–15: 132; d = 20: 260.

**Relaxations cannot do the hard strata** (triage, [P+C] witnesses). Fixed-list relaxations impose ‖cX‖₁ ≥ 2 for
every c of ℓ¹-norm ≤ r in the residue lattice. For 40 of the 42 strata where the r = 3 relaxation value is below T
or degenerate, an exact rational frame (rows of norm exactly 2) satisfies the whole r = 3 list with |det X|/p < T.
30 of these frames have det 0. So no fixed list with r ≤ 3 proves the target there.

The local-minimum strata 45, 47 and 79 clear T at r = 3 only by 4.4–4.7 % [Num]. They fail at r = 5/2 or r = 2,
with exact det-0 witnesses for 47 (r = 5/2) and for 45 and 79 (r = 2).

The relaxation values are upper estimates of the relaxation minimum, not bounds. The search missed known admissible
points in 133 strata, so margins under 10 % are optimistic.

## 4. The minimum map (upper bounds, [P+C] / [Num])

* [P+C] 615 strata with p ≥ 5 have a stored exact rational lattice. Each is admissible (by `exact_short_vectors`),
  has p ≥ 5, has a max-det frame in the stratum, and has the stated exact det. All 615 dets are > T. Checked by
  `minmap/check_exact.py` and independently by `minmap/verify/vexact.py`.
* [Num] No point with p ≥ 5 below T was found among 1 471 usable descent end points (1 514 runs). The minimum is
  0.40221668 (stratum 25, 3.00 % above T). The only points below T are the circulant (p = 3), a positive control.
* [Num] Every point found clears T by at least 2 %. Seven strata have points within 5 % of T, all of empty type with
  p ≤ 8:
  - 25 (+3.00 %), 26 (+3.01 %), 37 (+3.02 %), 39 (+3.04 %, exact 1358/3375);
  - 47 (+4.41 %), 79 (+4.43 %), 45 (+4.59 %).
* [Num] Basin hopping inside strata lowered 26, 37, 39 and 38, and free hopping lowered 79. The points in 26, 37 and
  39 reach the stratum-25 level (≈ 0.4022); 38 reaches 0.4111 and 79 reaches 0.4078. The median best det rises with
  p (Spearman 0.48). All margins under 8 % occur at p ≤ 11.
* 72 of the 678 strata left after R1 were never reached as a max-det stratum: restricted descents drift to a larger
  index. Strata 112, 216, 383 and 607 have only float upper bounds.

## 5. What this means

* The target is not proved. 370/891 strata are excluded, but these are the cheap ones: blocks, few parameters, and
  mostly p ≥ 16.
* What remains is 517 connected strata with 6–20 parameters, including every stratum within 5 % of T. Their
  margins are 3–10 % and no structural rule applies.
* Neither the box engine (exponential in d) nor fixed-list relaxations (exact counterexamples at r ≤ 3) closes them.
* Next steps, in order of expected value:
  1. stratum 55 (3 cases at the 60 s cap) and the four 1+4 strata, which need a faster engine;
  2. for the connected low-p strata, contact-set methods as in n = 4 (Stage A under T, then B1), or adaptive-cut
     relaxations rather than fixed lists;
  3. a residue-coupling block rule for the 98 block strata with p ≥ 16 [Conj].
