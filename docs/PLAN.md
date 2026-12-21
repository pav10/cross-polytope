# PLAN — the computation that proves Theorem Z

**Current computation.** EXACT_B1 §§1–7 covers the six structural inputs
by integer Stage A, the 291 reduced sets by exact B1, and 9,094 of the
11,080 resulting families by a partial exact B2 pass. The replay commands
and measured CPU budget are there. Keep the global selection in
CONTACT_REDUCTION §§7–8. Strata 1 and 4 are complete for that selection.
The remaining work is in 2, 3, 5 and 11. POLAR clears
all 767 residual families of stratum 2 sets 0, 1 and 21 by cubic
certificates. Remove these sets from `results/exact_budget.json` to
obtain the current list of 1,219 families. Test the same method on
the 379 remaining families in stratum 2 and the 678 in stratum 5.

**Stratum 14 is excluded.** STRATUM14_SIGNS proves D > 81/100 with
fourteen short vectors. Run `python3 verify/verify_stratum14_signs.py`
for the complete calculation. No cluster array or B1 search is needed for 14.

**Index one is settled for the search.** STRATUM0 Theorem 0 removes stratum 0
from the global argument. Section 6 proves that all local minima with maximum
frame index one have determinant 1 (G9). PAIR_BOUNDS excludes 9 and 10 for all realizations
and rules out repeated parities in 14 and 17. Replay with
`python3 verify/verify_pair_bounds.py` (G9 checks the controls only).
The six inputs to Stage A have index ≤ 4. Stratum 17 is excluded by COMMON_FACET §§7–8.

## Historical plans

**Strategy review, 18 December 2026 (`docs/STRATEGY_REVIEW.md`; read §0 and §2 before launching any cluster run).**
Keep the skeleton (frames → strata → per-stratum argument), but choose the engine per stratum:
* certified realization-wide box B&B for **8** (done: excluded [P+C], docs/STRATUM8.md), **17, 9, 10** (pilots first; stratum 10 with
  the vectors of norm ≤ 5/2), and **14** only if a ≤ 100 CPU-h decision experiment forecasts ≤ 5·10³ CPU-h;
* the contact-set pipeline, with certificates emitted on the fly, for **2, 3, 5, 11** (ζ frames) and **1, 4**
  (degenerate relaxations). The finished float stratum-11 B1 is the known answer for its certified rerun.
* Stop: float-only B1 arrays as proof runs; any stratum-14 cluster run before the experiment; the pipeline (and the
  Stage-A run) on 8, 9, 10, 17; `--slack-tol 1e-6`; more Stage-C cover time before the reduced B2 array.

**Update, 18 December 2026.** Stratum 15 is excluded (STRATUM15 §6, [P+C]); 12 strata remain. New tools:
* reduced B2 for leaves with rank-one directions (RANK_ONE Thm 4): `stageB2_stratum.py --rankone` (G12), run after
  the sympy and msolve B2 passes and before Stage C;
* the certified multilinear box branch-and-bound (STRATUM15_BB), next for stratum 17.

See STATUS §3, "Multi-agent theory pass".

**Theory update, 9 November 2026.** Before using the original campaign plan
below, read `THEORY_REVIEW.md`, `BLOCK_COUPLING.md`, `FACET_LAYERS.md` and
`COORDINATE_SECTIONS.md`: their proved reductions exclude 25 of the 39 strata,
leaving **14**: 0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 17, 30 (STATUS §3). The current priority is theoretical reduction, not larger searches.
`INDEX_ONE_GEOMETRY.md` and `COMMON_DESCENT.md` give further necessary geometry
and a sufficient intersection test for the index-one case. Search completeness still needs the certification work
identified in THEORY_REVIEW §4. Existing search scripts have not been changed
to implement these reductions.

Read `STATUS.md` first (what is proved), then this file (what to compute), then `DEAD_ENDS.md`
(what not to try). Every number below marked *measured* was produced by the scripts named.

## 0. The proof skeleton (all reductions already [P])

```
critical lattice Λ (exists, Thm 4.1)
  └─ max-det frame X, Γ = ΛX⁻¹ ⊇ ℤ⁴, index p            (Thm 6.1)
       └─ Γ is one of 39 strata                          (Thm 6.2)            → data/strata.json
            └─ contact set S ⊆ candidates(Γ) satisfying (A1)–(A5)   (Lemma A.1, Cor A.2)   → Stage A
                 └─ face datum (s_c)_{c∈S}, affine space A, dim A ≤ 6   (Thm B.1)          → Stage B1
                      └─ |det X| = |critical value of det|_A|          (Thm B.1)          → Stage B2
                           └─ Cor B.2: no critical value in [2p/3, p·D*)   ⇒ Theorem Z
```
Theorem Z ⟸ for every leaf, the eliminant R(D) has no real root in `[2p/3, p·D*)`, and the root `p·D*`
occurs only on leaves of Λ_ζ (stratum 11). Leaves violating this go to Stage C.

## 1. Gates (each already passed unless marked) — rerun with `python3 verify/run_all.py`

| gate | expected | status |
|---|---|---|
| G0 audit checker | PASS | passed |
| G1 strata | 39 orbits / 1040 superlattices / p-set; strict Lee: 6 / 54 | passed |
| G2 ζ located | stratum 11, p = 4, 15 contacts | passed |
| G3 Stage A, p = 1 | exactly 3 sets, all = A₄ (size 10) | passed (13 s) |
| G4 Stage A, stratum 11 contains ζ's S | ζ's canonical S ∈ output | **passed**: `stageA_run.py 11` with the frame-swap rule, 1 469 sets in ~2 min, ζ's S = set #200 |
| G5 Stage B2 on ζ's face datum | eliminant contains `64D³−1920D²+13584D−26011` with root `4·D*` | **passed** (21 s, sympy grevlex+FGLM); other factors `D−6`, `D³+62D²+8D+200` — no root in `[8/3, 4D*)` |
| G6a B1 witness | ζ's datum survives every prune contact by contact | **passed** |
| G6f Stage B1 facet-only pass on ζ's S | ζ's face datum among the facet-only leaves | **passed** (65 148 nodes, 23 min; 6 leaves, all dim 3) |
| G6 Stage B1 on ζ's S (complete run, original faces) | ζ's face datum among leaves (up to ambient group) | **ζ's datum found** (≈ 1.73 M nodes, 46 leaves; 288 / 1 633 depth-3 subtrees); not complete. **Superseded by G6S** (supporting facets, complete) — no need to finish it |
| G6s supporting-facet B1 witness | ζ and D4 (frame e₁±e₂, e₃±e₄; 28 zero coordinates on non-frame contacts) keep their own half-open path through the real branching code, with/without ball rows and the pre-filter | **passed** (`scripts/stageB_witness_supporting.py`) |
| G6S supporting-facet B1 on ζ's S (complete run) | ζ's datum among the leaves (`--supporting --ball --static --determine --prefilter --frame-symmetry`) | **passed** (complete: 55 613 nodes, 38 min, 15 leaves, ζ hit) |
| G5S B2 on the complete G6S leaves | no critical value in [8/3, 4D*) except ζ's own p·D* (both orientations) | **passed** (`results/stageB2_zeta_G6S.json`) |
| G6Z stratum-wide B1 driver on ζ's set | `stageB_stratum.py 11 --only 200` complete, ζ's datum among the leaves (eutaxy prune on) | see STATUS §4 |
| G8 covector pre-filter (ζ's S) | covector list certified exactly (1 705 faces, 372 topes, Zaslavsky per flat); ζ's datum passes the column filter on its static path and 20 random orders | **passed** (13 s, `scripts/check_covectors_zeta.py`) |
| G9 structural exclusions | `verify_support_reduction.py`, `verify_structural_exclusions.py`, `verify_coordinate_sections.py` all PASS (25 strata excluded, exact) | **passed** (~20 s) |
| G7a merged-search witness | ζ's labels (15 in, 53 out) survive every prune of `src/cp4/merged.py`; leaf dim A = 3 | **passed** (4 s) |

## 2. Stage A — contact sets (`src/cp4/contacts.py`, `scripts/stageA_run.py <sid>`)

Include/exclude branching over the candidate list with hull-closure forcing; output reduced mod the
stratum stabiliser; heartbeat every 20 000 nodes; output `results/stageA_<sid>.json`
(`contact_sets`: list of sets of numerator 4-tuples; `stats`).

*Measured:* stratum 0 — 54 726 nodes, 3 sets. Stratum 11 — ~1 000 nodes/s, ~10 sets per 1 000 nodes,
> 6 000 sets after 560 000 nodes and still growing. Pruning profile: `dead_det` ≈ 82 % of kills,
`dead_interior` ≈ 4 %, **volume (A4) never fires**, `dead_excluded_forced` ≈ 5 %.
**Conclusion: (A1)–(A5) alone leave 10⁴–10⁵ sets per mid-size stratum.** Stage A must be strengthened
before running all 39 strata. Options, in order of expected value:

1. **Realisability needs face data.** The convex relaxation "∃X: ‖cX‖₁ ≤ 2 on S" is trivially feasible
   (X = 0) and `‖eᵢX‖₁ = 2`, `F(c) ≥ 2` off S are non-convex (DEAD_ENDS A8). So the only strong
   realisability test is B1 itself ⇒ the **merged search of §4** is the main remedy, not a new Stage-A rule.
2. Already implied (do not re-add): the parity rule (Lemma 1.6 ⇒ for `c, c′ ∈ S` with `(c−c′)/2 ∈ Γ`,
   both `(c±c′)/2` are minimal) is a special case of hull closure (A3b) — the midpoint lies in P.
3. Rank ≥ 10 / eutaxy (Thm 5.1/5.2) need face data → B1.
4. Possible cheap additions to test: (a) the frame rows' sign vectors (≤ 15⁴/384 choices up to the
   ambient group) + LP "F(c) ≤ 2 on S with equality on the frame" — non-trivial and convex once the frame
   signs are fixed; (b) volume (A4) is useless as implemented — drop it or strengthen via Minkowski's
   second theorem.
5. Symmetry: results are canonical under the stabiliser of Γ; the ambient group acts in B1.

Decision rule: try 4(a) (≤ 1 day); re-measure stratum 11 (target < 2 000 sets). Otherwise implement
the merged search of §4.

*Outcome (14 Oct 2026):* **4(a) fails.** In its sound form (one closed facet `uᵢ ∈ {±1}⁴` per frame row,
330 patterns mod the ambient group) it kills **0** of the 200 Stage-A sets of stratum 0 and **0** of 931
of stratum 11 (`scripts/probe_A6_frame_facets.py`; DEAD_ENDS B12). The merged search of §4 was prototyped
next; in its frame-first form it is infeasible too (§4; DEAD_ENDS B13). Next step: undecided.

## 3. Stage B — face data and critical values

**B1** (`src/cp4/faces.py`, `scripts/stageB_faces_zeta.py`): for fixed S, branch over sign vectors
`s_c ∈ {−1,0,1}⁴∖0`; dynamic order = contact with fewest coordinatewise-allowed signs (8 closure LPs
per contact, conservative); orbit reduction under the subgroup of the 384 ambient signed permutations
fixing the chosen signs (stabiliser chain — complete and non-redundant; contacts are not moved by the
ambient group, so the dynamic order is equivariant); prune by strict LP feasibility (max common slack);
leaves: exact `solve_affine`, discard `dim A > 6`.
*Measured on ζ's S (15 contacts):* ~5 nodes/s; 7 596 nodes in 1 500 s, all dead by depth 14, no leaf
yet, still inside the first few depth-3 branches (8 at depth 3) ⇒ a full B1 run on one S is hours. With
~10⁴ sets S per stratum, **B1 as implemented is infeasible campaign-wide; this is the bottleneck.**
Structural reason: after ~13 facet equations the system has rank 16 (X determined), so most work is
enumerating sign vectors of 13 contacts that are later killed by the overdetermined remainder.
Remedies:

* **Determine-then-check.** Branch only until the equation rank reaches 16 − d for the target d (or
  until X is unique), then compute X (or the small affine family) exactly and *read off* the remaining
  sign vectors instead of branching on them; and choose the first contacts to maximise rank growth
  (independent equations first). Expected gain: the tree is cut at depth ≈ rank, not 15.
* **Eutaxy prune (Thm 5.2).** At any node where the contacts with fixed signs already have rank ≥ 10,
  the KKT condition `I ∈ cone{σ_cᵀ(cX)}` over *all* contacts is necessary; a Farkas certificate on the
  partial data does not prune soundly (more contacts can be added), but at a leaf it is a cheap exact check.

* **Cache by A.** The certificate depends only on the affine space A (Thm B.1): store eliminants keyed by
  the RREF of A's equations; different (S, face datum) with equal A cost nothing. Also: A is determined
  by any subset of contacts whose equations span; enumerate face data contact-by-contact and stop
  branching (go straight to B2) once `rank = 16 − dim A` stops growing? **No** — remaining contacts
  still constrain the cell (sign conditions); they matter for Stage C only. So: once rank reaches its
  final value is unknowable; keep full branching but cache B2.
* **Cheaper LPs:** replace 8 range LPs per undecided contact by one LP for the current point + a
  sign-pattern guess; or use a warm-started HiGHS model (`highspy`) instead of `scipy.linprog`.
* **Facet-only first pass:** at ζ every contact is interior to a facet (all `s_c` full). Leaves with
  some `s_cj = 0` have more equations ⇒ smaller A; enumerate them too (they are needed), but a
  facet-only pass gives the fastest complete picture for the dominant case.

*Measured on ζ's S (15 Oct 2026; Knuth estimates, 300 probes, `results/stageB_faces_zeta_estimate.json`):*
the original dynamic order spends ~116 LPs per node on closure ranges; a **static order** needs ~35 and
gives a tree of similar size (5.6·10⁵ vs 6.2·10⁵ nodes, medians ~3·10³), so it is ~2× cheaper overall.
**highspy** (`src/cp4/lp.py`) gives identical verdicts on 3 011 recorded LPs at 0.66 vs 2.06 ms/LP
(`scripts/check_lp_backend.py`). **Determine-then-check** is implemented (`determine=True`) but never fired
on ζ's S (no branch reached rank 16). A norm-range lookahead (min/max of `‖cX‖₁` over the cell for undecided
contacts) cut the tree only 2–3× at 1.5–2.5× the cost per node — no net gain (DEAD_ENDS B14). The
**facet-only pass is complete**: 65 148 nodes, 1 404 s, 6 leaves (all dim A = 3), ζ's datum among them (G6f);
an interrupted and resumed run gives the identical leaf set. The **full run** (zeros allowed) is ≈ 12 nodes/s at
the top of the tree; expected 10–40 h ⇒ cluster (`scripts/slurm_stageB_zeta.sbatch`, chained `--resume`).
Campaign-wide (10⁴ sets S per stratum) B1 remains far too slow; a structurally better enumeration is needed.
*Measured (15 Oct 2026):* the column-wise alternative (each column of the sign matrix is a covector of the
contact arrangement in ℝ⁴; ζ's S has N = 852 classes, T = 186 topes) is **worse**: no LP prunes before all
4 columns are fixed, so it needs C(N+3,4) = 2.2·10¹⁰ leaf LPs (5.2·10⁷ facet-only) against row-wise B1's
~5.6·10⁵ nodes (65 148 facet-only) — DEAD_ENDS B15, `scripts/estimate_covector_B1.py`.
*Covector pre-filter inside row-wise B1 (measured 15 Oct 2026, `scripts/measure_covector_prefilter.py`):* with the
static order, each column of the partial sign matrix must be the restriction of one of the 1 704 nonzero covectors
to the decided contacts — a set lookup before each LP. **Facet-only complete pass: 319 s instead of 1 420 s
(4.5×)**, identical tree (65 148 nodes) and leaves (6), 213 807 LPs instead of 1 030 938. **Full run: 93 instead of
9.6 nodes/s (9.7×)** over the same 600 s, 8 leaves already found. Sound and LP-subsumed: of 20 031 candidates it
rejected on random walks of the full tree, 0 were LP-feasible. With it the full run on ζ's S (G6) should take a few
hours instead of 10–40 h.
**Built in (16 Oct 2026):** `enumerate_face_data(..., prefilter=True)` / `estimate_face_data(..., prefilter=True)`,
`--prefilter` in `scripts/stageB_faces_zeta.py` and the sbatch (`src/cp4/covectors.py`). Soundness is
STATUS §3 Lemma B.3 (columns of a nonsingular `X` are covectors at nonzero points); the float covector list is
accepted only after the exact certificate (exact point per cell, flats, Zaslavsky count per flat; 13 s on ζ's S,
gate G8). The filter is order-independent (any set of decided contacts) and commutes with the orbit reduction.
Validated against the search without it (`scripts/compare_prefilter_zeta.py`): identical trees and leaf sets,
and LP-dead(off) = LP-dead(on) + rejections exactly, in the facet-only pass (337 vs 1 404 s), the static full
order (first 2 000 nodes, 33 vs 209 s) and the dynamic order (first 1 000 nodes; no gain there, the closure LPs
dominate — use the static order). A checkpoint written without the filter can be continued with it
(`prefilter='mixed'`).

*Frame symmetry (9 November 2026).* B1 now has an optional isomorph rejection under the frame symmetries of
S: `enumerate_face_data(..., frame_group=frame_stabilizer(S, residues, p))`, `--frame-symmetry` in
`scripts/stageB_faces_zeta.py`. These are signed permutations P of frame coordinates with ΓP = Γ and SP = ±S,
acting by X ↦ PX (same lattice, same |det|). The frame vectors are decided first. A depth-4 node is kept iff the
AMB-orbit of its frame-row sign matrix holds the lex-minimum of its G_S × AMB orbit, so leaves are complete up
to G_S × AMB. Validated on ζ's S (`scripts/check_frame_symmetry.py`, `results/frame_symmetry_*.json`):
* facet-only exact pass: 14 304 nodes and 1 leaf, against 82 069 nodes and 6 leaves without the group (same
  frame-first order; the original order gives 65 148 nodes); the leaf sets agree up to G_S × AMB, and all
  six facet-only leaves are ζ's own datum up to frame symmetry;
* Knuth estimates (full tree, 300 probes): ζ's S 3.5·10⁶ → 3.8·10⁵ nodes (|G_S| = 24);
* stratum 0's star-frame A4 set: 1.8·10⁶ → 3.7·10⁴ (|G_S| = 48).
**Stratum 0 needs only the star embedding** (STATUS §3), so its whole B1 is now ≈ 4·10⁴ nodes. For contact
sets with a small G_S (the other two A4 embeddings have |G_S| = 4) the gain is 1–2×.

*Supporting facets and ball rows (13 November 2026; STATUS §3 Theorem B.1′, Lemmas B.4–B.5).* **The new default
for every B1 run.** `enumerate_face_data(..., supporting=True, ball=True)` (static order, frame first; `--supporting
--ball` in `scripts/stageB_faces_zeta.py`). The frame rows keep the 80 exact faces (stabiliser chain, frame
symmetry). Every other contact takes one of the 16 facets, in a half-open cell whose tie side ρ is chosen per node.
This is complete, because THEORY Thms 5.1–5.2 hold for every choice of supporting facets. Every LP also carries
`‖cY‖₁ ≤ 2` for the undecided contacts.
* Measured B1 on stratum-11 contact sets (Knuth, 400 probes, scratchpad prototype; same order and symmetry):

  | set | original B1 | supporting + ball |
  |---|---|---|
  | ζ's S | 1.2·10⁶ | 5.4·10⁴ |
  | #1165 | 8.3·10⁶ | 3.4·10⁵ |
  | #275 | 3.2·10⁶ | 2.1·10⁵ |

  LPs per node are 17 against ~35.
* Rejected variants (closed cells, fixed tie side): DEAD_ENDS B18.
* Engineering, same verdicts (`scripts/check_lp_backend.py`; the facet-only frame-symmetry pass reproduces 14 304
  nodes and every count): floats cached per row (`faces._Row`) and a vectorised HiGHS matrix build.
  1.7× more nodes/s.
* **Stratum-11 cost.** Real-code Knuth sample of 24 of the 1 469 frame-swap Stage-A sets (`--supporting --ball
  --prefilter --frame-symmetry --determine`): per-set means 7.6·10⁴–4·10⁶ nodes (mean 7.4·10⁵), heavy-tailed,
  so ≈ 1.1·10⁹ nodes for the stratum. Real enumeration runs at 25–50 nodes/s on one core. ζ's S is **complete in
  55 613 nodes (38 min)** with 15 leaves, ζ's datum among them (G6S). So the total is ≈ 6·10³ CPU-hours: a
  cluster array, no longer out of reach.
* An LP-free contact order (fewest covector-allowed facets first) is sound but gave **no gain** in the real run on
  ζ's S (≈ 3× worse): DEAD_ENDS B20. The static order stays.
* **Eutaxy leaf prune** (STATUS §3 Lemma B.6, `eutaxy=True`). Small contact sets have very many leaves: set #1468
  (|S| = 10) gave 10 698 leaves of dim 3–6 after only 36 k nodes, all distinct affine families. The RLT eutaxy LP
  drops 97 % of them (12 ms per leaf) and keeps both ζ leaves. It is inert at internal nodes (B19).
* Stage C on a supporting leaf checks the leaf's half-open cells (`signs`, `rho`), not exact faces.

### The stratum pipeline (13 November 2026)
1. **Stage A** with the frame-swap rule (A6), `python3 scripts/stageA_run.py 11` → `results/stageA_11.json`:
   1 469 sets in ~2 min (G4).
2. **B1 on every set**: `SID=11 sbatch --array=0-299 --export=ALL scripts/slurm_stageB_stratum.sbatch`.
   * Options: supporting facets, ball rows, covector pre-filter, frame symmetry, determine-then-check, eutaxy leaf
     prune, static order.
   * There is one checkpoint per set (`results/stageB_11/set_<k>.pkl`); tasks stop after 11.5 h.
   * Resubmit until `python3 scripts/stageB_stratum.py 11 --summary` shows no partial or untouched set.
   * ζ's set alone (`--only 200`) is gate G6Z.
3. **B2**, also a job array (`SID=11 sbatch --array=0-199 --export=ALL scripts/slurm_stageB2_stratum.sbatch`,
   resubmit until complete, then `python3 scripts/stageB2_stratum.py 11 --merge` → `results/stageB2_11.json`).
   Status: **B1 is complete for all 1 469 sets** (Pavlo's cluster: ≈ 3 000 CPU-h, 637 555 leaves; STATUS §4). Of
   the leaves, 47 830 have dim ≤ 3 (sympy, a few hundred CPU-h) and 589 725 have dim 4–6.
   * Positive-dimensional critical ideals are handled by lex elimination (STATUS §3); they no longer stop B2.
   * Every `zeta` leaf records its equality fibre (`zeta_fibre`: one critical point over p·D* or not).
   * **First cluster B2 run (15 Dec 2026):** 1 434 of 1 469 sets done. Totals: eutaxy2 595 306, clear 2 115,
     pending 8 613, above 71, below 4, zeta 8, **window 84**. The other 35 sets' tasks were OOM-killed by sympy
     Gröbner blow-ups. Each elimination now runs in a capped child process; over-limit leaves are `deferred` and go
     to msolve with the pending ones. The 84 window roots are Stage C candidates.
   * Dim 0: exact |det x0|. Dim 1–3: sympy eliminant. Dim ≥ 4: *pending* (msolve).
   * The window [2p/3, p·D*) is checked exactly, by isolating intervals, against the CRootOf p·D*, for the roots of
     R(D) **and** R(−D), since det may be negative on a family.
   * Roots in the window are listed for Stage C. On ζ's own S: 10 leaves clear, 3 above, 2 = p·D* (ζ in both
     orientations), 0 in the window (gate G5S).
4. **Stage C** (`src/cp4/stagec.py`, `python3 scripts/stageC_stratum.py 11 [--pkl-dir DIR] [--jobs N]` →
   `results/stageC_11.json`; gate G10 on ζ's set 200). For each flagged leaf, until one step decides it:
   * `zeta` leaves: every real critical point with |det| in [2p/3, p·D*] is solved (grevlex + FGLM, shape lemma,
     mpmath at 60 digits) and checked for cell membership, admissibility (coefficient bound from the inverse) and
     contact set;
   * window leaves: a **cover** of the cell in t by bisection. A box closes if it misses the cell (LP), if an
     interval ∂f/∂tᵢ excludes 0, if interval |f| avoids the window, or if one Γ-vector c ∉ S has
     max ‖cX‖₁ ≤ 2 on box ∩ cell (16 LPs: a short vector or an extra contact). Then the critical points are
     checked (zero-dimensional ideals), or the fibres V(∇f, f − v) at rational values v (positive-dimensional
     ideals), then a larger cover.
   Every verdict is [Num] (float LPs and mpmath). **Run (16 Dec 2026): all 92 flagged leaves decided, 90 closed,
   2 = ζ (set 200); no survivor. After the complete B2 (16 Dec): 124 flagged
   leaves, 122 closed, 2 = ζ** (STATUS §4).
5. **Still open:**
   * **the 589 725 leaves of dim 4–6**: the two-sided eutaxy pre-filter in B2 (Lemma B.6′) dropped 97 % of the
     post-B1 leaves of set #1468, so expect ≈ 2·10⁴ to remain (one set only). The filter runs before the dimension check, so the default B2
     array (`MAXDIM=3`) already reports how many dim 4–6 leaves survive, as `pending`; then msolve for those;
   * **exact certificates for Stage A** (hull classification, volume, quadruple screen are float; STATUS §3
     certificate status) as well as for B1;
   * **equality classification**: every leaf reporting `zeta` needs a single-point fibre (or a classification
     of its fibre) before uniqueness of ζ can be claimed;
   * certificates for the float LP prunes (B1 strict-slack LPs, ball rows, eutaxy);
   * LP warm start and B1 prefix sharing across contact sets: 42 distinct non-frame prefixes of length 4, 279 of
     length 6, among the 1 469 sets.
   * **Strict-slack tolerance.** 42 % of the accepted cells on ζ's S have t < 10⁻⁷ (float noise on empty
     degenerate cells), with a clean gap up to 10⁻⁵. `--slack-tol 1e-6` halves the tree with the same leaves
     (STATUS §4). Either adopt it, or resolve borderline cells exactly (an exact LP for 10⁻⁹ < t < 10⁻⁵).
     That would be rigorous and gives the same 2× speed-up.


**B2** (`src/cp4/critical.py`, `scripts/stageB_critical_zeta.py`): `f = det(x0 + Σ t_k N_k)`
(degree 4, `d = dim A ≤ 6` variables); eliminant of `{∂f/∂t_k = 0, D − f = 0}` by sympy grevlex +
FGLM → lex; exact real roots in the window. *Measured:* d = 3 in 21 s. For d = 5, 6 sympy will be too
slow (Bézout 3^d critical points): use **msolve** (`apt`/conda, or build from source — it is a single C
library; `msolve -P 1` gives the eliminating polynomial with exact real-root isolation) or Singular/M2
on the cluster. Positive-dimensional critical sets (non-zero-dimensional ideal) are reported and must be
handled by restricting to the component (they arise e.g. when A contains a direction along which f is
constant).

**Stage C** (only for leaves with a root in the band; implemented for dim ≤ 3 as `cp4.stagec`, see the
pipeline step 4 above — the original recipe follows): locate real critical points (msolve), check the
strict sign conditions of the face datum (cell membership), the frame condition (Thm 6.1: all `|cᵢ|≤1`,
quadruple dets ≤ 1), then exact admissibility of `ΓX` via `cp4.lattice.is_admissible_exact`
(Fincke–Pohst bound, never fixed coefficient boxes). A surviving critical point below `p·D*` would be a
counterexample to Theorem Z — check it three ways before believing it.

## 4. Merged search (fallback if Stage A stays large)

Branch directly on pairs (candidate c, sign vector s_c) with the LP in X-space as the only state; a
candidate is "excluded" ⇔ the constraint `F(c) > 2` is imposed later via its own face datum (i.e. its
sign vector with `Σ s_j(cX)_j > 2`). Hull closure (A3) and quadruple dets (A2) still prune combinatorially.
This removes the Stage A / B1 duplication (every S is re-realised in B1 anyway).

*Prototype (14 Oct 2026, `src/cp4/merged.py`, `scripts/merged_run.py`):* labels `in(s)` / lazy `out` per
candidate; root frame pattern reduced mod (stratum stabiliser × ambient group) — 927 roots (stratum 0),
10 511 (stratum 11); exact frame-sign filter; A2, A3, A5, strict-slack LP; determine-then-check at rank 16;
exclusion test at full leaves; Knuth estimator. ζ witness passes (G7a). *Measured* (Knuth, 200 probes,
`results/merged_{0,11}_estimate.json`): stratum 0 ≈ 5.3·10⁷ nodes (median 3.4·10⁶) against Stage A's
54 726; stratum 11 ≈ 4.2·10⁸ (median 1.8·10⁷), ≈ 4.8·10⁵ leaves; ~240 nodes/s, 85 % of the time in LPs.
**Infeasible as designed.** Reason: branching on the frame signs first replays Stage A's combinatorial
tree once per frame pattern, and partial face data are rarely LP-infeasible at shallow depth (the B1
depth-14 effect), so the LP prune cannot pay for the replication. A revival must defer sign branching
until S is (nearly) fixed and be Knuth-estimated before it is built. The full stratum-0 gate (G7) was not
added: at this cost it would take more than a day.

## 5. Order of work (recommended)

1. `python3 verify/run_all.py` (≤ 2 min). Read the result lines in STATUS §4.
2. Finish G6 (B1 on ζ's S): if it does not complete in 1 h, implement the B1 remedies first.
3. ~~Implement (A6) in Stage A~~ (A6 = §2 option 4(a): kills nothing, DEAD_ENDS B12); strengthen
   Stage A by other means; re-measure stratum 11; then run all strata in increasing candidate-pool
   size (`data/strata.json`, field `candidates`), on the cluster (one SLURM job per stratum,
   partition `ffa`, ≤ 10 GB, 12 h; checkpoint the include/exclude path; heartbeat).
4. B1 + B2 for every S; cache eliminants by A; record per-leaf certificates as JSON
   (`{stratum, S, signs, A_rref, eliminant_factors, window_roots: []}`) — this JSON *is* the proof.
5. Independent checker: a separate script that re-derives A from (S, signs), recomputes det(A) and the
   eliminant (or verifies it via a Groebner certificate), and confirms no root in the window.

## 6. Cost model (to be filled in as measurements arrive)

`total ≈ Σ_strata #S(stratum) × #leaves(S) × cost(B2)`. Known: #S(0) = 3; #S(11) ≥ 6 000 (A1–A5 only);
cost(B2, d=3) ≈ 20 s (sympy). Unknown: #leaves(S). Do not launch the full campaign before
#leaves(ζ's S) and #S(11) with a working Stage-A strengthening are measured ((A6) does not work).
Merged search, frame-first (§4): ≈ 5·10⁷ nodes (stratum 0) and ≈ 4·10⁸ (stratum 11) at ~240 nodes/s.
B1 per S (ζ's S, §3): facet-only 23 min (6 min with the pre-filter); full ≈ 5.6·10⁵ nodes (Knuth), 10–40 h
single-core without the pre-filter, ≈ 90 nodes/s with it.
