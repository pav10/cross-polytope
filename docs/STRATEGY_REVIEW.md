# Strategy review of the C4 campaign (Theorem Z) — synthesis, 18 Dec 2026

Synthesis of four research fronts (A audit, B global branch-and-bound, C convex relaxations, D classical/literature),
each followed by an adversarial verifier. Nothing in the repository was edited. Scratch of all fronts:
`scripts/mas/strategy_review/{frontA,verA,frontB,verB,frontC,verC,frontD,verD,synth}/`.

Tags: **[P]** proved, **[P+C]** proved with an exact computer certificate, **[Num]** float / forecast,
**[Conj]** conjecture, **[Cite]** literature, **[J]** judgement. "Verified" means the adversarial verifier
reproduced the claim with its own code or reading; "front only" means it did not.

---

## 0. Answer in one page

**Is the present route the best way to prove Theorem Z?** The skeleton is; the per-stratum engine is not.

1. **Keep the skeleton** (max-det frame → 39 strata → per-stratum argument). It is the Minkowski / Betke–Henk method
   lifted to dimension 4, and two independent literature searches found nothing cheaper [Cite, verified].
   Voronoi-type walks, Cohn–Elkies bounds and global sum-of-squares certificates are not routes (§3).
2. **Choose the engine per stratum by a three-question triage**, not by default:
   (a) does the stratum contain a frame of Λ_ζ? (b) is the short-vector relaxation minimum above 0.81?
   (c) how many parameters are left after forced supports?
   The contact-set pipeline (Stage A → B1 → B2 → C) is the right tool only where (a) is yes or (b) fails:
   **strata 0, 2, 3, 5, 11 (ζ frames) and 1, 4 (degenerate relaxations)**. For the others a certified
   realization-wide branch-and-bound is cheaper and is a proof object from the start.
3. **Stratum 8 is already excluded** by such a certificate, found during this review: det Λ > 81/100 > D* for every
   admissible realization. Three independent exact checkers agree (§1.1). It replaces 1 700 Stage-A sets and
   ≈ 7.9·10⁷ B1 nodes (≈ 240 CPU-h float) by ≈ 3 CPU-minutes. **11 strata remain.**
4. **Certification cannot be added afterwards.** The B1 checkpoints store leaves, not dead nodes [verified in code], so
   the finished 3 000 CPU-h stratum-11 run is not part of a proof and must be rerun with on-the-fly exact checks
   (forecast 4 000–9 000 CPU-h [Num]). Every further float-only B1 array is paid for twice.
5. **Stratum 14 decides the budget** (17 000–29 000 CPU-h float by B1, ×2–3 certified) and no engine has yet been
   shown to beat another on it. It needs a ≤ 100 CPU-h decision experiment before any cluster time.

**Expected cost to a complete certified proof** [Num/J, all forecasts]:

| Scenario | CPU-h | What happens to stratum 14 | Human time |
|---|---|---|---|
| best | 0.7–1.3·10⁴ | theorem (14.R by hand) or B&B ≤ 5·10³ CPU-h; the certified rerun of stratum 11 then dominates | 4–6 months |
| typical | 4·10⁴–1·10⁵ | certified B1 | 9–12 months |
| worst | ≈ 3·10⁵, or a stall | heavy tails, certification ×5, a Stage-C leaf that never closes | open |

---

## 1. What is established (verified items only)

### 1.1 New result: stratum 8 is excluded [P+C candidate]

Γ₈ = ℤ⁴ + ℤ(0,0,½,½) + ℤ(½,½,0,0). The unit-shell vectors force supp X₁ ∩ supp X₂ = ∅ and supp X₃ ∩ supp X₄ = ∅
[P, THEORY_REVIEW §2, re-derived by verifier A]. After normalisation: 112 cases × 4 parameters, det multilinear,
constraints = the 52 vectors of Γ₈ of norm ≤ 2. Claim: |det X| > 81/25 on every relaxed-feasible frame.

| Check | By | Result |
|---|---|---|
| Repo checker (`bbcertgen.Cert.check`, Fractions) on all leaves | front A | 38 618 leaves, 0 failures; cover replay 112/112 |
| Third exact checker, no shared code | verifier A | 38 618 / 38 618 pass, identical kind counts; cover by volume + disjointness 112/112 |
| Case list: orbit closure over all 50 176 sign/support patterns | verifier A | no case missing |
| LP-free integer checker on dyadic boxes, own 112-case list | verifier B | 112/112 complete, 867 516 nodes |
| Same LP-free checker, rerun for this synthesis | synthesis | 112/112 complete, 867 516 nodes, 32 s wall (`synth/s8ind_81_25.log`) |
| Same checker, rerun from the repository copy | main session | 112/112, 867 516 nodes, 33 s; control 17/5: 104/112 |
| Negative control at TH = 17/5 (> 4·68/81) | A, verifier A, verifier B, synthesis | exactly 8 of 112 cases stay open, as they must |
| Bound not vacuous: admissible stratum-8 lattice of det 68/81 | verifier A | exact, λ₁ = 2, 16 minimal pairs |

**Recorded 19 Dec 2026** (`docs/STRATUM8.md`, gate G9, `cp4.strata.EXCLUDED`). Front B closed the same stratum independently in float with 56 cases (it also uses the swap c₃ ↔ c₄); the two case
lists are consistent. **Remaining before STATUS records it:** a written proof of the normalisation, the two checkers
in `verify/` as a gate, 8 added to `cp4.strata.EXCLUDED`. Excluding 8 does not change the 1 469 stratum-11 Stage-A
sets (8 precedes 11 in the frame-swap order; excluding 15 does change them) [verified in `frameswap.py`].

### 1.2 Triage of the remaining strata

| Stratum | ζ frames | Short-vector relaxation | Parameters / cases | Engine | Float cost [Num] |
|---|---|---|---|---|---|
| 0 | 831 | — (inf = D*) | — | certified pipeline (one contact set) | < 1 CPU-h B1 |
| 2 | 80 | — | — | certified pipeline | ≈ 52 |
| 3 | 24 | — | — | certified pipeline | < 1 |
| 5 | 9 | — | — | certified pipeline | ≈ 790 |
| 11 | 1 (the max-det frame) | needs vectors outside the cube (DEAD_ENDS A14) | — | certified pipeline | 3 000 spent; rerun 4–9·10³ certified |
| 1 | 0 | **degenerate**: a singular frame satisfies every Γ₁ vector of norm ≤ 7/2 [exact, verifier B] | — | certified pipeline | ≈ 73 |
| 4 | 0 | degenerate [Num, HEAVY_STRATA §5; no exact frame yet] | — | certified pipeline | ≈ 950 |
| 8 | 0 | 68/81 | 4 / 112 | **done**, box B&B | 3.5 CPU-min |
| 17 | 0 | 15/16 [Num upper bound of the relaxed min; the 15/16 lattice is exact] | 12 / 3 patterns | box B&B (existing engine) | 15–20 + ≈ 3× replay; uncertain ×3–10 |
| 9 | 0 | 0.83875 with norm ≤ 2 [Num] | 8 / ≤ 128 | box B&B after pilot | ≥ 15–60, termination unproved |
| 10 | 0 | norm ≤ 2 **fails**: exact frame of det 115/144 [P+C]; 68/81 with norm ≤ 5/2 [Num] | 8 / ≤ 128 | box B&B with the 62 vectors, after pilot | ≥ 15–60, termination unproved |
| 14 | 0 | 0.86886 [Conj 14.R] | 12 / 68 patterns (exact count) | **undecided** (§2, step 2.2) | 10³·⁵–10⁵ (B&B) vs 1.7–2.9·10⁴ (B1) |

Facts behind the table: ζ's 945 frames lie in strata 0/2/3/5/11 as 831/80/24/9/1 [P+C]; a box B&B proves only
realization-wide inequalities, because max-det and local minimality are invisible on a closed box [P], so the five
ζ strata have margin exactly 0. ζ's frames in 0, 2, 3, 5 are not max-det frames, so the equality case of Theorem Z
lives only in stratum 11 [P+C]. Pipeline costs are STATUS §4 Knuth nodes at 0.011 s/node.

### 1.3 Soundness of the reduction chain

* No unsound step was found. Re-derived by a verifier: Thm 5.2 for a general ℓ₁ subgradient (so the eutaxy prune with
  zero signs on frame rows is sound — a documentation gap only), the forced disjoint-support lemma, the frame-swap
  induction, the dim > 6 discard. **Not** re-checked by a verifier: Thm 6.1/6.2, B.1′, B.3–B.5, RANK_ONE Thm 4. The
  audit is by reading, not machine-checked.
* Excluding more strata later never invalidates a finished run [P].
* The |S| ≤ 20 cap (Miller, arXiv:2501.09245, a preprint) is idle in Stage A for strata 11, 5, 10 (identical output
  with cap 40). With 8 excluded, only stratum 14 (199 sets of size exactly 20) still needs the cap-40 rerun. Note
  `dead_size = 0` in the results files does not show this: refusals of a 21st vector are booked under `dead_det`.

### 1.4 What is *not* a proof today

Only the 27 (+1) exclusion theorems and the ζ-local facts are [P]/[P+C]. Every search output is [Num]:

| Float decision | Size | Remedy |
|---|---|---|
| Stage A: qhull classification (1e-9), volume rule, float quadruple screen | 10⁵–10⁶ nodes per stratum | redo in exact rational arithmetic; minutes per stratum |
| B1: LP rejections (slack ≤ 1e-9), ball rows, closure LPs; dead nodes not stored | ≈ 2·10⁹ certificates for stratum 11 with the (exact) covector filter on | on-the-fly Farkas: float dual → rational → exact integer check; exact LP for borderline cells |
| B1: a solver status other than `optimal` is returned as "infeasible" (`cp4/lp.py`) | unknown | must not count as a rejection |
| B1: no a-priori lower bound on the slack of a true critical cell | — | exact borderline test; do **not** adopt `--slack-tol 1e-6` before it |
| Eutaxy leaf prunes B.6/B.6′ | 621 844 leaves in stratum 11 | exact Farkas; clean residual gap, should rationalise |
| msolve eliminants (multi-modular) | 7 391 "clear" verdicts | exact I_L = (1) certificate (RANK_ONE) where it applies; else membership check or exact cover |
| Stage C | 124 flagged leaves decided in float; 1 388 msolve window leaves outstanding | exact engine; 3 leaves open (two of them only under time caps on a loaded machine) |
| Uniqueness | 8 + 6 ζ leaves in stratum 11 | fibre classification; done only for set 200 (G5S) |

### 1.5 Other verified facts used below

* **Chord relaxation** for sign-ambiguous coordinates is sound [P] and free; on stratum 14 it cuts the median tree
  ≈ 10× and the mean depth 28 → 21 [Num]; the mean gain (≈ 3.5×) is within one standard error.
* **Local theorem at ζ.** The closed cell of ζ is a tetrahedron with vertices (z,u,v) = (½,±½,0), (⅔,0,±⅔),
  determinants 53/64 and 70/81; every lattice of the closed tetrahedron is admissible with contact set exactly S
  [P+C, verifier D]. A first- plus second-order argument gives det ≥ D* on a ball of Frobenius radius ≈ 0.0147
  around B(ζ) [Num radius; inequality chain checked by hand]. Degree-4 certificates are numerically tight on ζ's
  sign cell [Num].
* **Sign-cell certificates.** On a full sign cell a degree-4 certificate reproduced the known minimum in three tests
  [Num, to solver accuracy; two values overshoot the true minimum by ≈ 5·10⁻⁷]. The stratum-15 core case closes with
  ≈ 100 sign-tree nodes against 309 374 box nodes, also with LP (Handelman) certificates only [Num, verifier C]. It
  needs several hundred LP duals, and one degenerate cell needs exact direct treatment.
* **Witness tests.** 481 of 481 exact coface contact sets of ζ's cell are in `results/stageA_11.json`; exact
  witnesses for 78 distinct stratum-11 sets all survive the real B1 branching code (≈ 3 s each). This measures the
  branching logic; it does not probe the 1e-9 threshold and it certifies nothing.
* **Literature standard.** Betke–Henk's dimension-3 theorem is a numerical run with a symbolic check of the winner
  [Cite, text read]. A fully certified Theorem Z is a stronger kind of theorem than the dimension-3 literature has.

---

## 2. Recommended route and order of work

Routes, ranked.

| Rank | Route | Certified proof? | Cost [Num] | Verdict |
|---|---|---|---|---|
| 1 | **Hybrid**: certified realization-wide B&B for 8, 17, 9, 10 (and 14 if the experiment says so); certified pipeline for 0, 1, 2, 3, 4, 5, 11 | yes | 0.7–1.3·10⁴ best, 4·10⁴–10⁵ typical | recommended |
| 2 | Present plan: pipeline on all 12 strata, certificates added later | only after rerunning everything | float 3·10³ + 1.7–2.9·10⁴ (+ stratum 17, Stage A still running at > 13 000 sets), then ×2–4 | dominated by route 1 |
| 3 | Route 1 without rejection certificates (Betke–Henk standard) | no | ≈ ⅓–½ of route 1 | a fallback for a first paper, owner's call (§5, D1) |
| 4 | Box B&B over all strata | impossible for 0, 2, 3, 5, 11 [P]; non-terminating for 1 (and 4) with fixed lists | — | rejected |
| 5 | Global SOS / Cohn–Elkies / Voronoi walk | no | — | rejected (§3) |

### Step 0 — this week (< 1 CPU-h, 2–3 days of work)

0.1 **Record stratum 8.** Write the normalisation proof; put the Farkas-based checker and the LP-free checker in
    `verify/`; add 8 (and 15) to `EXCLUDED`; rerun the Stage-A gates.
0.2 **Stop the pipeline on 8, 9, 10, 17**, including the Stage-A run of 17.
0.3 **Run the reduced B2 array and the Hessian filter** (RANK_ONE Thm 4, Lemma 6; already implemented) on stratum 11's
    open leaves, before any more Stage-C cover time. Treat each leaf still open afterwards as a research item.
0.4 **Errata** (§6).

### Step 1 — weeks 1–4 (10²–10³ CPU-h)

1.1 **Stratum 17** by the existing box engine: a pilot sub-box to completion, then the 3 patterns as a job array.
    15–20 CPU-h float plus ≈ 3× exact replay; allow ×3–10.
1.2 **Strata 9 and 10**: run 3–4 whole cases to completion with a volume-fraction heartbeat (stratum 10 with the 62
    vectors of norm ≤ 5/2), and repeat the relaxed-minimum search on exactly the list used. Go if the extrapolated
    total is below ≈ 500 CPU-h per stratum; certified B1 would be ≈ 490 and ≈ 280 CPU-h float ×2–4.
    A stratum-9 case did not finish in 1.06·10⁶ nodes against a Knuth mean of 3–4·10⁵, so no figure is safe yet.
1.3 **Chord relaxation**: validate on the stratum-15 known answers, then adopt in `bbgen.py` / `bbcertgen.py`.
1.4 **Measure the certification factor**: on ζ's S (55 613 nodes, 38 min float) count how often the float dual
    fails to rationalise. Until this is measured the overhead is only bracketed as +30 % to +500 %.
1.5 **Exact Stage A**, cap 40 for stratum 14. This makes Stage A [P+C] and removes the only preprint from the search.
1.6 **Sign-cell gate** (few CPU-minutes plus rounding code): exact Handelman-LP re-proof of the stratum-15 core; it
    must stall at threshold 5.3 on the 5.2224 and 5.25 cells.

### Step 2 — weeks 2–8 (mostly design)

2.1 **Certificate-emitting B1 with an independent checker** (3–6 weeks [J]). Requirements: exact Farkas vector for every
    rejected cell; exact decision for borderline cells; non-optimal status never counts as infeasible; exact Farkas for
    the eutaxy LPs; the proof object is "rerunnable program + independent checker", not stored certificates.
2.2 **Stratum-14 decision experiment** (≤ 100 CPU-h). For all 68 patterns: relaxed minimum under the 14.R vectors
    (a pattern with minimum ≤ 0.81 needs longer vectors); Knuth for box + chord with ≥ 300 probes; Knuth for the LP
    sign tree; closure rate of the Handelman LP at internal nodes in 12 variables; the row-expansion remainder of
    STRATUM15_BB §6 in place of the 2¹² vertex loop; the structure lemma of HEAVY_STRATA §3.2.
    **Go by B&B if the forecast is ≤ 5·10³ CPU-h; otherwise certified B1.** A hand proof of 14.R would remove
    70–90 % of the typical budget and is worth serious theory time in parallel.

### Step 3 — cluster, months 2–5

3.1 Certified B1 on **0, 2, 3** first (≈ 55 CPU-h float; they also show early whether these strata hold window or
    ζ leaves), then **1, 5, 4** (≈ 73, 790, 950).
3.2 Certified **rerun of stratum 11** (4 000–9 000 CPU-h); the float leaf list is the known answer.
3.3 **Stratum 14** by the engine chosen in 2.2.

### Step 4 — B2, C, uniqueness, paper

4.1 Exact replacement for msolve "clear" verdicts; exact Stage C (same box engine as strata 15 and 8, or cell
    certificates — pilot on stratum 11's 124 decided leaves: 122 closed, 2 = ζ).
4.2 **Uniqueness**: exact local theorem at ζ (constants in ℚ(ζ) or on the cell [5239/10000, 131/250], rational LP
    duals; about a day of coding [J]); fibre classification of every ζ leaf.
4.3 Write-up: "Voronoi theory for a polyhedral norm" (admissible region = union of convex polyhedra P_σ; Hessian of
    log|det| of signature (6, 10) explains dim A ≤ 6).

### Budget by item [Num]

| Item | Float CPU-h | Certified CPU-h |
|---|---|---|
| Strata 0, 1, 2, 3, 4, 5 by B1 | ≈ 1 900 (1 100 after the 1.7× Knuth calibration) | 1.5–6·10³ |
| Stratum 11 B1 | 3 000 (spent) | 4–9·10³ rerun |
| Strata 17, 9, 10 by B&B | 50–150, uncertain ×10 | 2·10²–2·10³ incl. replay |
| Stratum 14 | 1.7–2.9·10⁴ (B1) or 10³·⁵–10⁵ (B&B, unreduced) | ≤ 5·10³ if the experiment succeeds; else 3.5–9·10⁴ |
| B2 + Stage C | a few 10² so far for stratum 11; 20–1 400 for its ≈ 1 500 window leaves | not measured |

---

## 3. What to stop doing

1. **Float-only B1 arrays as proof runs.** (A scouting run of strata 0, 2, 3 at < 60 CPU-h is defensible.)
2. **Any stratum-14 cluster run** before the step-2.2 experiment.
3. **The contact-set pipeline on strata 8, 9, 10, 17**, including the Stage-A run of 17.
4. **`--slack-tol 1e-6`** without the exact borderline test; and counting non-optimal LP status as infeasible.
5. **More Stage-C cover time** on open leaves before the reduced B2 and the Hessian filter have run.
6. **Box B&B on stratum 1 or 4 with a fixed vector list** (exact counterexample for 1), **on stratum 10 with norm ≤ 2**
   (exact counterexample), **unreduced on stratum 11**, **funnels around ζ's 944 other frames**, **one tree for all strata**.
7. **Global convex relaxations**: Cohn–Elkies / Dostert et al. bounds (not strata-aware, not sharp: 0.913 vs 0.8249
   [Num]); root-level or high-order Lasserre (the linearised root problem has true minimum −8, so no order helps).
8. **A Voronoi-type cell walk as a proof engine**: no completeness theorem for a non-convex cell complex; and the
   Morse mass formula, which does not exist for ℓ₁.
9. **Treating msolve "clear" verdicts as proof**, and citing the Miller cap where it is idle.
10. **Quoting these figures**: "6 / 20 CPU-h" for strata 9 / 10; "10⁸ nodes per pattern regardless of margin";
    "2^(1.8 d) boxes"; "stratum 14 is 70–90 % in every scenario"; "317 775 leaves".
11. **Planning the n = 3 end-to-end run as cheap**: the pipeline code is hard-coded to n = 4; it is a port.
12. **The sign-tree cross-check of stratum 11 at D*(1 − 10⁻⁶)**: the proposed margin equals the observed solver error.

---

## 4. Strategy shape for dimension 5 and higher

**Honest position [Num/J]:** a complete n = 5 analogue of Theorem Z is out of reach of every engine examined.
913 strata (700 after the block rule at the new threshold), 20 frame parameters, det of degree 5, 32 facets, cells
of dimension up to 10, ≥ 15 contact pairs. Unreduced box B&B grew roughly like 2^(2.2 d) boxes per sign pattern at
d = 8 and 12 (a two-point fit; order of magnitude only), with 2²⁰ vertex determinants per box at d = 20. The degree-5
moment relaxation in 20 variables has a 1 771 × 1 771 block. For scale, Voronoi's algorithm for spheres in
dimension 9, with full convexity, took ≈ 3·10⁶ core-hours [Cite].

**The shape that transfers** is "triage first, certificates first":

1. **Find the candidate** by structured families *and* descent. New here [P+C]: the Cools–Govaert circulant
   circ(−1,−4,4,5,6) gives **D₅ ≤ 781/2000 = 0.3905**, 3.8 % below the repo's 0.40575, and it is a strict local
   minimum (25 pairs, contact rank 25 = n², positive multipliers). circ(−3,−4,5,4,9,3) gives **D₆ ≤ 1591/9604**, a
   strict local minimum by a second-order certificate. The lattices are Cools–Govaert's; the certificates are new.
2. **Prove the local theorem once** for the candidate; it serves all its frames. For a rank-n² vertex lattice this is
   a first-order certificate, far easier than ζ's.
3. **Compute the candidate's frame occupancy.** Strata that carry it have zero realization-wide margin and need a
   contact-set argument; the others can take realization-wide bounds.
4. **Triage every other stratum in seconds to minutes**: relaxed minimum under norm ≤ 2 and ≤ 5/2; degenerate or not;
   effective dimension after unit-shell-forced supports and common facets. Forced supports are worth orders of
   magnitude (stratum 8: 12 → 4 parameters, 240 CPU-h → minutes). Only strata with about ≤ 8–10 effective parameters
   are B&B candidates.
5. **Design for certificates from the first run**: proof object = exact leaf certificates + exact cover replay.
   A design whose proof object is 10¹⁰ unstored LP rejections does not scale.
6. **Engine improvements needed before n = 5**: per-box cut generation (short vector at the box centre) for
   degenerate strata such as 1 and 4, untested; the row-expansion remainder instead of vertex enumeration; sign
   branching with low-degree cell certificates, if the n = 4 gate succeeds.
7. **Dimension-free theory to keep**: stratum exclusion theorems; the P_σ / signature (n(n−1)/2, n(n+1)/2) framing;
   the lemma that congruent minimal vectors mod 2 have disjoint supports, so "one pair per class" is automatic when
   contacts lie in facet interiors [P]; the classical bound 3ⁿ − 1 where the kissing cap is idle.

**Realistic n = 5 targets:** local optimality theorems (done for the circulant), theory exclusions of strata, the
count of strata by effective dimension, and comparison with the classical classification of lattice cross-polytopes
in dimension 5 (Bantegnie 1967, Wessels 1989; cited through Betke–Henk, unread).

Data on best known lattices [P+C]: n = 3: 7 pairs, rank 7/9, index 2. n = 4: 15 pairs, rank 13/16, index 4, cubic
irrational. n = 5: 25 pairs, rank 25/25, index 3. n = 6: 36 pairs, rank 33/36. No monotone pattern in cell dimension
or index; the repo's "optimum index 2, 4, 4" becomes 2, 4, 3 if the circulant is optimal.

---

## 5. Disagreements

| # | Question | Positions | Status |
|---|---|---|---|
| D1 | How much certification does the first paper need? | A: no further float-only B1. Verifier A: float scouting of 0, 2, 3 is fine. D: Betke–Henk's standard is numerical + exact winner; rejection certificates could be a second paper | **Open; owner's call.** The repo's hard rules ask for exact decisions, so this review plans for certificates |
| D2 | Engine for stratum 14 | A: box B&B with row expansion + structure lemma, or certified B1. B: box + chord, 3–4·10³ CPU-h. C: sign tree, "largest saving on the table". Verifiers: B's range is 10³·⁵–10⁵; C's Knuth estimate moved 6–10× under a new seed, ≈ 400 CPU-h per L14-like pattern, not below the box engine | **Open**; step 2.2 |
| D3 | Engine from 12 parameters upward | C: adopt the sign tree. Verifier C: an experiment, not an adoption; the box engine is the only one with an exact pipeline | Resolved for now: box engine for 17; sign tree after its gate |
| D4 | Is stratum 1 closable by B&B? | B: yes (8 parameters). A, verifier B: no, exact singular frame up to norm 7/2 | Resolved: no |
| D5 | Stratum 10 vector list | B: norm ≤ 2. A, both verifiers: exact frame of det 115/144 | Resolved: norm ≤ 5/2 |
| D6 | Cost of 12-parameter B&B | B: ≈ 10⁸ nodes per pattern regardless of margin. Repo: 3–9·10⁶ for stratum 17 | B's rule holds only for 11 and 14 |
| D7 | Cost of certifying B1 | A: +30 % to +500 %. B: at least the size of B1 | Unmeasured; step 1.4 |
| D8 | Replacement for the Stage-C cover | A: the box engine. C: degree-4 cell certificates ("milliseconds", untested). B: local theorem for the equality leaves | Complementary; pilot on the 124 decided leaves |
| D9 | Exact certificate at ζ over ℚ(ζ) | C: nobody has built cubic-field rounding. Verifier C: general number-field rounding exists (arXiv:2403.16874), with a reported failure in a degree-3 case | Try the existing tool before budgeting weeks |
| D10 | Cost of a cell walk | D: same order as B1. Verifier D: a guess in both directions | Irrelevant: rejected for lack of a completeness theorem |
| D11 | Stratum-8 case count | A: 112. B: 56 | Not a conflict; the 112-case list is the exactly checked one |

---

## 6. Errata (status after integration, 18 Dec 2026)

* **Fixed.** `docs/STATUS.md`, `STRATUM15.md`, `STRATUM15_BB.md`: the stratum-15 per-case leaf counts sum to
  **318 275**, not 317 775 [verifier B; re-added from `results/stratum15_bb/*.log`].
* **Noted** in `docs/HIGHER_DIM.md` and `CLAUDE.md`: D₅ ≤ 0.40575 is superseded by **781/2000**; block rule 213 unconditional,
  700 remaining; add Cools–Lyness, Cools–Govaert to REFERENCES after reading them.
* **Noted** in `docs/STRATUM15_BB.md` §5: stratum-17 relaxed value 0.945 → 15/16 (exact admissible lattice).
* **Fixed.** `cp4.lattice.B_of_z` returned floats for the integer entries of M(z); `is_admissible_exact(B_of_z(z))`
  wrongly returned False at z = 11/20 and 2/3 [verifier A]. Integer entries are now `Fraction(x, 4)`; both give True.
  Every pipeline caller converts to float anyway, so no earlier result is affected.
* `src/cp4/contacts.py`: the 21st-vector refusal is booked under `dead_det`; `dead_size = 0` is not evidence.
* `docs/THEORY.md` Thm 5.2 / STATUS Lemma B.6: state the theorem for a general ℓ₁ subgradient.
* **Done**, `docs/DEAD_ENDS.md` A18: record the two exact counterexample frames (stratum 10 at norm ≤ 2; stratum 1 at norm ≤ 7/2).

---

## 7. Limits of this review

* All forecasts are Knuth estimates with heavy tails (single probes 100–1000× the median); factors of 5–10 either
  way are possible, and one stratum-9 case already exceeded its estimate by > 2.5×.
* Relaxed minima for 9, 10, 17 and 14 are upper bounds from local descent. If a true relaxed minimum is ≤ 0.81 the
  B&B stalls; it cannot give a wrong answer.
* The certification factor, the Stage-C termination and the funnel cost are unmeasured.
* Literature: full texts read of Betke–Henk (math/9909172), Miller (2405.04143), parts of 2508.20719 and
  2403.16874; abstracts only of 2501.09245, 1510.02331, 2001.00256, 1206.0319. The classical sources (Minkowski,
  Swinnerton-Dyer, Cools–Lyness, Cools–Govaert, Ash, Bavard, Bantegnie, Wessels) were not read. "No cheaper method
  exists" means "not found by two independent searches".
* Human-time figures are judgements.
* Synthesis computation: the two reruns of the LP-free stratum-8 checker, ≈ 5 CPU-minutes.
