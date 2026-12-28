# CLAUDE.md — brief for Claude Code sessions on the C₄ lattice-packing campaign

## Mission
Prove **Theorem Z**: the densest lattice packing of the 4-dimensional cross-polytope
`C₄ = {‖x‖₁ ≤ 1}` has determinant `D_pack = D* = (16−9ζ+6ζ²)/16 = 0.80822000090353537…`
(`ζ` = root of `z³−6z+3` in `(1/2,2/3)`), attained only by signed-permutation images of `Λ_ζ = ℤ⁴B(ζ)`.
Owner: Pavlo Yatsyna (Charles University). Everything except the finite computation is already proved.

## Read order (do not skip; do not re-prove)
1. `docs/STATUS.md` — every established fact with its tag ([P], [P+C], [Cite], [Num], [Conj]) and §0 conventions.
2. `docs/PLAN.md` — the reduction tree, the gates, Stages A/B/C, measured costs, decision rules.
3. `docs/DEAD_ENDS.md` — false statements and failed computations. **Never revive one without new math.**
4. For the proof-read and the write-up: `docs/PROOF_MAP.md` (the chain, the hand proofs, a reading order by risk).
5. As needed: `docs/THEORY.md` (full proofs), `docs/audit_note.tex` (external audit), `docs/SLICING.md`, `docs/REFERENCES.md`.

## Hard rules
* All thresholds are **determinants** (`D*`, window `[2p/3, p·D*)` in frame coordinates), never densities.
* Accept/reject decisions in **exact arithmetic** (`cp4.exact`, `fractions`, sympy rationals). Floats only to
  search or to prune conservatively (the LP prunes in B1 use a strict-slack test; closure LPs are conservative).
* Admissibility via `cp4.lattice.exact_short_vectors` (rigorous coefficient bound). **Never** fixed coefficient boxes.
* Validate every new tool on a known answer first (gates in PLAN §1; `python3 verify/run_all.py`).
* Every long job prints a heartbeat and has a time limit or checkpoint; launch detached:
  `setsid nohup python3 -u script.py args > results/x.log 2>&1 < /dev/null &` and poll the log.
* Separate [P] / [P+C] / [Num] in everything written. Record new results in `docs/STATUS.md` (tagged) and new
  failures in `docs/DEAD_ENDS.md` with the measured reason.
* Do not edit `data/audit_certificate.json`, `docs/audit_note.tex`, `verify/verify_audit.py` (read-only, external).

## Claude Code workflow
* Use Plan Mode before new features, significant design tradeoffs, and bugs that survive the first attempted fix.

## Layout
```
src/cp4/exact.py      exact det/inv/rref/nullspace/solve_affine
src/cp4/lattice.py    conventions, M(z), B(z), ZETA, DSTAR, exact & fast short vectors
src/cp4/strata.py     HNFs, Lee criterion, 39 strata, stabilisers, candidate points
src/cp4/contacts.py   Stage A (contact sets S; Lemma A.1 / Cor A.2; swap= frame-swap rule A6)
src/cp4/frameswap.py  exact frame-swap classification (FRAME_SWAP.md): FrameSwapRule(strata, sid).ok / pool_excluded
src/cp4/faces.py      Stage B1 (face data, LP pruning, ambient-orbit reduction, affine families; supporting=True,
                      ball=True: half-open facet cells + ||cY||<=2 rows, STATUS §3 Thm B.1', Lemmas B.4-B.5;
                      eutaxy=True: eutaxy leaf prune, Lemma B.6)
src/cp4/covectors.py  certified covectors of the contact arrangement; LP-free column pre-filter of B1 (Lemma B.3)
src/cp4/critical.py   Stage B2 (eliminant of critical values of det on an affine family)
src/cp4/msolve_backend.py  B2 eliminant by msolve (dim 4-6; [Num], gate G11)
src/cp4/rankone.py    reduced B2: rank-one directions of a leaf, I_L on a (d-r)-slice (RANK_ONE Thm 4; gate G12)
src/cp4/stagec.py     Stage C (critical points + cell/admissibility/contact checks; cell cover by bisection) [Num]
src/cp4/merged.py     merged Stage A + B1 search prototype (PLAN §4; infeasible frame-first, DEAD_ENDS B13)
scripts/              make_strata, zeta_frame, stageA_run, stageB_faces_zeta, stageB_critical_zeta, classify_catalog,
                      probe_A6_frame_facets, merged_run (--estimate K = Knuth tree-size estimate), merged_witness_zeta,
                      check_covectors_zeta (G8), compare_prefilter_zeta (pre-filter vs none),
                      stageB_witness_supporting (G6s: zeta and D4 paths in supporting mode),
                      stageB_stratum (stratum-wide B1 driver, per-set checkpoints; --summary),
                      stageB2_stratum (B2 window check over B1 leaves; job-array task, --merge),
                      stageC_stratum (Stage C over the B2-flagged window/zeta leaves -> results/stageC_<sid>.json),
                      slurm_stageB_stratum.sbatch / slurm_stageB2_stratum.sbatch / slurm_stageC_stratum.sbatch (job arrays)
data/                 strata.json, zeta.json, audit_certificate.json, wolff test sets, catalog
results/              outputs + logs of runs
docs/STRATUM15_BB.md, RANK_ONE.md, AXIS_FIBER.md, HEAVY_STRATA.md, HIGHER_DIM.md   18 Dec 2026 multi-agent theory pass
docs/SMALL_INDEX.md       28 Dec 2026 small-index lemma (local form false in n = 5) and local leaf certificates
docs/N5_BOUNDS.md         28 Dec 2026 n = 5 det bounds at 781/2000 for p >= 5: 341/891 strata excluded (scripts/mas/n5bounds/)
docs/STRATEGY_REVIEW.md   18 Dec 2026 whole-strategy review (engine triage, certification gap, route ranking)
scripts/stratum15_bb/ Theorem 15 certificate: run_cert.sh (build + 2 exact checkers + cover; ~25 min on 4 cores)
scripts/stratum8_bb/  Theorem 8 certificate checkers: run_cert.sh (~10 min; the gate verify_stratum8.py is the third)
scripts/mas/          prototypes of the 18 Dec tracks (strategy_review/: the whole-strategy review, stratum 8 in frontA/verA/verB): rankone/ (reduced B2), axis_fiber/, core15_17/ (bb17.py),
                      heavy_strata/ (interval_adm.py exact family admissibility), higher_dim/ (strata_n.py)
lean/                 Lean 4 + Mathlib formalisation (docs/LEAN.md): Steps -> TheoremZ, hand lemmas
verify/               verify_audit.py (external), run_all.py (regression gates), verify_support_reduction /
                      verify_structural_exclusions / verify_coordinate_sections (exact stratum exclusions, gate G9),
                      verify_frame_swap (FRAME_SWAP counts), verify_stratum11 (11.A counterexample),
                      verify_stratum15 (axis case 8/9, candidate 544/625),
                      verify_common_descent (index one: 35 admissibility tests), verify_stratum15_bb (fast part
                      of Theorem 15), verify_stratum8 (Theorem 8 in full, LP-free, ~35 s), verify_stratum0 (Theorem 0's
                      finite facts + the cut construction on an explicit A4 lattice, < 1 s), verify_zeta_section (paper §3,
                      6 s), verify_strata_generators (39 strata by generators, 83 s) - all in G9
```

## Commands
```
python3 verify/run_all.py              # all cheap gates, ~2 min; must print ALL PASS
python3 verify/verify_lean.py          # Lean: lake build + no sorry/axiom + #print axioms (LEAN PASS; docs/LEAN.md)
OPENBLAS_NUM_THREADS=1 python3 scripts/exact_b1.py --trace-check --jobs 4 --timeout 7200   # certified B1 cover, ~1.5 h on 4 cores
                                       # (EXACT_B1 §3a; 4.5e8 Farkas certificates; gate verify_b1_trace.py)
OPENBLAS_NUM_THREADS=1 python3 scripts/exact_b1.py --paper-skip --new-only --jobs 4 --out results/exact_b1_v1m.jsonl
                                       # paper v1m: the 209 sets added by dropping two_pairs/squares/norm (~3 min); then
                                       # --trace-check --archive results/exact_b1_v1m.jsonl (~12 min), audit_b1_filter.py
                                       # --paper-skip --archive results/exact_b1_v1m.jsonl, verify/verify_polar_v1m.py (9 families)
OPENBLAS_NUM_THREADS=1 python3 verify/audit_b1_filter.py --jobs 4   # independent check of the §4 filter (orbits,
                                       # eutaxy certificates, rank), ~25 min; EXACT_B1 §4a; gate verify_audit_b1_filter.py
python3 verify/audit_mass_bounds.py --jobs 4   # Rust second implementation of strata 9, 10, 14, 17 (identical node
                                       # counts, ~19 min); audit_stage_a.py: second exact Stage A (~1 min); gate
                                       # verify_audit_independent.py
python3 scripts/flat_certificates.py --jobs 4 && python3 verify/check_flat_certificates.py --jobs 4
                                       # cofactor certificates of the 9,094 fast_flat exclusions (Singular producer,
                                       # ~4 min; exact checker ~7 min; EXACT_B1 §5b, [P+C]; gate verify_flat_certificates.py)
python3 verify/verify_polar_rankone.py --audit --jobs 4   # cubic certificates of the 9 094 rank-one families (paper v1l
                                       # §8; checker + audit_polar; gate: --quick)
python3 verify/audit_fast_flat.py --jobs 4   # msolve re-derivation of the 9,094 fast_flat exclusions, ~4 min
                                       # (EXACT_B1 §5a, [Num]; gate verify_audit_fast_flat.py)
python3 scripts/stageA_run.py <sid>    # Stage A for one stratum (frame-swap rule on) -> results/stageA_<sid>.json
                                       # stratum 11: 1 469 sets in ~2 min
python3 scripts/stageB_faces_zeta.py [seconds] [--facet-only] [--static] [--determine] [--prefilter]
                                     [--frame-symmetry] [--supporting] [--ball] [--estimate K] [--resume] [--out F]
                                                 # Stage B1 on zeta's S (G6 / G6f / G6S); the complete default is
                                                 # --static --determine --prefilter --frame-symmetry --supporting --ball
python3 scripts/stageB_critical_zeta.py          # Stage B2 gate (zeta cubic, 21 s)
SID=11 sbatch --array=0-299 --export=ALL scripts/slurm_stageB_stratum.sbatch   # B1 over all sets (resubmit until done)
python3 scripts/stageB_stratum.py 11 --summary   # B1 progress; --only k runs one set locally
SID=11 sbatch --array=0-199 --export=ALL scripts/slurm_stageB2_stratum.sbatch  # B2 over the leaves (resubmit until done)
python3 scripts/stageB2_stratum.py 11 --merge    # combine B2 results -> results/stageB2_11.json
python3 scripts/stageC_stratum.py 11 [--pkl-dir DIR] [--jobs 3] [--resume]   # Stage C -> results/stageC_11.json
SID=11 sbatch --array=0-99 --export=ALL scripts/slurm_stageC_stratum.sbatch   # Stage C, deferred leaves, 1 per task
python3 scripts/stageC_stratum.py 11 --status deferred --merge results/stageC_11_deferred --out results/stageC_11_deferred.json
SID=11 sbatch --array=0-99 --export=ALL scripts/slurm_stageB2m_stratum.sbatch   # B2 by msolve on pending/deferred leaves
python3 scripts/stageB2_stratum.py 11 --msolve --merge  # -> results/stageB2m_11.json; window leaves -> Stage C with
                                       # STATUS=window,zeta B2=results/stageB2m_11.json (slurm_stageC_stratum.sbatch)
SID=11 sbatch --array=0-99 --export=ALL scripts/slurm_stageB2r_stratum.sbatch   # reduced B2 (RANK_ONE Thm 4) on open leaves
python3 scripts/stageB2_stratum.py 11 --rankone --merge # -> results/stageB2r_11.json (flat-empty / r0 / window ...);
                                       # then Stage C with B2=results/stageB2r_11.json (r0 rows keep their old verdict)
```
Dependencies: python3, numpy, scipy (HiGHS via linprog), sympy ≥ 1.12, and `highspy` (used by `cp4.lp` when
installed: ~3× faster LPs, same verdicts — `scripts/check_lp_backend.py`). `msolve` (B2 for dim 4-6:
`apt-get install msolve`) and `python-flint` (certified root isolation in B2). `singular` (`apt-get install
singular`) only to regenerate the cofactor certificates.

## Environment
* Pavlo's cluster: SLURM, partition `ffa`, 5–10 GB RAM, 12 h wall time. Pavlo runs cluster jobs; Claude writes
  code and math. Give him a single sbatch script per job array, with checkpointing and heartbeat.
* The claude.ai Project "Cross-polytopes" holds the literature PDFs and older scripts (several superseded —
  see DEAD_ENDS A1–A4 before using any of them).

## Where we are (18 Dec 2026)
**Theory first:** 29 of the 39 strata are excluded by proofs with exact certificates — THEORY_REVIEW (15),
BLOCK_COUPLING + FACET_LAYERS (7), COORDINATE_SECTIONS (6, 7, 25), COMMON_FACET §3c (30, det ≥ 196/225),
STRATUM15 §6 (15, certified box branch-and-bound, det > 81/100; 18 Dec 2026), STRATUM8 (8, same engine; 19 Dec),
STRATUM0 (0: no (N, Z)-maximal minimiser, a cut-metric proof; 21 Dec; `cp4.strata.EXCLUDED_EXTREMAL`, not a det bound).
**10 remain: 1, 2, 3, 4, 5, 9, 10, 11, 14, 17** (STATUS §3). Search rejections by float LPs are not
yet certified (THEORY_REVIEW §4).

**Whole-strategy review (18 Dec 2026, `docs/STRATEGY_REVIEW.md` — read §0 and §2 before any cluster run).**
* **Stratum 0 is excluded** [P] (docs/STRATUM0.md: no extremal minimiser has index one; gate in G9).
* **Stratum 8 is excluded** [P+C] (docs/STRATUM8.md; gate G9 `verify/verify_stratum8.py`; in `cp4.strata.EXCLUDED`).
* Engine per stratum: box B&B for 8, 17, 9, 10 (and 14 if a ≤ 100 CPU-h experiment says so); certified pipeline
  for 2, 3, 5, 11 (ζ frames, zero margin; 0 is now excluded by STRATUM0) and 1, 4 (degenerate relaxations, DEAD_ENDS A18).
* No search output is yet a proof: B1 must emit exact Farkas checks on the fly (the stratum-11 float run becomes
  the known answer for a certified rerun). Do not launch more float-only proof runs.

**Stratum 11 (ζ's)** is now a search problem of cluster size:
* **Conjecture 11.A is false.** An exact frame of det 115/144 satisfies the 7-point and cube constraints; its short
  vector lies outside the cube (STRATUM11 §3, DEAD_ENDS A14, `verify/verify_stratum11.py`). So there is no
  cube-only relaxation proof.
* **Frame-swap lemma** (docs/FRAME_SWAP.md, `verify/verify_frame_swap.py`): unimodular quadruples of minimal
  vectors give other max-det frames, which prune Stage A. It is now Stage-A rule (A6) (`cp4.frameswap`,
  `enumerate_contact_sets(swap=...)`, on by default in `stageA_run.py`). Stratum 11: **1 469 sets in ~2 min**
  (`results/stageA_11.json`, gate G4).
* **Supporting-facet B1** (STATUS §3 Thm B.1′, Lemmas B.4–B.5; PLAN §3): non-frame contacts take only the 16
  facets in half-open cells, and every LP carries `‖cY‖₁ ≤ 2` for the undecided contacts. Complete; gates G6s/G6S.
  ζ's S is **complete in 55 613 nodes (38 min, 15 leaves, ζ found)**; the original B1 was incomplete at 1.7·10⁶.
  This is the new default (`supporting=True, ball=True`, static order; the LP-free filter order gave no gain,
  DEAD_ENDS B20).
* **Eutaxy leaf prune** (Lemma B.6, `eutaxy=True`): an RLT relaxation of THEORY Thm 5.2 drops 97 % of the
  (numerous, dim 5–6) leaves of small contact sets. It is useless at internal nodes (B19).
* **The pipeline is ready for the cluster** (PLAN §3):
  * `scripts/slurm_stageB_stratum.sbatch`: a job array over all sets, with per-set checkpoints; resubmit until
    `stageB_stratum.py 11 --summary` is complete;
  * then `scripts/stageB2_stratum.py 11` checks the window [2p/3, p·D*) exactly for the leaves of dim ≤ 3 (both
    signs of det). Leaves of dim ≥ 4 are *pending (msolve)*.
  * **On ζ's own S, B2 finds no critical value in the window except ζ itself** (both orientations; gate G5S).
  * Estimated B1 cost ≈ 1.1·10⁹ nodes, ≈ 3–6·10³ CPU-h (Knuth, 24 sets).
  * `--slack-tol 1e-6` (`SLACK_TOL=1e-6` for the sbatch) halves that, with the same leaves on ζ's S. Half the
    accepted LP cells are float noise around the 10⁻⁹ threshold (STATUS §4). This is Pavlo's call; the exact
    alternative is an exact LP for borderline cells.

* **B2 is complete** for all 1 469 sets (16 Dec 2026): window 116, zeta 8, deferred 100 (dim 3, over the memory cap),
  pending 12 048 (dim 4–6).
* **Stage C** (`scripts/stageC_stratum.py`, gate G10): all 124 B2-flagged leaves (116 window, 8 zeta) are decided [Num]:
  122 closed (no admissible lattice with contacts S at a window critical point), 2 = ζ (set 200, contacts exactly S).
  Sets 201–203 reach ζ's lattice with extra contacts. Deferred leaves: `--status deferred` (cover only, no eliminant).

**Next work:**
* **Stratum-11 B1 is complete** (Pavlo's cluster: 1 469 sets, 9.9·10⁸ nodes, ≈ 3 000 CPU-h, 637 555 leaves; ζ
  found). Next: the B2 array for the 47 830 leaves of dim ≤ 3 (`slurm_stageB2_stratum.sbatch`).
* The 589 725 leaves of dim 4–6: the two-sided eutaxy pre-filter in B2 (Lemma B.6′) dropped 97 % of them on set
  #1468; the B2 array now reports how many survive as `pending`; msolve for those (PLAN §3).
* Equality classification: one critical point over p·D* in every `zeta` leaf (shown for ζ's own S, G5S).
* Stage C for the 12 048 pending dim 4–6 leaves (msolve, or the cover); exact certificates for Stage C.
* Certificates for the float prunes of Stage A (hull, volume, quadruples) and B1 (STATUS §3).
* Faster LPs (warm start) and prefix sharing across sets (PLAN §3).
* **Reduced B2 (docs/RANK_ONE.md Thm 4)**: implemented (`--rankone`, `slurm_stageB2r_stratum.sbatch`, G12); next: the
  cluster array on stratum 11's ~13 500 open leaves, then Stage C on `results/stageB2r_11.json`.
  - A leaf whose direction space contains rank-one matrices can hold a critical lattice only on a whole flat of
    constant det.
  - I_L = (1) closes the leaf with an exact certificate: 87 % of a local sample of pending dim-4–6 leaves, and all
    10 of its window leaves.
  - Lemma 6, the Hessian test, filters Stage-C points.
  - The prototype is in `scripts/mas/rankone/`.
* **Stratum 17 by the stratum-15 engine** (docs/STRATUM17_BB.md, `scripts/stratum17_bb/`): pilot done (6 sub-boxes
  certified, negative control stalls at 15/16 as it must). Forecast ≈ 0.6–1.6·10⁸ nodes, 100–250 CPU-h incl. the
  exact check [Num]; ready for Pavlo's cluster: `s17.py plan`, `sbatch --array=0-99 scripts/stratum17_bb/slurm_s17.sbatch`,
  re-plan and resubmit until `s17.py status` is done.
* Conjectures 14.R and 9.R (docs/HEAVY_STRATA.md): finite vector relaxations that would delete strata 14 (≈ 90 % of
  the remaining B1 estimate) and 9. The engine of STRATUM15_BB may prove them if the row faces can be fixed.
* Higher dimensions: docs/HIGHER_DIM.md (n = 5: 913 strata, 208 excluded unconditionally); D₅ ≤ 781/2000 and
  D₆ ≤ 1591/9604 by Cools–Govaert circulants, strict local minima [P+C] (STRATEGY_REVIEW §4).

The original full B1 on ζ's S (G6, 46 leaves, incomplete) is superseded by G6S; its cluster job
(`scripts/slurm_stageB_zeta.sbatch`) is no longer needed.

Earlier B1 history (PLAN §3): highspy, static order, determine-then-check, resume, the covector pre-filter (G8,
Lemma B.3), frame-symmetry isomorph rejection (`frame_group`; stratum 0 needs only the star A4 set,
≈ 4·10⁴ nodes). Rejected: option 4(a) (DEAD_ENDS B12), frame-first merged search (B13), column-wise B1 (B15),
closed facet cells (B18). Knuth-estimate any new search before building it.
