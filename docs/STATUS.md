# STATUS — what is established (read this before doing anything)

Date: 14 October 2026.  Tags: **[P]** proved (proof here or in `THEORY.md`, section given);
**[P+C]** proved with an exact finite computation (script named, reproducible);
**[Cite]** literature; **[Num]** numerical evidence only; **[Conj]** open;
**[Lean]** proved in Lean 4 + Mathlib (`lean/`, docs/LEAN.md, gate `verify/verify_lean.py`);
**[Lean+eval]** a Lean Bool fact evaluated by compiled Lean (`lake exe`), not by the kernel.

Do **not** re-derive anything tagged [P] or [P+C]. Do **not** use anything not tagged [P]/[P+C]/[Cite] in a proof.

---

## Proposed computer-assisted proof — reviewed 22 Dec 2026, no error found ([REVIEW_FINAL_CELLS](REVIEW_FINAL_CELLS.md))

[FINAL_CELLS](FINAL_CELLS.md) assembles the argument and replay
instructions. EXACT_B1 gives an integer Stage A replay for the six
structural inputs and 11,080 B1 masks on 291 reduced contact sets.
Its symbolic tests clear 9,094 masks. POLAR certificates clear 1,985.
The remaining cell in stratum 11, set 200, has a direct equality proof
using the determinant identity of THEORY §3.

**[P+C]** FINAL_CELLS §4 records the fresh six-stratum replay.
All 291 B1 records agreed after removing timings. The second checker
in POLAR §6 validated the vertex lists and all 1,985 cubic exclusions.
This replay and checker were rerun on a second machine on 22 Dec 2026, with
the same cover digest f6b833e2… and POLAR AUDIT PASS. The independent review
(REVIEW_FINAL_CELLS) found no error; its open items are listed there in §3.
**[P+C]** The B1 cover is certified (EXACT_B1 §3a): 454,804,637 Farkas certificates on all 291 sets were checked by an
independent replay of the §2 branching, `verify/check_b1_trace.py`. The masks and families equal the archive.
**[P+C]** Second checks of paper §§3–4 (23 Dec 2026, gate G9). `verify/verify_zeta_section.py` (6 s) re-checks the
Λ_ζ computations of THEORY §2–3 in the paper's notation: its own enumeration of the Wolff set T (1,156 pairs, equal to
the audit checker's list), the 2·1,156 inequalities, the contacts, KKT modulo the cubic, rank 13, the kernel and the
determinant identity, with exact sign tests at ζ by Sturm counts on (5239/10000, 131/250]. `verify/verify_strata_generators.py`
(83 s) classifies the strata by adding generators, independently of the HNF enumeration: 39 classes, 1,040 lattices,
the per-index counts of data/strata.json.
**[P+C]** The 9,094 `fast_flat` exclusions carry cofactor certificates (EXACT_B1 §5b, 23 Dec 2026): unit-ideal and
q(f₀) ∈ I identities from Singular, checked by exact expansion in `verify/check_flat_certificates.py`
(`FLAT CERTIFICATES PASS 9094`; gate G9 `verify_flat_certificates.py`).

**n = 5 stratum-wide determinant bounds, 28 December 2026** (docs/N5_BOUNDS.md; multi-agent pass, four tracks, each
checked by an independent verifier; `scripts/mas/n5bounds/`). Target: det > T = 781/2000 on every n = 5 stratum with p ≥ 5.
* [P+C] 341 of the 891 strata with p ≥ 5 are excluded at T. By rule: R1 block rule 213 ([P]); block B&B R4 41 and R4′
  19; R5 (induction through the n = 4 exclusions) 5; a dimension-generic port of the STRATUM15 box engine 77, of which
  14 overlap the block rules. Every B&B exclusion passed an independent exact replay.
* [Num] 14 more are closed by the box engine with the exact check not yet run; 536 are open. These include all 8
  strata with p ≥ 5 local minima (d = 20), and 517 connected strata with 5–20 free parameters.
* [P+C] 615 strata with p ≥ 5 have an exact admissible lattice above T with a max-det frame there (upper bounds on the
  stratum minima). [Num] No lattice with p ≥ 5 below T was found; the lowest is still 0.40221668 (stratum 25).
* [P+C] Fixed-list relaxations (r ≤ 3) cannot prove the target on 40 strata: exact frames satisfy the list below T
  (DEAD_ENDS B24).

**Small-index lemma and local leaf certificates, 28 December 2026** (docs/SMALL_INDEX.md; multi-agent pass, every
track checked by an independent verifier; `scripts/mas/small_index/`):
* [P+C] The local small-index lemma is false in n = 5: 107 certified strict local minima with p ≥ 5 (DEAD_ENDS A19).
  The global form (critical lattice of C₅ has p ≤ 4) is open; the best p ≥ 5 minimum found is 3.0 % above 781/2000 [Num].
* [P + Cite] Theorem CB: p·det Λ ≥ √(n!)(2/n)ⁿ at every local minimum, so the critical lattice of Cₙ has p → ∞
  (p > 4 from n = 73).
* [P+C] The axis lattice 2Γ₁₈ (n = 4, p = 18) is perfect and eutactic but not a local minimum; no axis lattice with
  p ≥ 5 is a local minimum in n = 3, 4, 5. A second-order test must use the one-sided critical cone.
* [P] logic, [P+C] on the tested leaves: a local leaf certificate (exact box cover, seven tests) agrees with B2 on all
  n = 4 leaves tested and isolates ζ above D* without an eliminant; independent replay checker. It does not close
  n = 5 leaves of dim 7–10 (DEAD_ENDS B22).
* `faces.eutaxy_residual` and `exact_b1.eutaxy_certificate` use Σλ = 2 = n/2 for n = 4; any n ≥ 5 port must use n/2.
* [Num] n = 5 with the lemma is still out of reach of the n = 4 pipeline (DEAD_ENDS B23).

**Lean milestone 6g, 27 December 2026 [Lean]**: Theorem indexone (§5.1) in Lean; `index_one` leaves `Steps`, so
28 of the 33 excluded strata need no assumption and the other 5 only their run facts [Lean+eval].
* Lemma A-config: a kernel-checked backtracking search (IndexOneConfig.lean, 5 249 nodes, ≈ 25 s) with a soundness
  proof; it agrees with `verify/verify_index_one_config.py` (largest sets 10).
* Counting (IndexOneCount.lean): `N` is the number of lexicographically positive `q`; perfection gives `N ≥ 10`, and
  a maximal frame in stratum 0 gives `N ≤ 10`.
* Lemma E2-trace in the case used (IndexOneTrace.lean): second-order expansion of `det(I + tT)`, `E ⊕ Sym₄`, and
  `K = σᵀ(x − y) ∈ E` with `K² = 0`, `det(I + tK) = 1`.
* Theorem local is used only through `zeta_rigid` (ZetaRigid.lean): no line `B(ζ)(I + sK)`, `s ∈ (−η, 0]`, with
  `tr K = 0` and constant determinant keeps the 15 contacts at norm ≥ 2. The proof uses Lemma kkt (checked modulo the
  cubic), the integer kernel `span(M₁, U, V)` and the `s²`-coefficient of (eq:detidentity); no Taylor expansion.
* Lemma E2-shear and Prop A-eleven (IndexOneShear.lean). The Lean proof takes `τ` as the supremum of the `t ≥ 0` up
  to which `ℤ⁴B(I + tK)` stays admissible with all old minimal vectors of norm 2, instead of the paper's set `J`.
  The paper is unchanged.
* `verify_lean.py`: LEAN PASS (118 theorems), standard axioms only.

**Prior art found, 25 December 2026 [Cite] + [P+C]**: Λ_ζ is already in N. Miller's doctoral thesis *Lattices and
packings of convex bodies* (Aalto, Doctoral Theses 147/2025), §3.2.7. His L₄ has generator matrix (B(z)/2)ᵀ with
z = (11+α)/21, α the smallest positive root of x³+33x²−2283x+8, and x = 21z−11 turns this cubic into 21³(z³−6z+3)
(checked exactly), so Λ_ζ = 2L₄. He states local criticality (Thm 3.2.12, details omitted), proves the eutaxy identity
for polytopes (Prop 3.2.10), and conjectures global criticality (Conj 3.2.1), which Theorem Z proves. The rational
lattice ℤ⁴B(11/21) is only the arXiv version of his article. Paper v1t (paper/cp4-v1t.tex) attributes accordingly.

**Paper v1s, 25 December 2026** (paper/cp4-v1s.tex): new Corollary 1.2 on lattice rules, [P] given Theorem Z. The
smallest number ν(δ) of points of a 4-dimensional lattice rule of trigonometric degree δ−1 satisfies ν(δ) > D*δ⁴/16,
and ν(δ)/δ⁴ → D*/16. An exact enumeration of all sublattices of ℤ⁴ of the relevant indices (scratch program, no gate)
gives ν(2..6) = 2, 9, 16, 45, 68 [P+C], and shows ν(8) > 207 although the bound rounds up to 207.

**Paper v1n, 24 December 2026**: Lemma C-block (3) and its proof are removed (paper/cp4-v1n.tex). The new display
(C-eight) at the end of Step 3 shows that `Y + L ≤ 1` implies `|det X| ≥ 8`, from (1), (2) and `Σ_f ≤ L`. Step 4 and the
first case of Step 5 use it, so the vertex enumeration of Step 5 (which also had an undefined `F` for `Σ_f`) is gone.
Proposition C-30's bound 37/45 is unchanged. `verify_structural_exclusions.py` still checks the removed part's identities;
they are no longer used by the paper.

**Lean milestone 6f, 25 December 2026 [Lean] / [Lean+eval]**: Proposition D2-masses for stratum 14 in Lean;
`prop_D2_masses` leaves `Steps`, so all of Table 4 is in Lean.
* Lemma D2-affine and the affine discard rule (`MassBox.affine14`, a mirror of `verify/determinant14.hpp`) with
  `affine14_sound`; the cut tests as rules (`mkCut_ok`); `visitA_sound`.
* The hand reduction (Lemma D2-14hand, the three steps of the proof) is a Lean proof (`s14_main`); the 4 096
  positive-diagonal patterns reach 𝓔₂ by kernel-checked words (`words_ok14`).
* New Steps field `run14 : MassBox.fact14 = true` [Lean+eval], **evaluated 25 Dec 2026: FACTS PASS**. All 2 677
  searches close; 451 233 097 nodes (𝓔₁ 122 348, 𝓔₂ 451 110 749), equal to the C++ counts case by case
  (`results/stratum14_cases.log`). The run was `scripts/lean_mass_data.py --facts 14 --jobs 3` here (≈ 12 CPU-h; longest
  case 2 h 10 min). Log: results/lean_facts14.log, results/lean_facts14_run.log.
* `verify_lean.py`: LEAN PASS (108 theorems), standard axioms only.

**Lean milestone 6e, 24 December 2026 [Lean] / [Lean+eval]**: Propositions D1 (stratum 15) and D2-masses
(strata 9, 10, 17) in Lean. `prop_D1_box` leaves `Steps`; `prop_D2_masses` keeps only stratum 14 (6f).
* The hand reductions are Lean proofs: Lemma D2-910 (`reduce910`; 2·256 sign patterns to `cases9`/`cases10` by
  kernel-checked words), Lemma D2-17 (`reduce17`), Lemma D1-cases15 (`reduce15`, five normal forms, `Xs(v) = 960·Y`).
* New Steps fields, one per stratum, each a closed computational fact about Lean terms, tagged **[Lean+eval]**
  (evaluated by compiled Lean, not by the kernel; docs/LEAN.md, trust model): `run9`, `run10`, `run17`
  (`MassBox.factN = true`, `lake exe massrun facts`) and `run15` (accepting trees for the five box problems).
* `run15` evaluated: all five `run true` (`lake exe boxrun15`, 1–4 s each; leaves 53 700 / 100 988 / 50 503 /
  29 791 / 83 293; the controls at θ = 6·0.9 fail). Trees from `scripts/lean_s15_data.py` (local cert15*.pkl).
* `run9`, `run10`, `run17` evaluated (24 Dec, `scripts/lean_mass_data.py --facts`, results/lean_facts.log):
  **FACTS PASS**, all 47 conjuncts closed, node counts equal to C++ case by case. Stratum 9: 18 cases,
  168 167 570 nodes, 2.6 CPU-h; 10: 26 cases, 317 365 042 nodes, 4.5 CPU-h; 17: 3 masks, 46 567 839 nodes,
  0.6 CPU-h (7.7 CPU-h in all, ≈ 2 h on 4 cores, ≈ 2·10⁴ nodes/s).
* `verify_lean.py`: LEAN PASS, standard axioms only.

**Lean milestone 6d part 2, 24 December 2026 [Lean]**: the mass-box search of §5.6 in Lean.
* `MassBox.visit` (lean/CrossPolytope/MassBox.lean) mirrors `verify/mass_bounds.hpp` step by step.
* MassSound.lean proves it sound: Lemmas D2-budget, D2-rules (1)–(4) and D2-tree (`visit_sound`; `search_sound`
  in frame coordinates, `θ p < 100 |det X|`).
* Compiled (`lake exe massrun`), its node counts equal the C++ ones case by case on stratum 17: labelled
  1 665 574, unlabelled 46 567 839 (38 min). Negative controls: same node counts, unresolved.
* Strata 9, 10: run `scripts/lean_mass_data.py --check 9 --check 10` (log `results/lean_massrun_910.log`).
* `prop_D2_masses` stays a Steps field. The hand reductions and Lemma D2-affine come in 6e.
* `verify_lean.py`: LEAN PASS, 77 theorems, standard axioms only.

**Lean milestone 6d part 1, 24 December 2026 [Lean]**: Proposition D1 for stratum 8 in Lean; `prop_D1_box` keeps
only stratum 15. The box-search checker (lean/CrossPolytope/BoxSearch.lean) is proved sound (BoxSound.lean,
`run_sound`: Lemma D1-vertex, D1-relax, the tests C1–C5 of D1-closed, the bisection). Lemma D1-cases8 is a Lean proof
(D1S8Reduce.lean). The 112 cases run in the kernel (`decide +kernel`, 8 files of 116–174 s, ≈ 18 min sequential,
77 124 nodes). They use the C2–C5 certificate trees of frontA/s8.py, converted by `scripts/lean_d1s8_data.py`, which
re-checks every leaf with the same integer tests. Control: at 17/5 the same trees fail in 104 of the 112 cases.
`verify_lean.py`: LEAN PASS, 68 theorems, standard axioms only. Table 4 in Lean: 27 of the 33 strata
(left: stratum 15 of D1, and D2).

**Lean milestone 6c, 24 December 2026 [Lean]**: Proposition C-30 in Lean (lean/CrossPolytope/C30Core.lean,
C30.lean); the field `prop_C30` leaves `Steps`. The Lean proof shortens the paper's: Lemma C-block (3) is not needed,
since (1), (2) and `Σ_f ≤ L` give `(2 − Y)(8 − 4L) − 4YΣ_f ≥ 8 − 8(Y + L) + 4Y(L − Σ_f) ≥ 8` whenever `Y + L ≤ 1`, which
covers Step 4 and the first case of Step 5. Table 4 in Lean: 26 of the 33 strata (left: D1-box, D2-masses).

**Lean milestone 6b, 23 December 2026 [Lean]**: Proposition C-7-25 in Lean (lean/CrossPolytope/Window.lean,
WindowGrid.lean, C725.lean); the field `prop_C7_25` leaves `Steps`. Lemma C-window's grid is checked by
`decide +kernel` (about 3 min; the bound 5903/1600 is attained at (D, θ, δ) = (33, 31, 13)/40, so it is sharp on the
grid). Lemma C-axis is now one lemma for strata 6, 7 and 25 (`axis_core`). Table 4 in Lean: 25 of the 33 strata.

**Lean milestone 6b part 1, 23 December 2026 [Lean]**: Proposition B-layers (7 strata) in Lean
(lean/CrossPolytope/Slice.lean, BLayers.lean); the field `prop_B_layers` leaves `Steps`. Lemma B-section is proved
as the lower bound vol ≥ 20/3 by 20 kernel-checked unimodular simplices (`scripts/lean_layers_cert.py`, which also
checks that their volumes add up to exactly 20/3), and Minkowski is applied in ℝ⁴ to a cylinder over the slice.

**Lean milestone 6a, 23 December 2026 [Lean]**: Propositions B-forced (15 strata) and C-6 in Lean
(lean/CrossPolytope/Exclusions.lean, Forced.lean, Axis.lean); the fields `prop_B_forced` and `prop_C6` leave
`Steps`. Lemma B-graph by kernel-checked witnesses (generator `scripts/lean_table4_cert.py` recomputes the sign-graph
components and agrees with Table 5 and `verify/verify_support_reduction.py`). Prop C-6 uses a direct choice of
`c ∈ Γ₆` in place of the projection of Lemma C-axis (same bound `det ≥ 1`); the paper is unchanged.

**Lean milestone 5b, 23 December 2026 [Lean]**: Theorem strata (§4) in Lean (lean/CrossPolytope/HNF.lean,
StrataCert.lean, StrataCheck0–3.lean, StrataProof.lean), so the field `strata` leaves `Steps`. Column HNF existence;
a kernel-checked certificate (`decide +kernel`, no `native_decide`) over all 201 677 HNFs of index ≤ 24: each is
rejected by an explicit short point or matched to one of 1 040 table entries (stratum, signed permutation). Kernel
time ≈ 530 s; negative control: an HNF with its table entry dropped is refuted by the kernel. Generator:
`scripts/lean_strata_cert.py --cert` (replays every check in Python; counts per p as in the paper).

**Lean milestone 5a, 23 December 2026 [Lean]**: the 39 strata of Table 3 in Lean (lean/CrossPolytope/Strata.lean; data
from `scripts/lean_strata_cert.py`, transcription checked against data/strata.json). The step "no selected
minimiser" is split into Theorem strata, Theorem indexone, the seven propositions of Table 4 and §§6–8
(`remaining`); Theorem exclusions is proved in Lean from them.

**Lean milestone 4, 23 December 2026 [Lean]**: Theorem eutaxy in Lean (lean/CrossPolytope/Eutaxy.lean), so paper §2 is
formalised in full. Includes a finite Farkas lemma (Carathéodory for cones, closed simplicial cones, Hahn–Banach),
since Mathlib lacks closedness of finitely generated cones. The proof uses `tr(B⁻¹H)` in place of
`det B·tr(B⁻¹H)`, which removes the paper's assumption `det B_* > 0`.

**Lean milestone 3, 23 December 2026 [Lean]**: paper §2 in Lean (lean/CrossPolytope/Local.lean): local minima for the
ℓ¹ operator norm, Lemma gap, Proposition perfection (E ∩ B·Sym₄ = {0}; proof by the spectral theorem and
`1 + x < eˣ` instead of the second-order expansion), rank ≥ 10 and |S| ≥ 10, spanning, and frames of minimisers.
`minimiser_frame` is removed from `Steps`; two steps remain: Mahler and §§4–8 (no selected minimiser).

**Lean milestone 2, 23 December 2026 [Lean]**: `zeta_admissible : Admissible (Bz ζ)` is proved in Lean
(lean/CrossPolytope/ZetaAdm.lean) and removed from `Steps`. Argument: if `‖qM(ζ)‖ < 8`, then
`q·det M = (qM)·adj M` and bounds on `adj M(ζ)` give `|q₁|,|q₃|,|q₄| ≤ 1, |q₂| ≤ 2`; the 134 nonzero q of this box
pass the sign certificate of Theorem family, checked by the kernel (`decide +kernel`; negative control with
threshold 17 fails). Three steps remain: Mahler, §2 frames of a minimiser, §§4–8.

**Lean milestone 1, 23 December 2026 [Lean]** (docs/LEAN.md, `lean/`, gate `verify/verify_lean.py`: LEAN PASS).
Lean proves `theorem_Z_of_steps : Steps → TheoremZ`, a sorry-free reduction of Theorem Z to four named steps:
§3 admissibility of Λ_ζ, Mahler, §2 spanning of minimal vectors, and §§4–8 (no selected minimiser).
Proved in Lean: Minkowski `det Λ ≥ 2/3`, `det B(ζ) = −D*`, `D* < D⁺ < 81/100`, Lemma frame (1)–(4) incl. `p ≤ 24`,
`2N < 49⁴`, Lemma B-facet, Lemma E1-parity. Standard axioms only.

**Paper v1m simplifications, 23 December 2026 [P+C]** (paper/cp4-v1m.tex).
- **Contact reduction without two_pairs, squares and norm** (`cp4.contact_reduction.PAPER_SKIP`, which also turns off
  triple, high_index and pair_frame): the six open strata keep 16/10/2/15/180/277 = **500 sets** (a superset of the
  old 291; 209 new: stratum 1: 12, 4: 6, 5: 64, 11: 127). Gate: `verify_contact_reduction.py` (paper mode; local
  counts 28/23/4/61/264/533 = 913 without shear/mean_shear). This deletes Lemmas E2-midpoint, E2-classes,
  E2-squares and E2-norm from the paper.
- **Exact B1 on the 209 new sets** (`scripts/exact_b1.py --paper-skip --new-only`, `results/exact_b1_v1m.jsonl`):
  6 963 647 nodes, 111 548 738 LP calls, 34 masks, 686 CPU-s. Trace check (`--trace-check --archive
  results/exact_b1_v1m.jsonl`): **B1 TRACE CHECK PASS 209 sets, 104 573 705 certificates**, 1 958 CPU-s. Filter audit
  (`verify/audit_b1_filter.py --paper-skip --archive results/exact_b1_v1m.jsonl`): PASS 209 (15 classes, 6 eutaxy,
  9 kept). The 9 new families (stratum 1 set 1; stratum 5 set 39, 8 families; dims 3-6) all have whole-cell cubic
  certificates for both signs (`verify/verify_polar_v1m.py`, `results/polar_v1m.jsonl.gz`, both checkers; gate G9).
  Totals for the paper: 500 sets, 353 602 masks, 11 089 kept families, 11 088 closed by cubic certificates.
- **Bug fixed in `verify/exact_b1.cpp` / `verify/check_b1_trace.py`:** extra rows had ids from 300, which overlapped
  the facet ids 17 + 16 i + mask once a set has 18 contacts (the size bound was also raised from 16 to 20). The trace
  checker caught it on set 11/2 (I2 identity failed); extra rows now start at 1000. The old 291 sets have at most 16
  contacts and are unaffected (same pivots: extra ids still sort after facets); the rerun of set 11/2 changed only
  its pivot count.
- **Stratum 17 at 81/100 only:** `verify/verify_stratum17.py --unlabelled` (46 567 839 nodes, 3 masks) is now the
  gate; Lemma D2-17main (COMMON_FACET §7) and the 9/10 bound leave the paper. The Rust audit covers this mode.
- Strata 28 and 31 now go through the facet-layer bound 5/6 (their generators have positive coordinates with sum
  1); the coupled-residues subsection (BLOCK_COUPLING) leaves the paper. Corollary count (Miller's kissing number)
  and Lemma E1-prim are dropped: N is bounded by Lemma frame(2),(3).

**The 9 094 rank-one families also close by cubic certificates, 23 December 2026 [P+C]** (paper v1l §8;
`verify/verify_polar_rankone.py`, data `results/polar_rankone.jsonl.gz`, 0.7 MB). Every one of them has a
whole-cell η-certificate of POLAR for both signs (no split, no missing pair): `verify_polar.check` accepts all
9 094 (kind `direct`), and the independent `audit_polar.audit` accepts all 9 094. Cuts: none 8 282, curvature
only 743, square only 43, both 26. Cells have 1–40 vertices (median 8). Generation + check ≈ 280 CPU s. So the
paper closes all 11 079 non-equality kept families by one method (11 002 direct for both signs, 6 split, 71
pair) and no longer needs the rank-one/Gröbner route, Singular or msolve; those results stay valid as a second
proof. Gate G9: `verify_polar_rankone.py --quick` (every 25th family + negative controls).
**[Num]** They also have a second implementation (EXACT_B1 §5a). It uses an independent
construction and msolve in place of sympy, and all 9,094 agree. The §4 filter (symmetry classes, eutaxy, rank: 353,568 masks → 11,080 families) is checked
independently too (EXACT_B1 §4a, [P+C]): verified symmetries, 114,845 integer eutaxy certificates, all 291 sets match.
**[P+C] Second implementations of the remaining exact searches (22 Dec 2026).**
- **Strata 9, 10, 14 and 17** (PAIR_BOUNDS, STRATUM14_SIGNS, COMMON_FACET §8): `verify/mass_bounds_rs` is a Rust
  engine written from the documents, with inputs re-derived by `verify/audit_mass_bounds.py`. All 2,736 cases close,
  with node counts identical to the C++ replay (1.03·10⁹ nodes).
- **Exact Stage A** (EXACT_B1 §1): `verify/audit_stage_a.py` reproduces the six open lists exactly.
- **CONTACT_REDUCTION** (26,605 → 291) is checked from stored witnesses by `verify/verify_contact_reduction.py`:
  frame maps, determinants, relations, ranks and norm certificates. For the hand-proved reasons (shear, mean_shear,
  mean_layer, triple, two pairs, high index) it checks the preconditions only; those cases rest on the [P] text.
- Gate: `verify/verify_audit_independent.py` (G9).

Every exact computation of the proof now has an independently checked certificate or two implementations; strata 8
and 15 have two exact checkers each. What remains is a human proof-read of the [P] foundations, and the
write-up. **[PROOF_MAP](PROOF_MAP.md)** lists the chain, every hand-proved link, what has been reviewed, and a
reading order by risk. The Tier 1 review ([REVIEW_TIER1](REVIEW_TIER1.md), 22 Dec 2026) found no error that affects
the proof. It lists the text fixes still to make: four minor gaps, the Cor B.2 statement, and wording.

Keep all six inputs in OPEN_STRATA for the canonical frame assignment.
G9 checks the new certificates and equality cell. See FINAL_CELLS §3
for the additional full calculations required to reproduce the argument.
Older progress counts below record intermediate stages of the search.

## §0 Conventions (load-bearing — two earlier campaigns died on normalisation slips)

* `‖x‖ = ‖x‖₁` on ℝ⁴; `C₄ = {‖x‖ ≤ 1}`, `vol C₄ = 2/3`; body `K = 2C₄`.
* Lattice `Λ = ℤ⁴Y`, **rows** of `Y` form a basis; coefficient row `q` ↦ `v = qY`.
* Admissible ⟺ `‖v‖ ≥ 2` for all `v ∈ Λ∖{0}` (Lemma 1.1: ⟺ translates of `C₄` pack). Normalise `λ₁ = 2`.
* `D_pack = inf det Λ` over admissible `Λ` ( = Δ(2C₄) = 16·Δ(C₄); do not call it "the critical determinant of C₄").
* Density `δ = (2/3)/det`. **Every threshold in code is a DETERMINANT: `D* = 0.80822000090353537…`, never the density `0.82485791730…`.**
* `ζ` = root of `z³−6z+3` in `(1/2,2/3)` ≈ 0.52397639708186596553; isolating interval `[5239/10000, 131/250]`.
* `M(z) = [[2−2z,2+z,−2−z,−2],[2z−4,−2z,2,−2],[−2z,−2z,2z−4,4−2z],[2−2z,2+z,2,2+z]]`, `B(z)=M(z)/4`, `Λ_ζ = ℤ⁴B(ζ)`.
* `D* = det Λ_ζ = (16−9ζ+6ζ²)/16 = 0.80822000090353537300824717153…`; density `0.82485791730145054648…`.
* **Frame coordinates.** For a frame `X` (4×4, rows = 4 independent minimal vectors), `Γ = ΛX⁻¹ ⊇ ℤ⁴`, `p = [Γ:ℤ⁴] = |det X|/det Λ`, and `F(c) = ‖cX‖₁` (so `F(eᵢ) = 2`). In data files a frame-coordinate point is stored as its **integer numerator** `n = p·c`.
* Symmetries: signed permutations (order 384) act (a) on ambient coordinates = columns of `X`, (b) on frame coordinates = rows of `X` / coordinates of `c`. Both preserve everything.

**Target Theorem Z (proposed proof in FINAL_CELLS).** `D_pack = D*`, attained exactly by the signed-permutation images of `Λ_ζ`.

---

## §1 Settled facts about the candidate (all exact; `verify/verify_audit.py` re-checks them)

| # | statement | tag | where |
|---|---|---|---|
| 1.1 | Miller's `L₄ = ℤ⁴A/84` (det `2514935/3111696`) is **not optimal**: `B(131/250)` is admissible with det `50513750079/62500000000` < det L₄. | [P+C] | audit §2 |
| 1.2 | `ℤ⁴B(z)` admissible for all `z∈[1/2,2/3]`; `det B(z) = −(16−12z+12z²−z⁴)/16`; unique minimum at `ζ`. Hence `D_pack ≤ D*`. | [P+C] | THEORY Thm 2.1 |
| 1.3 | `L₄ = B(11/21)` and `d′(11/21) = −2/9261 < 0`: L₄ is not even stationary. | [P] | THEORY Rem 2.2 |
| 1.4 | `Λ_ζ` has exactly 15 minimal pairs (on the cell `[5239/10000,131/250]`), contact rank 13, kernel `{M′, U, V}`; identity `−det(M+uU+vV) = 16(16−12z+12z²−z⁴)+16(z²−2z+2)u²+16z²uv+8(z²−2z+4)v²`; 15 strictly positive KKT multipliers. | [P+C] | audit §3, `data/zeta.json` |
| 1.5 | `Λ_ζ` is a **strict local minimum** of det among admissible lattices. | [P+C] | THEORY Thm 3.1 |
| 1.6 | Among matrices with ζ's contact signs (the whole 3-parameter cell), `|det|` is uniquely minimised at `M(ζ)`. | [P+C] | audit Prop 3.2 |
| 1.7 | Minor distribution of the 15 pairs: `{0:420,1:831,2:104,3:9,4:1}`; every independent quadruple is clean; unique max-det frame, index **p = 4**; Λ_ζ lies in **stratum 11** (§3). | [P+C] | `scripts/zeta_frame.py` |

Status: `2/3 ≤ D_pack ≤ D* < det L₄`.

---

## §2 General theory (all [P], full proofs in `THEORY.md`)

| result | content | THEORY § |
|---|---|---|
| Lemma 1.1 | packing ⟺ admissibility | §1 |
| Cor 1.4 | `det Λ ≥ 2/3` (Minkowski) | §1 |
| Lemma 1.5/1.6 | minimal vectors primitive; same-parity minimal pairs have disjoint supports | §1 |
| **Thm 1.7** | finite admissibility test for an **arbitrary** frame lattice `Γ ⊇ ℤ⁴` (not only clean frames); finiteness via van der Corput, `|cᵢ| ≤ (nᵢ+2)·4!/p`; Cor 1.8: passing the test ⟹ nonsingular, `|det X| ≥ 2p/3` | §1.7 |
| Thm 4.1/4.2 | critical lattice exists [Cite Mahler]; its minimal vectors span | §4 |
| **Thm 5.1** | at a local minimum, for any choice of supporting facets the contact functionals have rank ≥ 10 (`E ∩ B·Sym = 0`); ≥ 10 minimal pairs | §5 |
| **Thm 5.2** | ℓ¹-eutaxy: `Σ λ_q σ_qᵀ v_q = I`, `λ ≥ 0`, `Σλ = 2`, for **every** facet choice | §5 |
| Thm 5.3 | [Cite Miller arXiv:2501.09245] at most 20 minimal pairs; 20 only for D₄⁺-equivalents | §5 |
| **Thm 6.1** | max-det frame: all minimal vectors have frame coords in `Γ∩[−1,1]⁴`; all quadruple dets ≤ 1 in frame coords; `Γ ∩ {‖c‖₁<1} = {0}`; `p ≤ 24`; minimal vectors are p-modular in a basis | §6 |
| **Thm 6.2** | exactly **39 strata** (Γ mod signed perms), `p ∈ {1,…,10,12,16,18}` | §6, `scripts/make_strata.py` [P+C] |
| **Thm 7.1** | stratum p = 1: exactly 10 minimal pairs, forming `A₄` (`{±Xᵢ, ±(Xᵢ−Xⱼ)}`, an ℓ¹-equilateral 5-point set) | §7 [P+C] |
| Thm 8.1 | slicing: `det Λ ≥ Δ₃(K∩ŵ^⊥)/‖w‖₂` for primitive dual `w` (a pruning tool, not a proof route; see DEAD_ENDS) | §8, `SLICING.md` |
| **Thm 9.1** | Reduction: `D_pack` is the minimum of finitely many explicit critical values; algebraic; Theorem Z ⟺ finite Claim C | §9 |
| six types | [Cite Brunngraber/Wolff/Mordell] + independent exact HNF certificate (54 clean superlattices, 6 orbits) | audit §5 [P+C] |

---

## §3 New results of this campaign set-up (14 Oct 2026) — proofs here

**33 of 39 excluded [P+C].** The six open strata are **1, 2, 3, 4,
5 and 11**. PAIR_BOUNDS §§1–3 gives D > 81/100 for every
realization of 9 and 10. Run `python3 verify/verify_pair_bounds.py`
for both full trees. G9 runs the controls. Section 4 shows that at
maximum index five or six below the cutoff all contacts have different
parities. See `cp4.strata.OPEN_STRATA` for current coverage. The historical
frame-swap list is unchanged to preserve saved set IDs.

**Stratum 14 [P+C].** STRATUM14_SIGNS proves D > 81/100 for every
realization using only fourteen short vectors. The affine estimate in
§5 combines the determinant expansion with the forced sign inequalities.
Run `python3 verify/verify_stratum14_signs.py` for all 451,233,097 nodes.
G9 checks the singleton cases, orbits and controls. The exact sharp
constant in HEAVY_STRATA §3.3 is still conjectural.

**Contact reductions [P+C].** At D < 81/100 and maximum index ≤ 6,
at most one parity class repeats and it contains at most two contacts.
Thus N ≤ 16. Forced common facets and equivalent frames further reduce B1.
CONTACT_REDUCTION §§1–9, G9 `verify/verify_contact_reduction.py`: 26,605
saved sets reduce to 291, including 116 in 5 and 150 in 11.
The rank-ten mean lemma excludes local minima. The norm inequalities exclude incomplete contact lists. The shear lemmas select
a global counterexample with maximal contact count across all strata,
preserving the uniqueness question by strictness at ζ.
EXACT_B1 §1 verifies coverage of the six inputs. Use `scripts/exact_b1.py` for the exact run.

**Stratum 17 [P+C].** COMMON_FACET §§7–8 proves D > 9/10 for every
realization. G9 runs the 81/100 proof. The stronger proof and the
independent check of the column reduction are described in §8.
All open strata now have maximum frame index at most four.

**Sharp index-one value [P+C].** Every local minimum with maximum frame index one
has determinant exactly 1. A six-dimensional family attains it. See STRATUM0 §6,
Theorem 0′ and G9 (`verify/verify_index_one.py`, 5 097 order classes). This strengthens
the extremal exclusion below. The bound
requires local minimality and maximum index one, so the frame-swap list stays separate.

**Stratum 0 holds no extremal minimiser, 21 December 2026 [P]** (`docs/STRATUM0.md`, Theorem 0; gate G9
`verify/verify_stratum0.py`, < 1 s; `cp4.strata.EXCLUDED_EXTREMAL`). An index-one local minimum has exactly ten
contacts (THEORY 7.1). Their multipliers are all nonzero for every supporting choice. So the zero equations are
implied and dim V_exact = 6. In the gap parametrisation, V_exact is the kernel of a matrix of cut vectors.
The 15 cuts of five points have nullity 5, so some cut must repeat in two coordinates. That repeated cut is a
rank-one direction in V_exact. This contradicts
RANK_ONE Prop 7, so no (N, Z)-maximal minimiser lies in stratum 0; the uniqueness version holds as well.
This is not a determinant bound, so 0 is kept out of `EXCLUDED` (the frame-swap rule reads that as det ≥ 81/100).
At that stage 29 of 39 were excluded. PAIR_BOUNDS above subsequently removed 9 and 10.

**Shorter proof of the stratum-0 exclusion, 23 December 2026 [P]** (paper v1k §5.1, Prop A-eleven and Thm
indexone). An N-maximal minimiser has N ≥ 11: if N = 10, two of the ten supporting sign vectors agree up to sign
(only eight pairs ±σ exist), and the rank-one matrix K = σᵀ(x − y) lies in E with det(I + tK) = 1. The shear
lemma (Lemma E2-shear) then gives a minimiser with at most 9 pairs, against perfection. An index-one lattice has
N ≤ 10 (Lemma A-config, Heller's bound). So the cut-metric argument, the Z count of the selection, Lemmas
A-face/A-strict/A-cuts/A-rankone and Remark A-sharp leave the paper; the selection is "N maximal". The old proof
and its gates (`verify_stratum0.py`, `verify_index_one.py`) stay valid; the paper no longer needs them.

**Whole-strategy review, 18 December 2026** (`docs/STRATEGY_REVIEW.md`; four fronts, each adversarially verified;
scripts in `scripts/mas/strategy_review/`).
* **Stratum 8 excluded [P+C]** (recorded 19 Dec 2026: `docs/STRATUM8.md`, gate G9 `verify/verify_stratum8.py`,
  `cp4.strata.EXCLUDED`; **28 of 39 excluded, 11 remain: 0, 1, 2, 3, 4, 5, 9, 10, 11, 14, 17**). Every admissible
  realization has |det X| > 81/25, i.e. det Λ > 81/100 > D*.
  Certified box B&B, 112 cases × 4 parameters (disjoint supports forced by the unit shell), the 52 vectors of Γ₈ of
  norm ≤ 2. Three exact checkers agree: the repo's Farkas checker (38 618 leaves, 0 failures, cover 112/112), a third
  independent checker on all leaves, and an LP-free integer checker on dyadic boxes (867 516 nodes, 33 s; rerun from
  the repo copy `scripts/mas/strategy_review/verB/s8ind.py`). Negative control at 17/5 > 4·68/81: 8 cases stay
  open, as they must. The normalisation (112 cases) is proved in STRATUM8 §2 and checked by an orbit closure over
  all 50 176 sign/support patterns. Excluding 8 does not change any Stage-A root exclusion (stratum 11: 1 469 sets).
* **Stratum 17 pilot [Num]/[P+C per sub-box]** (19 Dec 2026, `docs/STRATUM17_BB.md`): 6 sub-boxes certified
  exactly (196 872 leaves, 0 failures); negative control at 57/10 stalls at the 15/16 lattice. Forecast 100–250
  CPU-h for the stratum; the cost is infeasibility leaves, not det. Cluster array ready.
* **Triage [P+C]/[Num].** A realization-wide bound cannot exist for strata 0, 2, 3, 5, 11 (they contain frames of
  Λ_ζ: 831/80/24/9/1 of its 945) [P+C]; the fixed-list relaxation degenerates on stratum 1 (exact singular frame
  satisfying every Γ₁ vector of norm ≤ 7/2) and needs norm ≤ 5/2 on stratum 10 (exact frame of det 115/144
  satisfying all vectors of norm ≤ 9/4) [P+C, DEAD_ENDS A18]. Strata 17, 9, 10 are box-B&B candidates [Num]; 14 is
  undecided between engines.
* **Certification gap.** No search output is yet part of a proof. B1 stores leaves, not dead nodes, so the
  stratum-11 B1 must be rerun with on-the-fly exact Farkas checks to become [P+C]. `cp4/lp.py` maps a non-optimal
  solver status to "infeasible"; this must not count as a rejection in a certified run.
* **Local facts at ζ.** The closed cell of ζ is a tetrahedron with vertices (z,u,v) = (½,±½,0), (⅔,0,±⅔) and
  |det| 53/64, 70/81; every lattice in it is admissible with contact set exactly S [P+C].
* **Higher dimensions.** The Cools–Govaert circulant circ(−1,−4,4,5,6) gives **D₅ ≤ 781/2000 = 0.3905** [P+C], a
  strict local minimum (25 pairs, contact rank 25, positive exact multipliers); circ(−3,−4,5,4,9,3) gives
  D₆ ≤ 1591/9604, a strict local minimum by an exact second-order certificate [P+C]. The lattices are
  Cools–Govaert's; the certificates are new.
* Errata fixed: stratum-15 leaf total 318 275 (was 317 775); `cp4.lattice.B_of_z` now exact on integer entries.

**Multi-agent theory pass, 18 December 2026 (five tracks, each adversarially verified).** Summary; the details,
the verdicts and the scripts are in the docs named.
* **Stratum 15 excluded [P+C]** (STRATUM15 §6, `docs/STRATUM15_BB.md`, `scripts/stratum15_bb/`). Every admissible
  realization has det Λ > 81/100 > D*. The proof is a certified box branch-and-bound over the five 8-parameter
  cases of STRATUM15 §4d: 318 275 leaves, every one checked in exact arithmetic by two independent checkers,
  and the cover replayed exactly. **27 of 39 strata are excluded; 12 remain: 0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 17** (since 19 Dec: 28 and 11, stratum 8 excluded, STRATUM8).
  `cp4.strata.EXCLUDED` does not yet contain 15. Adding it would make the frame-swap rule (A6) cut swaps into stratum
  15, and that changes the Stage-A set counts the gates check (G4: 1 469 sets for stratum 11) and the cluster runs
  built on them. It is sound, since det > 81/100. Do it together with a new Stage A for the strata that are still
  to run.
* **Reduced B2 for leaves with rank-one directions [P]**, with per-leaf exact certificates [P+C] (`docs/RANK_ONE.md`).
  - det is affine along a rank-one direction u vᵀ (a facet-parallel shear). By Thm B.1′, a critical lattice in a
    leaf whose direction space contains such directions spans a whole flat X + R of critical points of constant det.
  - So B2 can be run on a (d − r)-dimensional slice with an overdetermined ideal I_L. If I_L = (1), the leaf holds
    no critical lattice. R is computed exactly from (S, signs) alone.
  - Sample of 280 pending-type leaves of dim 4–6 from four stratum-11 sets (biased towards #832):
    * r > 0 in 278;
    * I_L = (1) in 244 (87.1 %), each confirmed by an exact sympy basis [1];
    * all 10 full-B2 window leaves of the sample vanish.
  - The savings on the cluster population are [Num]/[Conj] until it runs there.
  - Also proved: Lemma 5 (pencils force σ·Λ = 2Z, then det ≥ 5/6) and Lemma 6 (second-order test: G = tr(X⁻¹N_kX⁻¹N_l)
    must be NSD; it is a Stage-C filter).
  - A leaf with r > 0 never holds a strict local minimum, hence never ζ.
  - **Implemented** (18 Dec 2026): `cp4.rankone` and `stageB2_stratum.py --rankone` (RANK_ONE §8), gate G12. Next
    step: run the cluster array `slurm_stageB2r_stratum.sbatch` on stratum 11's open leaves, then Stage C on
    `results/stageB2r_11.json`.
* **Axis fibers [P] / [P+C]** (`docs/AXIS_FIBER.md`).
  - Lemma F: an admissible Λ containing 2e₁ has det Λ = 2 det π(Λ), with a fiber criterion. Lemma P: the pair
    inequality.
  - Theorem X1: a hand-structured proof of the X₁-axis case of stratum 15 (det ≥ 89/108) [P+C].
  - Exact case minima: X₁ axis (928 − 79√79)/243 = 0.92935; X₄ axis ≤ 22/25 (this corrects the 8/9 table entry).
  - The axis constant c₄ := min det over admissible Λ ∋ 2e₁ is ≈ 0.85235, only 5.5 % above D* [Num/P+C attained].
    So one-axis-row arguments cannot cheaply close strata 9 and 10.
* **Heavy strata [P] / [P+C] / [Conj]** (`docs/HEAVY_STRATA.md`).
  - The frames of Λ_ζ lie only in strata 0, 2, 3, 5 and 11 [P+C, at ζ itself]. So strata 0, 2, 3 and 5 cannot be
    closed by any bound that ignores the max-det or frame-swap structure.
  - Exact admissible lattices:
    * stratum 14: (3214 − 91√91)/2700 = 0.86886;
    * stratum 9: D₉ ≈ 0.83875, root of 64D³ − 48D² + 93D − 82;
    * stratum 4: 12468/14641 = 0.85158, which corrects the older 0.891.

    All three are [P+C]. **They are not local minima** (descent directions exist), so they are known answers only
    for searches without local-minimum prunes.
  - Stratum-14 structure lemma [P].
  - Conjectures 14.R and 9.R [Conj]: finite vector relaxations that would delete strata 14 and 9. They are
    numerically tight and not refuted. 14.R alone is ≈ 90 % of the remaining B1 estimate.
* **Higher dimensions [P] / [P+C] / [Conj]** (`docs/HIGHER_DIM.md`).
  - Strata are linear Lee codes. n = 5 has exactly 913 strata [P+C]. The block rule excludes 208 of them
    unconditionally, using D₄ ≥ 2/3 only.
  - D₅ ≤ 0.4057545… by an exact admissible lattice [P+C], so δ_L(C₅) ≥ 0.6572.
  - Facet-layer constant L_n [P]. Stochastic determinant inequality det P ≥ 1 − n + tr P [P].
  - Index-one theorem in every n: S = A_n, modulo [Cite] Heller and Brylawski–Lucas.
  - Small-index conjecture [Conj]: it would remove strata 14 and 17 in n = 4.
  - [Num] The n = 4 pipeline does not scale to n = 5 without new theory.

**Stratum 30 excluded, 10 November 2026 [P] (exact checks: G9). 26 of 39 strata excluded; 13 remain:
0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 17.** `docs/COMMON_FACET.md` §3–3c. Every admissible realization of
stratum 30 has **det Λ ≥ 196/225 = 0.871 > 81/100 > D*** [P+C] (the 196/25 minimum of COMMON_FACET §3c is found by the verifier); **by hand det Λ ≥ 37/45 = 0.822 > 81/100 [P]** (paper Prop C-30, 22 Dec 2026; the paper uses this bound); 8/9 is attained (sharp axis lattice, 16 minimal pairs).
The proof uses only six vectors of Γ₃₀: three of norm 10/9 and three of norm 11/9. [Num] The three 10/9 vectors
alone allow |det X| ≈ 7.31, so the 11/9 ones are essential. The steps:
* *Per-coordinate form.* Each constraint reads Σ_k min(Pos_k + 3x_k⁺, Neg_k + 3x_k⁻) ≤ 1 or ≤ 2.
* *Structure.* Facet-row overlaps are ≤ ½, so every facet row has a main entry d_r > ½ on its own coordinate.
  Then |X_1(k_r)| ≤ ⅓, so |x_t| ≥ 1, and then every d_r > 1.
* *Linearity.* Every cost then takes its linear value, except M_s at k_{i(s)} ("failure").
* *Budget.* A budget identity (each unit of leakage costs exactly 9), and exact rational certificates for the
  8 failure patterns, give x_t ≥ 1 + L when x_t > 0.
* *Determinant.* A 3×3 determinant lemma (column trick plus Laplacian bound) then gives |det X| ≥ 8.
  For x_t < 0 a weighted sum gives ≥ 196/25 (≥ 8 numerically), or a failure forces X_1 ≤ 0 on the row
  coordinates, which gives ≥ 8.

**Frame-swap lemma, 13 November 2026 [P] / [P+C].** `docs/FRAME_SWAP.md`, exact check
`verify/verify_frame_swap.py`. If four minimal vectors Q ⊆ S have |det Q| = 1 in frame coordinates, then QX is
another max-det frame, with frame lattice ΓQ⁻¹. Consequences:
* (a) Γ′ has no point of frame norm < 1. This is already implied by Stage A's hull-interior rule.
* (b) If Γ′ is an excluded stratum, then det ≥ 0.81.
* (c) Assign each critical lattice to the first remaining stratum, in a fixed order, among those of its max-det
  frames. A stratum's search may then discard Q whose Γ′ lies in an earlier stratum.
The rules are hereditary. Single-vector swaps shrink every remaining candidate pool except stratum 0's (table in
the note); for stratum 11, 24 of 68 candidates go by (b)/(c). **[Num] Stage A for stratum 11 now completes:**
* pool rules alone: 2 477 contact sets in 126 s;
* pool rules plus the dynamic quadruple rule: **1 469 sets in 113 s**.
Before, it stood at ≥ 9 800 sets after 25 min and was still growing. ζ's S survives, and every set passes the
exact re-verification. This was a scratchpad prototype; it is not yet integrated into `src/cp4/contacts.py`.

**Stratum 11, a 7-point reformulation, 10 November 2026 [P] / [Num] / [Conj].** `docs/STRATUM11.md`.
Put A = (½,¼,¼,¼)X, B = (−½,¼,¼,¼)X and C = A + B. Then Λ = ℤ⟨A, B, X_2, X_3, X_4⟩ with the single relation
X_2 + X_3 + X_4 = 2C, and det Λ = |det[A, B, X_2, X_3]|. ζ's 15 contacts are exactly the pairs at distance 2 in
{O, A, B, C, X_2, X_3, X_4}: every pair except O–C and the X_r–X_s (exact check) [P].
Conjecture 11.A (these 19 pair constraints alone imply det ≥ D*) is **false** (13 Nov 2026) [P]: an exact rational
frame satisfies them, and ‖cX‖₁ ≥ 2 for all 68 candidates of the cube, with det = 115/144 < D*. The lattice is not
admissible, because the vector (½, ¾, −¼, −5/4), outside the cube, has norm 4/3 (`verify/verify_stratum11.py`,
STRATUM11 §3, DEAD_ENDS A14). Programme to settle stratum 11 without search (it must use vectors outside the cube):
* a local configuration theorem on ζ's face-datum region, extending audit Prop 3.2;
* a budget configuration lemma, as for stratum 30.

**Stratum 15: common facet plus a disjoint pair, 18 December 2026 [P] / [P+C] / [Num]. Excluded (STRATUM15 §6) [P+C].** `docs/STRATUM15.md`.
In relabelled frame coordinates Γ = ℤ⁴ + ℤ(0,⅓,⅓,⅓) + ℤ(½,0,0,½). Rows 2–4 lie on one facet, and
supp X₁ ∩ supp X₄ = ∅ [P]. The norm-4/3 vectors give a per-coordinate inequality (STRATUM15 (1)) [P].
*Axis case* (rows 2–4 axis rows): det ≥ 8/9, attained [P] / [P+C].
*Upper bound* [P+C]: an exact admissible lattice of the stratum (max-det frame, 14 minimal pairs) has
det 544/625 = 0.8704 > D* (`verify/verify_stratum15.py`, gate G9). It is a *strict local minimum* of |det| under
only 9 constraints: the 3 shell vectors, the 5 of norm 4/3 and (½,⅓,−⅔,−⅙). Certificate: positive multipliers and
active rank 16 [P+C] (STRATUM15 §4c). No search found anything lower [Num]. Up to norm 2, the facet rows alone are
constrained only by the three D_r (facet-functional lemma, STRATUM15 §2b) [P].
The general case is settled by the certified branch-and-bound of STRATUM15 §6 (above); the same engine is the plan for stratum 17.

**Strata 17 and 30: structure and necessary conditions, 9 November 2026 [P].**
Rows 2–4 lie on one facet, Λ = (ℤc ⊕ Λ''_0) + ℤh, and det Λ = d_V(h)·‖N‖_∞/3.
*Cancellation-budget lemma:* a vector c ∈ Γ with ‖c‖₁ = 1 + ε allows total cancellation ≤ 2ε. (The case ε = 0
is the forced-shell lemma.) Consequences:
* stratum 30: Σ_k min(3|X_1k|, 2R_k) ≤ 3 and pairwise row overlaps ≤ ½;
* stratum 17: Σ_k min(3|X_1k|, R_k) ≤ 2 and Σ_k min(2X_2k, X_3k+X_4k) ≤ 1.
For stratum 17 the axis case gives 16/9, but its low configurations are not near-axis [Num] (relaxed minimum
≈ 0.958, with one facet row split). The plan for 17 is COMMON_FACET §6.3: the same programme as stratum 30.

**Stratum 0 needs one contact set, 9 November 2026 [P].** *(Superseded 21 Dec 2026: stratum 0 needs no search
at all, STRATUM0 Theorem 0.)* A local minimum in stratum 0 has the A4 contact
set {±(x_i − x_j)} (THEORY 7.1). In stratum 0 every four independent minimal vectors form a basis (max-det
index 1), so for any vertex v the star X_i = x_i − x_v is a max-det frame. Hence B1 on the **star embedding** of
A4 (one of the three Stage A sets, the one with frame stabilizer of order 48) covers all of stratum 0. The path
and fork embeddings are redundant. With frame symmetry its Knuth estimate is ≈ 3.7·10⁴ nodes (PLAN §3).

**Numerical triage of the next targets, 9 November 2026 [Num].** Constrained Nelder–Mead from feasible
starts, with full admissibility via short vectors.
* *Pair problem*: admissible Λ containing minimal u, v with disjoint supports and (u+v)/2 ∈ Λ, which covers
  strata 1, 8, 9, 10, 15. With the two other frame rows of norm 2 (stratum 1's form) the search found
  det 0.853 (supports 2+2), 0.867 (1+3) and 0.922 (1+2) (`scripts/probe_pair_stratum1.py`). A realization-wide "pair lemma" at 81/100 would
  therefore have only ~5 % slack; not pursued in that form (DEAD_ENDS B17).
* *Common-facet strata* (shell vector (0,⅓,⅓,⅓), rows 2–4 on one facet; the search keeps rows 2–4 ≥ 0):
  `scripts/probe_common_facet.py`; best found stratum 4: 0.891 (40 restarts); stratum 17: 1.030; stratum 30: 1.028 (partial runs). So 17 and
  30 may have up to ~27 % slack over 81/100; stratum 4 up to ~10 %. *Caveat:* these are upper bounds on each
  stratum's infimum from non-converged searches. The best stratum-30 point (det 1.035) has only 7 minimal
  pairs, and a local minimum needs ≥ 10 (Thm 5.1), so the true infima may be lower. The same caveat applies to
  the pair-problem values.
  Old catalog (`data/catalog_local_optima.json`): every local optimum found lies in stratum 11, except one in
  stratum 14 with det exactly 1.0.

**Coordinate sections, 9 November 2026 [P] / [P+C]: strata 6, 7, 25 excluded; 14 remain.**
`docs/COORDINATE_SECTIONS.md`. *Lemma [P]:* if Λ ∩ ℝ^T has full rank r with ℓ¹ covering radius μ_T, then the
projection of Λ to ℝ^{T^c} has ℓ¹ minimum ≥ 2 − μ_T, so det Λ ≥ det(Λ∩ℝ^T)·β_{4−r}((2−μ_T)/2)^{4−r}. Two axis rows
(X_i = ±2e_k) with Γ_{ij} = ℤ²+ℤ(½,½) give det ≥ 1. Three pairwise support-disjoint rows force two axis rows.
This excludes **stratum 6** (det ≥ 1). In **strata 7 and 25** it leaves one support pattern. There a
fiber-offset argument applies: the distances of the four coset offsets to 2ℤ² sum to 4 identically, so
every 4-window of g(k) = ‖x + (k/4)y‖₁ sums to ≥ 4. With a certified one-dimensional inequality
(`verify/verify_coordinate_sections.py`, exact rational grid with a Lipschitz margin) this gives
**det ≥ 81/100 > D*** [P+C]. [Num] The residual pattern of stratum 7 has inf det ≈ 1. Also, in strata 1, 8, 9,
10, 15 every realization with X_3, X_4 both axis rows (in stratum 8 also X_1, X_2) has det ≥ 1.
**Remaining 14: 0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 17, 30**, with indices {1,2,3,4,5,6,9}.

**Review of the 8–9 November notes (9 November 2026).** Every data-dependent claim of BLOCK_COUPLING and
FACET_LAYERS is now checked exactly by `verify/verify_structural_exclusions.py`: cyclic generators and
residue groups, shell vectors, the identities for aX and bX, the planar identity, the section volume 20/3 by
exact triangulation, and D* < D(13/25) = 8089/10000 < 81/100. All proofs check, including COMMON_DESCENT
against THEORY 1.7 and INDEX_ONE_GEOMETRY.
*Remarks.*
(i) The layer theorem is THEORY 8.1 with w = σ/2: s(1111) = 5/6 there, ×8 = 20/3. The new ingredient is the
arithmetic proof that σ/2 ∈ Λ*.
(ii) The generators of strata 28, (1,1,3,3)/8, and 31, (2,4,1,3)/10, are also positive with numerators
summing to p, so FACET_LAYERS alone excludes them too (BLOCK_COUPLING's bounds 9/8 and 9/10 are stronger).
(iii) THEORY_REVIEW §4.1 is right that B1/Stage A rejections by float LPs (slack ≤ 1e-9) are not certified.
That also covers the G6 run, and closing it needs exact Farkas certificates for every rejection.
(iv) The layer theorem as an in-search prune of B1 is inert (DEAD_ENDS B16).
(v) For ζ's S the frame stabilizer has order 24. B1's orbit reduction uses only the ambient column group,
so symmetry breaking on the frame rows could save up to 12× on the G6 gate (not on generic S).

**Common descent, 9 November 2026 [P].** For an equilateral A4 configuration,
the intersection of the finite admissibility test sets over all spanning-tree
bases is sufficient. The proof uses the common integer-valued affine mass
mu(b)=sum |b_i|/2; see `docs/COMMON_DESCENT.md`. At mass two, only the 15
disjoint-edge tests can fail. Higher masses have not been eliminated, and the
intersection size is not yet known. No additional stratum is excluded.

**Index-one geometric restrictions, 9 November 2026 [P].**
`docs/INDEX_ONE_GEOMETRY.md` records the general facet-generation obstruction,
its consequence that no facet can contain four independent contacts in an
index-one candidate below 5/6, and the 15 strict separation inequalities for
midpoints of disjoint edges of its equilateral simplex. These are necessary
conditions, not a new determinant bound. The remaining count stays **17**.

**Facet-layer obstruction, 8 November 2026 [P].** If an admissible lattice has
sigma.Lambda=2Z for a sign vector sigma, the central section of 2C4 has volume
20/3 and layer spacing 1, giving **det Lambda >= 5/6** by three-dimensional
Minkowski. A strictly positive unit-shell cyclic generator forces this layer
structure. This excludes strata **12, 13, 16, 18, 19**, without enumeration.
Full proof, including the section-volume calculation: `docs/FACET_LAYERS.md`.
Combined with the reductions below, **22 of 39 strata are excluded; 17 remain**:
**0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 25, 30**.
The possible indices are **{1,2,3,4,5,6,8,9}**. Stratum 11 remains. These are
theoretical exclusions; existing search code and its certification status are
unchanged.

**Further theoretical reduction, 8 November 2026 [P].** The explicit residue
coupling in strata **28** and **31** gives determinant lower bounds **9/8** and
**10/9** (sharpened from 9/10, BLOCK_COUPLING §3, 23 Nov), respectively. These exceed D*, so both strata are excluded. The proofs
use forced-contact sign compatibility and two planar row-width inequalities;
no new enumeration or numerical optimization is needed. See
`docs/BLOCK_COUPLING.md`. Together with the next paragraph, **17 of 39 strata
are excluded, leaving 22**, with indices in **{1,2,3,4,5,6,7,8,9}**. Stratum 11
remains. The existing support-reduction checker covers the earlier 15 exclusions
only; the two new exclusions are proved directly in the note.

**Update, 8 November 2026 — forced-support reduction [P+C].** Equality in the
triangle inequality for forced unit-shell contacts forces selected frame rows
to have disjoint supports. Block determinant bounds exclude strata **20, 21,
22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38** before Stage A, leaving
**24** strata (including 11). All indices 12, 16, 18 are excluded. Proof and
limitations: `docs/THEORY_REVIEW.md` §§2–3. Exact integer/rational checker:
`python3 verify/verify_support_reduction.py` (PASS). The search code has not yet
been changed to apply these exclusions.

**Certification qualification, 8 November 2026.** Existing floating LP/hull
branch rejections do not yet carry exact certificates or proved numerical error
bounds; rechecking surviving leaves does not establish completeness. Read
`docs/THEORY_REVIEW.md` §4 before treating Stage A/B enumeration outputs as a
global proof certificate. This does not retract the separately checked exact
candidate identities, strata regeneration, or covector certificate.

Notation: `Λ` critical, `X` a max-det frame, `Γ`, `p`, `F` as in §0, and
`S` = set of **all** minimal vectors of Λ in frame coordinates (one per ± pair).

**Lemma A.1 (hull closure) [P].** Let `P = conv(±S)`. Then
(a) `Γ ∩ int P = {0}`; (b) every nonzero point of `Γ ∩ P` lies in `±S`.

*Proof.* `F` is convex with `F = 2` on `±S`, so `F ≤ 2` on `P`.
(b) For `c ∈ Γ∩P`, `c≠0`: admissibility gives `F(c) ≥ 2`, so `F(c) = 2`, i.e. `c` is minimal.
(a) Let `c ∈ int P`, `c ≠ 0`. If `F(c) ≥ 2` then `F(c) = 2`; for small `ε>0`, `(1+ε)c ∈ P` but
`F((1+ε)c) = 2(1+ε) > 2`, contradicting `F ≤ 2` on `P`. So `F(c) < 2`, contradicting admissibility. ∎

**Corollary A.2 (volume) [P].** `vol(P) ≤ 16/p`. *(Minkowski for Γ, `det Γ = 1/p`, applied to (a).)*

**Consequences used by Stage A.** (A1) `S ⊇ {c ∈ Γ : ‖c‖₁ = 1}` (such `c` has `F(c) ≤ 2`); (A2) quadruple dets ≤ 1 (Thm 6.1); (A3) Lemma A.1; (A4) Cor A.2; (A5) `10 ≤ |S| ≤ 20` (Thm 5.1, Miller). (A2),(A3a),(A4) and `|S| ≤ 20` are hereditary; (A3b) is a forcing rule. Candidate points: `S ⊆ Γ∩[−1,1]⁴∩{‖c‖₁ ≥ 1}` (stored per stratum in `data/strata.json`).

**Theorem B.1 (critical-value reduction) [P].** Let `s_c ∈ {−1,0,1}⁴` be the exact sign vector of `cX` for `c ∈ S` (the *face datum*), and `A` the affine space of matrices `Y` with
`Σⱼ s_cj (cY)ⱼ = 2` and `(cY)ⱼ = 0` whenever `s_cj = 0` (all `c ∈ S`). Then
(i) `X ∈ A`, `dim A ≤ 6`; (ii) `X` is a critical point of `det|_A`; (iii) hence `p·D_pack = |det X|` is the
absolute value of a **critical value** of the polynomial `det|_A`.

*Proof.* For `Y ∈ A` close to `X`, nonzero coordinates of `cY` keep their signs and zero ones stay zero, so
`‖cY‖₁ = Σ s_cj(cY)ⱼ = 2` for `c ∈ S`; non-contacts keep a uniform gap above 2 (THEORY Lemma 5.0).
So `ΓY` is admissible and `|det Y|/p ≥ D_pack = |det X|/p`: `X` is a local minimum of `|det|` on `A`,
and `det X ≠ 0`, giving (ii). All directions of `A` are two-sided feasible, so the argument of Thm 5.1 gives
`(dir A) ∩ X·Sym₄ = 0`, i.e. `dim A ≤ 6`. ∎

**Corollary B.2 [P].** Theorem Z follows if, for every stratum `Γ`, every `S` passing (A1)–(A5), and every
face datum whose system is consistent with `dim A ≤ 6` and whose strict sign conditions are feasible,
no critical value `v` of `det|_A` satisfies `2p/3 ≤ |v| < p·D*`, and `|v| = p·D*` occurs only for
the data of `Λ_ζ`. *(Lower cut `2p/3` from Cor 1.4.)* **The certificate per leaf is a univariate polynomial
(elimination of the critical-value variable) with no real root in the band — no need to locate critical
points, verify cells, or test admissibility, except for leaves with roots in the band.**

**Lemma B.3 (covector column pre-filter) [P].** Let `X` be nonsingular with face datum `(s_c)_{c∈S}` and let
`Yⱼ` be the j-th column of `X`. Then each column `(s_cj)_{c∈S}` is the covector `(sign(c·Yⱼ))_{c∈S}` of the
central arrangement `{c^⊥ : c ∈ S}` in ℝ⁴ at a point `Yⱼ ≠ 0`. Hence a B1 node (decided contacts `D`) with a
partial column that is not the restriction to `D` of a covector realised by a nonzero vector has no
descendant cell containing a nonsingular `X`, and can be discarded without an LP; Cor B.2 only concerns
cells containing a critical (so nonsingular) `X`. The test commutes with the orbit reduction of B1.
*Proof.* `(cX)ⱼ = c·Yⱼ`, so `s_cj = sign(c·Yⱼ)` by the definition of the face datum, and `det X ≠ 0` gives
`Yⱼ ≠ 0`. An ambient element `g = (π, ε)` fixing the decided sign vectors maps column `k` of the partial
matrix to `ε_k` times column `π(k)`, and the covector set is closed under negation. ∎

**Covector certificate [P+C]** (`cp4.covectors.certified_covectors`). The float LP list of covectors is
accepted only if every listed cell contains an exact rational point (exact sign check), every zero set is a
flat (exact ranks), and for every flat `F` the number of listed covectors with zero set exactly `F` equals
`r_F = Σ_{G ⊇ F} |μ(F,G)|`, the number of regions of the arrangement restricted to `⋂_{i∈F} c_i^⊥`
(Zaslavsky 1975 [Cite]). Distinct genuine covectors with the right count on every flat are all of them.
ζ's S: 117 flats (by rank 1, 15, 55, 45, 1), **1 705 faces, 372 topes**, 13 s (gate G8,
`scripts/check_covectors_zeta.py`).


**Theorem B.1′ (supporting facets) [P]** (13 Nov 2026). Let `X` be a critical frame with contact set `S` and face
datum `(s_c)`. Fix any `T ⊆ S` (in B1: the four frame vectors) and keep `T` on its exact faces. For `c ∈ S∖T`
choose any **supporting facet** `σ_c ∈ {±1}⁴`, i.e. `σ_cj = s_cj` whenever `s_cj ≠ 0` (free where `(cX)_j = 0`).
Let `A′` be cut out by the equations of Theorem B.1 for `c ∈ T` and by `σ_c·(cY) = 2` for `c ∈ S∖T`. Then `X ∈ A′`,
`X` is a local minimum of `|det|` on `A′`, and (ii), (iii) of B.1, Cor B.2 and `dim A′ ≤ 6` hold with `A′` in
place of `A`.
*Proof.* For `Y ∈ A′` near `X`: `c ∈ T` as in B.1; `c ∈ S∖T`: `‖cY‖₁ ≥ σ_c·(cY) = 2` (Hölder, `‖σ_c‖_∞ = 1`);
the non-contacts by THEORY Lemma 5.0. So `ΓY` is admissible for all `Y ∈ A′` near `X`, in both directions of
every line; the rest is the proof of B.1 and THEORY Thm 5.1 (which is already stated for every choice of
supporting facets). ∎
*Use.* Non-frame contacts need only the 16 facets, never the 64 lower-dimensional faces with zero coordinates.
That was the dominant cost of B1: on ζ's S the facet-only pass is complete in 14 304 nodes (frame symmetry) while
the full one was not, at ≥ 1.7·10⁶. The leaf families have one equation per non-frame contact (zero equations
only for frame rows), so they can be larger than the B.1 families, but `dim ≤ 6` still holds.

**Lemma B.4 (half-open facet cells) [P].** For a contact `c` and any `ρ ∈ {±1}⁴` (the *tie side*), the 16 cells
`H_ρ(σ) = {Y : σ·(cY) = 2; σ_j(cY)_j ≥ 0 if σ_j = ρ_j, σ_j(cY)_j > 0 if σ_j ≠ ρ_j}`, `σ ∈ {±1}⁴`, partition
`{Y : ‖cY‖₁ = 2}`. `Y` lies in the cell with `σ_j = sign((cY)_j)`, and `ρ_j` where `(cY)_j = 0`; that `σ` is a
supporting facet of `cY`. Hence B1 may branch each non-frame contact over the 16 cells with any `ρ`, chosen
afresh at each node, and every critical `X` reaches exactly one leaf. That leaf's affine space is an `A′` of
Theorem B.1′.
* *Symmetry.* Below the frame no orbit reduction is applied (trivial group), so no compatibility of `ρ` with the
  ambient group is needed; the frame rows keep the exact faces, the stabiliser chain and the frame-symmetry
  isomorph rejection unchanged.
* *Pre-filter.* Lemma B.3 extends: a decided entry `σ_j = ρ_j` allows the true sign `σ_j` **or 0**
  (`ColumnFilter.allowed(..., zero_ok)`).
* *Choice of ρ* (efficiency only): `ρ_j = +1` iff `(cY)_j > 0` is possible on the node's cell (covector filter,
  else two closure LPs). This avoids spurious cells pinned to `(cY)_j = 0`. With a fixed `ρ` (frame-derived), or
  with closed cells and no tie rule, the trees are 2–20× (fixed `ρ`) and up to 10²–10⁴× (closed, duplicated
  boundaries, heavy tails) larger (scratchpad Knuth, DEAD_ENDS B18).
* *Determine-then-check.* At rank 16, decided non-frame contacts are checked against their half-open cells, and
  an undecided one only needs `‖cX‖₁ = 2` exactly.

**Lemma B.5 (ball rows) [P].** At a critical `X`, `‖cX‖₁ = 2` for every `c ∈ S`. So the rows
`−2 ≤ τ·(cY) ≤ 2` (`τ ∈ {1}×{±1}³`), i.e. `‖cY‖₁ ≤ 2`, may be added for **every** `c ∈ S` to every LP of B1
(decided or not) without losing `X`. *Not* DEAD_ENDS B14 (look-ahead LPs per undecided contact) or B12 (the same
inequality as a Stage-A prune, inert there). Inside the B1 LPs it is the convex half of the undecided contacts'
`F = 2`. Measured, B1 (Knuth, 400 probes): 2–20× fewer nodes at 1.4–2× the LP cost.

**Lemma B.6 (eutaxy leaf prune) [P]** (13 Nov 2026). Let `X` be a critical frame lying in a B1 leaf: contacts
`v_q = qX`, supporting facets `σ_q`, and a cell `P`. The cell is a polyhedron given by the leaf's equations and its
sign rows.
* By THEORY Thm 5.2 (any supporting facets) there are `λ ≥ 0` with `Σλ_q = 2` and `Σ_q λ_q σ_qᵀ v_q = I`.
* Put `Z_q = λ_q X`. Then each `Z_q` lies in the cone over `P`: `r·Z_q = b λ_q` for every equation `(r, b)`,
  `g·Z_q ≥ 0` for every sign row `g`, and `|Z_q| ≤ 2λ_q`.
* Also `Σ_q σ_qᵀ (q Z_q) = I`.
* So if this LP in `(λ, Z)` is infeasible, the leaf contains no critical frame. It is an RLT relaxation of the
  bilinear eutaxy system.
* *Implementation.* `faces.eutaxy_residual` minimises the max-norm residual of the identity. A leaf is dropped iff
  the residual is > 10⁻⁷ (`enumerate_face_data(..., eutaxy=True)`). This is a float prune, like the other B1 LPs,
  and needs a certificate later.
* *Measured:*
  * set #1468 of stratum 11 (|S| = 10, |G_S| = 24): 389 of 400 sampled leaves dropped, with residuals clearly
    positive (5 % quantile 0.033, median 0.23);
  * ζ's S: 5 of 15 leaves dropped, and both ζ leaves have residual 0.
* *Not useful at internal nodes.* With undecided contacts relaxed (`T_q` with `T_jj ≥ |(qZ_q)_j|`, `ΣT_jj = 2λ_q`,
  `|T_ij| ≤ T_jj`) it killed 2–3 of ~300 nodes (DEAD_ENDS B19).
* *X-free corollary* (weak, ~5 %): for every column `j`, `0 ∈ conv{(σ_{q,i}σ_{q,j})_{i≠j}}`.

**Lemma B.6′ (two-sided eutaxy) [P]** (27 Nov 2026).
* In Lemma B.6 the identity reads `M(λ)·X = I` with `M(λ) = Σ_q λ_q σ_qᵀ q`.
* Square matrices satisfy `M X = I ⟹ X M = I`, so also `Σ_q (Z_q σ_qᵀ) q = I`. In the variables `Z_q = λ_q X` this
  is a different linear system, and adding it to the RLT LP is sound.
* `faces.eutaxy_residual(..., two_sided=True)`; `faces.leaf_cell` rebuilds a leaf's cell from its `signs`/`rho`.
* *Measured* on the leaves that survived the one-sided prune in a local run of set #1468 (|S| = 10, 117 925 nodes,
  1 161 leaves):
  * it drops **1 129 (97 %)**, including 1 119 of the 1 151 leaves of dim 4–6;
  * the residuals have a clean gap (none in (10⁻⁹, 10⁻⁴));
  * adding an explicit `X` with `ΣZ_q = 2X` and McCormick envelopes drops nothing more.
* On ζ's S both ζ leaves have residual 0.
* It runs as a pre-filter in `stageB2_stratum.py` (status `eutaxy2`), so it applies to the existing B1 checkpoints
  without rerunning B1.
* If set #1468 is representative, the 589 725 leaves of dim 4–6 shrink to ≈ 2·10⁴. This is one set only; to be
  measured on the cluster.

**B2 sign convention.** The window concerns `|det X|`, and `det` may be negative on a leaf family (ζ's two leaves
on its own S have `det = ±4D*`). So the B2 driver tests the real roots of `R(D)` **and** of `R(−D)`.
`cp4.critical.roots_in_window` checks `R(D)` only, which is correct for G5 (ζ's own orientation).

**B2 for positive-dimensional critical sets [P].** The complex critical locus of `f = det` on a leaf family has
finitely many irreducible components, and `f` is constant on each (its differential vanishes there). So the
critical values form a finite set, and the elimination ideal `(∇f, D − f) ∩ ℚ[D]` is nonzero. Its generator
vanishes at every critical value, real or complex. `cp4.critical.critical_value_polynomial_any` computes it with a
lex Gröbner basis when the ideal is not zero-dimensional. The earlier code raised an error there, which would have
left such leaves undecided. These values are algebraic numbers.

**Equality classification at a leaf [P+C].** A root equal to `p·D*` gives the lower bound, but uniqueness needs the
whole fibre. `cp4.critical.fibre_point_count` counts the complex critical points over an irreducible factor. If the
count equals the factor's degree, there is exactly one critical point over each root, in particular over `p·D*`.
For ζ's two leaves on its own S (dim 3, cubic factor) the count is 3, so the only critical point at `4D*` in each
family is ζ's frame (gate G5S). Stratum-wide equality classification needs this for every leaf that reports
`zeta` (`stageB2_stratum.py` records it as `zeta_fibre`), plus the certificates below.

**Certificate status of the search (audit of 23 November 2026).** The following accept/reject decisions are float
prunes, not yet exact certificates:
* Stage A: hull classification (A3), volume (A4) and the quadruple-determinant screen (A2; exact recheck only of
  the outputs);
* B1: the strict-slack LPs, ball rows and the eutaxy leaf LP.

`verify_contact_set` re-verifies only (A1), (A2) and (A5) of the output sets. The `verify/test_regression.py` it used
to cite does not exist; the docstring is corrected. The covector pre-filter (Lemma B.3) is already certified exactly.

Implementation: `enumerate_face_data` / `estimate_face_data(..., supporting=True, ball=True)` (static order, frame
first); witness gate G6s (`scripts/stageB_witness_supporting.py`: ζ, and D4 with the frame (e₁±e₂, e₃±e₄), whose
non-frame contacts have 28 zero coordinates); complete run on ζ's S, gate G6S. Defaults are unchanged: the
facet-only frame-symmetry pass reproduces 14 304 nodes and the same LP-dead, filter-dead and symmetry-dead counts.
---

## §4 Computations already done, with their exact outcomes

| computation | outcome | script / data |
|---|---|---|
| audit checker | PASS (all items of §1, 54 clean superlattices, test-set counts 1156/182/196/65/29/16) | `verify/verify_audit.py` |
| strata | 39 orbits, 1040 superlattices, p ∈ {1..10,12,16,18}; candidate pools 40–220, forced points 4–20 | `data/strata.json` |
| ζ's stratum | stratum **11** (p=4, orbit 16, |stab| 24, 68 candidates, 4 forced) | `data/zeta.json` |
| Stage A, stratum 0 (p=1) | **exactly 3** contact sets, all of size 10 = the A₄ configuration in its 3 frame embeddings; 54 726 nodes, 13 s | `results/stageA_0.json` |
| Stage A, stratum 11 | still running at handover: ≥ 9 500 contact sets after 1.46 M nodes (~25 min, ~1 000 nodes/s); kills: det 82 %, interior 4 %, excluded-forced 5 %, volume 0 — **(A1)–(A5) leave ~10⁴ sets per mid-size stratum** (PLAN §2). Output file written only at the end; G4 (ζ's S present) checked by `verify/run_all.py` once it exists | `results/stageA_11.log/.json` |
| Stage B1 witness, ζ's S | ζ's face datum (all 15 contacts interior to facets) survives every prune when added contact by contact; allowed-sign counts 80,80,80,35,53,53,80,53,35,35,35,12,2,6,4 | `scripts/stageB_witness_zeta.py` |
| Stage B1 full, ζ's S | 1 500 s: 7 596 nodes, 0 leaves, incomplete; per-depth nodes 1,1,1,8,17,54,45,2455,1721,1550,891,514,274,64 — **every branch explored so far dies at depth 14**; ~5 nodes/s. 6 h rerun launched at handover | `results/stageB_faces_zeta*.log/.pkl` |
| Stage B2, ζ's face datum | dim A = 3; eliminant `(D−6)(D³+62D²+8D+200)(64D³−1920D²+13584D−26011)`, sympy grevlex+FGLM, 21 s; the last factor has the root `4·D*` (= `p·D*`, p = 4); no other root in `[8/3, 4D*)` — the leaf certificate of Cor B.2 works as designed | `scripts/stageB_critical_zeta.py`, `src/cp4/critical.py` |
| catalog `results.csv` (2169 searched lattices) | 26 distinct density values; **all 25 non-trivial ones have ζ's exact contact set** (stratum 11, 15 pairs); several are points of ζ's own family (z ≈ 0.5037, 0.548, 0.6254, 2/3). It is the output of the earlier ternary-configuration search, **not** an independent catalog of local optima. | `data/catalog_local_optima.json` |
| PLAN §2 option 4(a) ("A6", frame-facet LP) | kills **0** of 200 Stage-A sets (stratum 0, complete) and **0** of 931 (stratum 11, 30 000 nodes); sampled sets keep 187–270 of 330 facet patterns, ζ's S keeps 295 ⇒ fails the decision rule (DEAD_ENDS B12) | `scripts/probe_A6_frame_facets.py` |
| merged search prototype (PLAN §4, frame signs first) | G7a: ζ's labels survive every prune (15 in / 53 out, leaf dim A = 3, rank 13). Knuth estimate, 200 probes: stratum 0 ≈ 5.3·10⁷ nodes (median 3.4·10⁶), stratum 11 ≈ 4.2·10⁸ (median 1.8·10⁷); ~240 nodes/s ⇒ infeasible as designed (DEAD_ENDS B13) | `src/cp4/merged.py`, `scripts/merged_run.py --estimate`, `results/merged_{0,11}_estimate.json` |
| LP backend for float prunes | highspy and scipy give **identical verdicts on 3 011** LPs recorded from B1 walks on ζ's S; 0.66 vs 2.06 ms/LP | `src/cp4/lp.py`, `scripts/check_lp_backend.py` |
| Stage B1 on ζ's S, Knuth estimates (300 probes) | facet-only: 3.5·10⁴ (static) / 1.1·10⁴ (dynamic) nodes; full: 5.6·10⁵ (static, ~35 LPs/node) / 6.2·10⁵ (dynamic, ~116 LPs/node) | `results/stageB_faces_zeta_estimate.json` |
| **Stage B1 facet-only pass on ζ's S (G6f)** | **complete**: 65 148 nodes, 1 404 s, 6 leaves, all dim A = 3; **ζ's face datum is among them**; an interrupted + resumed run gives the identical leaf set. Facet-only is a validation pass, not complete for the proof (zero coordinates excluded) | `scripts/stageB_faces_zeta.py --facet-only --static --determine`, `results/stageB_faces_zeta_facet.{pkl,log}` |
| Facet-class layer prune inside B1 (ζ's S) | facet-only 65 148 → 64 094 nodes (−1.6 %), same 6 leaves; full static tree: same 25 depth-3 subtrees in 90 708 vs 90 819 nodes over 900 s; 0 of 46 + 6 known leaves killed — inert (DEAD_ENDS B16) | `scripts/measure_layer_prune.py`, `results/layer_prune_zeta.json` |
| B1 frame symmetry (ζ's S, stratum 0) | facet-only exact: 14 304 vs 82 069 nodes, leaves agree up to G_S×AMB, ζ found; Knuth (full): ζ 3.5·10⁶ → 3.8·10⁵, star-A4 1.8·10⁶ → 3.7·10⁴ | `scripts/check_frame_symmetry.py`, `results/frame_symmetry_*.json` |
| Structural verifiers | `verify_support_reduction.py` (15 strata), `verify_structural_exclusions.py` (BLOCK_COUPLING, FACET_LAYERS: 7 strata), `verify_coordinate_sections.py` (strata 6, 7, 25): all PASS, exact | `verify/` |
| Stage B1 full run on ζ's S (G6) | **superseded by G6S** (supporting facets, complete in 55 613 nodes; Thm B.1′). Original note: **incomplete; to be finished on the cluster** (`scripts/slurm_stageB_zeta.sbatch`, resumes from the committed checkpoint `results/stageB_faces_zeta.pkl`). Run here 16 Oct 2026 (`--static --determine --prefilter --resume`, ≈ 100–120 nodes/s): ≈ 1.73 M nodes in two long legs (2 h 10 min, 2 h 9 min), **46 leaves, ζ's face datum among them**; 288 of the **1 633 depth-3 subtrees** finished, all in the first depth-1 branch (contact 0 in a facet, 381 subtrees); every rank-16 read-off dead. The session container is reclaimed a few minutes after the session goes idle, so later legs (≈ 5 min) could not finish subtree 289 (> 50 000 nodes); local resumption stopped. **The Knuth estimate (5.6·10⁵) is ≥ 3× too low** (heavy tail: probe maxima 10⁷–10⁸). Per-branch Knuth (150 probes; contact 0 = facet / 1 zero / 2 zeros / 3 zeros): 1.1·10⁶ / 9.1·10⁴ / 1.0·10⁵ / 6.6·10³; the first branch dominates and already exceeds its estimate. Remaining work, roughly 1–3 M nodes (3–8 h single-core), is a guess | `scripts/knuth_G6_by_branch.py`, `scripts/stageB_faces_zeta.py`, `scripts/slurm_stageB_zeta.sbatch`, `results/stageB_faces_zeta_full.log` |
| Column-wise ("covector") B1 on ζ's S, cost | arrangement `{c^⊥}`: 1 705 covectors, N = 852 classes mod ±, T = 186 topes (ζ's columns among them); partial LP never prunes (1 000/1 000 at levels 1–3) ⇒ C(N+3,4) = 2.2·10¹⁰ leaf LPs (5.2·10⁷ facet-only), ~10²–10³× row-wise B1 (DEAD_ENDS B15) | `scripts/estimate_covector_B1.py`, `results/covector_B1_estimate.json` |
| Covector pre-filter in row-wise B1 (ζ's S, static order) | facet-only complete pass **319 s vs 1 420 s** (4.5×), identical tree (65 148 nodes) and 6 leaves, 213 807 vs 1 030 938 LPs; full run **93 vs 9.6 nodes/s** (9.7×) over 600 s; LP-subsumed: 0 of 20 031 rejected candidates LP-feasible | `scripts/measure_covector_prefilter.py`, `results/covector_prefilter_*.{json,log}` |
| **Covector pre-filter built into B1** (`enumerate_face_data(prefilter=True)`, Lemma B.3 + certificate) | validated against the search without it on ζ's S: facet-only complete pass through the real code path **337 s vs 1 404 s**, identical per-depth counts (65 148 nodes) and **identical leaf set** (6 leaves, ζ hit); static full order, first 2 000 nodes: identical tree, 33 s vs 209 s (incl. the 13 s certificate); dynamic order, first 1 000 nodes: identical tree, no speed-up (closure LPs dominate). In all three, LP-dead without the filter = LP-dead with it + filter rejections **exactly** (965 791 = 148 660 + 817 131; 150 015 = 11 395 + 138 620; 5 953 = 2 392 + 3 561) | `scripts/compare_prefilter_zeta.py`, `results/covector_prefilter_validation.{json,log}`, `results/stageB_faces_zeta_facet_prefilter.{pkl,log}` |
| **Stage B1 supporting-facet run on ζ's S (G6S)** (Thm B.1′, Lemmas B.4–B.5; `--static --determine --prefilter --frame-symmetry --supporting --ball`) | **complete: 55 613 nodes, 2 254 s** (one core, loaded machine; before the float-row cache), **15 leaves** (dim 0: 3, 1: 5, 2: 5, 3: 2), **ζ's datum among them** (leaves 4, 6). The original full B1 (G6) was still incomplete at 1.73·10⁶ nodes. The facet-only leaf (ζ's datum) is among the leaves, as it must be (a strict cell lies inside its half-open cell) | `results/stageB_faces_zeta_supporting_ball.{pkl,log}` |
| Supporting-facet B1, witnesses (G6s) | ζ (all facets) and D4 with frame (e₁±e₂, e₃±e₄) (16 contacts, **28 zero coordinates** on non-frame contacts) keep their own half-open path through the real branching code, with and without ball rows and the covector pre-filter; D4's leaf is dim 0 and equals X exactly | `scripts/stageB_witness_supporting.py` |
| Stratum-11 B1 cost, supporting + ball (Knuth through `estimate_face_data`, 150 probes, 24 random sets of the 1 469 frame-swap Stage-A sets) | per-set means 7.6·10⁴ – 4.0·10⁶ nodes (mean 7.4·10⁵, heavy tails); ⇒ ≈ 1.1·10⁹ nodes for the stratum, i.e. **~6·10³ CPU-h** at ~50 nodes/s. An LP-free contact order (fewest filter-allowed facets first) cuts 1.15–3.6× more (4 sets, 120 probes) | scratchpad `knuth11s.py`, `order_test.py` (prototype sets; Stage-A integration pending) |
| **Stage A, stratum 11, with the frame-swap rule (A6) (G4)** | `scripts/stageA_run.py 11` (`cp4.frameswap` + `enumerate_contact_sets(swap=...)`): **1 469 sets in 102 s**, 168 523 nodes, 38 root exclusions, 19 349 quadruple-rule cuts; identical to the scratchpad prototype; every set re-verified exactly; ζ's S = set #200. `verify_frame_swap.py` checks the root exclusions against its own classification in all 13 remaining strata | `results/stageA_11.json` |
| **Stratum pipeline on ζ's set (G6Z, G5S)** | `stageB_stratum.py 11 --only 200` (supporting + ball + pre-filter + frame symmetry + determine + eutaxy leaf prune, static order): **complete, 51 396 nodes, 9 leaves** (dim 1: 3, 2: 4, 3: 2), ζ found. `stageB2_stratum.py 11`: 7 leaves clear, 2 at exactly p·D* (ζ, both orientations), **0 roots in [8/3, 4D*)**. The same holds on the 15 G6S leaves without the eutaxy prune (10 clear, 3 above, 2 ζ). So on ζ's own contact set ζ is the only critical lattice with det ≤ D* — modulo the float LP prunes of B1 (not yet certified) | `results/stageB_11/set_00200.pkl`, `results/stageB2_11.json`, `results/stageB2_zeta_G6S.json` |
| Stratum-11 B1 cost, second Knuth sample (static, eutaxy; the same 24 sets, 150 probes) | mean of the per-set means 6.1·10⁵ nodes (median 4.4·10⁵, max 2.0·10⁶), consistent with the first sample (7.4·10⁵) ⇒ ≈ 0.9–1.1·10⁹ nodes for the stratum; at 40–70 nodes/s ≈ 4–7·10³ CPU-h | scratchpad `knuth11e.py` |
| Leaf counts of small contact sets | set #1468 (\|S\| = 10, \|G_S\| = 24): 10 698 distinct leaf families (dim 3–6) after 36 k nodes without the eutaxy prune; with it ~3 % remain (Lemma B.6) | `scripts/stageB_stratum.py --no-eutaxy` (smoke test) |
| Strict-slack tolerance of the B1 LPs (ζ's S, supporting + ball + eutaxy, static) | Along the run, 42 % of the accepted child cells (1 138 of 2 718) have max slack t < 10⁻⁷ and **none has 10⁻⁷ ≤ t < 10⁻⁵**. They are degenerate cells, almost surely empty in exact arithmetic, kept by float noise around the default threshold 10⁻⁹; 6.6 % of the verdicts flip when redundant rows are added. These cells are why the node counts of G6S (55 613) and G6Z (51 396) differ. With threshold 10⁻⁶ the run is **complete in 24 610 nodes (2.1× fewer) with the same 9 leaves (count and dimensions), ζ found**. `stageB_stratum.py --slack-tol` (recorded in the checkpoints) — the default stays 10⁻⁹; switching is the owner's call. Rigorous route: decide borderline cells (10⁻⁹ < t < 10⁻⁵) by an exact LP | scratchpad `ballcmp.py`, `tol_run.py` |
| **Stage B1, all of stratum 11 (Pavlo's cluster, November 2026)** | `stageB_stratum.py 11` (supporting + ball + pre-filter + frame symmetry + determine + eutaxy, static, slack 10⁻⁹): **all 1 469 sets complete**, 989 216 806 nodes, 10 767 566 CPU-s (≈ 3 000 CPU-h). **637 555 leaves**: dim 0: 78, 1: 547, 2: 6 029, 3: 41 176, 4: 146 743, 5: 253 868, 6: 189 114. ζ's set #200 has ζ's datum at leaves 4 and 6. Float prunes not yet certified | `results/stageB_11_summary_cluster.json` (the cluster's `--summary`; the local `stageB_11_summary.json` is rewritten by gate G6Z); the per-set checkpoints stay on the cluster |
| B2 on ζ's G6S leaves with equality fibres (G5S) | 10 clear, 3 above, 2 at p·D*; in both ζ leaves the cubic factor has exactly 3 complex critical points over its 3 roots, so ζ's frame is the only critical point at 4D* in each family | `results/stageB2_zeta_G6S.json` |
| **Stage C, stratum 11, on the B2-flagged leaves (December 2026)** [Num] | `scripts/stageC_stratum.py 11` (`cp4.stagec`) on the 92 leaves that the first cluster B2 run (1 434 of 1 469 sets) flags: 84 `window` (a critical value of \|det\| in [8/3, 4D*)) and 8 `zeta` (value 4D*). **Every window leaf is closed**: 66 by the cell cover (bisection in t; a box closes if it misses the cell, if an interval ∂f/∂tᵢ excludes 0, if interval \|f\| avoids the window, or if one Γ-vector c ∉ S has max ‖cX‖₁ ≤ 2 on box ∩ cell), 2 by a larger cover (806/240, 1257/9189: 2·10⁵ and 1.4·10⁵ boxes, ≈ 1 h each), 12 by the fibres V(∇f, f − v) at rational v, 4 by their critical points (all outside the half-open cell). **Equality:** in ζ's set 200 (leaves 4, 6) the only critical point at ±4D* is admissible with contacts exactly S (ζ); in sets 201–203 the single point at 4D* is the same lattice with 15 contacts ⊋ S. So no critical lattice in the window survives among the flagged leaves. [Num]: float LPs, mpmath interval arithmetic and 60-digit points; not an exact certificate. Not covered: the 35 B2 sets unfinished on the cluster (resubmission with the capped child, PR #15) and the 8 613 `pending` leaves of dim 4–6 (msolve). Gate G10 (set 200; perturbed frames rejected) | `results/stageC_11.{json,log}`, `results/stageB2_11.json` (cluster merge) |
| **B2 resubmission, stratum 11 (16 Dec 2026)** | With the capped child (PR #15) **all 1 469 sets are done**: eutaxy2 621 844, clear 3 361, pending (dim 4–6) 12 048, **deferred 100** (dim 3; 3 GB / 30 min cap), above 74, below 4, zeta 8, **window 116** (32 new: 30 in set 832, 2 in set 1450) | `results/stageB2_11.json` |
| **Stage C on the window leaves of the complete B2 run** [Num] | the 32 new window leaves: all closed (29 by the cell cover, 3 by their critical points). **Total: 124 flagged leaves (116 window, 8 zeta): 122 closed, 2 = ζ (set 200)**; no survivor | `results/stageC_11.{json,log}` |
| **B2 msolve backend (17 Dec 2026)** [Num] | `cp4.msolve_backend` (`msolve -e d`, elimination over Q, multi-modular: correct with high probability, no certificate) + certified real-root isolation by Arb (`python-flint`, replaces sympy's `intervals(eps=1e-40)`, which took up to 3 min on one degree-23 factor). Gate G11: the eliminants equal sympy's on all 9 leaves of ζ's set 200 and the B2 verdicts agree (7 clear, 2 ζ); on 24 random dim-1–3 leaves of 6 sets the factor sets are identical (12 more skipped: sympy > 2 min). Pending leaves of set 1468: 202 in 9 min (2.7 s/leaf), **92 window**, 110 clear — the eliminant flags about half, so Stage C carries the dim-4–6 work. pending leaves go through `stageB2_stratum.py --msolve` (`slurm_stageB2m_stratum.sbatch`), then Stage C | gate G11 |
| **Stage C cover on pending dim-4–6 leaves, sample (17 Dec 2026)** [Num] | set 1468: 9/9 closed by cover(20000) in 2–5 s (1–19 boxes); sets 217, 233: 10/12 closed in 4–176 s, 2 (217/786, 217/2524) open after cover(20000)+cover(100000) under time caps (oversubscribed CPU) | scratchpad |
| **Stage A, remaining strata, frame-swap rule on (17 Dec 2026)** [Num] (float prunes) | contact sets mod stabiliser: **1: 605, 2: 88, 3: 4, 4: 3 807, 5: 581, 8: 1 700, 9: 2 159, 10: 1 320, 14: 16 572**; 15: > 64 000 after 2.4·10⁶ nodes (40-min cap; rerun uncapped); 17: running. Knuth B1 estimates (cluster options, 4–6 random sets × 80 probes; the same sampler gives 1.7·10⁹ nodes for stratum 11 against the actual 9.9·10⁸): total nodes 1: 2.4·10⁷, 2: 1.7·10⁷, 3: 8·10⁴, 4: 3.1·10⁸, 5: 2.6·10⁸, 8: 7.9·10⁷, 9: 1.6·10⁸, 10: 9.3·10⁷, **14: 9.6·10⁹**; at the cluster's 0.011 s/node: ≈ 2 900 CPU-h for strata 1–5, 8–10 together, ≈ 29 000 CPU-h for 14 | `results/stageA_<sid>.json` |
| Common test set at index one | J = 45 pairs over all 125 spanning trees: 10 edges + **35 inequalities** (COMMON_DESCENT §4) | `verify/verify_common_descent.py` (G9) |
| Stratum 31 bound | 9/10 strengthened to **10/9** (BLOCK_COUPLING §3) | — |

## §5 Numerical evidence (never cite as proof)

* [Num] Stratum p = 1 (A₄): best determinant found ≈ 0.8363 (+3.5 % over D*), 263 restarts with exact shortest-vector checks; other local values 0.8674, 0.9075 seen.
* [Num] Slicing is tight at Λ_ζ: `Δ₃(K∩ŵ^⊥)/‖w‖ = 0.808220001` for `w = (−1,0,0,1)B*`.
* [Num] Cohn–Elkies grid LP (degree 5): ≈ 0.984 (octahedron, truth 18/19) and ≈ 0.913 (C₄) — not rigorous, not sharp.
* [Num] No numerical search to date has found an admissible lattice with det < D*.
