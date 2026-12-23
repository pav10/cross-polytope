# Proof map of Theorem Z — what a human proof-read must cover (22 Dec 2026)

**Purpose.** Every exact computation in the proof now has an independently checked certificate or two
implementations (STATUS, top). What is left is to read the hand-written proofs ([P]) on which the
computations stand, and to write the paper. This file lists those proofs: the chain of FINAL_CELLS, each
hand-proved link with its document and section, what has already been reviewed, and a reading order ranked by
risk. It contains no new mathematics.

Tags as in STATUS: [P] hand proof; [P+C] hand proof plus an exact computation; [Cite] literature; [C] a
computation alone.

## 1. The chain (FINAL_CELLS §1 → §2)

| Step | Statement used | Where | Tag | Computation and its checks |
|---|---|---|---|---|
| 0 | Normalisation: packing ⟺ admissibility; D_pack = inf det; det ≥ 2/3 | THEORY §§0–1 (Lemma 1.1, Cor 1.4) | [P] | — |
| 1 | Upper bound: B(z) is admissible, det minimal at ζ, so D_pack ≤ D* | THEORY §2 (Thm 2.1) | [P+C] | `verify/verify_audit.py` (external audit); `verify/verify_zeta_section.py` (second check, own enumeration of T) |
| 2 | Existence of a critical lattice; its minimal vectors span | THEORY §4 (Thm 4.1/4.2) | [Cite] Mahler + [P] | — |
| 3 | Selection: a minimiser inequivalent to Λ_ζ with the most contact pairs. Any uniform bound on the number of minimal vectors suffices: Minkowski's 3⁴−1 for a convex body, or Miller's 20 pairs | FINAL_CELLS §1; THEORY 5.3 | [P] (+ [Cite]) | — |
| 4 | Necessary conditions at a local minimum: rank ≥ 10, ℓ¹-eutaxy for every facet choice | THEORY §5 (Thm 5.1, 5.2; Lemma 5.0) | [P] | used by B1 (dim ≤ 6) and the §4 filter |
| 5 | Maximal-determinant frame; 39 strata | THEORY §6 (Thm 6.1, 6.2) | [P] / [P+C] | `scripts/make_strata.py` (HNFs), gate G1; `verify/verify_strata_generators.py` (by generators, G9) |
| 6a | Exclusion of 15 strata with p ≥ 8 by forced contacts | THEORY_REVIEW §§2–3 | [P+C] | G9 `verify_structural_exclusions.py` |
| 6b | Strata 28, 31 | BLOCK_COUPLING §§1–3 | [P] | G9 |
| 6c | Strata 12, 13, 16, 18, 19 | FACET_LAYERS §§1–3 | [P] | G9 |
| 6d | Strata 6, 7, 25 | COORDINATE_SECTIONS §§1–4 | [P] / [P+C] | G9 `verify_coordinate_sections.py` |
| 6e | Stratum 30 (det ≥ 196/225) | COMMON_FACET §§1–3c | [P] | G9 |
| 6f | Stratum 8 | STRATUM8 §§1–2 (+ §3 certificate) | [P+C] | two exact checkers + gate |
| 6g | Stratum 15 | STRATUM15 §§1–2, §6 | [P+C] | two exact checkers + gate |
| 6h | Strata 9, 10 (D > 81/100) | PAIR_BOUNDS §§1–2 (+ §3) | [P+C] | C++ + Rust, identical node counts |
| 6i | Stratum 14 (D > 81/100) | STRATUM14_SIGNS §§1–3, §5 (+ §6) | [P+C] | C++ + Rust, identical node counts |
| 6j | Stratum 17 (D > 81/100; paper v1m) | COMMON_FACET §8 (unlabelled search) | [P+C] | C++ + Rust, `--unlabelled`; the 9/10 bound needs §7 |
| 6k | Stratum 0 (index one): no extremal minimiser | paper v1k §5.1 (Prop A-eleven: N ≥ 11 by the shear lemma; Lemma A-config: N ≤ 10); earlier proof STRATUM0 §§1–4 | [P] / [P+C] | G9 `verify_index_one_config.py` (old proof: `verify_stratum0.py`, `verify_index_one.py`) |
| 7 | First available frame stratum (canonical assignment); frame swaps | FRAME_SWAP §1 | [P] | `verify_frame_swap.py` |
| 8 | Contact sets of the six open strata (1, 2, 3, 4, 5, 11) | EXACT_B1 §1 (exact Stage A; THEORY 6.1 tests) | [P+C] | C++ + Python, equal sets |
| 9 | Contact reductions 26,605 → 291 (paper v1m: → 500 without two_pairs, squares, norm; STATUS) | CONTACT_REDUCTION §§1–3, 5–9; PAIR_BOUNDS §4 | [P] / [P+C] | witnesses checked by `verify_contact_reduction.py` |
| 10 | Supporting-facet families; half-open cells; ball rows | STATUS Thm B.1, B.1′, Lemmas B.4–B.5; EXACT_B1 §2 | [P] | — |
| 11 | B1 cover by an integer dual simplex | EXACT_B1 §§2–3 | [P+C] | 4.5·10⁸ Farkas certificates, independent replay |
| 12 | Symmetry classes, eutaxy filter, dim ≤ 6 (353,568 → 11,080; v1m: 353,602 → 11,089 on 500 sets) | EXACT_B1 §4; STATUS Lemma B.6 | [P+C] | independent audit, integer certificates |
| 13 | 9,094 families cleared by whole-cell cubic certificates (paper v1l §8); earlier proof: rank-one flats / window | POLAR; EXACT_B1 §5; RANK_ONE Thm 4 | [P+C] | `verify_polar_rankone.py` (+ `--audit`: audit_polar), `verify_polar_v1m.py` (9 v1m families); earlier: cofactor certificates, `check_flat_certificates.py`, msolve [Num] |
| 14 | 1,985 families cleared by cubic positivity | POLAR §§1–3, §5 | [P+C] | two checkers |
| 15 | Equality cell (stratum 11, set 200): determinant identity | FINAL_CELLS §2; THEORY §3 (Thm 3.1, identity) | [P+C] | `verify_final_cells.py`, `audit_polar.py` |

## 2. Review history

- **External audit** (`docs/audit_note.tex`, read-only): the candidate. STATUS §1 facts, THEORY 2.1, 3.1, and
  the six types.
- **THEORY_REVIEW §4** (Oct–Nov 2026) proofread THEORY. Its points:
  - float certification of the search, now replaced by the exact pipeline;
  - the equality fibre, now FINAL_CELLS §2;
  - positive-dimensional critical loci, avoided by §§5 and POLAR;
  - both determinant signs, now enforced;
  - normalisation wording in THEORY 3.1, still to fix in the write-up.
- **REVIEW_FINAL_CELLS** (22 Dec 2026) reviewed FINAL_CELLS §§1–2 (valid), the POLAR certificates (valid) and
  the B1 code (sound). It explicitly **assumed** the following without rechecking them:
  - THEORY 5.1/5.2, 6.1/6.2 and 7.1;
  - Thm B.1′;
  - FRAME_SWAP;
  - CONTACT_REDUCTION §§1, 5, 9;
  - the exclusion proofs of 8, 15 and the structural strata ("reviewed in earlier rounds").
- No recorded review covers:
  - CONTACT_REDUCTION §§6–8 (beyond the referee's check of §§7–8 within the chain);
  - EXACT_B1 §§2, 4–5 as mathematics;
  - STRATUM14_SIGNS §§1–3, 5;
  - PAIR_BOUNDS §§1–2, 4;
  - COMMON_FACET §§4, 7.

  These are the newest hand proofs.

## 3. Reading order, by risk

Risk means how much rests on the step, how new and unrefereed it is, and how subtle the logic is. The
computations cannot repair a wrong hypothesis: each checker verifies the stated finite claim, not the reduction
to it.

**Tier 1: load-bearing and never independently read (about 900 lines).** *Reviewed 22 Dec 2026 by five
independent referees ([REVIEW_TIER1](REVIEW_TIER1.md)): no error affects the proof; one known statement is wrong
as written and unused (Cor B.2); four minor gaps and some wording remain.*
1. FINAL_CELLS §1 together with CONTACT_REDUCTION §§7–8: the global selection by maximal contact count across
   strata, and how uniqueness survives it (THEORY 3.1, discreteness). It is the most delicate logic in the proof.
2. THEORY §§5–6: Thm 5.1/5.2 (rank ≥ 10, eutaxy for every facet choice), Lemma 5.0, Thm 6.1 (frame
   coordinates in the cube, quadruple determinants ≤ 1, ‖c‖₁ ≥ 1), and Thm 6.2 (the 39 strata). Every later step
   uses them.
3. STATUS Thm B.1, B.1′, Cor B.2 and Lemmas B.4–B.6. These define exactly what B1 covers: half-open cells, sign
   ties, ball rows, and the eutaxy prune.
4. EXACT_B1 §2 (the cover is exhaustive), §4 (orbit reduction is legitimate on closed cells; the integer eutaxy
   test; dim ≤ 6) and §5 (rank-one flats ⇒ constant det; RANK_ONE Thm 4).
5. CONTACT_REDUCTION §§1–3, 5, 6, 9, and PAIR_BOUNDS §4 (index ≤ 4 after a repeated parity). The checker
   verifies only the preconditions of shear, triple, two-pairs and high-index removals.

**Tier 2: exclusions with heavy computation, whose set-up is hand-proved.** Check that the finite claim really
implies the exclusion: the domain, the test vectors and the symmetry reduction.

6. PAIR_BOUNDS §§1–2 (strata 9 and 10).
7. STRATUM14_SIGNS §§1–3 and the §5 inequality (stratum 14).
8. COMMON_FACET §4 and §8 (stratum 17; the `--unlabelled` run removes the need for §7).
9. STRATUM8 §§1–2 and STRATUM15 §§1–2, §6.
10. FRAME_SWAP §1 and EXACT_B1 §1 (the residue rules for the "first possible open stratum").
11. POLAR §§1–3 (degree lowering, positive combinations, cover).

**Tier 3: shorter or classical.**
12. STRATUM0 §§1–4, 6.
13. THEORY_REVIEW §§2–3, BLOCK_COUPLING, FACET_LAYERS, COORDINATE_SECTIONS, and COMMON_FACET §§1–3c.
14. THEORY §§0–4, 7, 9; FINAL_CELLS §2 (identity checked by computer; the inequality argument is two lines).
15. [Cite] statements to source-check: Mahler compactness, Miller's contact bound (arXiv:2501.09245),
    Brunngraber, Wolff and Mordell (six types), van der Corput, and Zaslavsky.

## 4. Known wording issues to fix in the write-up

- THEORY 3.1: state the neighbourhood claim at minimum 8, then scale by 1/4 (THEORY_REVIEW §4.6).
- THEORY §7 title: "classified" means the contact combinatorics only (THEORY_REVIEW §4.6).
- Legacy script names in THEORY; use the STATUS mapping.
- STATUS Cor B.2 does not match what the proof uses. It is stronger in excluding every critical value, where
  POLAR and the r > 0 verdicts of EXACT_B1 §5 exclude only local minima. Its uniqueness clause is too weak: it is
  wrong as written (REVIEW_TIER1 E1). The paper should state: no local minimum of |det| on A′, in the closed cell
  of a kept representative, has covolume in the closed window [2/3, 808221/10⁶], except in the equality cell,
  which FINAL_CELLS §2 settles.
- All other text fixes found by the Tier 1 review are listed in [REVIEW_TIER1](REVIEW_TIER1.md) §§1–2.

## 5. Suggested shape of the paper

1. Introduction, the result, and the candidate (THEORY §§0–3, audit).
2. Local theory: critical lattices, eutaxy, rank (THEORY §§4–5).
3. Frames and the 39 strata (THEORY §6, FRAME_SWAP).
4. Structural exclusions (6a–6k), with the large searches in an appendix.
5. The six open strata: contact sets and reductions (EXACT_B1 §1, CONTACT_REDUCTION).
6. Supporting-facet families and the B1 cover (B.1′, EXACT_B1 §§2–4).
7. Closing the families: rank-one flats, cubic certificates, the equality cell (EXACT_B1 §5, POLAR, FINAL_CELLS).
8. Computational appendix: what each program checks, its certificate and second implementation, and the
   commands with run times (CLAUDE.md, the audit scripts).
