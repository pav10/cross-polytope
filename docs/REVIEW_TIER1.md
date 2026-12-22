# Tier 1 review of the hand proofs (22 Dec 2026)

Five independent adversarial reviewers each read one Tier 1 item of [PROOF_MAP](PROOF_MAP.md) §3. Each had only
the documents and the code, and the instruction to break the argument. Every finding below was checked again
before it was recorded. Their check scripts are in `scripts/review_tier1/`.

**Outcome.** No mathematical error affects the proof. One statement is wrong as written: STATUS Cor B.2's
uniqueness clause. It was already known (THEORY_REVIEW §4.3) and the proof does not use it. There are four minor
gaps, all true and fixable in the text, and a list of wording fixes. No finding changes a result, a count or a
computation.

| # | Scope | Verdict |
|---|---|---|
| 1 | Global selection: FINAL_CELLS §1, CONTACT_REDUCTION §§6–8, THEORY §§3–4, FRAME_SWAP §1 | no error; 1 minor gap |
| 2 | THEORY §5 (Lemma 5.0, Thm 5.1–5.3), §6 (Thm 6.1, 6.2), §1.7, Cor 1.8 | no error, no gap |
| 3 | STATUS Thm B.1, B.1′, Cor B.2, Lemmas B.3–B.6′; EXACT_B1 §§2–4 | no error in B1; Cor B.2 wrong as written (known, unused); 2 gaps |
| 4 | EXACT_B1 §5, RANK_ONE, POLAR §§1–3 | no error; scope wording |
| 5 | CONTACT_REDUCTION §§1–3, 5, 6, 9; PAIR_BOUNDS §§1, 4 | no error; 1 minor gap |

## 1. Statements and gaps

**E1. STATUS Cor B.2, uniqueness clause (wrong as written; known; not load-bearing).**
- The clause reads "|v| = p·D* occurs only for the data of Λ_ζ". That does not give uniqueness: another point of
  ζ's own family could have the same critical value. B.1′ restates Cor B.2 and so inherits the clause.
- Cor B.2 is also stronger than needed in the other direction: it excludes all critical values, while the
  pipeline excludes only local minima.
- The paper should state what is used: *no local minimum of |det| on A′, in the closed cell of a kept
  representative, has covolume in the closed window [2/3, 808221/10⁶], except in the equality cell.*
  FINAL_CELLS §2 settles that cell.

**G1. Selection for stratum 0.**
- FINAL_CELLS §1 selects a minimiser with the most contact pairs N. STRATUM0 Theorem 0(b) [P] needs an
  (N, Z)-lexicographically maximal one.
- Stratum 0 is still excluded today by Theorem 0′ [P+C], which covers every index-one local minimum.
- Fix: select an (N, Z)-maximal minimiser inequivalent to Λ_ζ. CONTACT_REDUCTION §§7–8 use only N-maximality,
  which this choice implies. Then stratum 0 rests on a pure hand proof.

**G2. Transport lemma for the orbit reduction** (EXACT_B1 §4, FINAL_CELLS §1 step 3).
- The lemma to state: frame-stabiliser maps (ΓP = Γ, SP = ±S) and ambient signed permutations map closed sign
  cells onto closed sign cells.
- Every later exclusion uses only invariant data: minimality, Γ, completeness of S, the window and
  inequivalence to Λ_ζ. The symmetries need not preserve the frame assignment or the selection.
- `reduce_orbits` drops the actions that negate contact 0 (`src/cp4/exact_b1.py:28`). This is valid, because −I
  pairs g with −g and the column-normalised key is unchanged. It needs one sentence in the text.

**G3. Lemma B.4 as implemented.**
- The exact search uses the fixed tie side ρ = (+,+,+,+): the first tight facet in increasing mask order. That
  this cell is supporting relies on the ball rows being present in every LP, which they are.
- Several STATUS bullets describe the retired Python pipeline: "Choice of ρ", pre-filter, determine-then-check,
  and "exactly one leaf".
- The paper should say that some symmetric image of X reaches a retained mask.

**G4. PAIR_BOUNDS §4, index-four frames that are not maximal.**
- The 39-strata list (THEORY 6.2) covers maximal frames only.
- Reviewer 5 enumerated every order-4 subgroup of (¼ℤ/ℤ)⁴ that contains (½,½,0,0) and has all nonzero classes of
  ℓ¹ ≥ 1. Their types are exactly 6–10. The order-6 groups give {15, 16}.
- The claim is therefore true. The enumeration should be stated and added to the gate
  (`scripts/review_tier1/index4_groups.py`).
- No current list changes: `pair_frame` acts only at p = 4, and `high_index` never fires.

## 2. Wording and accounting

**Selection, CONTACT_REDUCTION and FRAME_SWAP**
- **FINAL_CELLS §1, CONTACT_REDUCTION §7.** "A segment cannot end at a copy of ζ" needs the three-line argument:
  Y_t = U⁻¹B(t)P⁻¹ → B_*, |det| = D*, and Y_t ≠ B_* because K² = 0 and K ≠ 0. This contradicts THEORY 3.1
  directly, with no discreteness argument.
- **CONTACT_REDUCTION §7.** State admissibility of the path first, before the two cases: old contacts keep
  support value 2, and only finitely many vectors come near norm 2.
- **CONTACT_REDUCTION §7.** The code applies the shear only for p ≤ 4; the text has no index hypothesis. This
  is sound, because the code removes fewer sets than the text allows.
- **CONTACT_REDUCTION §1.** "15, 16 or 18" should read "15 or 16".
- **FRAME_SWAP Cor 2(c).** The swap targets 11 → 9, 10 are covered by PAIR_BOUNDS, which holds for every
  realization, not by a search. Give the justification per target.
- **`src/cp4/strata.py`.** A stale comment says that listing 15 in EXCLUDED changes stratum 11's sets; it cannot,
  since 15 has p = 6 and 11 has p = 4.

**PAIR_BOUNDS**
- **§4, case (3,−3).** Add ⟨x,y,z,b⟩ = ⟨b,x₁,x₂⟩ = Λ∩a^⊥.
- **§4.** "The planar table and corner determinants are checked": `check_quotient` checks two determinants. The
  formula det/16 = −5/4 + (s+t−2st)/4 is right.
- **§1.** The block size is called p, which clashes with the index p.

**EXACT_B1, RANK_ONE and STATUS**
- **EXACT_B1 §5.** The r > 0 verdicts exclude only local minima (Lemma 3), as POLAR does. That is 8,244 `empty`
  and 668 `clear` families. The 147 r = 0 `clear` families and the 35 forced slices exclude all critical points.
  E1's statement covers both.
- **EXACT_B1 §5.** The forced-zeros rule needs its one-line proof: σ_m·(wY) ≤ 1 for each summand w, and the mean
  equals 1. The slice test uses first-order equations only.
- **EXACT_B1 §5.** In "(c u)(vᵀσ) = 0", σ is the contact's own σ_c.
- **EXACT_B1 §5.** Optional sentence: det is multi-affine on the span of the rank-one directions.
- **EXACT_B1 §4.** "|Zᵢ| ≤ μᵢ" is valid but not sharp: the sharp bound is μᵢ/p. "Equivalent support equations"
  should read "equivalent closed cells".
- **RANK_ONE §2.** "No admissibility is used" should read "none beyond B.1′".
- **STATUS §0.** "Signed permutations preserve everything" is true only for the stabiliser of Γ and ±S.
- **STATUS §3.** "Certificate status (audit of 23 Nov)" and B.6's "float prune" are history; the exact pipeline
  replaced them.
- **Precondition-only removals.** The list of removal reasons that the checker verifies only for preconditions
  must include `mean_layer` (664 removals, resting on CONTACT_REDUCTION §6). `triple` and `high_index` never
  fire.

**THEORY**
- **Lemma 5.0.** Name the norm: the ℓ¹→ℓ¹ operator norm. The neighbourhood is then uniform in q.
- **Thm 5.2.** State that N lies inside both the Lemma 5.0 neighbourhood and the local-minimum neighbourhood.
- **Thm 6.1(iv).** Say which matrix's 4×4 minors are meant, and drop the term "p-modular".
- **§§5–6.** Legacy script names; use the current files.

## 3. Independent computations by the reviewers

- **39 strata, recounted without HNFs.** A closure search over subgroups of (ℤ/p)⁴ of order p with Lee weight ≥ p
  gives orbits per p = 1, 3, 2, 7, 2, 4, 1, 9, 2, 1, 2, 4, 1 and 1,040 superlattices. Both equal
  `data/strata.json`. p = 20 and p = 24 are empty by coprime decomposition. Scripts: `strata_enum.py`,
  `strata_p24.py`.
- **Eutaxy at Λ_ζ, exact** (modulo z³−6z+3): Σλ_q σ_qᵀv_q = |det M(ζ)|·I and Σλ = |det M(ζ)|/2. The maximal
  quadruple determinant is 4. Script: `zeta_eutaxy.py`.
- **B1 coverage.** On 9 sets including 11/200, about 1,600 symmetric images of tie-rich points of closed cells
  were tested. Every one lands in a retained mask, and the representative's closed cell contains an image. A
  wrong column order misses on 11/200. Scripts: `b1_cover_test.py`, `b1_cover_negative.py`; rerun on 1/169 and
  3/0 from the repository.
- **B2 re-derivation.** 26 families were rebuilt with the RANK_ONE Thm 4 formulation; all match the stored
  verdicts. Script: `b2_rederive.py`.
- **Index-4 and index-6 groups** (G4): `index4_groups.py`.
- **Selection identities** (§7 eleven-contact case): `selection_chk.py`.
- **Miller's theorem** (arXiv:2501.09245): the abstract states lattice kissing number 40 for K₄, attained only by
  D₄⁺. It matches THEORY 5.3, and the proof needs only a uniform bound.

## 4. What remains

- Apply the fixes of §§1–2 to the text. This is the owner's call; the fixes are listed, not yet applied.
- Tier 2 of PROOF_MAP: whether the finite claims of the large exclusions (8, 9, 10, 14, 15, 17) are set up
  correctly.
- Tier 3: STRATUM0, the structural strata, and source checks of the remaining citations.
- The write-up.
