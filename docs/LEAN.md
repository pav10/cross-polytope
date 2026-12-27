# LEAN.md — the Lean formalisation of Theorem Z

Status: milestone 6g (27 Dec 2026): Λ_ζ admissible; §2 in full; Theorem strata (§4); Theorem indexone (§5.1);
Propositions B-forced, C-6, B-layers, C-7-25, C-30, D1 (strata 8, 15) and D2 (strata 9, 10, 14, 17); the
box-search checker of §5.5 and the mass-box checker of §5.6, with the affine rule of Lemma D2-affine, with their
soundness proofs; Theorem exclusions. Of the 33 excluded strata, 28 need no assumption and 5 (9, 10, 14, 15, 17)
need only their run facts [Lean+eval]. Table 4 is in Lean. Lean 4.38.0-rc2, Mathlib commit `0388df2`.

## Trust model: hypotheses first
Lean proves **"named steps ⇒ Theorem Z"**. Each step of the paper (cp4-v1t) that is not yet formalised is a field
of the structure `CrossPolytope.Steps` (`lean/CrossPolytope/Chain.lean`). It is a `Prop` with the paper reference
and tag in its docstring, never an `axiom` and never a `sorry`. The theorem

```lean
theorem theorem_Z_of_steps (H : Steps) : TheoremZ
```

is proved with Lean's three standard axioms only. Fields are removed one at a time as their proofs are formalised.

**[Lean+eval]** (the `run*` fields): a closed Bool statement about Lean terms (the checker applied to its data)
whose value `true` was obtained by evaluating those same terms with compiled Lean (`lake exe massrun facts`,
`lake exe boxrun15`). The kernel did not check the evaluation; the trust is the Lean compiler and runtime, not
any external program. The search programs are proved sound in Lean, so no other part of the step is assumed.
For `run15` the witness trees are read from files written by `scripts/lean_s15_data.py`; the parser is not
trusted, since any parsed `T` with `run … T = true` is a witness.

Searches (decision of 24 Dec 2026): **verified checkers**. A Bool checker is proved sound in Lean, and its run on
the data is a theorem. When the kernel can afford it (stratum 8: `decide +kernel`, ≈ 18 min), the field is gone. For
the larger searches (stratum 15, D2), the field will shrink to the computational fact `checker data = true`, executed
by compiled Lean (`lake exe`) and tagged [Lean+eval]. `native_decide` is not used, and the axioms stay the standard ones.

## The statement (`lean/CrossPolytope/Statement.lean`; check it against paper Theorem 1.1)
* `l1 x = ∑ |xᵢ|`; `lat B = ℤ⁴ B` (rows); `Admissible B :⇔ det B ≠ 0 ∧ ∀ q ∈ ℤ⁴ ∖ 0, ‖qB‖ ≥ 2`;
  `Dpack = sInf {|det B| | B admissible}` (Basic.lean).
* `ζ` = the unique root of `z³ − 6z + 3` in `(1/2, 2/3)`, `Dstar = (16 − 9ζ + 6ζ²)/16`, `Bz z` = paper (1.2)
  (Zeta.lean). `IsSignedPerm P :⇔ P = (s_i δ_{σ(i) j})` with `s ∈ {±1}⁴`.
* `TheoremZ`:
  1. `∃ B, Admissible B ∧ |det B| = Dpack` (the minimum exists);
  2. `Dpack = Dstar`;
  3. `∀ P signed permutation, Admissible (Bz ζ * P) ∧ |det (Bz ζ * P)| = Dstar`;
  4. `∀ B, Admissible B → |det B| = Dstar → ∃ P signed permutation, lat B = lat (Bz ζ * P)`.

## Steps still assumed (fields of `Steps`)
| field | paper | tag |
|---|---|---|
| `mahler : ∃ B, Admissible B ∧ |det B| = Dpack` | Mahler's selection theorem | [Cite] |
| `run9 : MassBox.fact9 = true`, `run10 : MassBox.fact10 = true`, `run17 : MassBox.fact17 = true`, `run14 : MassBox.fact14 = true` : the mass-box searches of strata 9, 10, 17, and those of stratum 14 with the affine rule, close | Lemmas D2-comp910, D2-comp17, D2-comp14 | [Lean+eval] |
| `run15 : fact15` (`∀ k : Fin 5, ∃ T, BoxSearch.run (p15 k) (lo15 k) (hi15 k) T = true`) : the five box searches of stratum 15 have accepting trees | Lemma D1-comp15 | [Lean+eval] |
| `remaining` : no selected minimiser has all its maximal frames in strata 1, 2, 3, 4, 5, 11 | §§6–8: Prop E2-kept, Prop F-families, Thm G-closing | [P+C] |

`InM B` (the set 𝓜 of §5), `Selected B` (N maximal in 𝓜) and `FrameIn B s` are defined in Chain.lean;
`stratumLat s` (Γ_s of Table 3) and `InStratum B X s` in Strata.lean. `remaining` will be split into its sections
as their data (sets 𝓚_s, families) are brought into Lean.

## Proved in Lean [Lean]
| Lean theorem | paper |
|---|---|
| `theorem_Z_of_steps` | the glue: §5 selection (N bounded on 𝓜, a selected minimiser exists), §8 conclusion |
| `two_thirds_le_det`, `Dpack_bounds` | §2 Minkowski bound `det Λ ≥ 2/3`; `2/3 ≤ D_pack ≤ D* < 81/100` |
| `zeta_admissible` (ZetaAdm.lean) | §3: `Λ_ζ` admissible. If `‖qM(ζ)‖ < 8`, the adjugate of `M(ζ)` gives `|q₁|,|q₃|,|q₄| ≤ 1`, `|q₂| ≤ 2` (as in Prop contacts); the 134 nonzero `q` of this box pass the sign certificate of Theorem family (`cert_zbox`, `decide +kernel`, ~20 s). Replaces Lemma descent and the 1156 pairs of T for the single lattice Λ_ζ |
| `det_Bζ`, `abs_det_Bζ` | §1: `det B(ζ) = −D*` (det B(z) = z⁴/16 − 3z²/4 + 3z/4 − 1, reduced by the cubic) |
| `ζ_bounds`, `Dstar_lt_Dplus` | `523976·10⁻⁶ < ζ < 131/250`; eq:Dplus `D* < D⁺ < 81/100` |
| `frame_one_le`, `frame_minVec` | Lemma frame (1) |
| `index_le_24` | Lemma frame (2), `p ≤ 24` |
| `maxFrame_coord`, `maxFrame_det_le` | Lemma frame (3), (4) |
| `minVecs_finite`, `exists_maxFrame`, `ncard_minVecs_le` | §5: finitely many minimal vectors, maximal frames exist, `2N < 49⁴` |
| `abs_det_eq_of_lat_eq`, `IsSignedPerm.admissible` | bases of one lattice; signed permutations preserve admissibility and det |
| `IsLocalMin`, `opNorm` (Local.lean) | §2 definitions: local minimum w.r.t. the ℓ¹ operator norm (= largest ℓ¹ norm of a row; `opNorm_isLeast`) |
| `gap` | Lemma gap |
| `perfection` | Prop perfection: at a local minimum, `B·T ∈ E` with `T` symmetric forces `T = 0`. Proof via the spectral theorem: `det(I+tT) = ∏(1+tλᵢ) < exp(t tr T) ≤ 1` for small `t` with `t tr T ≤ 0` (replaces the paper's second-order expansion) |
| `perfection_rank` | Prop perfection, consequences: the functionals `ℓ_q` (q ∈ S) have rank ≥ 10 and `|S| ≥ 10` |
| `minVecs_span`, `exists_frame_of_span`, `minimiser_frame` | Prop perfection, spanning; a minimiser has a frame |
| `caratheodory`, `farkas` (Eutaxy.lean) | Farkas' lemma for finitely many vectors (Carathéodory for cones, closedness of simplicial cones, Hahn–Banach); Mathlib has separation but not closedness of finitely generated cones |
| `trace_nonneg` | the derivative step of Thm eutaxy: `tr(B⁻¹H) ≥ 0` when `ℓ_q(H) ≥ 0` for all q (via `det(I+tA) = 1 + t tr A + O(t²)`) |
| `eutaxy`, `eutaxy_sum` | Thm eutaxy: `λ_q ≥ 0` with `∑ λ_q σ_qᵀ v_q = I₄`, and `∑ λ_q = 2` for every such family. We use `tr(B⁻¹H)` instead of `det B·tr(B⁻¹H)`, so the sign of `det B` plays no role |
| `stratumLat`, `strata_cert`, `stratumLat_eq` (Strata.lean, data StrataData.lean) | Table 3: Γ_s = {c : pc ∈ pℤ⁴ + Σℤr}; = {c : cH_s ∈ ℤ⁴} for an integer lower-triangular H_s with diagonal product p (kernel-checked certificates). Data generated by `scripts/lean_strata_cert.py`, which checks the transcription against `data/strata.json` |
| `exists_hnf`, `abs_det_eq_of_hnf`, `det_hnf` (HNF.lean) | column Hermite normal form of a 4×4 integer matrix with `det ≠ 0`: `H = UN'`, `U = HN`, `H` lower triangular, `H i i > 0`, `0 ≤ H i j < H i i` (j < i) |
| `quadB_ok` (StrataCert.lean, StrataCheck0–3.lean, StrataAll.lean; table StrataTable.lean) | the kernel certificate of Thm strata: each of the 201 677 HNFs of index ≤ 24 (408 diagonals, one `decide +kernel` theorem each) is either rejected by an explicit `k` (a point `w/p` of `{c : cH ∈ ℤ⁴}` with `0 < ‖w/p‖ < 1`) or matched by a table entry (stratum `s`, signed permutation `P` with `p ∣ adj(H)Pᵀ H_s` and `p ∣ A_s P H`). 1040 entries; kernel time ≈ 530 s sequential (4 files, ≈ 2.5 min each, ≤ 6 GB each) |
| `checkH_sound`, `strata` (StrataProof.lean) | Thm strata: `X = UB`, so `Γ = {c : cU ∈ ℤ⁴} = {c : cH ∈ ℤ⁴}` for the HNF `H` of `U`, `∏ Hᵢᵢ = |det U| ≤ 24`; a rejection contradicts Lemma frame (1), a match gives `Γ = Γ_s P` |
| `inStratum_normal`, `abs_det_frame`, `B_sign`, `B_disjoint`, `planar_minkowski` (Exclusions.lean) | a frame in stratum s can be taken with frame lattice exactly Γ_s, and then `|det X| = p·|det B|`; Lemma B-sign; Minkowski for the ℓ¹ norm in the plane (`|det M| ≥ r²/2`) |
| `witOK_all` (Forced.lean, data Table4Data.lean) | Lemma B-graph: kernel-checked witnesses `c, d ∈ Γ_s` of norm 1 with `cᵢcⱼ > 0 > dᵢdⱼ` for every pair in different components (15 strata, 87 pairs; generator `scripts/lean_table4_cert.py`, which recomputes the components) |
| `blocks_four`, `blocks_three`, `prop_B_forced` (Forced.lean) | Lemma B-blocks in the two shapes used (`|det X| = 16`, `|det X| ≥ 8`, via the Gram matrix and planar Minkowski) and Prop B-forced |
| `det_axis`, `axis_core`, `prop_C6` (Axis.lean) | Lemma C-axis and Prop C-6. In place of the projection in Lemma C-axis: if the frame lattice contains `α`, `β`, `(0, 0, 1/2, 1/2)`, then for each `q ∈ ℤ²` the vector `q₀α + q₁β + (0, 0, m/2, n/2)` (`m ≡ n mod 2`, chosen by a covering lemma) has norm ≤ 1 on the two axis columns, and planar Minkowski gives `|det(α₀₁; β₀₁)| · |det X| ≥ 2` |
| `gridOK_true`, `window` (WindowGrid.lean, Window.lean) | Lemma C-window: the grid `(1/40)ℤ³` by `decide +kernel` in scaled integers (about 3 min), and the Lipschitz rounding step |
| `window_case`, `prop_C7_25` (C725.lean) | Prop C-7-25: the axis case by `axis_core`; the window case with four consecutive `k` (`pair_cover`: the distances to `2ℤ` of `x` and `x ± 1` add up to at most 1). A negative `D'` is handled by `s ↦ −s` instead of the paper's symmetry `c₁ ↦ −c₁`; the exchange of rows 3, 4 is kernel-checked to preserve `Γ₂₅` |
| `core30`, `pre30_det`, `prop_C30` (C30Core.lean, C30.lean) | Prop C-30. Step 1 from the lattice (B-sign for `(0,1,1,1)/3`, the six vectors `v_{ijl}`, `w_{ijl}`); the columns are normalised by a sign change and a permutation putting the main coordinates on the diagonal. Each cost inequality is used as `Σ_k min(P_k, N_k) ≤ R`, and Step 3 picks the side of each `min`. Lemma C-block (3) is not needed: (1), (2) and `Σ_f ≤ L` give `|det X| ≥ 8` whenever `Y + L ≤ 1` (`det_ge_eight`), which covers Step 4 and the first case of Step 5. In the second case of Step 5, `c⁺`, `c⁻` are replaced by their bounds `4Σ_f`, `Σ_e/2` (`step5_final`) |
| `slice_cert`, `volume_slice` (Slice.lean, data LayersData.lean) | Lemma B-section as a lower bound: the slice `{y ∈ ℝ³ : ‖φ(y)‖ < 2}` contains 20 disjoint open unimodular simplices (kernel-checked: inverses, vertex norms 2, a separating form for each of the 190 pairs; generator `scripts/lean_layers_cert.py`, total exactly 10/3), and the open standard simplex has volume ≥ 1/6 (eight reflections cover the ℓ¹ ball of volume 4/3) |
| `exists_lat_mem`, `B_layer`, `prop_B_layers` (BLayers.lean) | Minkowski for a general convex symmetric body; Prop B-layer by Minkowski on the cylinder `{|σ·x| < 2, ‖x − (σ·x/4)σ‖ < 2}` of volume ≥ 4 · 10/3 (in place of the paper's 3-dimensional Minkowski in `H`, same bound 5/6); Prop B-layers with kernel-checked `r/p ∈ Γ_s` and `H_s w = 𝟙` |
| `polyR_mem`, `MA_det`, `leaf_sound`, `chk_sound`, `run_sound` (BoxSearch.lean, BoxSound.lean) | §5.5, the box search in integers: Lemma D1-vertex (a multi-affine polynomial on a box lies between its vertex values; `det Xs(v)` is multi-affine when each parameter sits in one row, interpolated by its Möbius coefficients, `polyOK` checks them at `{0,1}ⁿ`), Lemma D1-relax and the leaf tests C1–C5 of Lemma D1-closed (C4/C5 with integer Farkas multipliers, C5 with an affine bound of `M·det − G·v` over the box), and the bisection tree (depth first, cut at the integer midpoint). `run_sound`: if `wfB p n` and `run p lo hi T` hold, every feasible `v` of the box has `|det Xs(v)| > th` |
| `realise`, `case_det` (D1S8Defs.lean) | stratum 8: the layout of a sign pattern (`mkE`, `mkA`, scaling `S = 5·2²⁴`), `Xs(v) = S·Y` for the parameter vector of a frame `Y` with that pattern; a solved case gives `|det Y| > 81/25` |
| `reduce8` (D1S8Reduce.lean) | Lemma D1-cases8: by signed column permutations, the swap of rows 1, 2 and the negation of row 3 or 4 (which keep `Pre8` and `|det|`), every frame with `Pre8` gets the pattern of a case in normal form (`CodeOK`) |
| `all_solved` (D1S8Data0–7.lean, D1S8Cases.lean) | Lemma D1-comp8: 112 cases, 77 124 nodes (the C2–C5 certificate trees of `scripts/mas/strategy_review/frontA/s8.py`, converted and re-checked by `scripts/lean_d1s8_data.py`), one `decide +kernel` theorem per case; ≈ 2–3 min per file, 18 min sequential. Control: at the threshold 17/5 (> 4·68/81) the same trees fail in 104 of the 112 cases (compiled `#eval`) |
| `pre8_of_frame`, `prop_D1_s8` (D1S8.lean) | Prop D1 for stratum 8: `Pre8` from the frame (B-sign for `(1/2, ±1/2, 0, 0)`, `(0, 0, 1/2, ±1/2)`; the 52 test vectors are kernel-checked in `Γ₈`), so `|det B| > 81/100` |
| `tightenAll_sound`, `sigma_id`, `exists_sigma`, `ruleStep_sound`, `propagate_sound` (MassSound.lean) | Lemma D2-rules (1) (the row rules), (D2-sigma), Lemma D2-budget, Lemma D2-rules (2) (the unique-σ raise, with the rounding of `verify/mass_bounds.hpp`), the five rounds |
| `detIv_sound`, `finalB_sound` (MassSound.lean) | Lemma D2-rules (3) (interval Laplace expansion along rows 1, 2) and (4) (the final test at width `2⁻²²`) |
| `visit_sound`, `search_sound` (MassSound.lean) | Lemma D2-tree for the program `MassBox.visit` (MassBox.lean, a step-by-step mirror of `verify/mass_bounds.hpp`): a closed search gives `θ p < 100 |det X|` for every frame matrix with the sign pattern, supports and tests of the problem in the initial box. Exhausted fuel returns `false`, which is sound |
| `reduce910`, `words_ok9`, `words_ok10`, `prop_D2_s910` (D2Glue.lean, D2S910.lean, D2S910Words.lean) | Lemma D2-910 and Prop D2-masses for strata 9, 10: B-sign for `(0, 0, 1/2, ±1/2)`, column signs, a row swap and a column permutation give the supports of `prob910`; the 2·256 sign patterns map to `cases9` / `cases10` by kernel-checked words (≤ 6 moves) of tests-preserving moves; then `search_sound` and `run9`, `run10` |
| `reduce17`, `prop_D2_s17` (D2S17.lean) | Lemma D2-17 and Prop D2-masses for stratum 17: B-sign for `(0,1,1,1)/3`, column signs, the negation of row 1 and a column permutation give mask ∈ {0, 1, 3}; then `search_sound` and `run17` |
| `mkCut_ok`, `propagateA_sound`, `visitA_sound` (MassAffineSound.lean) | the cut tests `(c, {σ})` of Lemma D2-comp14 as rules (D2-sigma for one prescribed σ); `propagate` that records the unique choices (D2-unique holds for them in the final box); Lemma D2-tree for `visitA`, `visit` with a discard hook |
| `det_expand`, `euler`, `qall_bound` (MassAffineAlg.lean); `affine14_sound` (MassAffineSound.lean) | Lemma D2-affine (the expansion of `det (x + Δ)` by rows, Euler `Σ cof·x = 4 det x`, the permanent bound of the remainder) and the rule of eq. (D2-affine) as programmed in `verify/determinant14.hpp` (`MassBox.affine14`, MassAffine.lean): midpoints and radii in units `2⁻⁸`, multipliers `λ ≥ 0` (exact since `2¹⁴ ∣ budget`), summation by parts along the sorted row; a `true` verdict gives `θ p < 100 |det X|` |
| `search14_sound`, `words_ok14`, `hand2`, `not_extreme`, `odd_close`, `close2`, `s14_main`, `prop_D2_s14` (D2S14.lean, D2S14Hand.lean, D2S14Words.lean) | Lemma D2-14hand and Prop D2-masses for stratum 14: `σ·(5u) ≥ 10`, `τ·(5w) ≥ 10` for the sign vectors of `u, w`; `|H| ∈ {0, 4}` is impossible; `|H|` odd: the third map, column signs and permutations, Lemma D2-14hand (2) (an LP in positive and negative parts plus the test `(2,−3,−1,−1)`), the 𝓔₁ box; `|H| = 2`: a vanishing coordinate of `u` or `w` makes `|H|` odd, else `u > 0`, `H = {1,2}`, a positive diagonal, and a kernel-checked word (≤ 5 of the five generators; `scripts/lean_s14_words.py`) to a representative of 𝓔₂; then `visitA_sound`, `affine14_sound` and `run14` |
| `frame15`, `reduce15`, `realise15`, `prop_D1_s15` (D1S15.lean, data D1S15Data.lean) | Lemma D1-cases15 and Prop D1 for stratum 15: in the paper frame `Y = X∘π` (π = (3,1,2,4)), B-sign for `(2,2,0,2)/6` and `(0,0,3,±3)/6` gives rows 2–4 of one sign per column and disjoint supports of rows 1, 4; by column permutations and signs, `X₁ ↦ −X₁` and `X₂ ↔ X₃` (the 39 tests are kernel-checked in `Γ₁₅` and closed under both), `|supp X₄| ∈ {1,2,3}` gives the five normal forms (1±), (2), (3±); `Xs(v) = 960·Y` for the scaled parameters, the A rows hold, and `run_sound` with `run15` gives `|det Y| > 6·81/100` |
| `noExt_seven`, `noExt_sound`, `config_card` (IndexOneConfig.lean) | Lemma A-config: a backtracking search over the 36 normalized vectors of `{-1,0,1}⁴` other than `e₁…e₄` (5 249 nodes, `decide +kernel`, ≈ 25 s), with its soundness proof |
| `N_eq`, `ten_le_N`, `N_le_ten` (IndexOneCount.lean) | `N` as the number of lexicographically positive `q`; Prop perfection gives `N ≥ 10`; a maximal frame in stratum 0 has integer coordinates in `{-1,0,1}⁴` and unimodular minors, so `N ≤ 10` by Lemma A-config |
| `quartic`, `trace_sq_nonpos`, `mem_E_of_trace`, `exists_K` (IndexOneTrace.lean) | Lemma E2-trace in the case used: `tr T = 0`, `tr T² ≤ 0` on `E` (second-order expansion of `det(I + tT)`); `dim E ≥ 6` and `E ∩ Sym₄ = 0` give `E ⊕ Sym₄`; the matrix `K = σᵀ(x − y)` of Prop A-eleven lies in `E`, with `K² = 0` and `det(I + tK) = 1` |
| `zeta_rigid` (ZetaRigid.lean) | the consequence of Thm local used by Lemma E2-shear: no line `B(ζ)(I + sK)`, `s ∈ (−η, 0]`, with `K ≠ 0`, `tr K = 0`, `det(I + sK) = 1`, keeps the 15 contacts of Table 2 at norm `≥ 2` (signs of `qM(ζ)`, Lemma kkt via `adj M(ζ)`, the kernel `span(M₁, U, V)`, the positive definite `s²`-coefficient of (eq:detidentity)); no Taylor expansion |
| `eleven_le_N`, `not_index_one` (IndexOneShear.lean); `index_one` (Chain.lean) | Lemma E2-shear, Prop A-eleven and Thm indexone. The shear argument takes `τ` as the supremum of the `t ≥ 0` up to which `ℤ⁴B(I + tK)` stays admissible with all old minimal vectors of norm 2 (the paper uses the set `J`); Lemma gap past `τ` and `ten_le_N` give a new minimal vector at `τ`, and `zeta_rigid` keeps `Y_τ` in 𝓜 |
| `exclusions` (Chain.lean) | Thm exclusions: from `strata`, `index_one` and the Table 4 fields, every maximal frame of a selected minimiser lies in strata 1, 2, 3, 4, 5, 11 |
| `facet` | Lemma B-facet (§5.3) |
| `parity` | Lemma E1-parity (§6.1, [Au, Lemma 6.1]) |

## Build
```
cd lean && lake exe cache get && lake build     # fresh checkout: downloads Mathlib's cache (~5 GB)
python3 verify/verify_lean.py                   # LEAN PASS: build, no sorry/axiom/native_decide, #print axioms
```

The run facts [Lean+eval]:
```
python3 scripts/lean_mass_data.py --facts 17 --facts 9 --facts 10 --jobs 4   # run9/10/17, resumable, 7.7 CPU-h;
                                       # FACTS PASS when every conjunct is true with the C++ node count
sbatch --array=0-46 scripts/slurm_lean_facts.sbatch                          # the same as a job array (one case per task)
python3 scripts/lean_s15_data.py --write    # D1S15Data.lean + trees results/lean_s15/tree15_k.txt (needs cert15*.pkl)
cd lean && for k in 0 1 2 3 4; do lake exe boxrun15 $k; done   # run15: `run true`, 1–4 s each; --control fails
```

Evaluated 24 Dec: **FACTS PASS** (results/lean_facts.log). Stratum 9: 18 cases, 168 167 570 nodes, 2.6 CPU-h;
10: 26 cases, 317 365 042 nodes, 4.5 CPU-h; 17: 3 masks, 46 567 839 nodes, 0.6 CPU-h; every case equal to C++.
`run15`: five `run true`, 1–4 s each. In the cloud container a detached run survives only while the session is
active (the container is reclaimed when idle); use `scripts/slurm_lean_facts.sbatch` for unattended runs.

Pitfall (24 Dec): a closed computable constant (`def fact9 : Bool := …`) is evaluated when a compiled program
that imports its module starts, before `main`. With `fact9`, `fact10`, `fact17` computable, every `massrun`
process first spent ≈ 8.7 CPU-h on all three facts (a 6-case run took > 8 min instead of 22 s). They are now
`noncomputable` (the statement is unchanged); keep any future run fact `noncomputable` or a function.

The mass-box search, compiled:
```
cd lean && lake exe massrun 17 all 81 --unlabelled      # compiled mass-box search (not a proof step)
python3 scripts/lean_mass_data.py --check 9 --check 10 --jobs 3   # Lean vs C++ node counts, case by case
python3 scripts/lean_mass_data.py --controls            # negative controls stay unresolved, same node counts
```
`massrun` runs `MassBox.visit` compiled. On stratum 17 its node counts equal the C++ ones case by case:
labelled 1 665 574 (97 s), unlabelled 46 567 839 (20 825 337 + 15 002 011 + 10 740 491, 38 min, one core).
Controls: 17 at 94/100 with the witness entries, 1 node; 9 at 85/100, 733 410 nodes; both unresolved, as in C++.
Data: `scripts/lean_mass_data.py --write` → `lean/CrossPolytope/Run/MassData.lean`. It imports the tests and
cases from verify_pair_bounds.py and verify_stratum17.py, so they cannot drift.

Stratum 14 (6f): `lake exe massrun facts 14 K` runs case `K` of `fact14` (`visitA` with `affine14`); `massrun 14
control` gives the L14(13/100) control (closed at 86/100, open at 87/100, as in C++). `run14` evaluated 25 Dec 2026:
FACTS PASS, 451 233 097 nodes, equal to the C++ counts case by case (results/lean_facts14.log; fallback
`SID=14 sbatch --array=0-99 scripts/slurm_lean_facts.sbatch`).

In the cloud container, `lean/.lake/packages/*` are symlinks to a prebuilt Mathlib checkout in the scratchpad, so
`lake build` takes ~30 s. `verify_lean.py` is not part of `run_all.py` (it needs the Lean toolchain).

## Next milestones
1. The data of §§6–8 (`remaining`).
2. The certificate checkers (B1 traces, cubic certificates) as Lean programs.
4. Mahler's selection theorem (or keep it as [Cite]).
