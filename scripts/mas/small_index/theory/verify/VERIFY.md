# Adversarial verification of the small-index "theory" track (28 Dec 2026)

Directory `scripts/mas/small_index/theory/verify/`. For every decisive check I used my own code, not the theory
scripts. The one exception: `v_axis_first.py` imports `localmin.first_order_milp` and `axis_test.gamma_basis`. These
only *search* for H and build a basis; I check |det| = 2ⁿ/p and decide in exact arithmetic myself.
Tags: [P] hand proof, [P+C] exact computation, [Num] numerical only.
Compute: about 15 CPU-minutes, 1 core.

## Main finding: a logical gap in the deformation certificates (the conclusions survive)

The theory scripts (`localmin.certify_descent`, `second_order.py`, `second_order_axis18.py`, `recert_n5.py`) prove
"Λ is not a local minimum" by exhibiting one admissible lattice Y + tH at one finite t with a smaller |det|.

* The first success is returned at the *largest* t tried: 1/5, 1/16, ….
* One distant lattice says nothing about a neighbourhood of Y, so this alone does **not** prove non-minimality.
  The norms ‖q(Y+tH)‖₁ are convex in t and can dip below 2 between 0 and t.
* The local data that would close the gap is never checked exactly. That data is φ_q(H) ≥ 0 on all contacts plus
  either tr(Y⁻¹H) < 0, or tr(Y⁻¹H) = 0 with tr((Y⁻¹H)²) > 0. Instead H is rounded and only the finite-t point is
  checked.

**Repair [P+C].** I checked exactly the local first- or second-order certificate:
* first order: φ_q(H) ≥ 0 for every minimal q and tr(Y⁻¹H) < 0;
* second order: φ_q(H) ≥ 0, tr(Y⁻¹H) = 0 and tr((Y⁻¹H)²) > 0.

Then, for all small t > 0:
* ‖q(Y+tH)‖₁ = 2 + tφ_q(H) ≥ 2 holds exactly (the form is piecewise linear), and the other vectors keep a gap;
* |det(Y+tH)| = |det Y|·(1 + t·tr M − t²·tr(M²)/2 + O(t³)) is smaller than |det Y|.

| case | result | rerun |
|---|---|---|
| n = 3, all 6 axis lattices | exact first-order descent, 6/6 | `python3 v_axis_first.py 3 all 20` |
| n = 4, 39 axis lattices | exact first order 35/39; exact second order for 34, 36, 37, 38 | `python3 v_axis_first.py 4 all 20`; `python3 v_axis_second.py 4 34,36,37,38` |
| n = 5, the 108 strata with ≥ 15 pairs | exact first order 107/108; **stratum 890 (p = 48): exact second-order descent, tr M² = 161/12** | `python3 v_axis_first.py 5 $(cat sids15.txt) 20` (~8 min); `python3 v_axis_second.py 5 890` |
| n = 5, the 783 strata with < 15 pairs | THEORY Thm 5.1 (its proof is dimension-free; I checked it) gives \|S\| ≥ 15 at a local minimum | [P] |

So all 891 n = 5 axis lattices with p ≥ 5 are **not** local minima [P+C/P]. The theory track had stratum 890
undecided; it is now decided. The 435 finite-t certificates on strata with < 15 pairs are redundant.

## Verdicts

1. **p is an invariant (Lemma 1.1) [P]: VERIFIED.** det V_T = det Q_T·det Y, so |det Q_T| = |det V_T|/det Λ. Every
   max-det frame attains the same maximum, and [Γ : ℤⁿ] = |det X|/det Λ. The lemma is trivial and correct.
2. **Exact frame data [P+C]: VERIFIED** (`python3 v_frames.py`, about 3 min). My own enumeration, minors, residue
   groups, and canonical form under the signed permutations, compared with sN.json:
   * 38/27: p 2, 1 frame, stratum 2;
   * ζ: p 4, 1 frame, stratum 11;
   * circulant 781/2000: p 3, 90 frames, all in stratum 7;
   * hd_best5: exact minimum 2000071/10⁶, a single pair; near-contacts (relative 2·10⁻⁴): 23 pairs, p 4, 11 frames,
     strata {17: 2, 18: 7, 20: 2}.

   All minor distributions match. Caveat (stated by the track): the choice of the hd near-contact set is a float
   decision.
3. **Theorem CB and Corollary [P + Cite]: VERIFIED.** I checked the proof line by line.
   * KKT gives Σλσᵀv = I and Σλ = n/2 (THEORY Thm 5.2, dimension-free).
   * Cauchy–Binet with Cauchy–Schwarz holds as written.
   * Hadamard applies: the diagonal of A′ᵀA′ is Σλσᵢ² = n/2.
   * e_n(λ) ≤ e₁(λ)ⁿ/n! holds, since the expansion of e₁ⁿ contains every squarefree monomial n! times.
   * D_n = 2ⁿ/(n!·δ_L) holds.
   * Minkowski–Hlawka δ_L ≥ ζ(n)/2ⁿ⁻¹ for symmetric convex bodies is the standard form [Cite].

   I recomputed the thresholds independently (mpmath): f > 1, 4, 64, 10⁶ from n = 70, 73, 78, 96. With Ball's bound:
   59, 63, 69, 88. The small-n values are 0.516, 0.379 and 0.287. All match.
4. **Two strict local minima with p = 6 in ℝ⁵ [P+C]: VERIFIED** (`python3 v_p6.py 26`, `python3 v_p6.py 1`, 3 s
   each). Independent code from the stored rational centre Y_r:
   * Exactly 22 (resp. 23) pairs have norm ≤ 201/100. All have norm exactly 2, and no coordinate is zero.
   * p = 6 with a unique frame, stratum 37 (resp. 39); the minor distributions match.
   * rank 22, dim A = 3.
   * Exact Sylvester test: Hess|det| on dir A ⪰ ½·I (resp. ⅛·I).
   * |proj grad| = 1.4·10⁻⁴⁸ (resp. 3.9·10⁻⁵⁰).
   * Own third-derivative bound (Hadamard on row norms, 60·R²·c_N³) gives a unique critical point within 10⁻²⁰ in
     the parameters a.
   * Multipliers (high-precision least squares at Y_r; for B the τ-interval [−0.160, 0.299]): min 0.02357 (resp.
     0.00533), Σ = 2.5. Mine are [Num]. The theory script's exact transfer to Y* (fixed rows I, ‖A₂₂⁻¹‖_∞·Δg) checks
     out line by line.
   * The second-order sufficiency theorem (all multipliers > 0, so the critical cone is dir A) applies without LICQ.
   * The det values match: ratios 1.04029 and 1.05602 to 781/2000.

   The consequences (SI_loc(5, c) false for c ≤ 5; SI_thr(5, 4, T) needs T < det A ≈ 0.4062324341) are correct.
5. **2Γ₁₈ [P+C]: VERIFIED, with a corrected proof.** Own construction from the s4.json residues (`python3 v_axis18.py`,
   `python3 v_perf18.py`).
   * Eutaxy with λ = ¼ on the 8 full-support contacts holds exactly, for every σ.
   * Perfection: rank 10 mod 1000003 for all 65 536 choices.
   * The theory's evidence for non-minimality (one admissible lattice at t = 1/16) is insufficient (see above).
     I give an exact local certificate: H ∈ K₀ with ℓ_q(H) = 0 on the full-support contacts, min φ = 16/105 on the
     zero-coordinate contacts, tr M = 0, tr M² = 615399/156800 > 0. So 2Γ₁₈ is not a local minimum.
   * The "no first-order argument proves p ≤ 17 in n = 4" consequence follows.
6. **Axis lattices [P+C]/[P]: VERIFIED, and strengthened** to all 891 in n = 5 (see the table above). The evidence
   as written was logically incomplete (finite t); it is now repaired.
7. **Two-sided second-order test vacuous at 2Γ₁₈: VERIFIED.**
   * At the nonsingular choices E_σ = 0 (a tautology), and there the multipliers are 0 on the 8 zero-coordinate
     contacts by uniqueness.
   * The stated reason does not cover the 41 512 singular choices (count confirmed), where E_σ ≠ 0. I checked those
     too: Q = tr(M²) is negative definite on E_σ at every one of them (max eigenvalue −0.0659) [Num]. So Lemma 6
     detects nothing there either.
   * The descents found are one-sided (φ > 0 on some contacts).
8. **n = 3: VERIFIED.**
   * s3.json has p ∈ {1, 2, 3, 4}. The enumeration bound Pmax = 6 ≥ 3!, the hull bound, as used in REPORT §4 for
     n = 4.
   * The point Y = [[7/4, 0, −1/4], [5/4, 1, 1/4], [9/4, 1/2, 3/4]] is admissible with det 3/2, 7 pairs and p = 3
     (stratum 3), checked exactly.
   * Its local minimality is [Num], as tagged; I did not test it.
9. **n = 4 descent statistics [Num]: VERIFIED** from the jsonl files: 74 runs, 47 starting at p ≥ 5; 68 end points
   with ≥ 10 pairs, with p counts {2: 1, 3: 42, 4: 25}. The listed dets omit the near-ζ stalls 0.80846–0.80849, which
   is harmless.
10. **Routes [P]/[P+C]: VERIFIED** as mathematics:
    * (a) |X⁻¹ᵢⱼ| ≤ Σλ = n/2 holds, and upper bounds on |det X⁻¹| give lower bounds on p;
    * (b) in frame coordinates the contacts of 2Γ₁₈ have ℓ¹ norm 1 and include ±eᵢ, so the hull is the
      cross-polytope;
    * (c) |S| = 16 with Δ = 18.

    "Route (d) is the only route still open in n = 4" is a judgement, not a theorem. I did not check "Cor A.2 gives
    p ≤ 24" against the source of Cor A.2.

## Files (all new, this directory)
* `v_p6.py`: claim 4.
* `v_frames.py`: claims 2 and 8.
* `v_axis18.py`: claims 5 and 7.
* `v_perf18.py`: perfection at 2Γ₁₈.
* `v_axis_first.py`: exact local first-order descent, writing `v_axis_first_n{3,4,5}.json` and `v_axis_first_n5.log`.
* `v_axis_second.py`: exact local second-order descent (log `v_axis_second_890.log`).
* `sids15.txt`: the n = 5 strata with ≥ 15 pairs.

## Recommendations for the lead
* Replace the finite-t "certificate" in `localmin.certify_descent` with the exact local test. As a function it is
  about ten lines: φ_q(H) ≥ 0 exactly for all q, plus slope < 0, or slope = 0 with tr M² > 0. Re-tag REPORT §4
  accordingly.
* Update REPORT §4 and §0.5: stratum 890 is decided (not a local minimum), so all 891 n = 5 axis lattices with p ≥ 5
  are non-minima.
* Note in §4 that the claim about the two-sided test being vacuous also needs the singular choices
  (negative definite there, [Num]).
