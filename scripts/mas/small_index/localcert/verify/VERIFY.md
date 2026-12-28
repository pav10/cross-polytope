# Adversarial verification of the "localcert" track

28 December 2026. Verifier's files: `scripts/mas/small_index/localcert/verify/` (`replay.py`, `iso_check.py`,
`v_circulant.py`, `logs/`). Nothing outside this directory was changed. Compute: about 0.5 CPU-h, at most 2 cores.

## Method

* I read `lc.py` line by line against REPORT.md §2. I checked the proofs against THEORY Thm 5.2 and STATUS Thm B.1′,
  B.6 and B.6′.
* I wrote an **independent replay checker**, `replay.py`. `lc.Cover(record=True)` is used only to *propose* the list
  of closed boxes and the initial box. Every deciding step is redone with separate code:
  * the leaf family X(t) and f = det X(t) are rebuilt with sympy from the pickle, and the leaf identities are
    re-asserted;
  * enclosures are exact centred Taylor forms computed by sympy, not flint;
  * the window, gradient and Hessian tests are rechecked (Hessian: lc's `u` taken as data, the quadratic form
    recomputed and enclosed);
  * the adjugate-eutaxy and cell LPs are re-solved with a **different dual LP** (min z·b + U·s,
    −s ≤ Aᵀz ≤ s, z ≥ 0, Σz = 1), and the rounded z is checked exactly;
  * Krawczyk is reimplemented in exact rationals, and Newton contraction is redone without assuming uniqueness;
  * tiling is checked exactly: every box lies inside the initial box, the boxes are pairwise interior-disjoint, and
    their volumes sum to the initial box's volume;
  * the initial (`tight_box`) box is checked to contain the cell by **exact vertex enumeration** of the cell. The cell
    is bounded because the frame rows are contacts with `‖X_i‖₁ = 2` on it.
* `iso_check.py` rechecks the isolated boxes with its own code:
  * Krawczyk uniqueness;
  * a contraction to width 2⁻⁵⁵ with an exact f-enclosure, compared with D* to 60 digits from the exact root of
    z³ − 6z + 3;
  * [Num]: the l1-minimum and contact count of the critical lattice.

## Verdicts

1. **Leaf certificate soundness [P]: VERIFIED.**
   * The logic is correct line by line. On the closed cell every critical frame satisfies (W), (G), (H), (E) and (A),
     for these reasons:
     * σ ∈ {±1}ⁿ with σ·v = 2 gives ‖v‖₁ ≥ 2 (Hölder). So Thm B.1′ applies to every point of the closed cell, frame
       rows included, and X is a local minimum of |det| on all of A′.
     * |f| ≥ w > 0, so |f| = s·f is smooth near t*.
     * Thm 5.2 holds for every supporting facet, including zeros completed by +1, because τ·v = 2 still holds.
     * Minkowski: |det X| = p·det Λ ≥ p·2ⁿ/n!.
   * The Krawczyk inclusion is right: the mean value theorem is applied row by row, each Hessian entry is enclosed
     separately, and it holds for any Y. Uniqueness and existence follow by contraction plus Brouwer, and Y is
     nonsingular because ‖I − YJ‖ < 1.
   * Newton contraction keeps every zero of B in K(B) ∩ B, with outward dyadic rounding.
   * The McCormick inequalities and the implied bounds U_i are correct (|W| ≤ max(|a|,|b|)·λ ≤ (n/2)·max(|a|,|b|)).
   * The Farkas test y·b + z·b < −Σ|r_i|U_i is a valid infeasibility proof.
   * The interval split may round the midpoint with `limit_denominator`. Coverage survives even if the midpoint falls
     outside [lo, hi].
   * Caveats, not refutations:
     * `Leaf` does not assert that the n frame unit vectors are among the contacts, and `apriori_box` (B0) depends on
       this. It holds for every leaf used: n = 4 pickles (indices 0, 1, 5, 14) and `build5.make_leaf`.
     * The theorem is conditional on B1 completeness: every critical frame lies in the closed cell of some leaf.
2. **Adjugate eutaxy [P]: VERIFIED.**
   * (Σλ τᵀq)X = I gives Σλ τᵀq = X⁻¹. Multiplying by |det X| gives sign(det)·adj X. The trace gives Σν = (n/2)|det X|.
   * No inverse is needed, so rank-deficient contact matrices are handled. The `adj` index convention
     ((−1)^{i+j} M_{ji}) is correct, and sympy's `adjugate` agrees in the replay.
   * Side remark: REPORT §3 says *adjeut* fires "only where frame rows have exact-face zeros, at ζ's leaves". In set
     200, leaves 4 and 6, the frame rows have **no** zero signs (all ±1). *adjeut* fires there through the sign of ν
     only. The explanation is wrong; the test is still sound.
3. **Σλ = n/2 [P]: VERIFIED.**
   * The trace argument is correct: τ·v = 2 for every contact.
   * `faces.eutaxy_residual` hard-codes `beq = 2.0` and the bound `(0, 2)`, and the whole routine is n = 4-specific
     (17 = 1 + 16 columns).
   * Independent exact check (`v_circulant.py`): the circulant's eutaxy system has a **unique** solution, all 25
     multipliers are positive (min 1717/23430), and the sum is 5/2.
   * Patching `lc.py` to Σλ = 2 makes the vertex leaf "closed by eutaxy" at T = 2343/2000 + 10⁻⁶. With n/2 it is OPEN.
     At T − 10⁻⁶ it closes by the window test. All three reproduced.
4. **ζ gate below D* [P+C]: VERIFIED** (box counts 285 and 331 reproduced exactly).
   * The independent replay passes on both leaves:
     * leaf 4: 143 leaf boxes; 0 failures (grad 68, krawczyk 36, outside 20, adjeut 10, window 8, cell_lp 1);
     * leaf 6: 166 boxes; 0 failures (krawczyk 81, grad 40, outside 30, adjeut 9, cell_lp 5, newton 1);
     * in both, the tiling is exact and the cell lies inside the initial box.
   * Minor: the claim gives the times as "6–7 s". REPORT §3 and my reruns give 9–19 s on the loaded machine. This is
     timing only.
   * The tag [P+C] is now supported by a second implementation, `replay.py`.
5. **ζ gate above D*, isolation [P+C]: VERIFIED.**
   * Reproduced: exactly one iso box per leaf, with no open boxes. The replay of all other boxes gives 0 failures.
   * My own Krawczyk test certifies uniqueness on the iso box.
   * After my own contraction, |f|/4 is within **1.5·10⁻³⁵** (leaf 4) and **1.4·10⁻⁴¹** (leaf 6) of D*. lc's own
     enclosure is within 1.7·10⁻³⁵ and 1.1·10⁻³¹. This is far inside 2⁻⁵⁰.
   * [Num]: the point's lattice ΓX(t*) has index 4, det 0.80822000090353…, l1-minimum 2 and 15 minimal pairs, i.e.
     ζ's data.
   * The identification with Λ_ζ is correctly tagged [Num].
   * Wording: "exactly one critical point of det on the leaf family" means exactly one critical point **in that box**.
     The other boxes exclude only critical frames satisfying (W), (H), (E) and so on, not all zeros of ∇f. Read it as
     "in the box".
6. **15 G6S leaves and set 200 [P+C]: VERIFIED.**
   * G6S rerun: all 15 close below. Above, 13 close and leaves 4 and 6 are ISOLATED. This matches `logs/g6s_v2.log`
     leaf by leaf.
   * Set 200: all 9 leaves reproduced, and I replayed every one, both thresholds: 0 failures, exact tiling, cell inside
     the box.
   * Most dim 1–2 leaves close in one box by *newton*, and the replay confirms each independently.
   * The ≈ 45 s total is plausible (≈ 50 s here under load).
7. **16 synthetic n = 4 leaves [Num]: VERIFIED, with a provenance remark.**
   * The rerun of `python3 sub4.py 3,4,5,6 4 90 7` (`logs/sub4_rerun.log`, about 12 min) picks the same 16 leaves. The
     cover closes all 16 at 4(D* − 10⁻⁴), and msolve B2 says `clear` on all 16.
   * For d = 4–6 the box counts are identical to `logs/sub4.log` (17–1 179).
   * For **d = 3 they differ**: now 129, 121, 109 and 365 boxes, against 299, 299, 299 and 379 in the log.
     * `lc.py` was last modified at 08:43. `logs/sub4.log` was finished at 08:45 after a run of about 10 min. So the
       logged d = 3 rows were produced by an **earlier lc.py**.
     * The verdicts agree. The range "17–1 179 boxes" still holds.
   * The msolve outlier is real but variable: the same leaf `zsub2,3,8,9,12,13` took 164 s for B2 this time (350 s in
     the log), against 13 s for the cover. The other B2 times were 0.0–17 s.
   * Methodological note: these synthetic leaves drop contacts. Thm B.1′ needs the **full** contact set, so (G), (H)
     and (E) are not necessary conditions for real critical lattices on these families. As a comparison of verdicts and
     timings with B2 the claim is fine. It is weak as a soundness test, because B2 says "clear" and there is nothing to
     find.
8. **n = 5 plain cover does not close [Num]: VERIFIED in part.**
   * `logs/run5c.log` matches the claim: d = 7: 23.3 %, d = 8: 1.4 %, d = 9: 7.2 %, d = 10: 0.0067 %, 960–1 734
     boxes, adjeut = eutaxy = 0.
   * Rerun of d = 7 and d = 8 at 120 s (`logs/run5_rerun.log`): the same deterministic trajectory (d = 7: 17.8 % at
     1 407 boxes, versus 17.7 % at 1 395 in the original trace; d = 8: 1.03 % at 864 boxes).
   * "≥ 10⁵ boxes per leaf at d = 8" is a linear extrapolation of the closed-volume fraction. Volume fraction is a poor
     progress measure under DFS, so this is a rough guess, not a bound. [Num] is the right tag, but "at least" should
     read "roughly".
9. **Circulant data [Num]: VERIFIED, and upgradable to [P+C].**
   * `v_circulant.py` uses the rigorous coefficient bound |q_i| ≤ R·max_j |(Y⁻¹)_{ji}| with R = 20, the shortest
     row. It gives the box [−1,1]⁵, so the claim's box [−2,2]⁵ is in fact sufficient.
   * Exact results: minimum 20 (scaled to 2), 25 minimal pairs, no zero coordinates, max-det frame index 3, frame
     (0, 1, 11, 16, 17) in my enumeration order, det X = −2343/2000, det Λ = 781/2000.

## Overall

* No claim refuted.
* The soundness argument (claims 1–3) holds. Every n = 4 closure tested (set 200: 9 leaves × 2 thresholds) survives an
  independent replay.
* Corrections:
  * the explanation of why *adjeut* fires on ζ's leaves (there are no frame zeros there);
  * the claim-4 timings;
  * "at least 10⁵ boxes" is an extrapolation;
  * "exactly one critical point" is per box;
  * claim 9 can be upgraded to [P+C].
* Outstanding before any proof use: the replay checker covers only the set-200 n = 4 leaves. A general n replay
  (including the McCormick LP and n = 5 leaves) and the exact ζ containment (REPORT §6.6) are still to do.

## Rerun

```
cd scripts/mas/small_index/localcert/verify
python3 v_circulant.py                       # claims 3, 9 (~1 min)
python3 replay.py 4 -1/10000; python3 replay.py 6 -1/10000; python3 replay.py 4 1/10000; python3 replay.py 6 1/10000
python3 iso_check.py 4 1/10000; python3 iso_check.py 6 1/10000
for i in 0 1 2 3 5 7 8; do python3 replay.py $i -1/10000; python3 replay.py $i 1/10000; done
```
