# Heavy strata (14, 4, 5, 9; also 0, 2, 3): theory and triage — track "heavy-strata"

18 Dec 2026 (multi-agent theory pass; adversarially verified, see the final section). Scripts in
`scripts/mas/heavy_strata/`, prefixed `hs_` (plus `frames_strata.py`; the verifier's `interval_adm.py`, `zeta_cert.py`,
`l14cert.py`, `l9fam.py`, `descent_check.py`, `relax_attack.py`).
Tags: [P] proved here; [P+C] proof + exact computation (command given); [Num] numerical only; [Conj].

## 0. Tool: sequential polyhedral descent (validated) [Num]
`hs_descent.py SID BOUND RESTARTS SEED` minimises |det X|/p subject to ||X_i||_1 = 2 and ||cX||_1 >= 2 for every
c in Gamma_SID with ||c||_1 <= BOUND (facet linearisation, SLSQP, re-linearise until stable; half the starts near a
signed permutation, half Laplace-random). It reports the best relaxed value and the best value whose true
lambda_1 (fast_lambda1) is 2. Env: HSFILT=frac keeps only c not in Z^4 (above norm 1), HSKEEP=i,j,.. a subset.
Validation: stratum 11, BOUND 2 -> finds zeta (0.808220) and the 115/144 non-admissible relaxed point of
DEAD_ENDS A14; stratum 0, BOUND 3 -> finds zeta's index-1 frame (0.808220). (With only near-permutation starts it
missed zeta in stratum 0: keep the Laplace starts.)

## 1. Which strata contain zeta at all (any frame, not only max-det) [P+C]
`python3 frames_strata.py` (exact; all independent quadruples of zeta's 15 minimal pairs at z = 131/250,
classified by canon_group): frames of Lambda_zeta lie only in strata
**0 (831 frames), 2 (80), 3 (24), 5 (9), 11 (1, the max-det frame)**.
Consequence [P]: in strata 1, 4, 8, 9, 10, 14, 15, 17 a lattice of det <= D* would be a lattice different from
zeta in every frame; a *realization-wide* lower bound (no max-det hypothesis) is not obstructed by zeta there.
In 0, 2, 3, 5 any proof must use the max-det property (zeta itself realises those strata with det D*).

## 2. Exact admissible lattices: upper bounds and "known answers" for the stratum searches [P+C]
`hs_check9.py`, `hs_exact_fam.py <X.npy> SID [rational params]`, `hs_vertex.py`, `hs_occ.py` (exact admissibility
via exact_min_and_minimal / exact_short_vectors; strata of all frames via frames_strata.occupancy).

| lattice | det | min pairs | frames in strata | max-det stratum |
|---|---|---|---|---|
| L14(x), x = 13/100 (exact X in hs_occ.py) | 1390173/1600000 = 0.868858125 | 13 | 0,2,3,5,11,14 | **14** (unique index-5 frame) |
| family min of L14 (1-dim face family) | (3214 - 91*sqrt(91))/2700 = 0.86885753 | 13 | | 14 |
| L9(t) = rows (-t,t-1,0,1),(1,0,1-t,t),(1-t,0,-1-t,0),(0,-1-t,0,t-1), Gamma_9 basis e1,e2,(0,0,1,1)/2,(1,1,0,1)/2; t=313/1000 | 0.83875246 | 14 | 0,1,2,3,9 | **9** (unique index-4 frame) |
| L9 family min: det = (t^4+3t^2-2t+2)/2 at 2t^3+3t-1 = 0 | root of 64D^3-48D^2+93D-82, 0.8387524474 | 14 | | 9 |
| L9(1/3) | 68/81 = 0.839506 | 16 | 0,1,2,3,5,8,9,10 | 8, 9, 10 (7 index-4 frames) |
| X = [[-7,2,7,-6],[5,17,0,0],[4,1,-11,-6],[21,0,-1,0]]/11 in Gamma_4 | 12468/14641 = 0.851581 | 13 | 0,2,3,4,5,11 | 11 |

* The L14 and L9 critical points are strict minima of |det| along their 1-dim face families (exact eliminants
  60x^2-92x+11 and 2x^3+6x^2+9x+4; Hessian of |det| positive) [Num for the algebraic point; exact at the rational
  points listed]. They are the analogues of zeta for strata 14 and 9: **(corrected by the verifier: L14 and L9 are NOT local minima of det, see the final section; use them as
  validation gates only for realization-wide searches without local-minimum prunes)** for any
  stratum-14 / stratum-9 search (B1 must reach their contact sets; B2 must report their critical value above the
  window). L14's 13 frame-coordinate contacts (numerators over 5) are listed by `hs_an.py hsX_14_2_3.npy 14`.
* Realization-wide upper bounds (any frame): 1 <= 0.83875 (L9), 4 <= 0.85158, 8, 10 <= 68/81, 9 <= 0.83875,
  14 <= 0.86886. The older triage numbers (stratum 4: 0.891, catalog stratum 14: 1.0) were not infima.

## 3. Stratum 14 (p = 5, Gamma = Z^4 + Z g, g = (1,1,2,2)/5; 16 572 Stage-A sets, 9.6e9 B1 nodes)

**Update.** STRATUM14_SIGNS uses the fourteen tests in §3.3 to
prove D > 81/100 in all sign patterns, excluding stratum 14. The sharp value conjecture remains open.

### 3.1 Short vectors and budgets [P] (`hs_shells.py`)
No unit shell beyond the frame. Mod +-, Gamma \ Z^4 has: norm 6/5 (budget 2/5): (1,1,2,2), (2,2,-1,-1);
7/5: (1,1,-3,2), (1,1,2,-3), (2,-3,-1,-1), (3,-2,1,1); 8/5: (1,1,-3,-3), (3,3,1,1); 9/5: 4 vectors; 2: 8 vectors
(all numerators /5). Every coordinate-section group Gamma ∩ R^T (|T| <= 3) is Z^T, so the coordinate-section,
block and layer tools have nothing to act on (no axis-row or facet forcing).

### 3.2 Structure lemma [P]
Let a,b,c,d be the frame rows, A = a+b, B = c+d, u = gX = (A+2B)/5, w = (2g - e3 - e4)X = (2A-B)/5.
(i) Lambda = Zu + Zw + Za + Zc and det Lambda = |det(u,w,a,c)|; A = u+2w, B = 2u-w; Lambda ∩ span(A,B) = L := Zu+Zw.
*Proof.* Lambda = ZX + Zu; b = A - a, d = B - c, A = u+2w and B = 2u-w lie in Zu+Zw+Za+Zc, and w = 2u - c - d.
det(A,B,a,c) = det(u+2w,2u-w,a,c) = -5 det(u,w,a,c), and det(A,B,a,c) = det(b,d,a,c) = ±det X; so
det(u,w,a,c) = ±det X/5 = ±det Lambda, hence the four vectors are a basis. The section statement follows since
a, c are independent modulo span(A,B) (det X ≠ 0). ∎
(ii) ||A||_1 >= 3 and ||B||_1 >= 3; more precisely ||A|| + 2||B|| >= 10 and 2||A|| + ||B|| >= 10.
*Proof.* ||A+2B|| = 5||u|| >= 10 and ||2A-B|| = 5||w|| >= 10; triangle inequality and ||A||,||B|| <= 4. ∎
So rows 1,2 (and rows 3,4) are nearly sign-compatible: their total opposite-sign overlap
sum_k min(|X_1k|,|X_2k|)[X_1k X_2k < 0] is <= 1/2.
(iii) L has ||u||,||w||,||u+w||,||u-w|| >= 2 (vectors (1,1,2,2),(2,2,-1,-1),(3,3,1,1),(1,1,-3,-3)) and
||u+2w||, ||2u-w|| in [3,4].
Geometric form of the 20 non-integral constraints of norm <= 2: u must be at l1-distance >= 2 from the ten
points 0, c, d, c+d, a, b, a+c, a+d, b+c, b+d (and similarly w with the roles of the pairs swapped).

### 3.3 A small relaxation reproduces the stratum's minimum [Num]
* All 36 vectors of norm <= 2: relaxed minimum 0.868858 (9 000+ starts, 6 seeds), attained by L14 (admissible).
* Only the 20 non-integral ones (HSFILT=frac): 0.868858. Integral ones only (+ norm < 2): 0.5833 (7/12).
* Greedy elimination (`hs_greedy.py 14 20 0.85`): **14 vectors suffice**: norms 6/5 and 7/5 (6 vectors) plus the
  8 norm-2 vectors u - X_i - X_j, w - X_i + X_j (i in {1,2}, j in {3,4}): numerators
  (3,-2,-4,1),(1,-4,2,-3),(2,-3,-1,4),(4,-1,-2,3),(3,-2,1,-4),(4,-1,3,-2),(2,-3,4,-1),(1,-4,-3,2).
  Dropping any one of the 8 norm-2 vectors, or using norm <= 9/5 only, drops the relaxed minimum to 7/12 or 0.
* **Conjecture 14.R [Conj, strong Num].** If ||X_i||_1 = 2 and ||cX||_1 >= 2 for these 14 vectors c, then
  |det X|/5 >= (3214 - 91 sqrt 91)/2700 ≈ 0.86886 (> 81/100). Equivalently every admissible realization of
  stratum 14, max-det or not, has det >= 0.8689, with equality only at L14's orbit.
  A proof would remove stratum 14 completely: **9.6e9 B1 nodes, ≈ 29 000 CPU-h, 16 572 Stage-A sets, i.e. ~90 %
  of all remaining B1 work** (strata 1-5, 8-10 together ≈ 9.4e8 nodes). Slack 7.5 % over D*, the largest of any
  stratum that does not contain zeta (compare stratum 30's proof, slack 7.8 %).
  Route: COMMON_FACET §3c programme on 14 constraints in the coordinates (u, w, a, c) of §3.2: per-coordinate
  form of the 8 norm-2 constraints, then a local configuration theorem at L14 (1-dim face family, strict min).

## 4. Stratum 9 (p = 4; 2 159 sets, 1.6e8 nodes)
Gamma_9 = Z^4 + <(0,0,1,1)/2, (1,1,0,1)/2>. Unit shell (0,0,1/2,±1/2): rows 3,4 support-disjoint [P,
THEORY_REVIEW §2]. Norm 3/2 (budget 1): (1/2,±1/2,±1/2,0), (1/2,±1/2,0,±1/2). Norm 2 non-integral: (0,0,1/2,±3/2)
etc. and (0,1,±1/2,±1/2), (1,0,±1/2,±1/2).
[Num] Relaxation by the 22 non-integral vectors of norm <= 2: minimum 0.8387524 = L9's (3 000 starts); greedy:
**18 suffice** (shell 2 + norm-3/2 8 + the 8 vectors (0,1,±1/2,±1/2), (1,0,±1/2,±1/2)).
**Conjecture 9.R [Conj]:** these 18 constraints force det >= root of 64D^3-48D^2+93D-82 ≈ 0.83875 (3.5 % over
81/100). A proof would remove 1.6e8 nodes (≈ 500 CPU-h). Since L9's frames also lie in stratum 1 and 68/81's in
8, 10, a single "pair + half-vectors" lemma might cover 1, 8, 9, 10 (together 3.6e8 nodes); but the pair-only
version is numerically false (DEAD_ENDS B17), so it must use the norm-3/2 vectors.

## 5. Stratum 4 (p = 3; 3 807 sets, 3.1e8 nodes)
Unit shell (0,1,1,1)/3: rows 2-4 on a common facet sigma (FACET_LAYERS §2 argument with c_1 = 0) [P];
Gamma = Z e_1 ⊕ Gamma_234, sigma.Lambda = (sigma.X_1)Z + 2Z (no layer theorem: sigma.X_1 is free).
[Num] Relaxations with norm <= 2 (and <= 3) vectors degenerate (relaxed det -> 0, or 2/3), so stratum 4 needs
long vectors or the max-det property. Realization-wide inf <= 12468/14641 = 0.8516 (exact lattice above), but that
lattice's max-det frame is in stratum 11, so it is not a stratum-4 critical configuration; the max-det-restricted
infimum is unknown (old probe: 0.891). No reduction proved.

## 6. Stratum 5 (p = 3; 581 sets, 2.6e8 nodes), and 0, 2, 3
Gamma_5 = Z^4 + Z(1,1,1,1)/3: shell norm 4/3 (budget 2/3) (1,1,1,1)/3, norm 5/3 (budget 4/3) four vectors.
Zeta has 9 frames in stratum 5 (and 831/80/24 in 0/2/3) [P+C, §1], so no realization-wide argument can exclude
5, 0, 2, 3: every proof must use max-det (Thm 6.1: all quadruple minors <= 1 in frame coordinates). Cheap closure
by theory: not found. Computationally 0 (4e4 nodes) and 3 (8e4) are already negligible; 2 (1.7e7) is ≈ 50 CPU-h.

## 7. What transfers to C_n, n >= 5
* Before any search, compute for each stratum (a) which strata the conjectured optimum's frames occupy
  (frames_strata.py works in any dimension with the strata machinery) and (b) the realization-wide infimum by
  polyhedral descent. Strata not containing the optimum and with slack can be attacked by small relaxations;
  strata containing it need the max-det property.
* In dimension 4 the realization-wide minimum of strata 9 and 14 is already pinned down by <= 18 short
  (norm <= 2, non-integral) Gamma-vectors, unlike stratum 11, which needs a vector of norm 11/4 (DEAD_ENDS A14).
* Several strata share their best lattices (L9 lives in 1 and 9; 68/81 in 8, 9, 10; zeta in 0, 2, 3, 5, 11):
  the frame-swap canonical assignment is essential, and stratum-wide proofs should be phrased per lattice family.

## Adversarial verification (18 Dec 2026)

An independent verifier agent tried to refute every claim above, with its own code (paths below are the
original scratch locations; the scripts that matter were copied to `scripts/mas/` and `scripts/stratum15_bb/`).
Where it disagrees, its correction is authoritative and has been applied in the text where marked.

**Overall.** Most of the exact claims hold, and two can be strengthened. One substantive error: L14 and L9 are not local minima of det, so the proposed 'B1 must reach / B2 must report' validation gates are unsound under eutaxy/local-min pruning.

Upgrades [P+C]:
* Claim 1 holds at ζ itself, not only at the rational stand-in. B(z) has the same 15 contacts on an interval that brackets both ζ and 131/250.
* The algebraic family minima are attained by admissible lattices. L14 at the root of 60x²−92x+11 has exactly 13 contacts; L9 is admissible on all of [3/10, 1/3] and has exactly 14 contacts at t₀. Both face families are exactly 1-dimensional.
* Method: Lipschitz bound plus exact piecewise-linear minima (scripts in scratch:adv_hs/; run python3 interval_adm.py, zeta_cert.py, l14cert.py, l9fam.py).

Error (exact counterexamples):
* L14 + E/100 is admissible with det 0.86528 < det L14, and L9 + E/100 is admissible with det 0.83595 < D₉. The direction E comes from a first-order descent LP: slope −0.44 for L14, −0.37 for L9, and 0 for the ζ control (descent_check.py).
* So they violate eutaxy for some facet choice. The eutaxy prunes (Lemma B.6 and B.6′) may legitimately discard them, and the gates could fail on correct code.
* They remain valid upper bounds on each stratum's infimum over all admissible lattices with such a frame, and valid known answers for relaxation searches or B1/B2 runs with eutaxy=False. The minimum over local minima in strata 14 and 9 may be strictly higher.

Structure lemma (claim 4): proof correct as written.

Conjectures 14.R and 9.R: not refuted. An independent sign-polytope search with a det-sign-change test reproduces 0.8688576 and 0.8387525 and finds no det-0 configuration. It was validated by reproducing 7/12 when a constraint is dropped.

Wording fixes:
* Claim 1 consequence: for 0, 2, 3 and 5, a bound that ignores max-det must be tight at ζ (zero slack). It does not show that bounds for the other strata exist.
* Savings: the 29 000 CPU-h may be overstated about 1.7×, since the same Knuth sampler overestimated stratum 11 by that factor. The 90 % excludes strata 15 and 17.

No computation is removed yet. Everything depends on proving 14.R or 9.R. Notes: scratch:adv-heavy-strata.md.

* **VERIFIED** — 1. Frames of Λ_ζ lie only in strata 0 (831), 2 (80), 3 (24), 5 (9), 11 (1). Consequence: strata 0, 2, 3, 5 cannot be closed without the max-det property.
  - *Reason:* I reran frames_strata.py and got the same Counter. All 945 nonsingular quadruples classify, with no unmatched keys. Their z = 131/250 is a rational stand-in for ζ, so I checked it represents ζ. I wrote an exact interval certificate (adv_hs/interval_adm.py, zeta_cert.py). On [5239/10000, 5241/10000], which brackets ζ and contains 131/250, B(z) is admissible and the same 15 contacts have norm exactly 2 throughout. So the coordinates, and hence the frame strata, at 131/250 are those of ζ. The count is now [P+C] at ζ itself. The wording of the consequence is overstated.
  - *Fix:* Restate the consequence as follows. In strata 0, 2, 3 and 5, any bound that ignores max-det or the frame-swap assignment must be tight at ζ (zero slack), so no relaxation with slack can close them, and strict exclusion needs max-det. A tight realization-wide proof is not logically excluded, but for stratum 0 it is essentially Theorem Z itself. For 1, 4, 8, 9, 10, 14, 15 and 17, ζ is no obstruction. That is all the claim shows, not that such bounds exist; stratum 4 already looks bad.
* **REFUTED** — 2. L14: an admissible lattice with 13 minimal pairs, a unique max-det frame of index 5 in stratum 14, det 1390173/1600000 at x15 = 13/100, family minimum (3214−91√91)/2700, eliminant 60x²−92x+11 (strict minimum). Prop…
  - *Reason:* The exact facts are true and can be strengthened. I reran hs_occ.py: the counts match and (5,14):1 is the only index-5 frame. My l14cert.py shows the face family of the 13 contacts is exactly 1-dimensional, with det = (40x³−92x²+22x−57)/64, critical polynomial 60x²−92x+11, and minimal polynomial of |det| matching (3214−91√91)/2700. interval_adm certifies admissibility with exactly these 13 contacts on [1307/10000, 1308/10000], which brackets the root. So the algebraic minimum is admissible [P+C], not just [Num]. The gate claim is false. L14 is not a local minimum of det among admissible lattices. At the critical point, a first-order descent LP over all sign choices for zero coordinates gives slope −0.44 (control: ζ gives 0). Exact confirmation (descent_check.py): L14 + E/100 with rational E is admissible with det 0.86528 < 0.86886, and this holds for every step 1/100 to 1/10000. The descent pushes the frame rows above norm 2, so the lattice leaves stratum 14. By LP duality, eutaxy (Thm 5.2) fails for some facet choice. The eutaxy prunes (Lemma B.6 and B.6′), which are justified only at local minima, may therefore legitimately discard this leaf. A gate requiring 'B1 must reach it, B2 must report it' could fail on correct code.
  - *Fix:* Keep L14 as an exact [P+C] upper bound on stratum 14's infimum over all admissible lattices with a stratum-14 frame, attained at the algebraic point. Use it as a known-answer test only for searches that cover all such lattices, not just local minima: the relaxation, and B1/B2 with eutaxy=False and without local-minimum prunes. State explicitly that it is not a local minimum, so the minimum over local minima in stratum 14 may be strictly higher.
* **VERIFIED** — 3. L9(t) family in stratum 9: det = (t⁴+3t²−2t+2)/2, admissible at t = 3/10, 313/1000, 1/3, minimum D₉ (root of 64D³−48D²+93D−82) at 2t³+3t−1 = 0. At t = 313/1000: 14 pairs and a unique max-det frame in stratum 9. At …
  - *Reason:* All the exact statements check out and can be strengthened. det X/4 = t⁴/2+3t²/2−t+1 symbolically, and the resultant gives 64D³−48D²+93D−82. The face family of the 14 contacts is exactly 1-dimensional and equals L9(t) (l9fam.py, with x15 = t−1). interval_adm certifies admissibility on all of [3/10, 1/3], with the 14 contacts identically 2. Two extra vectors reach norm 2 only at t = 1/3, giving the 16 pairs there. On [3129/10000, 3130/10000], which brackets t₀, the 14 contacts are exactly the minimal vectors, so D₉ is attained by an admissible lattice [P+C]. The frame counts from hs_occ.py match, including (2,1):32: L9 also has frames in stratum 1. The 'validation gate for strata 9, 8, 10' part has the same defect as claim 2. L9 is not a local minimum among admissible lattices: the descent LP slope is −0.37, and exactly, L9 + E/100 is admissible with det 0.83595 < D₉. The 3.5 % slack bound for a joint realization-wide proof of 1, 8, 9, 10 is correct.
  - *Fix:* Upgrade the algebraic minimum to [P+C] (rerun: python3 adv_hs/interval_adm.py). Drop the 'B1/B2 must report it' gate, or restrict it to searches without local-minimum prunes. L9 and the 68/81 lattice are realization-wide upper bounds, not local minima.
* **VERIFIED** — 4. Stratum 14 structure lemma: (u,w,a,c) is a basis of Λ with det Λ = |det(u,w,a,c)|; Λ ∩ span(A,B) = Zu + Zw; ||A||+2||B|| ≥ 10 and 2||A||+||B|| ≥ 10, so ||A||, ||B|| ≥ 3 and the opposite-sign overlap is ≤ 1/2; ||u||…
  - *Reason:* I checked every step. Γ14 = Z⁴ + Z(1,1,2,2)/5 (strata.json residues). w = (2g−e3−e4)X ∈ Λ. A = u+2w and B = 2u−w hold. b = A−a and d = B−c, so the span of (u,w,a,c) is Λ. det(A,B,a,c) = det(b,d,a,c) = ±det X, and the change of basis (u,w) → (A,B) has det −5, so |det(u,w,a,c)| = |det X|/5. (ii) follows from the triangle inequality with ||A||, ||B|| ≤ 4. The overlap bound comes from ||a+b|| = 4 − 2·overlap. (iii): u+w = (3,3,1,1)/5·X and w−u = (1,1,−3,−3)/5·X. Sections: k·g mod Z⁴ has all four coordinates nonintegral for k = 1..4, so any non-integral Γ element has full support. The claim 'the section/block/layer tools have nothing to work with' is informal but correct as far as coordinate sections go.
* **UNCLEAR** — 5. Conjecture 14.R: ||X_i|| = 2 plus ||cX|| ≥ 2 for the 14 listed Γ vectors forces |det X|/5 ≥ (3214−91√91)/2700. Dropping any one of the 8 norm-2 vectors drops the minimum to 7/12 or 0. Savings: 9.6·10⁹ nodes, about …
  - *Reason:* It is tagged [Num]/[Conj], and I could not refute it. All 14 vectors lie in Γ14 with the stated norms. The 8 norm-2 vectors are ±(u − e_i − e_j) and ±(w − e_i + e_j). Note (3,−2,1,1)/5 = u+w−b = a−w. I ran an independent search (adv_hs/relax_attack.py), which is not hs_descent.py. It fixes sign data, so each candidate region is a polytope, and checks whether det takes both signs on it (that would make det = 0 feasible). It then runs a trust-region sequential-LP descent. Over 1500 starts it found best 0.8688576 and never a polytope with det of both signs. The tool reproduces 7/12 when vector 6 or 13 is dropped; dropping vector 2 ran into a singular matrix, consistent with det → 0. The savings arithmetic matches STATUS §4: 9.6·10⁹ nodes, 16 572 sets, 29 000 CPU-h, and 9.6/10.5 ≈ 91 % of the listed B1 estimates. Two caveats. The same Knuth sampler overestimated stratum 11 by 1.7×. And the 90 % excludes strata 15 (over 64 000 Stage-A sets) and 17. A realization-wide bound above D* would remove stratum 14 soundly, including under the frame-swap assignment. Since L14 is not a local minimum (claim 2), the conjectured bound is the minimum over all stratum-14 realizations, not over local minima, which is the correct target for a relaxation proof.
  - *Fix:* Keep it tagged [Conj], with independent numerical support. Quote the saving as 'up to ≈ 2·10⁴–3·10⁴ CPU-h (the Knuth sampler overestimated stratum 11 by 1.7×); about 90 % of the listed B1 estimates, excluding strata 15 and 17'.
* **UNCLEAR** — 6. Conjecture 9.R: the 18 listed Γ₉ vectors force det ≥ D₉ ≈ 0.83875. Savings: 1.6·10⁸ nodes (about 500 CPU-h); a per-family version might also cover 1, 8, 10.
  - *Reason:* The vector lists are correct: the unit shell (0,0,½,±½), the eight norm-3/2 vectors, and the eight norm-2 vectors (0,1,±½,±½) and (1,0,±½,±½), all in Γ₉. My independent attack (relax_attack.py 9, 1500 starts) gives 0.8387525 = D₉, with no det-0 polytope. So it is not refuted, and it remains [Conj]. The 500 CPU-h figure follows from 1.6·10⁸ nodes at 0.011 s/node. The extension to 1, 8, 10 is speculative, and the notes say so.
* **VERIFIED** — 7. Strata 4 and 5: the stratum-4 structure (rows 2–4 on a common facet, Γ = Ze1 ⊕ Γ₂₃₄); an exact admissible lattice with X = [[-7,2,7,-6],[5,17,0,0],[4,1,-11,-6],[21,0,-1,0]]/11, det 12468/14641, 13 pairs, frames in …
  - *Reason:* I reran hs_vertex.py and got the same X, det 12468/14641, 13 minimal pairs, and Counter {(1,0):430, (2,2):44, (2,3):14, (3,4):6, (3,5):4, (4,11):1}. The common-facet argument holds: ||X2+X3+X4|| ≥ 6 = the sum of the row norms forces a common closed orthant. STATUS line 140 shows the old 0.891 came from probe_common_facet, a search over all admissible lattices with a stratum-4 frame, not only max-det frames. So 12468/14641 does correct it as an upper bound on that infimum. I did not check that the relaxations collapse; it is tagged [Num]. Stratum 5 holding 9 of ζ's frames is confirmed (claim 1).
