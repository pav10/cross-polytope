# Small-index track, numerics: looking for counterexamples (28 Dec 2026)

Directory: `scripts/mas/small_index/numerics/`. Tags: [P] proved, [P+C] proved with an exact computation (the rerun
command is given), [Num] numerical, [Conj]. Conventions as in STATUS §0, with 4 replaced by n. Rows of Y are a basis
and v = qY. Admissible means ‖v‖₁ ≥ 2 on Λ∖0. The max-det index p is the largest |det| over n-subsets of
minimal vectors, in basis coordinates. This equals [Γ : ℤⁿ] for a max-det frame.

## 0. Result

**The local form of the small-index lemma is false in n = 5 [P+C].** The local form says: a strict local minimum
of det among admissible lattices has p ≤ 4. The runs found **107 exactly certified strict local minima with
p ≥ 5**: 65 with p = 5, 32 with p = 6, 9 with p = 7 and 1 with p = 8.

The simplest one is rational. Λ = ℤ⁵Y with Y = M/79, where

    M = [[-21, 40, 27,-38,-32], [31, 20, 36, 14,-57], [-37,-42, 37,-28, 14], [39,-17, 34,-54,-14], [-42,-56,-28, 12,-20]]

* det Λ = 1262325564/79⁵ = 0.4102380…; λ₁ = 2 exactly.
* 26 minimal pairs, contact rank 25 = n² (a vertex), p = **7**, 3 max-det frames.
* The frames lie in strata 45 and 47. Stratum numbers in this report are indices into
  `scripts/mas/strategy_review/frontD/s5.json`.
* One contact has a zero coordinate. Both linear pieces have strictly positive exact multipliers.
* Rerun: `python3 vertex_example.py` (about 5 s).

**This does not refute the conjecture as the lead may intend it.** If the lemma is about the *critical* (globally
optimal) lattice, it survives. In n = 5 the p ≥ 5 minima found all have det ≥ 0.40221668, which is 3.0 % above the
Cools–Govaert circulant 781/2000 (p = 3) [Num]. In n = 4 **no** local minimum with p ≥ 5 was found [Num]. So a
proof of the lemma must use global information, for example a det lower bound for the p ≥ 5 strata that beats the
best known lattice. A purely local argument (eutaxy, perfection, second order) cannot work in n = 5.

## 1. Tools (all new, in this directory)

| file | what it does |
|---|---|
| `sidescent.py` | Randomised descent, rewritten from `higher_dim/descent5.py` [search only]. Trust-region LP on the linearised contact constraints. LLL reduction. Signs of near-zero coordinates are chosen at random. Every step is re-checked by float admissibility. Then it classifies the end point: contacts, rank, zeros, p, frames, float KKT, Newton polish on the face, Hessian. Start modes: `random`; `strata` (Λ = ΓX with Γ a stratum, p in [PMIN, PMAX], X = 2I + noise); `stratum:ID`. |
| `certify.py` | **Exact certificate** that a numerical end point is near a strict local minimum, and its p (method below). |
| `summarize.py` | Groups runs into distinct minima, keyed by (n, det to 1e-8, pairs, rank, p). Certifies one representative of each and prints the p distribution. Writes `results/sum{3,4,5}.json`. |
| `examples.py` | Re-certifies every minimum with p ≥ 5 and finds the stratum of each max-det frame (Γ = ℤⁿT⁻¹, canonical form from `higher_dim/strata_n.py`). Writes `results/examples_p_ge5.json`. |
| `vertex_example.py` | The rational p = 7 example above, rebuilt exactly from its contact set. |
| `known_answers.py` | Gate for `certify.py` (§2). |
| `perturb_check.py` | [Num] independent check: random perturbations, rescaled to λ₁ = 2, never lower det. |

**Method of `certify.py`.** It uses exact rational arithmetic, intervals with Fraction endpoints rounded outward to
2⁻¹⁶⁰, and Python-integer determinants. Floats are used only to locate.

1. **Face.** A is the set of Y with s_q·(qY) = 2 and (qY)_j = 0 on zero coordinates, for all contacts q. It is solved
   exactly by rref, giving the affine parametrisation y = y₀ + Σ t_k K_k with d = dim A. Then f(t) = det Y(t) is
   computed exactly in a sparse ℚ[t] ring.
2. **Critical point.** If d = 0, Y* = y₀ is exact. If d > 0, a Krawczyk test runs on a box of radius 10⁻²⁵ around
   the Newton point: K(T) ⊂ int T proves a unique zero t* of ∇f in T.
3. **On the whole box:**
   * (a) every nonzero coordinate of qY keeps its strict sign;
   * (b) no other lattice vector has ‖·‖₁ ≤ 2. This uses `cp4.lattice.exact_short_vectors` at the centre to radius
     2 + 1/50, plus a rigorous perturbation bound n·ε·‖q‖₁ for the box and for vectors outside that radius;
   * (c) for every linear piece, given by a sign choice on the zero coordinates, ∇|det| = Σ λ_q b_q with every
     λ_q > 0. When the b_q are dependent, a fixed exact left-kernel vector is added;
   * (d) for every piece, the Hessian of |det| on ker(B_u) is positive definite. This is exact Sylvester for
     H_c − μI plus a Frobenius bound for the box.
4. **Sufficiency [P].** Near Y*, admissibility is the union over pieces of finitely many linear-constraint sets.
   KKT with strictly positive multipliers plus positive definiteness on the critical subspace is the standard
   second-order sufficient condition. So Y* is a strict local minimum on every piece, hence among admissible
   lattices. Y ↦ ℤⁿY is a local homeomorphism onto the space of lattices.
   * If ker(B_u) is not inside the face directions, the tool stops with `piece_kernel_larger` rather than claim
     anything.
5. **Index.** p = max |det| over n-subsets of the contacts, as exact integers. The tool also counts the frames
   that attain it.

## 2. Validation (gate) [P+C]

Rerun: `python3 known_answers.py` (about 10 s). Output: `ALL PASS`.

* n = 3: circ(3,−2,1)/3 is certified, det 38/27, 7 pairs, p = 2.
* n = 4: B(ζ) is certified, det D*, 15 pairs, rank 13, face dim 3, p = 4, one max-det frame. This matches STATUS 1.4,
  1.5 and 1.7.
* n = 5: circ(−1,−4,4,5,6)/10 is certified, det 781/2000, 25 pairs, rank 25, p = 3, 90 max-det frames. This matches
  frontD's `cg_frame.py` and `cg_rank.py`.
* Negative control: ζ with one contact dropped is not certified (`adm_fail`).
* The descent re-finds 38/27 in n = 3 (627/638 runs), D* in n = 4 (399/1671 runs) and 781/2000 in n = 5 (from both
  random and strata starts).

## 3. Runs

All runs used one thread each, at most 2 at a time; about 2.8 CPU-h in total.

| n | runs | starts | distinct end points | certified strict local minima |
|---|---|---|---|---|
| 3 | 638 | random | 2 | 1 (38/27) |
| 4 | 1 671 | 529 random; 430 in p ≥ 5 strata; 223 / 213 / 224 seeded in strata 14 / 15 / 17 (SIGMA = 0.3); 15 test | 12 | 10 |
| 5 | 905 | 458 random; 447 in p ≥ 5 strata (213 over all p ≥ 5, 234 over p ∈ {5,6,7}) | 325 | 323 |

Rerun, writing to `results/`:

```
python3 sidescent.py 3 100000 240 23 random results/r3_random.jsonl
python3 sidescent.py 4 100000 600 21 random results/r4_random.jsonl
PMIN=5 python3 sidescent.py 4 100000 600 22 strata results/r4_strata.jsonl
SIGMA=0.3 python3 sidescent.py 4 100000 240 314 stratum:14 results/r4_s14.jsonl     # likewise 315 stratum:15, 317 stratum:17
python3 sidescent.py 5 100000 2400 11 random results/r5_random.jsonl
python3 sidescent.py 5 100000 1500 12 random results/r5_random2.jsonl
PMIN=5 python3 sidescent.py 5 100000 1200 24 strata results/r5_strata.jsonl
PMIN=5 PMAX=7 python3 sidescent.py 5 100000 1200 25 strata results/r5_strata567.jsonl
python3 summarize.py results/sum5.json results/r5_*.jsonl results/t5*.jsonl     # likewise sum4, sum3
python3 examples.py results/examples_p_ge5.json results/sum5.json            # about 3 min
```

* `r5_random.jsonl` and `r5_strata.jsonl` came from an earlier version of `sidescent.py`. Its LP took every vector
  with ‖v‖₁ ≤ 2 + 6n·step; it was 2.5× slower but gave the same minima.
* Runs stop on a time limit, so a rerun gives the same seeds but a different number of runs.

## 4. Results by dimension

### n = 3 [Num, with one [P+C]]

* One certified minimum: 38/27, p = 2 [P+C].
* The other 11 runs stalled at det 3/2 (p = 1). That point is not a KKT point: the float LP finds a degenerate or
  negative multiplier, and `certify.py` stops with a singular Newton system. It is not a local minimum.

### n = 4 [Num, each minimum [P+C]]

| det | pairs | rank | face dim | p | frames | times found | certified |
|---|---|---|---|---|---|---|---|
| 0.80822000 (D*) | 15 | 13 | 3 | 4 | 1 | 399 | [P+C] |
| 0.81212172 | 14 | 13 | 3 | 3 | 3 | 431 | [P+C] |
| 0.81370850 | 14 | 13 | 3 | 3 | 3 | 541 | [P+C] (1 zero coordinate) |
| 0.81884038 | 14 | 14 | 2 | 3 | 3 | 224 | [P+C] (1 zero coordinate) |
| 0.82020927 | 14 | 13 | 3 | 3 | 3 | 18 | [P+C] |
| 0.82227058 | 14 | 13 | 3 | 3 | 3 | 33 | [P+C] |
| 0.84666800 | 13 | 13 | 3 | 2 | 25 | 18 | [P+C] |
| 0.86442585 | 14 | 13 | 3 | 4 | 1 | 2 | [P+C] |
| 0.87148088 | 14 | 13 | 3 | 4 | 1 | 1 | [P+C] |
| 0.89987621 | 13 | 13 | 3 | 3 | 3 | 1 | [P+C] |
| 8/9 | 13 | 13 | 3 | 3 | 3 | 1 | not certified (degenerate KKT, Krawczyk fails) |
| 8/9 | 16 | 16 | 0 | **18** | 1 | 2 | **not a local minimum** [Num], see below |

* **Distribution of p over the 1 671 runs:** {2: 18, 3: 1 249, 4: 402, 18: 2}. Over the certified minima:
  {2: 1, 3: 6, 4: 3}.
* **No local minimum with p ≥ 5 was found [Num].** This includes the 660 starts seeded in strata 14 (p = 5) and
  15, 17 (p = 6), and the 430 starts in all p ≥ 5 strata.
  * Seeds in stratum 14 ended at p ∈ {2, 3, 4} except for one run (p = 18, the point below).
  * Seeds in strata 15 and 17 always ended at p ∈ {2, 3, 4}.
  * **In n = 4, high-index starts always descend into low-index strata, except at the degenerate point below.**
* **The p = 18 point.** Its det is 8/9 = 16/18, and in a max-det frame it is the axis lattice 2Γ₁₈. All 16
  contacts lie on lower-dimensional faces of 2C₄: 16 zero coordinates in total.
  * There are 2¹⁶ linear pieces. The 65 536 pieces split into 41 512 with a singular constraint matrix and
    24 024 with a zero multiplier, so it is first-order degenerate.
  * A trust-region descent capped at step t (10 steps) reaches det 8/9 − c·t² for t = 10⁻⁴, 10⁻⁵, 10⁻⁶, with
    c ≈ 34–41 (decreases of 3.4·10⁻⁷, 3.7·10⁻⁹, 4.1·10⁻¹¹). Points at distance O(t) have lower det.
  * So it is a degenerate saddle, not a local minimum [Num]. Perturbations of size ≥ 10⁻³ descend to D*, 0.8137 and
    other minima. (Scratch scripts for this test were not kept; the test is a capped run of `descend`.)
  * Its frames lie in stratum 18 (p = 18), excluded in Theorem Z's chain.
* **Gap of p ≥ 5 configurations in n = 4.** No local minimum with p ≥ 5 exists in the sample. The only stationary
  p ≥ 5 point met is the 8/9 saddle, 10 % above D*.

### n = 5 [Num, each minimum [P+C]]

* **Distribution of p over 905 runs:** {3: 95, 4: 571, 5: 145, 6: 83, 7: 10, 8: 1}. So 26 % of runs end at p ≥ 5.
* Over the 325 distinct minima: {3: 24, 4: 193, 5: 66, 6: 32, 7: 9, 8: 1}.
* 323 of them are certified [P+C]. The other two, at 0.40069084 (p = 4) and 0.40517727 (p = 5), stopped with
  `piece_kernel_larger` (zero-coordinate pieces). They are numerically KKT, but no claim is made.
* **Best det per p [Num, each value certified as a strict local minimum]:**

| p | best det | vs 781/2000 | data of the best |
|---|---|---|---|
| 3 | 0.39050000 = 781/2000 | 0 | 25 pairs, rank 25, vertex (Cools–Govaert circulant) |
| 4 | 0.40069084 | +2.6 % | 25 pairs, rank 24 (not certified, see above); best certified p = 4: 0.40178013 |
| 5 | 0.40221668 | +3.0 % | 22 pairs, rank 22, face dim 3, 1 frame, stratum 25 |
| 6 | 0.40623243 | +4.0 % | 22 pairs, rank 22, face dim 3, 1 frame, stratum 37 |
| 7 | 0.40772730 | +4.4 % | 25 pairs, rank 24, face dim 1, 3 frames, stratum 47 |
| 8 | 0.41329654 | +5.8 % | 23 pairs, rank 23, face dim 2, 1 frame, stratum 79 |

* **Strata of the max-det frames of the 107 certified p ≥ 5 minima** (minima counted per stratum; s5.json index:
  generator):
  * p = 5: 25 (1,1,1,1,2)/5 in 5 minima; 26 (1,1,1,2,2)/5 in 63.
  * p = 6: 37 (0,2,2,2,2)/6 + … in 29; 38 in 2; 39 in 8.
  * p = 7: 45 (1,1,1,2,3)/7 in 5; 47 (1,1,2,2,3)/7 in 7.
  * p = 8: 79 in 1.
  * Only 8 of the 891 p ≥ 5 strata occur.
* Face dimensions of these 107 minima: {0: 1, 1: 7, 2: 24, 3: 54, 4: 20, 5: 1}. 73 of the 107 were found only once,
  so the landscape is far from sampled. The best det per p is only an upper bound for the true best local
  minimum with that p.
* **High-index starts do not prefer low-index ends.** Seeds in p ≥ 17 strata ended at p ≥ 5 in 34/131 runs, seeds
  in p = 8–16 in 20/74, seeds in p = 5–7 in 58/242, and random starts in 127/458. Thirteen runs ended at a larger p
  than their seed stratum.
* **Independent check [Num]:** `perturb_check.py` on the best p = 5 minimum (0.40221668) and on the p = 7 minimum
  0.40772730: 400 random directions at each of t = 10⁻², …, 10⁻⁵, after rescaling to λ₁ = 2. The smallest value of
  (det − det*)/t was +0.46 and +0.55: no decrease.
  Rerun: `python3 perturb_check.py results/sum5.json 0.40221668 400`.

## 5. What failed or is open (measured)

* **Zero coordinates.** Contacts with zero coordinates make the constraint set a union of 2^z pieces.
  * `certify.py` handles z ≤ 10. It gives up when a piece's kernel exceeds the face: 2 n = 5 minima.
  * The 8/9 point (z = 16) was handled by a separate float scan of all 2¹⁶ pieces (degenerate).
* **The second 8/9 point in n = 4** (13 pairs, p = 3) has a degenerate KKT system (minimum multiplier ≈ 0). The
  Krawczyk test fails because the face Hessian is singular there. It is unresolved, and p = 3 anyway.
* **The descent is not exhaustive.** In n = 5 most minima were found once. This search cannot show that no p ≥ 5
  local minimum lies below 0.3905, or that the global optimum has p ≤ 4.
* An early version of the n = 5 descent took 17 s per run because it used too many LP rows. The fix (row filter
  ‖v‖₁ ≤ 2 + n·step·‖q‖₁) gives about 7 s per run.

## 6. Consequences and next steps

1. **Restate the lemma globally [Conj].** "Every admissible lattice with p ≥ 5 has det > D_n", or for n = 5,
   "every admissible lattice in a p ≥ 5 stratum has det > 781/2000". In the sample the margin is 3.0 % in n = 5,
   and n = 4 has no p ≥ 5 minimum at all [Num]. Local tools (eutaxy LPs, the second-order test)
   cannot prove the n = 5 statement alone: n = 5 has many strict local minima with p = 5–8. They
   remain useful per leaf.
2. **Strata to attack first in n = 5:** 26 (p = 5, 63 of 107 minima), 37 and 39 (p = 6), 47 and 45 (p = 7), 25 and
   79. These carry every p ≥ 5 local minimum found. A stratum-wise det lower bound above 781/2000 for these eight
   would be the first test of the global lemma.
3. **n = 4 local form [Conj, supported].** In n = 4 every strict local minimum has p ≤ 4. 1 671 descents found none
   with p ≥ 5. If true, strata 14, 15, 17 could be dropped by a local argument (eutaxy / second order on their leaves).
   A proof route is a per-stratum relaxation showing no eutactic configuration in strata 14, 15, 17.
4. Extend `certify.py` to degenerate KKT (zero multipliers) via copositivity on the critical cone. That would settle
   the two uncertified n = 5 minima and the n = 4 8/9 points.
5. Make the search more exhaustive in n = 5, aimed at p ≥ 5 minima below 0.40: basin hopping from the 107 examples,
   and seeds near the frames of strata 25/26/37/47. This would sharpen the 3 % margin in item 1.

## Files

* Data:
  * `results/sum{3,4,5}.json`: every distinct minimum with its contacts, basis and certificate;
  * `results/examples_p_ge5.json`: the 107 certified p ≥ 5 minima;
  * `results/vertex_p7.json`: the exact rational p = 7 example;
  * `results/*.jsonl` and `*.log`: the raw runs.
* No files outside this directory were changed.
