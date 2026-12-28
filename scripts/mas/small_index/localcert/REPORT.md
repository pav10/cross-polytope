# Track "localcert": local per-leaf certificates in place of the B2 eliminant

28 December 2026. Directory `scripts/mas/small_index/localcert/`. Compute used: about 1.6 CPU-hours on a shared
machine with load about 10 on 4 cores. No file outside this directory was changed.

## 0. Summary

* **What it is.** `lc.py` builds a certificate for one B1 leaf `L` and one threshold `T`. The certificate says that
  `L` contains no critical frame with `|det X| < T`. It is a finite cover of the leaf's cell by rational boxes. Each
  box is closed by one of seven exact tests:
  * the cell rows;
  * the window `p·2^n/n! ≤ |f| < T`;
  * a gradient sign;
  * the second-order test;
  * an adjugate form of eutaxy, new here;
  * Krawczyk exclusion with interval-Newton contraction;
  * the McCormick eutaxy LP (B.6/B.6′ on a box).

  All accept/reject decisions use exact rationals. Polynomial enclosures use flint `fmpq_mpoly` Taylor shifts. LP
  verdicts are integer-checked Farkas certificates with a slack bound. Floats only propose things: LP multipliers,
  eigenvectors and Newton inverses.
* **Soundness gate, n = 4: passed.** ζ's leaves are set 200 leaves 4 and 6, also G6S leaves 4 and 6.
  * At `T = 4(D* − 10⁻⁴)` both close, in 285 and 331 boxes, 9–14 s.
  * At `T = 4(D* + 10⁻⁴)` neither closes. Every box closes except **exactly one per leaf**, and that box is certified
    to hold **exactly one** critical point of det on the leaf family. Its `|det|/4` lies in an interval of width
    < 2⁻⁵⁰ around 0.80822000090353537. This is a local equality classification with no eliminant.
* **Agreement with B2, n = 4.** These are all the leaves present locally.
  * ζ's own S, 15 G6S leaves (B2: 8 clear, 5 eutaxy2, 2 zeta): at `T` below `4D*` all 15 close. Above, 13 close and the
    2 ζ leaves are isolated as described.
  * Set 200, 9 leaves: the same picture.
  * 16 synthetic leaves of dim 3–6: ζ's leaf with random non-frame contacts dropped; B2 by msolve says `clear` for all
    16. All 16 close at `4(D* − 10⁻⁴)`, in 0.5–37 s and 17–1 179 boxes.
  * No disagreement anywhere. In this sample the cover is usually 10–50× slower than the msolve eliminant for
    dim ≤ 6. The exception is one d = 6 leaf where msolve took 350 s and the cover 29 s, so msolve time has a heavy
    tail and the cover's does not.
* **Scaling to n = 5: does not close yet.** The synthetic leaves are sub-leaves of the Cools–Govaert circulant's
  leaf, of dim 7–10. In 240 s (960–1 734 boxes) the cover closes this fraction of the tight box's volume:
  * 23 % at d = 7;
  * 1.4 % at d = 8;
  * 7 % at d = 9;
  * 0.007 % at d = 10. The vertex leaf (d = 0, all 25 contacts) passes the gate both ways.
  * Measured verdict [Num]: on these leaves the plain interval cover is not yet a usable n = 5 tool.
  * The bottleneck is the region where `∇f` is small but `f` is not near the window boundary. There, box widths must
    shrink to the gradient scale in every one of d directions.
  * The cheap remedies are in §6. The main one is to run the cover on the *reduced* family (rank-one slice, RANK_ONE
    Thm 4) and on the adjugate-eutaxy variety rather than on the full cell.

## 1. Files and rerun commands

| file | content |
|---|---|
| `lc.py` | library: `Leaf` (any n), `Cover` (the box cover and all tests), `lp_farkas`/`farkas_check`, `tight_box` |
| `load4.py` | loads n = 4 supporting-mode leaves from `results/stageB_11/set_00200.pkl` and the G6S pickle |
| `build5.py` | the n = 5 circulant circ(−1,−4,4,5,6): 25 pairs, max-det frame (index 3), and leaves on its signs |
| `run200.py` | set-200 leaves at `4(D* ± eps)`: `python3 run200.py 1/10000 0,1,2,3,5,7,8 2000` |
| `zeta_gate.py` | **soundness gate**: `python3 zeta_gate.py 1/10000` (≈ 40 s) |
| `run_g6s.py` | all 15 leaves of ζ's S, both thresholds: `python3 run_g6s.py` (≈ 40 s) → `logs/g6s_v2.log` |
| `sub4.py` | n = 4 dim 3–6 synthetic leaves vs msolve B2: `python3 sub4.py 3,4,5,6 4 90 7` (≈ 10 min) → `logs/sub4.log` |
| `run5.py` | n = 5 scaling: `python3 run5.py 7,8,9,10 1 240 2` (16 min) → `logs/run5c.log` (with volume trace) |
| `gen4.py` | regenerates the B1 leaves of one stratum-11 set locally. It was too slow, see §5 |

## 2. The certificate and its soundness [P]

**Setting.** A critical lattice Λ is a local minimum of det among admissible lattices. Take a max-det frame `X`,
index `p`, contacts `v_q = qX` for `q ∈ S` (frame coordinates). By Lemma B.4 `X` lies in the half-open cell of exactly
one B1 leaf `L`, so in the closed cell `P` (STATUS §3). Write `X = X(t*)`, `X(t) = X0 + Σ_k t_k N_k` and `f(t) = det X(t)`.
The leaf equations, `σ_q·(qX) = 2` and the exact-face zeros of the frame rows, hold identically in `t`. `Leaf` asserts
this exactly. At `t*` the following hold.

* **(W)** `|f(t*)| ≥ p·2^n/n!`. Indeed `|det X| = p det Λ` and `det Λ ≥ vol C_n = 2^n/n!`, because translates of `C_n`
  pack (Lemma 1.1, Cor 1.4; for n = 4 this is `2p/3`).
* **(G), (H)** `∇f(t*) = 0`, and `sign(f)·Hess f(t*)` is positive semidefinite. By Thm B.1′, `X` is a local minimum of
  `|det|` on the whole affine space `A′ = X0 + span N_k`, not only on the cell. Also `f(t*) ≠ 0`, so `|f| = sign(f)·f`
  is smooth near `t*`. This is RANK_ONE Lemma 6 without the stationarity substitution.
* **(E)** Take any supporting facets `τ_q ∈ {±1}^n` of `qX`. Here `τ_q = σ_q` for non-frame contacts, and the frame
  rows' zeros are completed by +1. Then there is `λ ≥ 0` with `Σ_q λ_q τ_qᵀ(qX) = I` (THEORY Thm 5.2). Hence
  `Σλ_q = n/2` (trace), and `X Σ_q λ_q τ_qᵀ q = I` (Lemma B.6′).
  * **Correction to the n = 4 code when generalising:** `faces.eutaxy_residual` hard-codes `Σλ = 2`, which is `n/2`
    only for n = 4.
  * With `Σλ = 2`, the n = 5 circulant, which is eutactic with all 25 multipliers positive (Σλ = 5/2), was wrongly
    "excluded". This was measured, then fixed in `lc.py`.
* **(A) adjugate eutaxy (new form of (E)).** (E) says `X⁻¹ = Σ_q λ_q E_q` with `E_q = τ_qᵀ q`. Multiply by `|det X|`:
  `ν = |f| λ ≥ 0` solves `Σ_q ν_q E_q = sign(f)·adj X(t*)` and `Σ_q ν_q = (n/2)|f(t*)|`.
* **(P)** `t* ∈ P ∩ B0`. On the closed cell every frame row has `‖X_i‖₁ = 2`. So for any exact left inverse `Pinv` of
  the basis, `t = Pinv(x − x0)` lies in the explicit box `B0` (`Leaf.apriori_box`).

**Box tests.** Each test is decided exactly, for a box `B` with rational centre `c` and radii `r`. Polynomial
enclosures use the exact Taylor shift `F(h) = f(c + h)` and the bound `F(0) ± Σ_{α≠0} |a_α| r^α`.

1. *outside*: some cell row `g0 + g·t` has its interval maximum on `B` below 0. *cell_lp*: an exact Farkas
   certificate shows that `B ∩ P = ∅`.
2. *window*: the enclosure of `f` on `B` misses `[w, T) ∪ (−T, −w]`, where `w = p·2^n/n!`.
3. *grad*: some `∂_k f` has constant sign on `B`.
4. *hess*: `f` has constant sign `s` on `B`, and there is a rational `u` with `s·uᵀ Hess f(t) u < 0` for all `t ∈ B`.
   `u` is the float eigenvector at `c`, rounded. The quadratic form is one polynomial of degree `n − 2`.
5. *adjeut*: the LP in `ν` of (A) is infeasible when `adj X` and `|f|` are replaced by their enclosures on `B`. This
   is checked by an exact Farkas certificate. `ν` is bounded by `(n/2)·max|f|`.
6. *krawczyk*: `Y` is a rational approximation of `Hess f(c)⁻¹`. Each Hessian entry is enclosed on `B` separately, and
   `M = I − Y·[Hess f(B)]` in interval arithmetic. If `t*` in `B` has `∇f(t*) = 0`, then row by row the mean value
   theorem gives `0 = ∇f(c) + J(t* − c)` with `J_kj ∈ [Hess f(B)]_kj`. Hence
   `t* ∈ K(B) = c − Y∇f(c) + M(B − c)`. If `K(B) ∩ B = ∅` the box is closed.
   * If moreover `‖diag(r)⁻¹ M diag(r)‖_∞ < 1` and `K(B) ⊂ int B`, the box holds **exactly one** zero of `∇f`.
     Uniqueness follows by contraction applied to `t1 − t2`. Existence follows from Brouwer for
     `t ↦ t − Y∇f(t)`, which maps `B` into `K(B)`.
   * The box is then replaced by `K(B) ∩ B`, rounded outwards to 2⁻⁶⁴. This repeats (interval Newton), testing window,
     hess and K again: *newton*.
7. *eutaxy*: the McCormick LP of (E) on `B`. The variables are `λ_q`, `W_qk = λ_q t_k` and `t_k` with
   `(n/2)t_k = Σ_q W_qk`. The constraints are both identities, `λ_q·(cell rows)`, and the four McCormick inequalities for
   `λ_q ∈ [0, n/2]`, `t_k ∈ [a_k, b_k]`. Infeasibility is shown by an exact Farkas certificate.

**Farkas check** (`farkas_check`). Rows are scaled exactly. For multipliers `y` (free) and `z ≥ 0`, put
`r = yA_eq + zA_ub`. The box is closed iff `y·b_eq + z·b_ub < −Σ_i |r_i| U_i`, where the `U_i` are bounds implied by
the system itself: the box for `t`; `λ ∈ [0, n/2]`; `|W_qk| ≤ (n/2)·max(|a_k|, |b_k|)`; `ν ≤ (n/2)·max|f|`. Rounding the float duals therefore never needs an exact zero
residual.

**Theorem (leaf certificate) [P].** Suppose every leaf of the bisection tree of `B0` passes one of tests 1–7 (`B0` may
be tightened by `tight_box`, whose bounds are each Farkas-certified). Then `L` contains no critical frame with
`|det X| < T`.
* Equality case: suppose instead every leaf passes 1–7 except boxes that test 6 certifies to hold exactly one critical
  point, with `f`-enclosure inside `±[pD* − δ, pD* + δ]`. Then `L` holds at most that many critical frames with
  `|det X| < T`, each in its box.
* *Proof.* `t*` lies in some leaf box `B`. Each test shows that a necessary condition (W), (G), (H), (A), (E) or (P)
  fails everywhere on `B`, or (test 6) that the critical points of `B` lie in a smaller box where one of them fails. ∎

What is not certified: that the unique point of an isolated box *is* ζ's frame. It is [Num]: Newton from the box centre
converges to a point inside it with `f/4 = 0.8082200009035354`, and only one box per leaf remains. Exact containment
needs ζ's `t`-coordinates as elements of `ℚ(ζ)`, enclosed with ζ's isolating interval (next step).

## 3. n = 4 results [P+C for each closed leaf; the code is a prototype without an independent checker, see §6]

**Gate (ζ).** `python3 zeta_gate.py 1/10000`:

| leaf (set 200) | d | T = 4(D* − 10⁻⁴) | T = 4(D* + 10⁻⁴) |
|---|---|---|---|
| 4 (ζ, det > 0) | 3 | closed, 285 boxes, 9 s | ISOLATED: 1 box, exactly one critical point, f/4 ∈ 0.80822000090353537 ± 2⁻⁵⁰ |
| 6 (ζ, det < 0) | 3 | closed, 331 boxes, 12 s | ISOLATED: 1 box, f/4 ∈ −0.80822000090353537 ± 2⁻⁵⁰ |

* Without the Krawczyk/Newton step, the `T > pD*` run never terminates. DFS refines around ζ until the budget runs out:
  41 open boxes after 4 000 boxes, 88 s.
* An intermediate version marked a box "isolated" when Gershgorin certified `sign(f)·Hess f ≻ 0` on it (strict
  convexity, so at most one critical point). That left about 20 such boxes around ζ, and Newton from their centres
  showed that only one contained the critical point.
* With Krawczyk exclusion + uniqueness + Newton contraction, exactly one box remains.

**ζ's own S (G6S), all 15 leaves** (`python3 run_g6s.py`, `logs/g6s_v2.log`; B2: 8 clear, 5 eutaxy2, 2 zeta):
* below `4D*`: all 15 closed;
* above: 13 closed, and the two ζ leaves isolated as in the gate.
* Total about 45 s for both passes.
* Most leaves of dim 1–2 close in one box by *newton*: a unique critical point whose value leaves the window after
  contraction. The dim-0 leaves close by *window*.

**Set 200 (stratum 11), 9 leaves:** the same verdicts as G6S (`run200.py`).

**Synthetic dim 3–6** (`logs/sub4.log`, 16 leaves; ζ's leaf with non-frame contacts dropped, so ζ's frame is in each
family but is not critical there):

| d | leaves | cover closed | boxes | cover s | msolve B2 | B2 s |
|---|---|---|---|---|---|---|
| 3 | 4 | 4 | 299–379 | 8–9 | 4 clear | 0.1–0.6 |
| 4 | 4 | 4 | 17–311 | 0.5–9 | 4 clear | 0.4–0.6 |
| 5 | 4 | 4 | 155–1 021 | 6–31 | 4 clear | 0.5–27 |
| 6 | 4 | 4 | 377–1 179 | 12–37 | 4 clear | 0.7–1.5, and **350 s** for leaf `zsub2,3,8,9,12,13` (cover: 29 s) |

* Which tests matter. *grad* and *outside* do the bulk. *hess* is decisive at d ≥ 4: 8 of 17 boxes in one d = 4 leaf,
  206 of 1 021 in one d = 5 leaf. *krawczyk/newton* are decisive near critical points. *adjeut* fires only where frame
  rows have exact-face zeros, at ζ's leaves.
* The McCormick eutaxy LP closed boxes only in the first, pre-Newton version, at the root of set-200 leaves 0 and 1. It
  is dominated by *adjeut* + *newton* and costs most of the per-box time; it should be called only at the root.

**Fraction closed vs B2.** On every leaf available locally, the cover closes exactly the leaves B2 closes and
isolates exactly B2's `zeta` leaves. The stratum-11 dim 4–6 leaves (12 048 pending, 1 388 msolve-window) are not in this
checkout: only set 200's pickle is. Regenerating them locally costs hours per set (§5), so the comparison on real
dim 4–6 window leaves, where the Hessian test should beat B2, is still to do on the cluster.

## 4. n = 5 results [Num: none closed]

`build5.py`: circ(−1,−4,4,5,6), scaled to minimum 2. It has 25 pairs, no zero coordinates, index 3 (frame
(0,1,11,16,17)), and `det X = −2343/2000 = −3·781/2000`.

* Full leaf (all 25 contacts, d = 0): at `T = 2343/2000 − 10⁻⁶` closed (window). At `T = 2343/2000 + 10⁻⁶` OPEN: the
  eutaxy LP is feasible, as it must be. This was the test that exposed the `Σλ = 2` bug.
* Sub-leaves: the frame plus 20 − d non-frame contacts chosen at random (seed 2), `T = 3·781/2000`, 240 s each
  (`logs/run5c.log`; volume fraction of the tight box closed):

| d | boxes in 240 s | volume closed | closures by test |
|---|---|---|---|
| 7 | 1 598 | 23.3 % (linear in time: 3 % at 30 s, 12.5 % at 150 s) | grad 440, outside 245, cell_lp 67, hess 44 |
| 8 | 1 303 | 1.4 % | hess 216, cell_lp 182, grad 139, outside 110 |
| 9 | 1 734 | 7.2 % | grad 372, cell_lp 275, outside 129, hess 85 |
| 10 | 960 | 0.007 % | cell_lp 302, grad 144, outside 18, hess 5 |

* The earlier pre-Newton version (`logs/run5.log`, `logs/run5b.log`): d = 7 left 7–12 boxes open after 150–300 s
  (≈ 1 000–2 200 boxes).
* *adjeut* never fires here. The circulant's contacts have no zero coordinates, so the span part of (A) coincides with
  (G), and only the sign of ν carries information, which matters only near critical points.
* *eutaxy* (McCormick) never fires.
* Cost per box: 0.1–0.2 s at d = 7–10, in Python plus flint. f has 529 terms (d = 7) and 1 917 terms (d = 10).

## 5. What failed, measured

* **`Σλ = 2` in dimension n**: wrong for n ≠ 4. It made the eutactic n = 5 circulant look non-eutactic. Fixed (`n/2`).
  Any n ≥ 5 port of `faces.eutaxy_residual` / `exact_b1.eutaxy_certificate` must change the constant (STATUS B.6 is
  stated for n = 4).
* **First Krawczyk version unsound**: it enclosed `Σ_k Y_ik H_kj(t)` at a common `t`. The mean-value points differ
  between rows, so entries must be enclosed separately. This was caught by review before any claim and fixed.
* **Newton contraction with exact rationals blew up**: denominators exploded and a leaf hung for more than 3 min. Fixed
  with outward dyadic rounding to 2⁻⁶⁴ and a stop at width 2⁻⁵⁰.
* **"iso" (convexity) test placed early**: it marked boxes as isolated that the window or eutaxy tests would have
  closed. It now comes last, after contraction.
* **Regenerating stratum-11 leaves locally** (`gen4.py`, set 460 with 14 leaves on the cluster): 33 237 nodes and 0
  leaves in 600 s. That set needs hours. Set 86 was similar. This was abandoned; the dim 4–6 comparison needs the
  cluster's `results/stageB_11/*.pkl`.
* **The plain cover at n = 5**: §4. The volume closed grows roughly linearly in time at d = 7 and is ≈ 1 % per 4 min at
  d = 8. A rough extrapolation at d = 8 is ≥ 10⁵ boxes per leaf, i.e. ≥ 3 CPU-h per leaf at the current per-box cost.
  Not viable for ~10⁶ leaves.

## 6. Next steps (in order of expected gain)

1. **Run the cover on the reduced family, not the cell.** Use RANK_ONE Thm 4 / `cp4.rankone` when `r > 0`.
   * The adjugate-eutaxy span conditions `ℓ_j(adj X(t)) = 0` (functionals vanishing on `span{E_q}`) are exact
     polynomial equations of degree n − 1. They are implied by (A), and stronger than (G) whenever frame rows have
     zeros or two facet completions are used.
   * Eliminating a few `t` with them, or covering only a thin neighbourhood of their zero set via Krawczyk on the
     square subsystem, replaces d-dimensional boxes by boxes around a low-dimensional variety. This addresses the
     measured bottleneck.
2. **Two facet completions in (A).** For frame rows with zeros, Thm 5.2 holds for *every* completion. Two
   completions give two ν-systems that must hold simultaneously, almost for free.
3. **Cheaper per-box arithmetic.** Precompute shifted gradients once per box (now recomputed in 3 tests). Call the
   McCormick LP only at the root. Replace `Fraction` in the Farkas check by integer row scaling (`exact_b1` style).
   Expect 3–5×.
4. **Better splitting**: split along the direction of largest `|∂f/∂t_k|·r_k` or of the Hessian's negative eigenvector.
   The current rule (widest side) ignores the geometry.
5. **Independent replay checker**: store `(box, test, data)` with `record=True`. A separate script replays the
   deterministic bisection and rechecks each test, ideally with a second enclosure method such as Bernstein. Needed
   before any closure is used in a proof.
6. **Exact ζ containment**: compute ζ's `t`-coordinates in `ℚ(ζ)` for each ζ leaf and enclose them with
   `[5239/10000, 131/250]`. Then "the isolated point is Λ_ζ" becomes [P+C].
7. **Cluster comparison at n = 4** on the 1 388 msolve-window leaves of dim 4–6. These are the leaves where B2 cannot
   decide and the Hessian/Krawczyk tests should. Measure the fraction closed and the boxes per leaf.

Tags. §2 logic [P]. Individual closed leaves [P+C] modulo the absence of an independent checker (prototype code,
rerun commands above). All timings and closure fractions [Num]. B2 verdicts by msolve [Num] (uncertified, as in the
repo).
