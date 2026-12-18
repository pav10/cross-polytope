# Stratum 8 is excluded

19 December 2026. **Theorem 8 [P+C].** Let Λ be an admissible lattice whose max-det frame X lies in stratum 8.
Then det Λ > 81/100 > D*. In fact the max-det property is not used: the bound holds for every admissible lattice
ΓX with Γ = Γ₈ and frame rows of ℓ¹ norm 2.

Found during the whole-strategy review (`docs/STRATEGY_REVIEW.md` §1.1). It uses the certified box branch-and-bound
of `docs/STRATUM15_BB.md`; stratum 8 is far smaller than stratum 15. Conventions are those of STATUS §0 and
THEORY_REVIEW §2: Γ ⊇ ℤ⁴ of index p, frame rows Xᵢ with ‖Xᵢ‖₁ = 2, Λ = ΓX admissible (all nonzero vectors have
ℓ¹ norm ≥ 2), det Λ = |det X|/p.

**Proof checked by** `verify/verify_stratum8.py` (gate G9, ≈ 35 s on 4 cores; `--control` adds the negative control).
Two further exact checkers based on stored leaf certificates: `scripts/stratum8_bb/run_cert.sh` (≈ 10 min), logs in
`results/stratum8_bb/`.

## 1. Set-up [P]

`data/strata.json` gives p = 4 and

    Γ₈ = ℤ⁴ + ℤ(½,½,0,0) + ℤ(0,0,½,½).

The target det Λ > 81/100 is |det X| > 81/25 = 3.24.

*Unit shell.* The vectors (½,±½,0,0) and (0,0,½,±½) lie in Γ₈ and have frame norm 1. By the disjoint-support lemma
(THEORY_REVIEW §2; equality in the triangle inequality ‖cX‖₁ ≤ Σ|cᵢ|‖Xᵢ‖₁ = 2, applied to c and to the
vector with the opposite relative sign):

    supp X₁ ∩ supp X₂ = ∅   and   supp X₃ ∩ supp X₄ = ∅.                                             (1)

*Symmetries.*
* (a) Ambient: signed permutations of the columns of X preserve admissibility and |det X|.
* (b) Frame: if a signed permutation T of frame coordinates satisfies Γ₈T = Γ₈, then Γ₈(TX) = Γ₈X, so TX is
  another frame of the same lattice in the same Γ₈. The swap c₁ ↔ c₂ and the negations c₃ ↦ −c₃ and c₄ ↦ −c₄
  have this property: they fix both generators modulo ℤ⁴, since −½ ≡ ½. So rows 1 and 2 may be exchanged, and
  rows 3 and 4 may each be negated.

## 2. Reduction to 112 cases with 4 parameters [P]

Take an admissible frame X as above.

1. **Rows 1 and 2.** Put A = supp X₁ and B = [4] ∖ A; by (1), supp X₂ ⊆ B. Both are nonempty, because X₁ and X₂
   are nonzero. Exchange rows 1 and 2 if |A| = 3, so that |A| ≤ 2 (frame symmetry). Flip the sign of every column
   where X₁ or X₂ is negative; by (1) no column needs both, so afterwards X₁, X₂ ≥ 0. Permute the columns so that
   A = {1} or A = {1, 2}. (Columns are indexed 1–4 here and 0–3 in the code.)
2. **Rows 3 and 4.** Put A′ = supp X₃ and B′ = [4] ∖ A′; by (1), supp X₄ ⊆ B′. Here A′ is nonempty, and it is not
   all of [4], since X₄ ≠ 0. That leaves 2⁴ − 2 = 14 ordered pairs (A′, B′). For each column k choose a sign
   s_k ∈ {±1} with s_k X₃ₖ ≥ 0 if k ∈ A′ and s_k X₄ₖ ≥ 0 if k ∈ B′ (take + at a zero entry). Negate row 3 if
   s_{min A′} = −1 and row 4 if s_{min B′} = −1 (frame symmetry). Then s_{min A′} = s_{min B′} = +, and 2² = 4
   sign patterns remain.
3. **The cases.** Each row now lies on a closed face of the ℓ¹ sphere of radius 2:
   F(T, s) = {x : x_k = 0 for k ∉ T, s_k x_k ≥ 0 for k ∈ T, Σ|x_k| = 2}, a simplex of dimension |T| − 1. The
   four supports (A, B, A′, B′) are two partitions of [4], so the total dimension is (4 − 2) + (4 − 2) = 4.
   This gives **2 × 14 × 4 = 112 cases**, each a product of four simplices with 4 parameters. Parametrise a row
   on F(T, s) by the absolute values of its first |T| − 1 entries, v ∈ [0,2]^{|T|−1} with Σv ≤ 2; the last
   entry is s·(2 − Σv).

*Coverage check.* As a check on steps 1–2, `verify_stratum8.py` enumerates all 50 176 full sign/support patterns
of frames satisfying (1). Each column carries a choice of row 1 or 2 with a sign, and a choice of row 3 or 4 with a
sign, and every row is nonempty. The check confirms that the orbit of the 112 cases under symmetries (a) and (b)
contains all 50 176. A frame with zero entries lies in the closure of some full pattern.

*Multilinearity.* Every parameter belongs to one row, and each row is affine in its own parameters. So det X is
affine in each parameter, and its extrema over a box are attained at the 16 vertices (STRATUM15_BB Lemma 1.2).
For a fixed c, ‖cX‖₁ is convex in the parameters, so its maximum over a box is attained at a vertex.

## 3. The certificate [P+C]

*Constraints.* Admissibility gives ‖cX‖₁ ≥ 2 for every c ∈ Γ₈ ∖ {0}. The proof uses only the 52 vectors of
Γ₈ with ‖c‖₁ ≤ 2, up to sign, other than ±eᵢ. Any subset of these constraints gives a sound relaxation.

*Claim.* In every case, every parameter point that satisfies the 52 constraints has |det X| > 81/25.

*Gate proof (LP-free, `verify/verify_stratum8.py`).* The parameters are integers over N = 2²⁴ in [0, 2N]. Each case
starts from the box [0, 2N]⁴ and bisects at integer midpoints. A box is closed by one of three tests, each decided
in exact integer arithmetic:
* **dom**: the lower corners of one row's parameters sum to more than 2N, so the box misses the domain;
* **det**: all 16 vertex determinants exceed 81/25 in absolute value and have one sign;
* **vec**: one of the 52 vectors has ‖cX‖₁ < 2 at all 16 vertices.

A box that reaches width 1 unclosed is a failure. Floats only choose which test to try first.

**Result:** 112/112 cases closed, 867 516 nodes, leaves dom 16 496 / det 154 786 / vec 262 532, ≈ 35 s.

*Certificate checkers (`scripts/stratum8_bb/run_cert.sh`).*
1. The repository engine of Theorem 15 (`scripts/stratum15_bb/bbcertgen.py`), driven by
   `scripts/mas/strategy_review/frontA/s8.py`, gives 38 618 leaves with certificates of four kinds:
   * vdet: vertex determinants;
   * vinf: one short vector on the whole box;
   * lpinf: a Farkas combination of the sign-fixed relaxation rows;
   * lpdet: a tangent plane plus a multilinear remainder.

   Each certificate is checked in `Fraction`s, and the bisection cover is replayed exactly.
2. An independent re-implementation (`scripts/mas/strategy_review/verA/v8check.py`) re-checks every leaf. It
   uses its own X(v), determinant and relaxation rows, and verifies the cover by an exact volume sum plus
   pairwise interior-disjointness.

Both checkers report 0 failures and the cover in 112/112 cases (STRATEGY_REVIEW §1.1, reproduced in
`results/stratum8_bb/`).

*Controls.*
* An exact admissible stratum-8 lattice has det 68/81 = 0.8395, with λ₁ = 2 and 16 minimal pairs (checked in the
  gate). So the bound 81/100 is not vacuous, and it is within 3.6 % of the truth.
* At threshold |det X| > 17/5 > 4·68/81, exactly 8 of the 112 cases stay open, as they must (`--control`).
* Random falsification: 191 262 feasible points, minimum |det X| = 3.516 [Num, STRATEGY_REVIEW].

## 4. Consequences

* **28 of the 39 strata are excluded; 11 remain: 0, 1, 2, 3, 4, 5, 9, 10, 11, 14, 17.** Stratum 8 is in
  `cp4.strata.EXCLUDED`. Stratum 15 is excluded too but not listed there (STATUS §3).
* Frame swaps (rule A6). Swaps into 8 from strata 9 and 10 now count as "into an excluded stratum" (FRAME_SWAP
  table). The Stage-A root exclusions do not change, because rule (c) already removed them (8 precedes 9 and 10).
  No stratum other than 9 and 10 swaps into 8. Stratum 11's 1 469 sets are unchanged (gate G4).
* The planned Stage-A/B1 work on stratum 8 (1 700 sets, ≈ 7.9·10⁷ B1 nodes, ≈ 240 CPU-h float) is no longer
  needed.
* The method transfers: it worked because the unit shell forces two disjoint-support pairs, which cuts 12 frame
  parameters to 4. The same triage applies to strata 9 and 10 (8 parameters) and 17 (12 parameters);
  STRATEGY_REVIEW §2, step 1.
