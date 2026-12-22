# Stratum 0 (index one) holds no extremal minimiser [P]

For the sharp local value and a family attaining it, see §6 (Theorem 0′).

21 December 2026. A short proof needing no search. Its finite ingredients are checked exactly by gate G9,
`verify/verify_stratum0.py` (< 1 s).

It combines three established results:
- THEORY Thm 7.1 [P+C]: an index-one local minimum has exactly ten contacts, the A4 configuration;
- THEORY Thm 5.1 [P]: for every choice of supporting facets the contact functionals have rank ≥ 10;
- RANK_ONE §4 Prop 7 [P]: an (N, Z)-maximal minimiser has no rank-one matrix in V_exact.

The new step is a cut-metric count. It shows that an index-one local minimum always has a rank-one direction
in V_exact.

An independent referee pass (21 Dec 2026) found every step valid except one: a first draft wrongly concluded
G = 16, i.e. no zero coordinates, and used pigeonhole on the 15 cuts. Lemma 4 now uses the kernel embedding,
which holds for every G.

**Theorem 0 [P].**
- (a) Let Λ be an (N, Z)-maximal minimiser (RANK_ONE Prop 7). Then the max-det frames of Λ have index p ≠ 1,
  so Λ is not in stratum 0.
- (b) The same holds for an (N, Z)-maximal element of the set of minimisers not equivalent to Λ_ζ, if that set
  is non-empty.

**Use in the proof of Theorem Z.**
- Suppose D_pack < D*. Minimisers exist (Mahler), and (N, Z) takes finitely many values, so an (N, Z)-maximal
  minimiser Λ exists. Λ is a global minimum with det Λ < D*, and by (a) it lies in a stratum other than 0.
- Suppose D_pack = D* but some minimiser is not equivalent to Λ_ζ. Then (b) gives such a minimiser outside
  stratum 0.
- In both cases it suffices to rule out minimisers with det ≤ D*, other than Λ_ζ, in the 38 other strata.
  The remaining exclusions do this in two ways. The structural bounds (`EXCLUDED_REALIZATIONS`) apply to every
  realization. The joint search of strata 1, 2, 3, 4, 5 and 11 (FINAL_CELLS) applies to the minimiser with the most
  contact pairs (CONTACT_REDUCTION §§7–8). An (N, Z)-maximal minimiser is also N-maximal, so both selections pick a
  compatible lattice. Theorem 0′ (§6) removes stratum 0 independently of any selection.

**Caveat.** Theorem 0 does **not** say that every stratum-0 lattice has det > D*, unlike the bounds for the
strata in `cp4.strata.EXCLUDED`. So stratum 0 is listed separately as `cp4.strata.EXCLUDED_EXTREMAL`. The
frame-swap rule (A6) reads `EXCLUDED` as "det ≥ 81/100", so stratum 0 must not be put there. Since p is a lattice
invariant, a swap never leads from another stratum into stratum 0, so this costs Stage A nothing.

## 1. Setting

Let Λ be as in (a) or (b) and suppose its max-det frames have p = 1. Then:
- Λ is a global, hence local, minimum of det.
- By THEORY Thm 7.1 it has exactly ten minimal pairs, and there is a basis x₁, …, x₄ with
  M(Λ) = {±x_i} ∪ {±(x_i − x_j)}.
- Put x₀ = 0. The five points x₀, …, x₄ are pairwise at ℓ¹-distance 2.
- The matrix X with rows x₁, …, x₄ is a max-det frame. Indeed, four independent minimal vectors have
  |det| = k·det Λ with k ≥ 1 an integer, the maximum is p·det Λ = det Λ, and X attains it.

In frame coordinates Γ = ℤ⁴. The contact c_{ij} (0 ≤ i < j ≤ 4) has c_{ij}X = x_j − x_i, and
H ↦ c_{ij}H = h_j − h_i, where h₀ = 0 and h₁, …, h₄ are the rows of H.

**Notation.**
- A *supporting choice* σ = (σ_c)_{c ∈ S} has σ_c ∈ {±1}⁴ and σ_{cj} = sign((cX)_j) wherever (cX)_j ≠ 0.
- L_c^σ(H) = σ_c·(cH) is the contact functional of c under σ.
- ∇(H) = tr(X⁻¹H) is the derivative of log|det| at X.
- V_exact is the direction space of the exact-face family of STATUS Thm B.1:
  V_exact = {H : Σ_j s_{cj}(cH)_j = 0 and (cH)_j = 0 whenever s_{cj} = 0, for all c ∈ S}.

**Fact 1 (Thm 5.1).** For every supporting choice σ the ten functionals L_c^σ are linearly independent. So
dim ker L^σ = 6.

**Fact 2 (Thm B.1′, T = ∅).** For every supporting choice σ, X is a local minimum of |det| on
A′_σ = {Y : L_c^σ(Y) = 2 for all c ∈ S}. Hence ∇ vanishes on ker L^σ, and by Fact 1
∇ = Σ_c λ_c^σ L_c^σ with **unique** coefficients.

## 2. Strict multipliers and implied zero equations

**Lemma 1 (strict multipliers) [P].** λ_c^σ ≠ 0 for every supporting choice σ and every c ∈ S.

*Proof.* Suppose λ_c^σ = 0. The space K = ⋂_{q ≠ c} ker L_q^σ has dimension 16 − 9 = 7 (Fact 1), and
X·Sym₄ has dimension 10. Since 7 + 10 > 16, there is a symmetric S′ ≠ 0 with XS′ ∈ K. Then
tr S′ = ∇(XS′) = λ_c^σ L_c^σ(XS′) = 0. Replace S′ by −S′ if needed so that L_c^σ(XS′) ≥ 0. For Y = X + tXS′,
t ≥ 0 small:
- L_q^σ(Y) = 2 for q ≠ c, and L_c^σ(Y) ≥ 2. So ‖qY‖₁ ≥ σ_q·qY ≥ 2 for all q ∈ S (Hölder), and the other
  lattice vectors keep a gap above 2 (THEORY Lemma 5.0). Hence ℤ⁴Y is admissible.
- |det Y| = |det X|·|det(I + tS′)| = |det X|(1 − t²·tr(S′²)/2 + O(t³)) < |det X|.

This contradicts the local minimality of Λ. ∎

**Lemma 2 (zero equations are implied) [P].** Suppose (cX)_j = 0 for a contact c and a coordinate j. Then the
functional Z_{c,j}(H) = (cH)_j lies in span{L_q^σ : q ∈ S}, for every supporting choice σ. Consequently
V_exact = ker L^σ, and dim V_exact = 6.

*Proof.* Let σ′ agree with σ except σ′_{cj} = −σ_{cj}; it is again a supporting choice. Then
L_c^{σ′} = L_c^σ − 2σ_{cj} Z_{c,j}, and L_q^{σ′} = L_q^σ for q ≠ c. Writing ∇ in both bases gives
2σ_{cj} λ_c^{σ′} Z_{c,j} = Σ_q (λ_q^{σ′} − λ_q^σ) L_q^σ, and λ_c^{σ′} ≠ 0 by Lemma 1.

For the consequence: V_exact ⊆ ker L^σ always holds. Conversely, on ker L^σ every zero functional vanishes,
so Σ_j s_{cj}(cH)_j = σ_c·(cH) = 0. ∎

(Lemma 1 is the strictness of THEORY Thm 5.2's multipliers for |S| = 10. Indeed ∇ = Σ λ_c^σ L_c^σ is
Thm 5.2's identity multiplied by X⁻¹, so the λ_c^σ are those multipliers. Neither lemma uses p = 1, only
|S| = 10.)

## 3. Gaps and cuts

Fix a coordinate k. Let the five values x_{0k}, …, x_{4k} take m_k distinct values v₁ < … < v_{m_k}, and let
r_k(i) be the rank of x_{ik}. For t = 1, …, m_k − 1, the *gap* (k, t) has the *cut*
A_{k,t} = {i : r_k(i) ≤ t}, regarded as the unordered partition {A, Aᶜ} of {0, …, 4}.

**Lemma 3 (gap parametrisation) [P].** Let G = Σ_k (m_k − 1). Let C be the 10 × G matrix whose column (k, t) is
the cut vector δ_{A_{k,t}} ∈ {0,1}¹⁰, which has a 1 in row {i, j} iff the cut separates i and j. Then
V_exact ≅ ker C.

*Proof.* The zero equations of V_exact say h_{ik} = h_{jk} whenever x_{ik} = x_{jk}. So column k of H is
φ_k(r_k(i)) for a function φ_k on {1, …, m_k}. Together with h_{0k} = 0, it is determined bijectively by the
increments g_{k,t} = φ_k(t+1) − φ_k(t). The sign of (x_j − x_i)_k is sign(r_k(j) − r_k(i)). Hence
s_{c_{ij},k}(h_{jk} − h_{ik}) = Σ_t g_{k,t}·[A_{k,t} separates i, j], and the ten remaining equations of
V_exact read C g = 0. ∎

By Lemma 2, **dim ker C = 6**. (This does not force G = 16: ties are allowed, and then rank C = G − 6 < 10.)

**Lemma 4 (a repeated cut gives a rank-one direction) [P].** Two of the G gaps have the same cut, and they lie
in different coordinates k ≠ l. If A is the lower set of the gap in coordinate k, put
w_i = [i ∉ A] − [0 ∉ A] for i = 1, …, 4. Then H = w(e_k − ε e_l)ᵀ is a nonzero rank-one matrix in V_exact,
where ε = +1 if A is also the lower set in coordinate l, and ε = −1 if Aᶜ is.

*Proof.*
- **Two gaps share a cut.** The 10 × 15 matrix C₁₅ of all cut vectors of {0, …, 4} has rank 10, so its kernel
  has dimension 5 (checked exactly by the gate). If the G columns of C were pairwise distinct cut vectors, C
  would be a column submatrix of C₁₅, and ker C would embed in ker C₁₅ by extending with zeros. Then
  dim ker C ≤ 5, contradicting dim ker C = 6.
- **The two gaps lie in different coordinates.** The cuts of one coordinate form a strictly increasing chain
  A_{k,1} ⊂ A_{k,2} ⊂ … of non-empty sets, so no two are equal, and none is the complement of another.
- **H lies in V_exact.** The vector g with g_{k,t} = 1 and g_{l,t′} = −1 at the two gaps satisfies C g = 0.
  Through Lemma 3 it gives exactly H. Raising gap (k, t) by 1 adds [i ∉ A] to column k; normalising
  h_{0k} = 0 gives w. Lowering gap (l, t′) gives −w if the lower set is A, and +w if it is Aᶜ, because
  [i ∈ A] − [0 ∈ A] = −w_i.
- **H ≠ 0.** The partition is proper, so [· ∉ A] is not constant on {0, …, 4}; hence w ≠ 0. ∎

## 4. Proof of Theorem 0

Under the hypothesis of §1, Lemmas 1–4 give a rank-one matrix in V_exact(X) for the max-det frame X. This
contradicts RANK_ONE Prop 7, which covers both versions (a) and (b). (For (b): Λ_ζ has p = 4, so it is not in
stratum 0 to begin with.) ∎

*Remarks.*
- The flat in Prop 7's argument is explicit here. Along X + tH all ten distances stay 2 and every coordinate
  keeps its order, until two values of coordinate k or l meet. That is the first boundary time, where Z rises.
- det(X + tH) = det X·(1 + t·v·X⁻¹w) is affine in t, with v = e_k − εe_l. At a local minimum its slope must
  vanish, which is consistent with Lemma 1's two-sided feasibility.
- **Cost.** Stratum 0 was the smallest search (the star-A4 set, a Knuth estimate of ≈ 3.7·10⁴ B1 nodes).
  The gain is a proof with one stratum fewer, not CPU time.

## 5. Gate (G9, `verify/verify_stratum0.py`) [P+C]

1. The 15 cut vectors of {0, …, 4} have rank 10 (nullity 5; the fact Lemma 4 uses), and the chain cuts of one
   coordinate are distinct.
2. Stratum 0 is the only stratum with p = 1, and its Γ is ℤ⁴.
3. An explicit admissible lattice with exactly ten minimal pairs in A4 position: det 1977/2048, rows
   (−1/4, −1/2, −1/8, −9/8), (−1/8, 1/8, −1, −3/4), (−3/8, −3/4, −3/4, −1/8), (−1, −1/8, −3/8, −1/2).
   Contacts are found by `exact_short_vectors`. The gate checks:
   - the ten functionals have rank 10, and dim V_exact = 6;
   - the gap map of Lemma 3 is a bijection from ker C onto V_exact;
   - a repeated cut, {1, 3, 4} in coordinates 0 and 1, gives the rank-one H of Lemma 4 inside V_exact;
   - det is affine along H, with slope −63/256 ≠ 0. So this lattice is not a local minimum, consistent with Theorem 0′.

Origin: the cut argument was proposed in an external assessment (December 2026) and checked here. Its first half
(the extremal minimiser) is RANK_ONE §4.

## 6. Sharp classification of the local minimum value [P+C]

**Theorem 0′.** Every local minimum of covolume among admissible lattices whose
maximum frame index at the minimum is one has covolume **exactly 1**. Such local
minima exist in a relatively open six-dimensional family. Here local minimality
allows all nearby admissible lattices, including changes of contact pattern.
Theorem 0 above suffices for the global campaign. This stronger statement also
handles local minima without the extremality assumption. It gives no bound on
an arbitrary lattice admitting an index-one frame.

The finite calculation is `python3 verify/verify_index_one.py` (G9, SymPy with
assertions enabled). It uses THEORY 7.1, Facts 1–2 and Lemma 2 above, and the
rank-one reduction of RANK_ONE Thm 4.

### Orders and free variables

Put the five vertices in increasing order in each of four coordinates, breaking
ties arbitrarily. Use those orders for the ten supporting signs. By Fact 2 the
absolute determinant has a local minimum on the entire affine space of the ten
signed distance equations. In particular we may differentiate across a tied
gap. Independently, Lemma 2 implies that a gap zero at the minimum must be
identically zero on this affine space.

Use all 16 consecutive gaps, including tied ones, as linear coordinates after
translating vertex 0 to the origin. A cut contributes its gap to every edge
crossing it. Group gaps by the smaller side of the cut. In each column two
cuts are singletons and two are pairs, so the number m of distinct cuts is
at most 5 + 8 = 13. Only their totals occur in the ten equations, of rank ten
by Fact 1. Thus d = m − 10 ≤ 3 totals are free after row reduction.

For each cut use its last occurrence as the remainder and vary every other
occurrence against it. These 16 − m transfers are independent rank-one
directions by the formula in Lemma 4. In coordinates a for free totals and b
for transfers the signed determinant f is multi-affine in b. At a local minimum
with nonzero determinant the sign is locally fixed. At fixed a the value at
the centre of any sufficiently small b-box is the average of its corner values.
Every corner therefore has the same value. By polynomial identity f is constant
in b at those totals. Nearby points on this flat are also local minima, so all
first derivatives in a vanish identically in b there.

If a column has no cut unique to it, transfer all its gaps to other columns.
The determinant would vanish, a contradiction. This use of the polynomial
identity does not require the transferred lattice to be admissible.

### Exact elimination and checks

Permuting the vertices changes the star basis unimodularly. Signed coordinate
permutations preserve absolute determinant. Choose an oriented column and
relabel its vertices to 01234. Enumerate the other three columns as a multiset
of orders modulo reversal. Keep the least representative over all eight choices
of oriented column, sorting the columns after normalising reversals. This also
covers all refinements of tied orders.

Write f as a polynomial in b with coefficients in the free totals. Set every
nonconstant coefficient to zero and every a-derivative of every coefficient
to zero. Adjoin z times the constant coefficient minus one. Lexicographic
elimination gives a necessary polynomial in z, the reciprocal signed determinant.
The checker verifies that all its roots are rational by counting multiplicities.

| First disposition | Order classes |
|---|---:|
| A column can vanish | 2,679 |
| Inconsistent or deficient rank | 409 |
| Negative fixed total | 422 |
| Identically zero constant coefficient | 157 |
| Nonzero constant equation | 1,273 |
| Unit ideal after elimination | 125 |
| Roots requiring further checks | 32 |
| Total | 5,097 |

For each root reduce the gap expressions modulo the ideal with that z fixed.
Negative totals are impossible. A repeated cut needs a strictly positive total,
since each occurrence can vary and hence cannot vanish by Lemma 2. A single
gap forced to zero at the root must vanish on the original supporting family
as well. In one quadratic case split the root with |det| = 3/2 by the verified
relation t₂² = 1. Both signs force a negative total.

Two additional obstructions apply to the roots below one.

* At 49/54, x₁ + x₂ − x₃ − x₄ is independent of the transfers and has norm 2
  exactly. Its coefficients give an eleventh minimal pair, contradicting THEORY 7.1.
* At 15/16 the determinant is independent of all transfers. The leading 2 by 2
  block of the Hessian of its absolute value in the free totals has diagonal
  entries 2 and 6 and off-diagonal entry 7/2. Its determinant is −1/4, which
  contradicts second-order necessity on the supporting family.

Exactly one order class survives, represented by 01234, 01432, 02431, 03421.
Direct polynomial expansion gives **f = −1 identically** there. As a second
check, the verifier solves the ten supporting equations directly in the 16 matrix
entries and expands the resulting six-parameter determinant by Berkowitz's method.

There can be no ties at a local minimum in this class. Each gap is an
affine function on the family, as the following list of consecutive gaps shows.
Here a is the one free total and b, c, d, e, h are the five transfer variables.

    b                 e        1/2 − a   1/2
    c                 a − e    1/2       1/2 − a
    d                 a        1/2       h
    1/2 − a − b − c − d   1/2  a         1/2 − a − h

The four constant gaps are strictly positive. Every other gap varies, so Lemma 2
precludes zero.

### Attainment

Take the rows of

    X = [[ 1,  1, 15, 15],
         [ 3, 15,  1, 13],
         [ 7, 11, 13,  1],
         [15,  3,  5,  9]] / 16.

The checker verifies the strict orders, signed determinant −1, and exactly
the ten edge contacts with no shorter vector by `exact_short_vectors`.
Every independent quadruple of edges is a spanning tree and a lattice basis,
so the maximum index is one. The ten multipliers for log absolute determinant
in lexicographic edge order are (8,14,21,21,16,24,24,32,32,64)/128, all positive.

Complete the ten independent signed edge lengths to linear coordinates with
six complementary coordinates. Near X, the ten lengths are actual norms by
strict ordering. The partial derivatives of log absolute determinant in the
ten length coordinates at X equal the multipliers. They remain positive in
a small rectangular neighbourhood by continuity. For any admissible point
there, decrease its lengths one at a time to 2 with the other coordinates
fixed. The log covolume decreases whenever a length changes and ends at zero
by the polynomial identity. Hence every nearby admissible point has covolume
at least one. On the slice of lengths 2, all nearby points are admissible by
THEORY Lemma 5.0, with precisely the same contacts. This proves attainment
and the claimed family dimension.
