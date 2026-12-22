# Reducing the contact lists before B1

We seek a local minimum of covolume D < 81/100 with maximum frame index
p ≤ 6. This includes all six open strata. A contact means a pair ±v of norm
2. The parity of a contact is its class in Λ/2Λ. Write N for the number of
contacts. Use the complete contact set at the putative minimum.

## 1. At most one repeated parity [P+C]

*Note (22 Dec 2026).* At maximum index ≤ 4, which is all the paper needs, this section is [P] given the stratum bounds for 7 and 8 (paper Lemma E2-classes, using Props C-7-25 and D1-box); the index-six case does not arise.

**Claim.** At most one parity occurs twice and none occurs three times.
In particular N ≤ 16. The argument uses admissibility and the index bound,
so it also applies away from local minima when these hypotheses hold.

If a,b have equal parity then (a±b)/2 are lattice vectors and both have
norm 2 by admissibility and the triangle inequality. Hence a,b have disjoint
supports. Three contacts in one class force two axes in that class. In their
coordinate plane the axes and their half-sum generate a copy of D₂. It is
the full section since its covering radius is 1. COORDINATE_SECTIONS
Corollary 2 gives D ≥ 1.

Suppose two different classes have pairs a,b and c,d. If all four vectors
are independent their index is divisible by four, by replacing b,d with
the two half-sums. Thus it is exactly four and these replacements give a
basis. This frame realises stratum 8, even when p > 4. STRATUM8 applies to
any such frame and gives D > 81/100.

Rank two is impossible. In the plane of a,b the norm of ua+vb is
2(|u|+|v|). The half-sum and half-difference generate a lattice of covering
radius 1 in that plane (use coordinates u+v,u−v), hence the full section.
Its only additional contacts are these two generators. They have different
parities since a/2 is too short.

In rank three extend the span by a fourth independent contact w, available
because the frame spans. The four signed minors formed from three of
a,b,c,d and w, in a lattice basis, give a nonzero relation. Each minor is
even because it contains a same-parity pair. Absolute value six is impossible.
An index-six frame containing a same-parity pair has an order-two residue
of weight two, hence type 15 or 16 by the residue classification (corrected 22 Dec 2026; type 18 does not contain (0,0,3,3)/6)
(only 15 and 16 have that residue). These have realization-wide bounds by
STRATUM15 §6 and FACET_LAYERS. Thus the primitive relation has coefficients
of magnitude at most two.

Reduce modulo two. The two distinct nonzero parity classes are independent
over the binary field, so the coefficients within each pair agree modulo
two. Take signs into the vectors and write αa+βb = γc+δd with nonnegative
coefficients. The norm on each side shows α+β = γ+δ. Up to permutation
the only primitive possibilities are (2,0,1,1) and (1,1,1,1).

* If 2a=c+d, then (a+b)/2=(c+d+2b)/4 is a lattice vector. The frame c,d,b,w
  has index divisible by four and hence exactly four. It realises stratum
  7, excluded by COORDINATE_SECTIONS.
* If a+b=c+d, the following argument gives D ≥ 1.

### Shared midpoint [P]

Flip coordinates to make a+b nonnegative. Both pairs partition this vector
by disjoint support. In the four intersections of the two partitions the
masses are t,2−t,2−t,t by the row sums. The norms of a−c and a−d are
2(2−t) and 2t, so t=1. Each intersection is a single coordinate.
The lattice contains the first three of the orthonormal vectors

    m = (1, 1, 1, 1)/2,  h = (1, 1,−1,−1)/2,
    k = (1,−1, 1,−1)/2,  n = (1,−1,−1, 1)/2,

namely the common midpoint and the two half-differences. They generate
the full section perpendicular to n. Rounding the three coefficients
leaves Euclidean norm ≤ √3/2, hence ℓ¹ norm ≤ √3 < 2. Thus the spacing
of the layers along n is D.

Suppose D < 1. Reduce a vector in the next layer so its first three
coefficients in this basis have magnitudes A ≥ B ≥ C, all ≤ 1/2.
The ℓ¹ norm in these coordinates is the maximum of twice the largest
magnitude and the signed sums with an odd number of minus signs (apply
the displayed orthogonal matrix to all 16 sign vectors). For the wrong
sign parity the largest signed sum is A+B+C+D minus twice the least
magnitude. This is < 2, bounded by 1+D if C ≤ D and by 3/2 otherwise.
The same upper bound works if any coefficient vanishes. Hence all are
nonzero and the signs have the allowed parity. Subtract the signed unit
basis vector at A. The new magnitudes are 1−A,B,C,D, all < 1, and the
parity is now wrong. The signed sum is at most 1−A+B−C+D ≤ 1+D
if C ≤ D, and at most 1−A+B+C−D ≤ 3/2 otherwise. The vector is nonzero
because D > 0. This contradicts admissibility. ∎

## 2. Forced common facets [P]

If a signed contact m is the mean of two or three signed contacts, every
support of m supports each summand. Indeed every summand has functional
value at most 2 and their mean has value 2. Take the union of **all** such
representations for a given centre, including the centre itself. For every
contact in this block choose the shared functional with its appropriate
sign. The rank of the resulting contact functionals is exactly the linear
rank r of the contact vectors, by the common tensor factor.

* A block containing a lattice basis forces a facet functional taking
  values in 2ℤ on Λ, with equality of the image to 2ℤ. FACET_LAYERS
  gives D ≥ 5/6. A basis has absolute numerator determinant p³.
* Disjoint blocks of sizes b and ranks r give simultaneous loss Σ(b−r).
  If N minus this loss is below ten, THEORY 5.1 excludes local minimality.
  Disjointness concerns contacts up to sign. No simultaneous choice is
  presumed for overlapping blocks.

In particular 1, 9 and 10 have a forced parity pair, while 4 and 17
contain the mean of frame rows 2–4. Each therefore needs at least eleven
contacts. The restrictions on 17 hold in addition to COMMON_FACET §7.

## 3. Equivalent frames [P]

For a quadruple of numerator rows Q with |det Q|=p⁴, change frame by Q/p.
The map on contact numerators is right multiplication by p Q⁻¹, followed
by a signed permutation. It has absolute determinant one. Keep only maps
preserving Γ and identifying whole contact sets up to sign. Indeed, if
ΓT=Γ and S T=S′, then the frame X′=T⁻¹X gives the same lattice and precisely
the same physical contacts. This respects both orientation choices, all
admissibility tests and the equality question. Keep one original ID per
group of identified sets. A missing image costs only an opportunity to
reduce the list. This extends FRAME_SWAP within a stratum.

## 4. Exact replay on stored lists [C]

Run `python3 verify/verify_contact_reduction.py`. Each frame certificate
M=p³T is checked by determinant, images of integral and residue generators,
and the entire contact image. For parity the checker tests differences
modulo 2p directly. For the other decisions it replays signed sums, ranks,
disjointness and basis determinants. All matrix products used in the fast
path have integer inputs bounded by p ≤ 6 and cofactors bounded by 6p³.

PAIR_BOUNDS §4 gives two more tests. A repeated pair in an index-four
frame excludes that frame by the realization bounds for 6–10.
At maximum index five or six any repeated pair is impossible. The pair column counts these two tests after the earlier parity, layer and rank
tests. Removing a representative also removes the need to identify its
copies, so some former frame copies now count under the new tests.

Mean uses §6. The two shear columns use §§7 and 8 for the **global**
problem only. These columns count raw inputs before frame identification.
Norm counts representatives excluded after frame identification by §9.

| Stratum | Input | Parity | Facet layer | Rank | Pair tests | Squares | Mean | §7 shear | §8 shear | Frame copies | Norm | Kept |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 605 | 360 | 0 | 108 | 0 | 6 | 0 | 96 | 0 | 31 | 0 | 4 |
| 2 | 88 | 0 | 0 | 0 | 0 | 0 | 0 | 52 | 0 | 26 | 0 | 10 |
| 3 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 2 |
| 4 | 3,807 | 1,267 | 1,244 | 660 | 0 | 0 | 426 | 0 | 166 | 34 | 1 | 9 |
| 5 | 581 | 135 | 0 | 39 | 0 | 8 | 0 | 153 | 0 | 126 | 4 | 116 |
| 9 | 2,159 | 1,305 | 64 | 187 | 603 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10 | 1,320 | 747 | 114 | 170 | 289 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 11 | 1,469 | 240 | 217 | 252 | 0 | 16 | 238 | 74 | 179 | 34 | 69 | 150 |

Starting with the 536 representatives through §7, the rank-eleven shear
removes 144 in stratum 11 and 27 in 4. The norm inequalities remove 74
more. With global selection disabled the replay retains 199 in stratum
5 and 286 in 11. These local counts include §9 but omit both shears.

STRATUM14_SIGNS now excludes all 16,572 inputs of stratum 14 in
one step. Including that list, the totals are 26,605 inputs and 291
representatives. ζ remains at
original ID 200 in stratum 11. In 14 the previous 1,791 representatives
included 1,117 pairs extendible to index four and 87 with largest extension
index two. The quotient argument removed both groups, leaving 587 before
the realization-wide exclusion.

EXACT_B1 §1 independently verifies the six open Stage-A lists with
integer arithmetic. Costs per
surviving set can vary substantially. Stratum 17 is excluded independently by COMMON_FACET §8. The proof of PAIR_BOUNDS is independent of these lists.

For the exact run use EXACT_B1 §6. For legacy floating checkpoints,
use `python3 scripts/stageB_stratum.py 11 --reduce-sets --summary` to inspect
coverage and the same flag with the usual task arguments to run B1.
The reduced summary is separate. Existing set IDs and per-set checkpoints
are reused. Keep the same Stage-A input for every task sharing a checkpoint
directory. Older B2 merge scripts count files present, so confirm coverage
against the reduced B1 summary before drawing conclusions.

For historical experiments at index five or six,
`python3 scripts/stageA_run.py 14 --force --distinct-parity` applies §4 of
PAIR_BOUNDS to the forced set, each inclusion and each closure step.
Branches with too few available classes to reach the minimum size
also close. The output `results/stageA_14_distinct.json` has its own IDs.
Use a separate checkpoint directory for a new enumeration. This option
retains the original hull calculations and their certification caveat.

## 5. Two squares over the same parity pair [P]

**Claim.** Let a,b be distinct equal-parity contacts. Suppose z and z′
each give a square of four lattice contacts

    z ± a/2, z ± b/2    and    z′ ± a/2, z′ ± b/2,

and a,b,z+a/2,z′+a/2 form an index-two frame. Then
D ≥ 22801/27200 > 81/100. This uses only admissibility and the
specified contacts and index.

By §1 the pair has disjoint supports. A third contact of this parity
would give D ≥ 1, so assume there is none. Make a,b nonnegative by
flipping coordinates. Write ‖z‖₁=1+2t. The lattice vector 2z is nonzero
and has the parity of a. Equality ‖z‖₁=1 would give the forbidden third
contact, so t>0. Also t ≤ 1/2 by averaging z±a/2.

Consider the coordinates of a and put h=a/2 there. From ‖z±a/2‖₁=2
we obtain

    Σ_{zᵢ>0} min(|zᵢ|,hᵢ) = Σ_{zᵢ<0} min(|zᵢ|,hᵢ) = t.

Indeed the norm before cancellation is 2+2t and twice the overlap is
lost. The same holds for b. Thus each support has at least two entries,
hence exactly two, with opposite signs of z. In each of the four
coordinates both |zᵢ| and the corresponding half-contact entry are
at least t and their minimum is t.

The total excess of |z| above t is E=1−2t. Excess can occur only
where the half-contact entry equals t. If E>0 this proves that t is
the smallest of the four half-contact entries. If E=0 all four equal
1/2 by their sums. Consequently z′ has the same t. In either block
the magnitudes of z are t and t+e, where e is the excess in that
block and a positive excess is necessarily on its smaller half-contact
entry. The corresponding statement holds for z′.

Both z±z′ are nonzero lattice vectors by the frame hypothesis. Orient
z′ to agree in sign with z on the first block. If the signs agreed
also on the second, the distance would be at most 2E < 2. Thus they
are opposite on the second. Let e,e′ be the two excesses on the first
block. Then

    ‖z−z′‖₁ = |e−e′| + 4t + 2E − e − e′ = 2 − 2 min(e,e′).

Likewise ‖z+z′‖₁ = 2 − 2 min(E−e,E−e′). Admissibility forces one
centre to have all its excess in the first block and the other all in
the second. This also covers E=0.

In each block project by taking the two-by-two determinant against its
half-contact row. The magnitude of the projection of a centre is t
on a block without excess, and t+(1−t)E = 1−2t+2t² on a block with
all the excess. The projections agree in sign on one block and have
opposite signs on the other. Expanding along a,b and dividing by the
index two gives

    D = 2 [t² + (1−2t+2t²)²].

By Cauchy–Schwarz against (3,5) this is at least
2(10t²−7t+5)²/34 ≥ 2(151/40)²/34 = 22801/27200. ∎

In contact numerators store m=2z and n=2z′ in the same units as a,b.
The verifier checks all eight signed contacts and the absolute numerator
determinant 8p³ of a,b,m,n. The factor four comes from doubling both
centres. This test needs neither a sign search nor a floating-point hull.

## 6. Rank ten and a three-term mean [P]

Write physical vectors as columns in §§6–7. For each contact x choose
a supporting sign row s with sx=2. Define

    W = span {x s},     E = W^⊥,     ⟨A,B⟩ = tr(AB).

Thus M in E preserves all chosen evaluations under I+tM. For small t
of either sign this is admissible by the uniform gap (THEORY 5.0).
At a local minimum tr M=0 and tr(M²)≤0 by expanding the determinant.
The trace pairing has signature (10,6) by the symmetric/skew splitting.
If dim W≤10 then dim E=6 and W is nonnegative. Indeed, a negative
vector in W would extend E to a seven-dimensional nonpositive space.
Consequently every null vector of W is orthogonal to W, by testing
the quadratic form on lines. In particular

    x,y supported by s  ⇒  (x−y)s ∈ W ∩ E.

The square of this matrix is zero. Its shear I+t(x−y)s has determinant
one for every t. This conclusion holds for each rank-ten choice separately.

**Mean lemma.** Assume maximum contact index at most four and D<81/100.
Suppose a,b,c are independent contacts with contact m=(a+b+c)/3.
No local minimum has a choice of rank at most ten in which these four
share a support s. This includes the disjoint blocks of §2 whenever their
rank bound is ten and one contains such a relation.

Indeed put U=span(a,b,c). For every contact z outside U, the frame
a,b,c,z has index divisible by three (replace c by m), hence exactly
three. Thus a,b,m,z form a lattice basis. It follows that sz is neither
zero nor ±2, since otherwise sΛ=2ℤ and FACET_LAYERS gives D≥5/6.

For the chosen support q of z, orthogonality to (a−b)s gives
(sz)q(a−b)=0, and likewise q(a−c)=0. Thus every such q lies in
the same two-plane as s, the annihilator of a−b,a−c. A two-plane
contains at most two sign lines, since projection onto some two
coordinates is injective there. The line of s is unavailable, so all
outside contacts use one line ±q₀.

Let h be a nonzero row killing U. For every w in ker q₀ the matrix
w h belongs to E. Hence h w=tr(w h)=0, so q₀ is proportional to h.
Now q₀ vanishes on a,b,m and takes value ±2 on z. This again gives
a forbidden layer. ∎

## 7. Moving a global minimizer to more contacts [P]

**Selection lemma.** In the global determinant and uniqueness proof we
may omit N=10 and N=11 with a repeated parity. This step uses coverage
across strata. It does not assert that the omitted sets have no local
minima.

Suppose there is a global minimizer inequivalent to ζ and take one
with largest N among these. Such a choice is possible by the uniform
contact bound. A nonconstant admissible segment at constant determinant
cannot end at a copy of ζ by strict local minimality (THEORY 3.1).
We will produce a segment ending at a new contact with all old ones
still present, contradicting maximality.

**Ten contacts.** Choose any supports. They have rank ten by THEORY 5.1.
There are only eight sign lines. Orient two contacts x,y to share s
and use K=(x−y)s from §6. Along I+tK all old evaluations stay two.
Up to the first new contact no old contact can disappear, since that
would leave fewer than ten at a global minimum.

**Eleven contacts with a pair.** Write a,b for the equal-parity pair
and u=(a+b)/2, v=(a−b)/2. Choose supports s of u and r of v. Then

    sa=sb=ra=2,    rb=−2,    sv=ru=0,    su=rv=2.

Fix arbitrary supports for the other seven contacts. Together with u,v
these give nine contacts, so again obtain x,y sharing a support q up
to orientation. Put K=(x−y)q. Extend the nine choices in two ways,
using s,s on a,b or r,−r on a,b. Both ranks are at most ten by the
midpoint relation, hence ten. Section 6 puts K in both kernels.
Thus along I+tK the nine evaluations and **both** evaluations on a,b
are fixed.

We also have H=v s in the first W and its kernel. In particular
tr(HK)=0. The matrix I+tK+eH has determinant one for all real t,e.
Indeed its determinant is affine in each parameter by rank one, both
linear terms vanish and the mixed coefficient is
tr(K)tr(H)−tr(KH)=0. All eleven evaluations of the first choice stay
two throughout this two-parameter family.

Before the first new contact on I+tK, neither a nor b can have norm
greater than two. If a did, add a sufficiently small negative e. Then
a stays long while r(I+tK+eH)b=−2+4e<−2, so b is long too.
If b were long use positive e to make a long. In both cases no new
contact appears by the uniform gap at the current lattice. This gives
an admissible global minimum with at most nine contacts, impossible.
Now u,v stay contacts by the triangle inequality. Losing any of the
other seven would leave at most ten contacts with a midpoint relation,
contradicting the rank bound using the first choice.

**Endpoint.** In either case K is nonzero and moves x with nonzero
velocity. On any bounded interval only finitely many lattice vectors
can reach norm two by boundedness of (I+tK)⁻¹. Thus the first new
contact occurs at positive time and the path stays admissible up to
and including it. Such a time must exist since otherwise x would stay
of norm two forever. Continuity retains all old contacts there. This
proves the selection lemma, including when supports are nonunique. ∎

The endpoint can have a different maximal frame. Apply this argument
before selecting the stratum of a global counterexample. The function
`reduce_sets` uses §7 only with `global_search=True`, as requested by
the B1 driver's `--reduce-sets`. Its default retains these cases for
local analysis.

## 8. Rank eleven with a three-term mean [P]

Use §6 notation and assume maximum contact index at most four, D<81/100.
Let a,b,c be independent contacts with contact m=(a+b+c)/3. Put
U=span(a,b,c). Suppose the supports of the contacts **in U** can be
chosen with a,b,c,m sharing s and with rank at most 11−k, where k
counts the contact pairs outside U. Such a set can be omitted in the
global search of §7. The implementation uses a single block of §2
contained in U and counts every other contact separately.

Choose arbitrary supports outside U. By §6 the total rank at a minimum
must be exactly eleven, so dim E=5. The two-dimensional subspace

    L = {d s : d in span(a−b,a−c)}

lies in W and is totally isotropic for the trace pairing. All pairings
within L vanish since s kills both differences. Now E+L is nonpositive
because E is nonpositive and orthogonal to L. Its dimension is at most
six by the signature. Hence E intersects L nontrivially, say in w s
with w nonzero.

For every outside contact z with chosen support q we have
(qw)(sz)=0. By the index and layer argument of §6, sz cannot vanish.
Thus **all outside supports kill w**. Take a nonzero row h killing U.
Then K=w h lies in E, fixes U infinitesimally and satisfies K²=0.
The path I+tK has determinant one and fixes every point in U.

Up to the first new contact this path is admissible, with all old
evaluations preserved. If any outside contact disappears, the surviving
choices have rank at most ten and still include the common mean. All
frame indices are bounded by four since only contacts from the original
list remain and the deformation preserves indices. Section 6 contradicts
global minimality. At least one outside contact exists since the contacts
span. Its velocity is nonzero. The endpoint argument of §7 now gives
a global minimizer with more contacts and preserves the exception for ζ.
This proves the claim. ∎

The restriction to rank loss inside U matters. A relation involving
moving contacts might disappear together with a contact, leaving the
rank unchanged. We do not discard sets solely on a total rank of eleven.

## 9. Inequalities for sums of absolute values [P+C]

This obstruction applies to an exact complete set S, even without
minimality of the determinant. Write F(x)=‖xX/p‖₁ on lattice numerators.

**A hand proof for stratum 5.** Take five nonzero lattice numerators
vᵢ summing to zero. If all ten pair sums are contacts then every vᵢ
is a contact. Indeed for five real numbers tᵢ summing to zero,

    Σᵢ<ⱼ |tᵢ+tⱼ| ≥ 2 Σᵢ |tᵢ|.

Change overall sign and assign zeros so there are r=1 or 2 nonnegative
entries and 5−r nonpositive ones (the zero tuple is immediate).
Write T for each side's absolute mass. Same-side pairs contribute 3T.
Cross pairs contribute at least |5−2r|T by the triangle inequality.
Apply this coordinatewise. The ten contacts give 20 ≥ 2 Σᵢ F(vᵢ) ≥ 20,
forcing equality throughout. In sets 495, 503, 521 and 538 take

    (−1,−1,−1,−1), (1,−2,1,1), (1,1,−2,1), (1,1,1,−2), (−2,1,1,1).

All ten sums occur up to sign, but only 4, 3, 2 and 1 of the five
vectors respectively occur. This proves all four exclusions by hand.

**General certificate.** Let T consist of nonzero lattice numerators
outside ±S. Find signed integers Aₓ on S and nonnegative integers Bᵧ
on T with Σ Aₓ ≤ Σ Bᵧ and Σ Bᵧ > 0. For each triple a,b,c from S check

    Σₓ Aₓ |det(a,b,c,x)| ≥ Σᵧ Bᵧ |det(a,b,c,y)|.                 (1)

Assume S spans. Cut the space of columns u into closed cones by the signs
of x·u for x in S. Each cone is pointed since S spans. Each extreme ray
is the common kernel of three independent active rows, so (1) proves

    Σₓ Aₓ |x·u| ≥ Σᵧ Bᵧ |y·u|

on every ray. The left side is linear on each cone, even with signed
weights. The right side is subadditive and positively homogeneous.
Decomposing u into rays proves the inequality everywhere. Apply it to
each column of X/p and sum. This gives the contradiction

    2 Σ Aₓ = Σ Aₓ F(x) ≥ Σ Bᵧ F(y) > 2 Σ Bᵧ.

Strictness uses completeness of S. The proof does not discard partial
sets that might still acquire the missing contacts. ∎

After frame identification, norm_certificate searches on the unused
candidates with Σ Bᵧ normalized to one. A floating-point LP proposes
small signed weights. Rational reconstruction and clearing denominators
are followed by integer checks of both sums and all ray inequalities.
Failure to find or certify weights retains the case. Cross products use
entries at most 4 in absolute value, hence minors at most 6·4³ and
evaluations at most 24·4⁴. Weighted sums use Python integers.
The verifier independently expands (1) into products of two-row minors
on every triple and checks lattice membership and absence up to sign.
A frame copy may refer to a representative excluded by (1).
