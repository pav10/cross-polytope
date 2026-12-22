# Cubic exclusion of critical frames [P+C]

After EXACT_B1 §7, the remaining 767 families of stratum 2 sets 0, 1
and 21 all admit integer certificates. No critical points need to be
solved for in the proof of these exclusions.

| Set | Previously cleared | Whole cell | Missing pair | One bisection | Remaining |
|---:|---:|---:|---:|---:|---:|
| 0 | 111 | 139 | 43 | 0 | 0 |
| 1 | 337 | 266 | 14 | 4 | 0 |
| 21 | 753 | 301 | 0 | 0 | 0 |
| Total | 1201 | 706 | 57 | 4 | 0 |

## 1. Lowering the degree [P]

Use the normalization of EXACT_B1 §2. Let f(Y) = det Y. The lattice
determinant is 16 p³ |f(Y)|. Let L be the linear space parallel to
the supporting equations cYσ = 1. On the closed sign cell impose
σⱼ(cY)ⱼ ≥ 0 as well. If a desired minimizer lies in this cell, write
s = sign f(Y). By STATUS Theorem B.1′ it is a local minimum of s f
on the entire supporting affine space, even at sign ties. For each U in L,

    Df(Y)[U] = 0,       s D²f(Y)[U,U] ≥ 0.

**Cubic window lemma.** Fix any V in the supporting affine space.
At a stationary point, V−Y belongs to L, hence

    Df(Y)[V] = Df(Y)[Y] = 4 f(Y).

Consequently 16 p³ s Df(Y)[V]/4 must be in [2/3, 808221/1000000],
the enlarged closed window of EXACT_B1. This replaces a quartic by
a cubic without weakening the window at stationary points. In particular
one can combine both window bounds, stationarity and curvature in a
single degree-three identity. No division by a variable is required.

## 2. Positive combinations [P]

Write the cell as the convex hull of Xᵢ/hᵢ with integer matrices Xᵢ
and positive integers hᵢ. For nonnegative bᵢ put W = Σ bᵢ Xᵢ and
m = Σ bᵢ hᵢ. Every point has the form Y = W/m for some b ≠ 0.
Take V = X₀/h₀ and put

    D = 6 · 16 p³ Df(W)[X₀],       Q = 24 h₀ m³.

At the proposed minimum the following cubics are nonpositive.

* 1000000 s D − 808221 Q and 2 Q − 3 s D.
* −6 s m D²f(W)[U,U] for any constant tangent U.
* −3 m (Σ vᵢ hᵢ bᵢ)² for any real vector v.

The last inequality holds everywhere. It permits a stronger certificate
since a square may have negative mixed coefficients. Add any linear
combination of 6 Df(W)[U] for tangent basis vectors U, which vanish,
to a nonnegative combination of the displayed cubics. If **every**
degree-three coefficient is strictly positive, evaluation at b ≥ 0,
b ≠ 0 gives a contradiction. This covers boundary points too.

The checker stores symmetric tensor entries, dividing each monomial
coefficient by its positive permutation multiplicity (1, 3 or 6).
For the first derivative, expand the cofactor along the differentiated
row and sum over all six assignments of the three other rows to the
three input matrices. This gives the tensor of 6 Df. Inserting a
tangent in one of the three slots and summing the three choices with
the omitted slot supplying hᵢ gives the tensor of 6 m D²f. The square
term has entries −hᵢ hⱼ hₖ (vᵢvⱼ + vᵢvₖ + vⱼvₖ). Tests compare all
three formulas to exact fourth-degree finite differences or direct
evaluation. Verification uses integer arithmetic for all coefficients.

## 3. Cover and refinements [P]

Homogenize the affine parametrization from cp4.fast_flat.basis.
In coordinates (a,u) the matrix is a x + Σ uᵢ Lᵢ and the common
right side is a t. The coordinate sign inequalities imply a t ≥ 0.
Equality forces all contact images to vanish, hence the matrix is
zero by the frame rows and (a,u) = 0 by independence. Thus the cone
is pointed and every ray normalizes to a finite point.

Start with independent inequality rows forming an invertible matrix.
The columns of its inverse give the initial rays. Intersect with each
remaining halfspace, keeping nonnegative rays and adding intersections
on edges between positive and negative rays. Indeed a new extreme ray
lies in a minimal old face of dimension at most two, since the cut
lowers its dimension by at most one. Two old rays span such a face
exactly when no third ray satisfies all their common active equations.
This also works for cells of reduced dimension.

Two additional covers suffice.

* For w a nonzero signed sum of contacts absent from ±S, completeness
  demands ‖wY‖₁ > 1. For each sign column with wYσ > 1 at some
  vertex, check the intersection with wYσ ≥ 1. Other signs cannot
  give strict excess anywhere, even when the maximum equals one.
* Replace one of two selected vertices by their midpoint in turn.
  The two hulls cover the original by comparing the two convex
  weights and transferring twice the smaller weight to the midpoint.

In both refinements retain the **original** tangent space. The new
cuts only bound the possible location of a minimizer.

## 4. Replay [P+C]

From the repository root run

```sh
python verify/verify_polar.py
python verify/verify_polar.py --full
python verify/verify_polar.py --generate /tmp/polar.jsonl
```

The first command checks results/polar_2.jsonl against the saved
B1 masks, Stage A contacts and EXACT_B1 residual list. Each line gives
the set and family indices followed by certificates in order s = −1,+1.
Each certificate stores tangent and window weights followed by weighted
curvature (H) or square (S) terms. A split stores two vertex indices
and the two certificates. Missing orientations are checked on all
required pair branches recorded after the orientation list.

The second command also rechecks earlier B2 exclusions on every other
saved mask for these sets. Upstream A, contact selection and B1 remain
as in EXACT_B1 §6. The third command searches for new certificates.
Linear programs and eigenvectors suggest weights and directions.
A numerical stationary point may suggest a missing pair. None of these
numerical steps enters replay. The recorded generation plus replay took
29.4 CPU-seconds and standalone replay took 8.2 CPU-seconds on this run.

## 5. Completion of the reduced searches for strata 2 and 5 [P+C]

The same cubic lemma applies with p = 3 for stratum 5. The factor
16 p³ in D is 432 there and 128 for stratum 2. The sign constraints
and the supporting equations in Y have the same right sides in both
strata. In particular the strict threshold for a missing pair stays 1.

| Additional inputs | B1 masks | Earlier B2 | Whole cell | Missing pair | Remaining |
|---|---:|---:|---:|---:|---:|
| Stratum 2, seven other sets | 4,433 | 4,054 | 375 | 4 | 0 |
| Stratum 5, all 116 sets | 3,603 | 2,925 | 672 | 6 | 0 |

Six of the seven additional sets of stratum 2 contributed residual
families. The full replay also checks the seventh. Of the 2,925 earlier
exclusions in stratum 5, 33 use the forced slice from EXACT_B1 §5.
The new certificates cover both orientations on each of the 1,057
residual families without a bisection.

Run the following commands alongside §4. The first checks the additional
certificates in results/polar_2_5.jsonl in about 16.4 CPU-seconds.
Their records prepend the stratum ID to the §4 format. The second
also rechecks the earlier exclusions, including the forced slices.

```sh
python verify/verify_polar.py --extended
python verify/verify_polar.py --extended --full
```

To regenerate, pass `--extended --generate /tmp/polar-extended.jsonl`
with a fresh output path. Together the two full replays account for
10,004 B1 masks. Under the joint selection of CONTACT_REDUCTION §§7–8,
the inputs to [FINAL_CELLS](FINAL_CELLS.md) are precisely
the remaining lists for strata 3 and 11, with 30 and 132 families
respectively across 29 sets. The argument concerns global minimizers
with the stated frame assignment.

## 6. Second check of the cubic exclusions [P+C]

Run `python verify/audit_polar.py`. The checker uses the same saved
masks, frame order and certificate labels. It takes the ordered vertex
and tangent lists from `cell` as proposals. It checks the affine
equations, the tangent rank and the following two claims by separate
calculations. The equality cell also gets the vertex check. Its lattice
transport and determinant identity are checked in FINAL_CELLS.

### Vertex coverage from inequality evaluations

Write a homogeneous vertex as (h,X), representing X/h. Use one
proposed vertex and the tangent vectors with first entry zero as
columns of a basis for the homogenized supporting equations. This is
a basis since the vertex has h positive and the tangent check accounts
for the entire nullspace at h zero. Reconstruct every signed coordinate
inequality and any extra missing-pair inequality directly in this basis.
Let A be their matrix, with d columns.

Retain each ray by its vector of evaluations on **all** rows of A,
dividing out the positive gcd. An invertible d-row submatrix B starts
the calculation with the columns of A B⁻¹. These evaluation vectors
distinguish rays since A has full column rank. Add inequalities in
reverse input order, using the following rank test for an edge.
For rays of opposite signs on the new row, the minimal old face
containing both is cut out by their common tight rows. Their sum is
strict on all other old rows, so the face dimension is d minus the
rank of the common rows, even for a lower dimensional cone. Intersect
the pair with the new hyperplane exactly when that rank is d−2.
Every new extreme ray must come from such a face by §3. Compare the
resulting set of primitive evaluations with those of the proposals.
The check uses integer row elimination in place of the incidence test
in the original enumerator.

### Third differences in place of mixed cofactors

Let F be the homogeneous cubic in §2 obtained by applying the supplied
weights. Its third difference at zero in coordinate directions i,j,k is

    F(eᵢ+eⱼ+eₖ) − F(eᵢ+eⱼ) − F(eᵢ+eₖ) − F(eⱼ+eₖ)
    + F(eᵢ) + F(eⱼ) + F(eₖ).

For each triple this equals the coefficient of the corresponding
monomial times the product of the factorials of its multiplicities.
The test includes repeated indices. The checker evaluates 2F, folding
all first derivatives into one direction by linearity. For a direction
U it computes g(t) = det(W+tU) at −2, −1, 0, 1, 2 by expansion along
the first row. The five-point formulas for 12g′(0) and 12g″(0) are
exact through degree four. All operations here are on Python integers.
Strict positivity of every third difference proves the desired
exclusion, including on the boundary. Each missing pair and midpoint
split is reconstructed from its indices and checked in both orientations.
