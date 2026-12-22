# Stratum 14 excluded by fourteen short vectors

**Theorem [P+C].** Every admissible realization of stratum 14 satisfies
D > 81/100. The proof uses no maximality, local optimality, or contact
list. It establishes the cutoff needed for Theorem Z. The conjectured
sharp lower bound in HEAVY_STRATA §3.3 remains open.

**Reduction.** Write the frame rows as a,b,c,d, all of ℓ¹ norm two.
Put A=a+b, B=c+d, u=(A+2B)/5 and w=(2A−B)/5. Assume D=|det X|/5 ≤ 81/100
and just the fourteen norm inequalities of HEAVY_STRATA §3.3. These
are u,w, the four vectors a−w,b−w,c−u,d−u, and the eight vectors
u−x−y, w−x+y with x in {a,b} and y in {c,d}. Each must have norm ≥ 2.
In particular the result applies to any admissible realization at this
cutoff, without a maximality hypothesis.

1. For each of u,w **exactly one** sign functional has value ≥ 2. Both
   vectors have full support. Their signs agree on two coordinates H and
   disagree on the other two K.
2. Flip columns so u is positive. In rows a,b on H at least three of the
   four entries are strictly positive. The same holds for c,d on K.
   Hence columns can be ordered to give a strictly positive diagonal,
   and each pair of rows shares a positive coordinate in its own block.

Section 5 gives an affine determinant estimate. Section 6 uses it to
exclude all remaining signs and discharge the initial cutoff assumption.

## 1. Two budgets

Choose *any* sign functionals attaining values ≥ 2 on u and w.
Normalize the first to all plus, and write H for the plus positions
of the second. In the expressions A+2B, 2A−B, each weighted sum of
magnitudes before cancellation is 12. The total weighted magnitude
disagreeing with the chosen signs is therefore ≤ 1 for each expression.

In a,b, the mass outside the positive entries on H is at most 3/2.
Indeed all negative entries cost one per unit in the first budget,
and positive entries on K cost two in the second. Thus the positive
mass on H is ≥ 5/2. For c,d the positive mass on K is likewise ≥ 5/2,
by exchanging the pairs via (a,b,c,d) ↦ (c,d,−a,−b). This sends
(u,w) to (−w,u) and exchanges agreement and disagreement. The fourteen
tests are invariant up to sign, as are the row swaps a,b and c,d.

## 2. A singleton cannot occur

Both blocks are nonempty. If one is a singleton, make it H={0}.
Write α=a₀ ≥ β=b₀ by swapping the rows. Both are positive since
α+β ≥ 5/2 and each is ≤ 2. In 5(b−w)=3b−2a+c+d the cancellation
budget is two, since 14−2·2=10. Already at coordinate zero the
charge is at least min(3β,2α). Since 2α ≥ 5/2 we obtain

    1/2 ≤ β ≤ 2/3,       α ≥ 11/6.

The mass of b on K is ≥ 4/3, with negative mass ≤ 1 and positive
mass ≤ 1/2. Hence both signs occur there. Order two of its entries
negative then positive. The third is free, as are the other three
signs of a. Order the masks of c,d. This gives 8·2·136 = 2,176 cases.

Use the exact subdivision of PAIR_BOUNDS §§2–3 with index 5. The
first two tests have the chosen sign functionals fixed. For the other
twelve, allow all sixteen. For Y=NX/2 a numerator v requires
‖vY‖₁ ≥ 5N, with mismatch budget (‖v‖₁−5)N/2 and terminal error
at most 12 per column. The determinant test is
1600 max(l,−h) > 405 N⁴ for [l,h] enclosing det Y. Round the three
initial lower bounds on α, β and the complement of β down.
All cases close in 122,348 nodes with the affine estimate of §5.

Consequently any choices must give a two-two split. If two functionals
worked for u, take a maximizing sign and flip just one position where
the other differs. Its value is still ≥ 2. Holding the w sign fixed
would give a singleton, impossible. This also excludes zero coordinates.
The same reasoning applies to w. In particular every coordinate of u
has magnitude strictly greater than (‖u‖₁−2)/2, and likewise for w.

## 3. Balanced signs

Now H={0,1}, K={2,3}. On H the vector A=u+2w is positive, so each
column has a positive entry among a,b. Each row has one too, by the
5/2 bound. A two-by-two array with this property admits a positive
diagonal after permuting its columns. Use B=2u−w on K in the same way.

Encode the four row signs as masks with a set bit meaning negative.
Each zero may be assigned either sign. Enumerate the 2¹² masks with
positive diagonal modulo row swaps within the pairs, column swaps
within either block, and pair exchange followed by flipping the old
H columns and swapping blocks. Orbit traversal permits intermediate
masks without positive diagonal. There are 501 representatives.

Count the negative signs in each of the two indicated two-by-two
blocks, up to swapping blocks. The same subdivision now uses the
balanced sign functionals and **no** magnitude conditions apart from
the row sums. It closes the following groups.

| Counts | Representatives | Nodes |
|---|---:|---:|
| (1,2) or (2,2) | 179 | 1,746,523 |
| (0,2) | 58 | 5,939,694 |

Counting zeros as negative in both blocks is permitted since the
diagonal is strictly positive. Thus at most one entry per block is
nonpositive. This proves the sign reduction. The 264 remaining representatives
have counts (0,0), (0,1) or (1,1). They need not all be realizable.

## 4. Replay and use

Run `python3 verify/verify_stratum14_signs.py --jobs 4` for the whole
proof (log in `results/stratum14_signs.log`). G9 uses `--quick` to check
the singleton proof, test vectors, orbits, controls and sign filter.
The full command also replays all 501 balanced cases.

For historical B1 experiments the optional `--signs14` filter uses
separate checkpoints in `results/stageB_14_signs14/`. The full exclusion
makes B1 unnecessary here. In particular `--reduce-sets` skips all of 14.
For each possible pair of sign functionals (16·6 choices), the filter
counts strict positives after normalization from the exact frame faces.
When u or w is a contact its supporting sign must equal its unique
functional. Branch on those contacts first after the frame. The tests
are necessary for every allowed symmetry image and respect half-open
cells since u,w have no zero entry.

As a combinatorial check take ternary frame signs with no zero row or
column, modulo column permutations and column sign changes. The test
keeps 41,976 of 116,336. The checker verifies this independently by
maximizing the number of positive entries separately in each column
for each partition. These are counts of signs before LP constraints,
not a forecast of B1 runtime.

## 5. An affine determinant bound from the cancellation budgets [P]

The direct interval determinant can use the smallest allowed magnitude
in several entries of a row simultaneously, even where this violates
the prescribed row sum. The following bound retains that sum and lets
the active norm tests compensate for adverse determinant terms.

### Linearization with an explicit remainder

Use the notation of PAIR_BOUNDS. Let M = 512, q = N/M, and Z = Y/q
so each row has mass M. Write S for the sign matrix. Round the
magnitude interval in each entry of Z out to integers and choose its
lower integer midpoint, then restore the signs to obtain C. Let E
be the array of radii rounded up, so |Z−C| ≤ E entrywise. The affine
test can be skipped on coarse boxes.

Set s to the sign of det C (either sign at zero), and
Gᵢⱼ = s Sᵢⱼ cofᵢⱼ(C). Expansion by rows around C gives

    s det Z ≥ −3 |det C| + Σ Gᵢⱼ |Zᵢⱼ| − R.

The constant follows from Euler's identity in degree four. For the
remainder R, sum over all pairs of equally sized row and column
subsets I,J of sizes two through four the quantities

    per(E[I,J]) · |det(C[Iᶜ,Jᶜ])|.

Here per is the permanent and the empty determinant is one. Indeed
choose the rows of Z−C and expand on those rows. Each error minor
is bounded in absolute value by the permanent of the corresponding
radii. The implementation uses complementary two-row minors for size
two, a single midpoint entry for size three, and the permanent expanded
on the first pair of rows for size four.

### Adding valid inequalities

For a test with a unique possible supporting sign, its weighted
mismatch mass in Z satisfies W·|Z| ≤ b. Each row of W has the test's
absolute coefficient on the mismatching positions and zero elsewhere.
The budget b is the integer stored by the mass solver divided by q,
exactly divisible because M is even. A forced sign remains necessary
through all subsequent tightenings. The two prescribed cuts are also
available. For arbitrary nonnegative multipliers λ the lower bound remains
valid after adding Σ λᵥ(Wᵥ·|Z|−bᵥ) to its right side.

To evaluate the resulting linear form, sort the four coefficients in
one row into increasing order g₁,…,g₄. Let A,B,C₀ be the stored lower
bounds in Y on the last three, last two, and last one of these positions.
Summation by parts gives a lower bound for that row's contribution in Z

    [g₁ N + (g₂−g₁) A + (g₃−g₂) B + (g₄−g₃) C₀] / q.

Only nonnegative differences multiply lower bounds. Equivalently take
a dot product with (N−A,A−B,B−C₀,C₀)/q. This vector need not be feasible.
The code starts at λ=0, then raises or lowers the multipliers according
to the budget excess at those vectors, clipping each to [0,M³/4].
Each of seven passes separately proves a valid bound. Convergence of
the multiplier updates plays no role.

For a cutoff T/100 discard only if the resulting bound exceeds
⌈5 T M⁴ / 1600⌉, since D = 16 |det Z|/(5 M⁴). The comparison multiplies
through by q, with no division rounding in the linear form.

### Arithmetic and tests

The engine in `verify/determinant14.hpp` uses signed 32-bit cofactors
bounded by 6M³, signed 64-bit products for the expansion, and the original
128-bit interval test. The total error is at most 264M⁴ by counting the
24 permutation terms for each choice of at least two error rows. Each
multiplier is at most M³/4 and the fourteen tests have weight sum ≤ 12
each. Thus an adjusted coefficient is at most 48M³ in magnitude. The
absolute value of the scaled constant is below 360M⁴q, and all sixteen
linear terms together are bounded by 16·48M³N. Their sum fits in a
signed 64-bit integer. Each budget excess is bounded by 52N in magnitude,
including the possibility of negative entries in the auxiliary row.

`verify/check_determinant14.cpp` tests this step separately on 10,000
boxes containing known rational points using an independent Leibniz
expansion. The driver also verifies the admissible L14(13/100) frame
of determinant 1390173/1600000 by exact short-vector enumeration.
The box enclosing this frame must close at 86/100 and remain unresolved
at 87/100. Those thresholds apply only to the control.

## 6. Closing the balanced cases [C]

The positive diagonal from §3 leaves 4,096 masks before symmetry.
In addition to generating the 501 representatives by orbit traversal,
the driver checks coverage by applying the 32 combinations of pair
exchange, within-pair swaps and within-block column permutations to
the representatives and checking all positive-diagonal masks directly.

The last group of 264 masks closes in 443,424,532 nodes. Each starts
with just the four row sums, the given signs and the two prescribed
functionals. In particular the computation **does not assume** the
strict positivity of any entry. It covers the closed orthants, including
the boundaries. No pass through the other 237 balanced cases is needed
to justify the domain used for these 264.

Across the singleton and three balanced groups the replay visits
451,233,097 nodes. Every rejected box either violates a necessary
inequality, has an interval determinant beyond the cutoff, or has
the affine certificate of §5. A surviving terminal box causes the
verifier to fail. Hence the fourteen tests alone rule out D ≤ 81/100.
Since the actual lattice satisfies all fourteen, this proves the theorem. ∎

**Second implementation.** PAIR_BOUNDS §3 describes it. Its §5 bound is computed from this section with
overflow-checked integers. The 2,176 singleton cases and the 501 balanced cases all close, with the same
group totals (122,348; 1,746,523; 5,939,694; 443,424,532 nodes). The L14 box closes at 86/100 and stays open
at 87/100. A deliberately unsound build, with no terminal error and floor rounding, wrongly closes it at 87;
the gate checks this.
