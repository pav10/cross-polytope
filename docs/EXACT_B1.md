# Exact contact enumeration and supporting facets in four dimensions

Scope: the global determinant and equality search in strata 1, 2, 3,
4, 5 and 11. The search uses the representative selection of
CONTACT_REDUCTION, including the two global shear lemmas. Every retained
row of masks is a problem for B2. It need not describe a critical or
even an admissible lattice. The running times of the older Python
driver in STRATEGY_REVIEW §2 refer to different inputs and different
checks. All times are measurements or forecasts, never proof premises.

## 1. Stage A without a hull solver [P+C]

Run `python verify/verify_exact_stage_a.py`. The driver reconstructs
the candidate universe from the residue groups in data/strata.json,
using the unit cube in frame coordinates, numerator norm at least p,
one sign per pair (THEORY 6.1). All candidates of numerator norm p
are forced. Enumerate subsets by include/exclude, propagating each
freshly completed quadruple, keeping sets of size at least ten.
Every quadruple is checked when its last member enters, including
forced members. In each recursive call the pending queue and selected
set are disjoint. The finite search does not need a volume test.

Write Q for four contact numerators, d=|det Q|. Reject d>p⁴ by frame
maximality. When d>0, take any candidate x and replace each row of Q
in turn by x. Write v for the four absolute determinants. Then the
absolute coefficients of x in Q are v/d by Cramer's rule. If Σv<d
the physical vector has norm less than two. If Σv=d it must be a
contact, so force it or reject if already excluded. Sufficiency of
these **necessary** tests as an exact hull description is not required.

At d=p⁴ the alternative frame is maximal. The absolute least residues
of x in that frame are the distances of the entries of pv/d to pℤ.
These entries are integers because the quotient has order p. In the
order of FRAME_SWAP the following conditions are necessary for the
first possible open stratum of a global minimizer.

* At p=2, the nonzero residue has support at least 2, 3 or 4 in
  strata 1, 2 or 3 respectively. Smaller weights are impossible or earlier.
* At p=3 each nonzero residue has Lee weight at least 3 in stratum 4
  and at least 4 in stratum 5, for the same reason.
* At p=4 only 11 is open. Every nonzero residue therefore has sorted
  absolute entries (1,1,1,2) or (0,2,2,2). All other types are excluded
  for a maximal frame at the determinant in question.

Testing only candidates is safe since each failure exhibits a lattice
vector. The C++ replay memoizes by the colex rank Σ binom(iⱼ,j)
of a sorted quadruple, with indices starting at zero and j starting
at one. A determinant is bounded by 24·4⁴ and all indices fit in
signed 32 bits. The two masks use unsigned 128-bit arithmetic.
The Python verifier expands each stored set by signed permutations
preserving the residue group and compares **sets of tuples**, not
just counts. The standard strata gate verifies the group input.

| Stratum | Recursive visits | Expanded sets | Saved representatives |
|---:|---:|---:|---:|
| 1 | 463549 | 15286 | 605 |
| 2 | 179171 | 2372 | 88 |
| 3 | 13843 | 37 | 4 |
| 4 | 1331933 | 41139 | 3807 |
| 5 | 640607 | 9804 | 581 |
| 11 | 1247963 | 14903 | 1469 |

This independently covers all 6,554 input sets of the six open strata.

**Second implementation [P+C].** `verify/audit_stage_a.py` (Python, written from this section) defines the
admissible sets declaratively:
- the forced candidates are present;
- there are at least ten elements;
- every quadruple passes the tests above.

It enumerates them by include/exclude with forcing, so the branching order is irrelevant. The minors come from
generalized cross products, and quadruple verdicts are memoised by frozenset. The symmetry group is re-derived
from all 384 signed permutations. For all six strata the sets equal the stored lists expanded by that group
(15,286; 2,372; 37; 41,139; 9,804; 14,903), in about one minute [Num]. A control without the residue rule gives
14,893 sets in stratum 3 instead of 37. Rows: `results/audit_stage_a.jsonl`. Gate:
`verify/verify_audit_independent.py`.
The old Qhull runs and their discarded nodes are unnecessary.

## 2. B1 cover by facets [P]

Let Y=X/(2p) for the physical contact frame X, with contact numerators c
as rows. Thus ‖cY‖₁=1. Start with the 16 closed inequalities cYσ≤1
per contact, where σ is a sign column. Branch on a tight inequality
cYσ=1 for each contact, **including all four frame rows**. This uses
STATUS Theorem B.1′ with T empty. A local minimum is critical on the
affine space of these equations and the dimension must be at most six.
No zero coordinate needs to be recorded as an extra affine equation.

Bit j of a mask means negative in column j, with j starting at zero.
Choose positive on ties. Ambient sign flips make the first frame row
nonnegative, and column permutations sort the columns lexicographically
by their four frame bits in row order, positive first. An adjacent pair
of columns only needs checking while previous bits agree. A negative
frame bit imposes strict negativity. Any choice at zero would support
the vector, so this also covers zeros in the first row.

For later contacts try masks in increasing order. After a feasible child
returns, require its facet evaluation to be strictly below one on all
later siblings. An infeasible child needs no such restriction. Thus
each point uses the first tight facet, and the children cover the parent
subject to this contact being tight. The fixed ordering can cost extra
branches, as observed in DEAD_ENDS B18. The incremental exact LP below
changes the cost per branch.

At a complete mask, test signed sums c±c′ of two contacts, omitting zero
and members of ±S. Each such row v represents a noncontact and must have
‖vY‖₁>1 because S is complete. At a feasible LP vertex find a violation
and branch on the sixteen possible strict inequalities vYσ>1. A rejection
requires *all* children to fail. Retain the original mask if there is no
violation or the 64-node budget runs out. These tests are necessary only.
They do not certify lattice admissibility or add any equations to B2.

## 3. Integer dual simplex [P]

The solver in verify/exact_b1.cpp uses 17 variables x=(vec Y,t) in
row-major order. Subtract the same positive margin t on the right of
every strict inequality written as ≤. A finite collection of strict
inequalities holds exactly when some such t>0 exists. The initial bounds
xᵢ≤1 are valid by the frame balls and capping t at one. Rows are integers.

For a basis of inequalities Bx≤b with slacks u=b−Bx, maintain

    x = (z − A u)/d,   d=|det B|,   A=d B⁻¹,   z=A b.

Initially B=I. The t row of A is nonnegative, so zₜ/d is a global upper
bound on the margin. If zₜ≤0, reject. Otherwise test z/d against every
constraint, separating the ball rows by the sign attaining the norm.
A feasible vertex suffices. For a violated inequality fx≤g put
r=fA, h=fz−dg>0. Its new slack is (r u−h)/d. If no rⱼ>0 then the
inequality is impossible. Otherwise choose k minimizing Aₜⱼ/rⱼ over
positive rⱼ. Replace row k by the cut. Eliminating uₖ gives

    d′ = rₖ,   z′ = (z rₖ − A[:,k] h)/d,
    A′[:,k] = A[:,k],
    A′[:,j] = (A[:,j] rₖ − A[:,k] rⱼ)/d   for j≠k.

The ratio test preserves the nonnegative t row. By row replacement
d′ is the new absolute determinant, so all divisions are exact by
Cramer's rule. Children copy the parent's basis. Backtracking restores
the parent's constraints and basis together. Stalls, size bound failures
and process timeouts invalidate the run. They never close a branch.

Here p≤4, N≤16. Absolute coefficients are at most 8 on 16 entries,
one on t, and one on the right. Stored magnitudes are strictly below
2⁵⁵ or the run fails. Thus h and r are bounded by 130·2⁵⁵, within
signed 64 bits. Products and differences fit signed 128 bits since
260·2¹¹⁰ < 2¹²⁷. The signed 64-bit update is used only below 2²⁶,
where 260·2⁵² < 2⁶³. The audit build checks the basis equations,
scaled inverse and dual signs at every 997th pivot and enables UBSan.

## 3a. Certificates and an independent replay of the cover [P+C]

With `B1_TRACE=path` the search writes one line per LP call and per pair-sum test of §2,
in search order. An infeasible LP writes its Farkas certificate:

* **I1, margin.** The row y of A for t, with y ≥ 0, y B = d eₜ and y b = zₜ ≤ 0. So t ≤ 0 holds on every point of
  the basis rows.
* **I2, a cut.** r = fA, with r ≤ 0, r B = d f and r b = f z > d g. So f x > g holds on the basis rows, while f x ≤ g
  is itself a constraint.

`verify/check_b1_trace.py` does not use the solver. It rebuilds the §2 branching from the contact list, including
the symmetry and tie rules, the strict rows and the pair-sum disjunction. It keeps its own copy of every row:
the bounds, the 16 closed facets per contact and the constraints of the current node. Every row id that a
certificate names is resolved in that copy, and the identity is checked in Python integers.

A mask is dropped only if all 16 sign cells of a missing signed pair sum are certified empty. A mask is kept
without evidence when there is no violation or the 64-node budget runs out, which is always sound.

The masks derived by the checker must equal the C++ output. Their orbit and eutaxy reduction (§4) must equal
`results/exact_b1.jsonl`. The trace is streamed through a FIFO and never stored.

```sh
OPENBLAS_NUM_THREADS=1 python scripts/exact_b1.py --trace-check --jobs 4 --timeout 7200 --out /tmp/trace.jsonl
```

**Result (22 Dec 2026, 4 cores).** All 291 sets pass (`B1 TRACE CHECK PASS`). Counts:
* **454,804,637 Farkas certificates** accepted: 425,644,076 of kind I1 and 29,160,561 of kind I2.
* With 31,033,293 feasible results, they account for all 485,837,930 LP calls.
* 4,144,860 pair-sum tests.
* 353,568 retained masks, and after §4 the 11,080 families of the archive, set by set.
* The budget ran out 3 times, all in stratum 5, as recorded in §7.

The checker took 14,347 CPU-s [Num]. Per-set rows are in `results/b1_trace_check.jsonl`, and the log is in
`results/replay_check/b1_trace.log`.

The gate `verify/verify_b1_trace.py` (G9, about 1.5 min) runs the check on 14 sets:
* strata 1 and 4, and ζ's set 11/200;
* two deliberately unsound builds, `-DB1_FAULT=1` (no ratio test) and `-DB1_FAULT=2` (a strict row for the
  current facet). Both empty the cover of a stratum-1 set and are rejected;
* a trace with a line dropped and a trace with one multiplier changed. Both are rejected.

So the B1 cover is checked independently of the C++ dual simplex, its overflow guards and its audit invariant.
The proof still relies on the specification of §2, which is [P], and on the theorems it cites.

**Supplement for paper v1m (23 Dec 2026).** The 209 sets that the reduction without two_pairs, squares and norm
adds (`--paper-skip --new-only`, archive `results/exact_b1_v1m.jsonl`) pass the same trace check: 104,573,705
certificates, 34 masks, 9 families (`results/b1_trace_check_v1m.jsonl`). Sets may now have up to 20 contacts. Row ids:
bounds 0-16, facets 17 + 16 i + mask, extra rows from 1000 (before: 300, which overlapped the facets of the 18th
contact; caught by the checker on set 11/2, whose masks did not change).

## 4. Symmetry and integer optimality check [P]

After the search, act on the masks by signed row permutations preserving
both Γ and ±S. The image of each contact determines the corresponding
sign row including its orientation. Normalize each sign column by the
first entry and sort the columns. Equal keys therefore give equivalent
support equations. For the representative use **closed** sign cells
on every contact, since tie choices need not be invariant. B2 consumes
the original frame X, with right side two, and one equality per contact.

For contact i put Mᵢ=σᵢcᵢ. Eutaxy (THEORY 5.2) with the normalization
of §2 gives nonnegative weights μᵢ with Σ μᵢ MᵢY=I. Hence also
Σ μᵢ YMᵢ=I, and tracing gives Σ μᵢ=4. Set Zᵢ=μᵢY, flattened by
rows. Necessary conditions are

    A Z = b   (Σ MᵢZᵢ=I and Σ ZᵢMᵢ=I),
    F Zᵢ = 0  (all cⱼZᵢσⱼ equal),
    G Zᵢ ≤ 0  (−σⱼₖ(cⱼZᵢ)ₖ ≤ 0).

Also |Zᵢ| entrywise ≤μᵢ by the frame rows. Search for multipliers y
for the two identities, uᵢ for F and wᵢ≤0 for G. Write Rᵢ for block i
of yA plus uᵢF+wᵢG. Every solution satisfies

    y b ≤ Σ Rᵢ Zᵢ ≤ 4 maxᵢ ‖Rᵢ‖₁.

Only strict violation of this integer inequality rejects a mask. A
projected floating LP suggests multipliers. Rounding them, clipping w
to nonpositive entries and checking on the original integer matrices
removes dependence on floating null spaces, feasibility tolerances and
the quality of the LP solution. A failed proposal leaves the case open.
With multipliers at most 10¹³, each residual entry has magnitude at
most (32·4+15·8+64·4)·10¹³. Multiplying by 16 and four is safe in
signed 64 bits. The final affine rank uses rational elimination.

### 4a. Independent check of the filter [P+C]

`verify/audit_b1_filter.py` checks every mask the filter drops (with the masks from a fresh, certified §3a run):
- **Symmetries.** It enumerates the 384 signed permutations of frame coordinates and keeps those with Γ P ≡ Γ
  (mod p) and S P = ±S. It computes each contact action c_i P = ε_i c_π(i) directly. Every action that
  `reduce_orbits` uses must be one of these.
- **Classes.** It recomputes the classes with its own canonical form: image rows ε_i·σ_π(i), column signs
  normalised by the first row, columns sorted. The representative of a class is the first mask in search order.
- **Eutaxy.** Each exclusion carries integer multipliers (y, u, z) from `eutaxy_certificate`. The identity is
  rebuilt from M_i = σ_i c_iᵀ and the F and G rows above, not from `matrices()`. The checker tests z ≤ 0 and
  y·b > 4 maxᵢ ‖Rᵢ‖₁ in Python integers.
- **Rank.** It computes the dimension of {c_i Y σ_i = 1} with sympy, including the rank of the augmented system.

**Result (22 Dec 2026).** All 291 sets match the archive: 353,568 masks, 125,942 classes, 114,845 verified eutaxy
certificates, 17 rank rejections and 11,080 kept families (`B1 FILTER AUDIT PASS 291`, 1,502 CPU-s [Num]). The rows
are in `results/audit_b1_filter.jsonl` and the log in `results/replay_check/audit_b1_filter.log`.

The gate `verify/verify_audit_b1_filter.py` (G9, about 40 s) runs strata 1 and 4 and set 11/200, plus negative
controls:
- a non-symmetry is not a verified action;
- two corrupted certificates are rejected;
- every kept family of 11/200 has dimension ≤ 6.

## 5. Fast partial B2 [P+C]

Let Y=X/(2p) as above. Write the integer homogeneous equations as
c x σ=t. Exact nullspace elimination gives a particular (x,t) with
t nonzero and the whole tangent space of matrices H satisfying c H σ=0.
Use Y=(x+H)/t. The searches for rank-one generators use cross products
of triples of input rows and of triples of cube sign lines. Retain
u vᵀ only when (c u)(vᵀσ)=0 for every contact. Select independent
generators first, then extend them by the nullspace basis. Independence,
dimension and tangency are checked exactly. A partial set of rank-one
generators suffices.

In these coordinates let f(s,y)=det(x+H), with s parametrizing the r
rank-one directions, y the remaining k directions. By RANK_ONE Lemma 3
the whole affine translate through a local minimum along these
directions is critical and has constant determinant. Indeed a small
step along a rank-one line leaves the determinant unchanged because
it is affine along the line and stationary at the minimum. The new
point is also a local minimum. Iterate in the selected directions
and use polynomial identity. Thus at the transverse coordinates y of
the minimum, writing f=Σ s^α fα(y),

* fα(y)=0 whenever α≠0,
* every transverse derivative of every fα, including f₀, is zero.

Expand by complementary two-row minors directly in a polynomial ring
over ℚ. Compute a grevlex basis G of these equations. A unit ideal
excludes the family. Otherwise reduce powers of f₀ modulo G. A linear
dependence yields a nonzero polynomial q with q(f₀) in the ideal, even
if the critical variety is positive dimensional. Incremental elimination
tracks the corresponding polynomial in a formal variable. A constant
remainder for f₀ suffices by itself. A reduction that fails to find a
relation by degree twelve leaves the family open.

The physical covolume is |f₀| (2p)⁴ / (p t⁴). Check **both signs** against
the closed interval [2/3,808221/1000000] by rational comparisons or exact
real-root counts. The lower bound is the packing-volume bound. For the
upper bound, z₀=523976/1000000 satisfies z₀³−6z₀+3>0, hence z₀<ζ
on the decreasing branch. The determinant formula decreases there and
its value at z₀ is less than 808221/1000000. This test preserves equality.
A root in the interval does not establish a realizable critical point.

The first pass defers k>4 and k=4 with no shear. A CPU timeout also
retains a family. Only `empty` (unit ideal) and `clear` (window avoided)
are exclusions. The per-family time budget makes the precise remaining
list machine dependent. As a control, the three families at stratum 11
ID 200 have dimensions 2, 2, 3. The first two clear, and ζ survives in
the third. The ordinary B2 check with its floating filter disabled gives
the same two exclusions and the expected cubic in the third.

### 5a. Second implementation [Num]

`verify/audit_fast_flat.py` rederives all 9,094 exclusions:
- 8,244 unit ideals and 815 window clears from `results/fast_flat.jsonl`;
- the 2 + 33 forced slices of `results/exact_budget.json`.

It shares only the rank-one shears with the code above, and treats them as proposals. Each shear is checked
exactly: tangent to every contact equation, of rank one, and independent of the others. The rest is independent:
- the affine space comes from Fraction elimination with c Y σ = 1;
- the transverse coordinates are its own;
- the determinant is a Leibniz expansion;
- the ideals and elimination polynomials are computed by msolve (multi-modular F4, version 0.6.5), not sympy.

Root counts in the window, 16p³|D| ∈ [2/3, 808221/10⁶] with both signs, are exact.

**Result (22 Dec 2026).** All 9,094 agree (`FAST FLAT AUDIT PASS 9094`, 249 s wall on 4 cores):
- flat families: 8,244 empty and 815 clear;
- forced slices: 2 empty and 33 clear.

Each verdict is the same as the sympy verdict. The rows are in `results/audit_fast_flat.jsonl`, and the log is in
`results/replay_check/audit_fast_flat.log`.

The gate `verify/verify_audit_fast_flat.py` (G9, about 20 s) covers:
- all of stratum 1;
- 40 families from each of strata 2, 3, 5 and 11;
- the known answer at stratum 11 set 200. There the two dimension-2 families clear, and ζ's family does not. Its
  elimination polynomial vanishes at the covolume D*, which is checked modulo z³ − 6z + 3.

msolve gives no certificate, so this is a [Num] cross-check of the [P+C] sympy verdicts, not a replacement.

### 5b. Cofactor certificates [P+C]

The 9,094 exclusions of §5 now come with stored certificates. They are checked by exact polynomial expansion,
without Gröbner bases (23 Dec 2026). For each family, the critical equations g₁, …, g_m are built by the
independent construction of `verify/audit_fast_flat.py`: Fraction elimination, the proposed shears checked to be
tangent, of rank one and independent, and the Leibniz determinant. Their digest is stored. The certificate is one
of the following:

| kind | claim | what is checked | families |
|---|---|---|---:|
| `constant` | unit ideal | some g_i is a nonzero constant | 2,131 |
| `unit` | unit ideal | Σ h_i g_i = 1 | 6,115 |
| `relation` | window clear | Σ h_i g_i = q(f₀), q ≠ 0, no real root with 16p³\|D\| ∈ [2/3, 808221/10⁶], both signs (Sturm) | 744 |
| `value` | window clear | f₀ is a constant outside the window (q = D − f₀) | 104 |

The 35 forced slices are 2 `unit` and 33 `relation`.

- **Production.** `scripts/flat_certificates.py` produces the certificates with Singular 4.3.2 (`lift`, and
  `eliminate` for q). This is an untrusted producer: about 4 min on 4 cores, 804 CPU-s [Num]. It writes
  `results/flat_certificates.jsonl.gz` (36 MB, sha256 b3747f12…; regenerated on demand, not committed).
- **Checker.** `verify/check_flat_certificates.py` rebuilds the equations and compares digests. It expands the
  identities over ℚ with python-flint and counts the roots of q exactly. It also checks that the certified families
  are exactly the 9,094 exclusions, with the per-stratum counts of the paper.
- **Result.** `FLAT CERTIFICATES PASS 9094` (392 s wall on 4 cores [Num]; log
  `results/replay_check/check_flat_certificates.log`).
- **Gate.** `verify/verify_flat_certificates.py` (G9, about 20 s) checks 225 stored certificates
  (`results/flat_certificates_gate.jsonl.gz`), plus four negative controls, each of which is rejected:
  - a changed cofactor;
  - a dropped generator;
  - ζ's own family (11, 200, 2), whose honest relation has the root D* in the window;
  - a q given a root in the window.

So the §5 exclusions no longer depend on sympy's Buchberger or on msolve. msolve (§5a) remains an extra [Num]
cross-check.

### Additional forced zeros and small strata

If m is the mean of signed contacts then its chosen sign also supports
each summand. Any disagreement with a summand's own support forces the
corresponding coordinate to vanish. Parameterize this smaller affine
slice. For each direction H in the **original** tangent basis evaluate
the coefficient of u in det(x(y)+uH). It must vanish, even when H is
not tangent to the smaller slice. Run the same ideal and determinant
checks on these polynomials. This gives a unit ideal for both remaining
families at stratum 1 ID 169.

Run `python verify/verify_small_b1.py` after the Stage A and reduction
checks. The separate replay handles every reduced input in 1 and 4.

| Stratum | Sets | Families | Unit ideal | Window clear | Forced slice unit ideal |
|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 87 | 76 | 9 | 2 |
| 4 | 9 | 2 | 0 | 2 | 0 |

Neither stratum can be the canonical assignment of the selected global
counterexample. This is a joint search statement using §§7–8 of
CONTACT_REDUCTION. Keep both in the structural input list and in the
frame-swap ordering. The unresolved assignments are 2, 3, 5 and 11.

## 6. Reproduction

From the repository root, with the usual Python dependencies and g++
supporting signed and unsigned 128-bit integers, use a fresh output path.

```sh
python verify/verify_exact_stage_a.py
python verify/verify_contact_reduction.py
python verify/verify_exact_b1.py
python verify/verify_fast_flat.py
python verify/verify_small_b1.py
OPENBLAS_NUM_THREADS=1 python scripts/exact_b1.py --jobs 4 --out /tmp/cover.jsonl
OPENBLAS_NUM_THREADS=1 python scripts/fast_flat.py /tmp/cover.jsonl --out /tmp/ideals.jsonl
```

The B1 driver accepts `--sid 11 --only 200` for one set and `--export DIR`
for B2-compatible pickles in fresh subdirectories. Keep the legacy float
checkpoints separate. Use the existing B2 driver with `--no-eutaxy2`
when checking these pickles to avoid its legacy floating rejection.
The integer search is a deterministic replay program. Saved masks alone
are not a certificate of coverage. The audit gate exercises the C++
basis invariant, D₄ including 28 non-frame zeros, both ends of the ζ
isolating interval, and compares vectorized optimality matrices against
direct products. The polynomial gate checks the cutoff, both signs and
direct determinant evaluations on tangent spaces with and without shears.

## 7. Measured CPU budget and remaining work [Num for timing]

The December strategy review's largest forecast, 35,000–90,000 certified
B1 CPU-hours for stratum 14, no longer applies because of STRATUM14_SIGNS.
For stratum 11 the old cluster summary counts 10,767,566 CPU-seconds for
1,469 sets with floating filters. The old 4,000–9,000 CPU-hour certified
rerun was a forecast. The new measured figure is for the global selection
of 150 representatives with the algorithm above. It combines smaller
inputs, a different cover and faster rejection. There are no per-set
cluster times here from which to infer the old cost of those same IDs.

| Stratum | Sets | B1 CPU-s | Families | Fast B2 CPU-s | Remaining | Sets still represented |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 3.5 | 87 | 0.36 | 0 | 0 |
| 2 | 10 | 276.9 | 6,401 | 162.79 | 1,146 | 9 |
| 3 | 2 | 34.5 | 354 | 5.58 | 30 | 2 |
| 4 | 9 | 9.6 | 2 | <0.01 | 0 | 0 |
| 5 | 116 | 1,779.8 | 3,603 | 79.84 | 678 | 38 |
| 11 | 150 | 1,822.6 | 633 | 12.96 | 132 | 27 |
| **Total** | **291** | **3,927.0** | **11,080** | **261.54** | **1,986** | **76** |

B1 sums the C++ process clock and Python filtering process time per
recorded set. B2 sums the recorded symbolic passes, including retries
and the additional slice checks. These are aggregate kernel times.
Compilation, data preparation, exploratory runs, duplicate worker effort,
the verification gates and later B2/C work are outside these sums.
The B1 run used g++ -O3 -march=native. The replay driver uses portable
-O3. Three missing-contact searches exhausted their optional budget in
5, retaining the masks. The 12 initial symbolic timeouts were retried
with five CPU-seconds each and retained as open.

Of 3,709,395 complete masks, 353,568 survived pair sums, yielding 125,942
symmetry classes. The rank and integer dual filters left 11,080 families.
The symbolic pass gave 8,244 unit ideals and 815 window exclusions.
The additional slice argument eliminated two and 33 more respectively.
Remaining are 1,737 deferred by dimension and 249 without an exclusion
in the attempted calculation, including ζ. These counts do not measure
the cost of finishing a family.

The three targets subsequently cleared in POLAR are stratum 2 ID 21 (301 dimension-five
families), ID 1 (284 dimension-four families) and ID 0 (170 dimension-three
and 12 dimension-four families). All have zero detected shear rank.
Together they account for 767 remaining families. Only two families
in the entire remaining list have positive detected shear rank, both
in stratum 5 ID 556. POLAR reduces the global outstanding count to 1,219.

The archived files are `results/exact_b1.jsonl` (contact sets and retained
masks), `results/fast_flat.jsonl` (aligned triples of dimension, shear
rank and verdict), and `results/exact_budget.json` (summary and residual
indices, including the additional slice check). Within each set, the
first entry of each remaining tuple indexes the zero-based B1 kept list.
Rerun the summary against the archived inputs with

```sh
python scripts/exact_budget.py --out /tmp/remaining.json
```

For a new campaign pass both `--cover` and `--flat` from the same run.
The summary checks alignment and coverage of the reduced IDs. Replaying
the actual proof requires the programs in §6, including the preceding
Stage A and contact reductions.
