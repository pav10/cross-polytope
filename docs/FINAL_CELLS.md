# Theorem Z — final cells and equality

This is a proposed computer-assisted proof, using the structural results
and exact enumerations cited below. The last step needs a determinant
identity on just one closed cell. An independent review and a full replay on a second machine,
including a fresh B1 cover, found no error (REVIEW_FINAL_CELLS, 22 Dec 2026). The gaps it lists are
not errors.

## 1. Reduction to the saved families

Use the normalization and notation of THEORY §0. The candidate of
THEORY 2.1 is admissible and has covolume D*. If the claimed minimum
or uniqueness fails, Mahler compactness (THEORY §4) gives a global
minimizer inequivalent to the candidate. Among such minimizers choose
one with the most contact pairs, possible by the uniform contact bound.
Its covolume lies in [2/3,D*] by THEORY Cor 1.4 (lower bound) and
THEORY 2.1 (the candidate is admissible: upper bound), inside the rational
window of EXACT_B1 §5. In particular it is below 81/100.

1. THEORY §§4–6 give the maximal contact frame and 39 strata.
   Use the structural exclusions indexed in STATUS §3 and
   cp4.strata.EXCLUDED_REALIZATIONS, including the full calculations
   for 8, 9, 10, 14, 15 and 17. Index one is impossible by STRATUM0
   §6. This leaves the six inputs 1, 2, 3, 4, 5, 11.
2. Choose the first available maximal frame stratum as in FRAME_SWAP.
   EXACT_B1 §1 covers the contact sets in this assignment. Apply
   CONTACT_REDUCTION §§1–9. Its §§7–8 use maximality of the contact
   count across strata. A nonconstant segment of global minima cannot
   terminate at a copy of the candidate by THEORY 3.1. This is where
   the argument preserves uniqueness during the selection step.
3. The resulting 291 sets give 11,080 supporting families by
   EXACT_B1 §§2–4. STATUS B.1′ applies on the full affine space even
   at sign ties. Use the closed sign cell of the chosen representative.
   All frame changes and ambient signed permutations preserve the
   equality question.

| Stratum | B1 masks | EXACT_B1 §5 | POLAR exclusions | Equality cell |
|---|---:|---:|---:|---:|
| 1 | 87 | 87 | 0 | 0 |
| 2 | 6,401 | 5,255 | 1,146 | 0 |
| 3 | 354 | 324 | 30 | 0 |
| 4 | 2 | 2 | 0 | 0 |
| 5 | 3,603 | 2,925 | 678 | 0 |
| 11 | 633 | 501 | 131 | 1 |
| **Total** | **11,080** | **9,094** | **1,985** | **1** |

The last batch extends POLAR §§1–3 with p = 2 for stratum 3 and p = 4
for stratum 11. In 3 the counts are 25 whole cells, three missing-pair
checks and two midpoint splits. In 11 they are 130 whole cells and one
missing-pair check. All 161 certificates cover both determinant signs.

## 2. Equality without root enumeration

The remaining family is stratum 11, set 200, zero-based kept index 2.
Let X be its physical frame, Y = X/8 and Γ the frame lattice. Put

    R = [−1 −2 −1 −1]       (a,b,c,d) P = (d,−c,a,−b).
        [ 1  0  0  1]
        [ 0  0  1  1]
        [ 1  0  1  0]

The four residue numerators of Γ multiply R into 4ℤ⁴, and |det R|=4.
Thus ΓR ⊆ ℤ⁴ with covolume one, giving equality. Set N = 32 R⁻¹ Y Pᵀ.
Then ΓX = ℤ⁴ (N/4) P. In particular the covolume is |det N|/256.

For every vertex of the closed sign cell, the checker verifies

    N = M(z) + uU + vV,       1/2 ≤ z ≤ 2/3,

with M as in THEORY §0 and U,V from data/zeta.json. The parameters
are affine in N, given in one-based indices by z = −N₃₁/2,
u = −2−z−N₁₃ and v = N₁₄+2. The four vertices have z values
1/2, 1/2, 2/3, 2/3. Convexity extends the identities and bounds to
the entire cell. The determinant identity of THEORY §3 gives

    −det N = 16(16−12z+12z²−z⁴)
             + 16(z²−2z+2)u² + 16z²uv + 8(z²−2z+4)v².

The quadratic terms are at least (16−32/9)u² + (24−32/9)v²
by 2|uv| ≤ u²+v². Thus equality with the first term forces u=v=0.
The first term divided by 256 is strictly convex on this interval
with derivative −(z³−6z+3)/4. Its unique minimum is D* at ζ.
Consequently any point of this cell with covolume at most D* is the
candidate up to P. This contradicts the choice in §1. Together with
attainment, the argument gives both parts of Theorem Z under the cited
proofs and finite calculations.

## 3. Reproduction

Use ordinary Python with assertions enabled. The following replays the
downstream exclusions on the archived masks, including the 9,094
earlier symbolic exclusions. The small-strata command regenerates its
B1 inputs. The last command also checks the lattice transport, all four
vertices and the polynomial identity.

```sh
python verify/verify_small_b1.py
python verify/verify_polar.py --full
python verify/verify_polar.py --extended --full
python verify/verify_final_cells.py --full
```

For upstream coverage follow STATUS §3, the full structural runs in
PLAN and EXACT_B1 §6. The regression suite uses shorter controls for
several structural calculations. To bind a regenerated cover to the
downstream masks use a fresh path and run

```sh
OPENBLAS_NUM_THREADS=1 python scripts/exact_b1.py --jobs 4 --out /tmp/cover.jsonl
python verify/verify_final_cells.py --full --cover /tmp/cover.jsonl
```

The comparison checks each reduced contact set and every retained mask
in order. A mismatch requires investigation before reusing the archived
indices. To regenerate the 161 new certificates, use
`python verify/verify_final_cells.py --generate /tmp/final.jsonl`
with a fresh path. The format follows POLAR §5. The equality case
is checked directly and has no exclusion record.

## 4. Fresh six-stratum replay and second cubic check [P+C]

On revision `03a27bd` the six Stage A expansions matched exactly.
The contact reductions, B1 controls, small-strata searches and all full
downstream commands above passed. A fresh four-worker B1 run produced
291 records. Comparing parsed records in order after dropping only
`search_cpu` and `filter_cpu` gave equality in every field, including
all 11,080 retained masks. The new B1 kernel times totalled 4,080.13
CPU-seconds [Num]. See [the replay log](../results/replay_check/exact_cover.log)
for the commands, versions and per-stratum counts.

To reproduce the timing-independent digest on either cover, run this
from the repository root, substituting the new cover path as needed.

```sh
python - results/exact_b1.jsonl <<'PY'
import hashlib, json, sys
digest = hashlib.sha256()
with open(sys.argv[1]) as records:
    for row in map(json.loads, records):
        del row['search_cpu'], row['filter_cpu']
        line = json.dumps(row, sort_keys=True, separators=(',', ':'))
        digest.update((line + '\n').encode())
print(digest.hexdigest())
PY
```

The separate command `python verify/audit_polar.py` passed on all
1,985 exclusions and the equality polytope. See POLAR §6 for its
independent rank and polynomial calculations. This replay shares the
upstream search code and saved inputs. It covers the joint six-stratum
calculation. The separate structural exclusions in §1 retain their
own verification requirements.
