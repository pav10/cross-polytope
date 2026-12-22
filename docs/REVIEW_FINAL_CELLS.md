# Independent review of the final proof (FINAL_CELLS), 22 December 2026

This document records the review of branch `codex/polar-strata-2-5` (commits 09232aa and 03a27bd). That branch
adds FINAL_CELLS, the extended POLAR certificates and the equality cell. The review has two parts: a full
replay on a second machine, and three independent adversarial referees.
**No mathematical or soundness error was found.** Each referee assumed the earlier foundations rather than
rechecking them. Those foundations, and the minor gaps, are listed in §3. Tagging Theorem Z is the owner's call.

## 1. Replays (second machine, 4 cores)

| Command | Result |
|---|---|
| `verify/verify_small_b1.py` | SMALL B1 PASS |
| `verify/verify_polar.py --full` | POLAR PASS (767 families of stratum 2, sets 0, 1, 21) |
| `verify/verify_polar.py --extended --full` | POLAR PASS (1,057 families of strata 2 and 5; about 3 CPU-min) |
| `verify/verify_final_cells.py --full` | FINAL CELLS PASS (161 certificates of strata 3 and 11, plus the equality cell) |
| `scripts/exact_b1.py --jobs 4` (fresh) then `verify_final_cells.py --full --cover` | **EXACT B1 COMPLETE, 291 sets, 11,080 families; B1 cover matched 11,080** (15 min) |
| `verify/verify_stratum17.py --unlabelled` | STRATUM17 PASS; 17 is excluded without COMMON_FACET §7's hand proposition |
| `verify/verify_pair_bounds.py`, `verify_stratum14_signs.py`, `verify_stratum17.py --strong` (21 Dec) | all PASS; node counts identical to the committed logs |
| `verify/run_all.py` | ALL PASS |

## 2. Referee findings

**A. The logical chain of FINAL_CELLS §§1–2: VALID.**
- *Selection.* The selected lattice is a minimiser with the most contacts that is inequivalent to Λ_ζ. Every
  cited exclusion applies to it:
  - EXCLUDED_REALIZATIONS holds for all realizations;
  - STRATUM0 Theorem 0′ applies to every index-one local minimum;
  - the frame-swap stratum is a lattice invariant;
  - strata 1 and 4 fall under the joint selection;
  - the eutaxy bound holds for any σ;
  - B.1′ holds at sign ties.
- *Uniqueness.* CONTACT_REDUCTION §§7–8 can be checked directly. A segment of minimisers cannot end at a copy
  of ζ, because THEORY 3.1 makes ζ a strict local minimum and lattice automorphisms form a discrete set.
- *POLAR certificates prove what the argument needs.* They exclude every local minimum of |det| whose
  determinant lies in the closed window [2/3, 808221/10⁶], which contains D*. They do not exclude every
  critical value, so they do not satisfy STATUS Cor B.2 literally. The argument does not need that, because it
  is about a selected global minimiser.
- *Equality cell.*
  - The cell is a simplex with vertices (z, u, v) = (2/3, 0, ±2/3) and (1/2, ±1/2, 0), and it contains
    (ζ, 0, 0).
  - The lattice change (ΓR = ℤ⁴, covolume |det N|/256) and the coefficient bounds are correct.
  - The other two families of set 200 are cleared by the earlier B2.
  - Sets 201–203 are handled consistently. Set 201 is ζ's set minus one contact; it is closed by the pair
    branch, which uses completeness of the contact set.

**B. The 1,218 new POLAR certificates: VALID.**
- *Constants.* The constants for p = 2, 3, 4 are right: the covolume is 16p³|f|, the window is in lattice
  determinant, and the pair threshold is 1.
- *Coverage.*
  - Both determinant signs are required.
  - Unbounded, empty or non-pointed cells raise an error.
  - The vertex sets match an independent enumeration (cdd).
- *Exact checking.*
  - Every acceptance uses integers.
  - The certificates are re-verified from the archived masks, not trusted.
  - All 12 deliberate corruptions were rejected, including a wrong p, wrong signs, negative weights and bad
    pair vectors.
- *Recomputation.* Five certificates were rebuilt independently, from strata 3, 5 and 11 and covering every
  branch type. Every cubic coefficient is positive.
- *Counts.* The counts reconcile exactly with `results/exact_budget.json`: 9,094 + 1,985 + 1 = 11,080.

**C. The exact B1 code (`verify/exact_b1.cpp`): no soundness bug.**
- *Pruning.*
  - An infeasibility verdict rests on the invariant A = d·B⁻¹. The ratio test keeps the margin row
    nonnegative.
  - Strict rows use one shared margin t ≤ 1.
  - A stall aborts the run, so it never closes a branch.
- *Certificate audit.* An instrumented copy dumped every infeasibility verdict on 12 sets (strata 1, 2, 3, 4
  and 11, including set 200). An exact checker confirmed all **4,639,265 Farkas certificates, 0 bad**. Two
  deliberately broken builds were caught: 1,843 and 3,152 bad certificates.
- *Integer arithmetic.*
  - Storage is int64 and stays below 2⁵⁵; products are __int128.
  - Builds under UBSan + ASan run clean, including a basis audit at every pivot.
  - All outputs match the archive.
- *Other prunes.* The pair-sum disjunction, the eutaxy test, the closed-cell orbit reduction and the dim > 6
  prune are all sound and exact.
- *Differential test.* An independent LP on 15,459 pruned nodes found no feasible point.

## 3. Remaining gaps (not errors)

- **Explicit B1 certificates.** B1 emits no infeasibility certificates, and its audit build checks the
  invariant only every 997th pivot. The external audit covers 4.6·10⁶ prunes on 12 of the 291 sets. Emitting
  certificates on the fly, with a small separate checker, would make the whole cover independently checkable.
- **Unchecked computations.**
  - The 9,094 earlier symbolic B2 exclusions (`fast_flat`) were seen to replay, but nobody re-derived them
    independently.
  - About 1,213 of the new certificates were not recomputed by an independent implementation.
- **Foundations assumed, not rechecked in this round:**
  - THEORY 5.1/5.2, 6.1/6.2 (39 strata), 7.1;
  - Thm B.1′;
  - FRAME_SWAP;
  - CONTACT_REDUCTION §§1, 5, 9 (hand proofs);
  - the exclusion proofs of 8, 15 and the structural strata (reviewed in earlier rounds). The full stratum-8
    and stratum-15 certificates (`scripts/stratum8_bb/run_cert.sh`, `scripts/stratum15_bb/run_cert.sh`) were
    last run before this update.
- **Fixed in this PR:**
  - the citation for the window [2/3, D*] in FINAL_CELLS §1;
  - the −2+2e typo in CONTACT_REDUCTION §7;
  - the STRATUM0 sentence on how the remaining exclusions apply;
  - a regression control of the covolume factor 16p³ at p = 2, 3, 4 (`verify_polar.py`, `controls()`).

## 4. Addendum (22 Dec 2026, commit 5a405f7)

Commit 5a405f7 records a fresh B1 cover on the owner's machine and adds a second checker, `verify/audit_polar.py`,
for all 1,985 cubic exclusions and the equality polytope (POLAR §6). The second checker recovers the vertices by
its own rank-test double description and checks the cubic coefficients through integer third differences, not
mixed cofactors. On the reviewer's machine:
- the archived cover, the owner's fresh cover and the reviewer's fresh cover (21 Dec) have the same
  timing-free SHA-256, `f6b833e26e6d0daa0cd44f6a2673479811066aab2a4c2536ae1e25217302a27d`;
- `python3 verify/audit_polar.py` prints POLAR AUDIT PASS (60 s).

This closes the gap "about 1,213 certificates not recomputed independently" in §3: all 1,985 are now checked by
two implementations. The B1 certificate gap and the single-implementation status of the 9,094 `fast_flat`
exclusions remain open.

## 5. Certified B1 cover and certificate reruns (22 Dec 2026)

- **B1 is now independently checked** (EXACT_B1 §3a, gate `verify/verify_b1_trace.py`):
  - `verify/exact_b1.cpp` can write a Farkas certificate for every infeasible LP;
  - `verify/check_b1_trace.py` rebuilds the §2 branching on its own and checks every certificate in integers;
  - on all 291 sets, 454,804,637 certificates were accepted, and the derived masks and families equal the archive;
  - unsound builds and tampered traces are rejected.

  This closes the first gap in §3.
- **The stratum-15 and stratum-8 certificates were rebuilt from scratch** (`scripts/stratum15_bb/run_cert.sh`,
  38 min; `scripts/stratum8_bb/run_cert.sh`, 3 min). Both report 0 failures and complete covers. The stratum-15
  node, leaf, failure and cover counts are identical to the committed logs.
- **Still open:**
  - ~~the 9,094 `fast_flat` exclusions rest on one implementation~~: **closed the same day** (EXACT_B1 §5a).
    `verify/audit_fast_flat.py` rederives all 9,094 with its own construction and with msolve, and all agree. This is
    [Num] (msolve has no certificate) on top of the exact sympy verdicts;
  - a human proof-read of the [P] foundations (THEORY, CONTACT_REDUCTION, EXACT_B1 §2 and §4, FINAL_CELLS)
    remains.
- **The §4 filter is checked too** (EXACT_B1 §4a, 22 Dec 2026). The step from the 353,568 certified masks to the
  11,080 families had not been independently checked (the §3a check re-ran the same code).
  `verify/audit_b1_filter.py` verifies the symmetries exactly, recomputes the classes, checks the 114,845 eutaxy
  certificates in integers from the definitions, and recomputes the 17 rank rejections. All 291 sets match.
- **Scope note (22 Dec 2026).** The independent checks in §§4–5 cover the six-stratum pipeline. The exclusions of
  strata 9, 10, 14 and 17 (PAIR_BOUNDS, STRATUM14_SIGNS, COMMON_FACET §8) and the CONTACT_REDUCTION replay are exact
  searches. They now have second implementations: a Rust engine for 9, 10, 14 and 17, with identical node
  counts, and a declarative Python Stage A (STATUS, PAIR_BOUNDS §3, EXACT_B1 §1). CONTACT_REDUCTION is checked
  from stored witnesses; its hand-proved reasons rest on the text.

