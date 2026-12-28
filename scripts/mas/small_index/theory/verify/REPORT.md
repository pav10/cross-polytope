# Verify track report: theory track

The full notes are in `VERIFY.md` (verdicts, evidence and rerun commands).

## Summary
* All 10 claims hold mathematically (VERIFIED).
* The highest-stakes result is reproduced by independent exact code: two strict local minima in R^5 with p = 6
  (det 0.40623…, stratum 37; det 0.41237…, stratum 39) [P+C].
* **Gap found and repaired.** The theory track certified "not a local minimum" by one admissible lattice at a finite t
  with a smaller det. That is not a proof. I replaced it with exact local first- or second-order certificates:
  * all n = 3 and n = 4 axis lattices;
  * 2Gamma_18;
  * all 108 n = 5 axis lattices with >= 15 pairs [P+C].
* **New result.** Stratum 890 (n = 5, p = 48), undecided by the theory track, is not a local minimum: an exact
  second-order descent [P+C]. So all 891 n = 5 axis lattices with p >= 5 are non-minima.

## What remains numerical
* At 2Gamma_18, the claim that the two-sided test is vacuous at the 41 512 singular facet choices is [Num] (Q is
  negative definite on E_sigma).
* The n = 3 det-3/2 point is a local minimum only [Num].
* The n = 4 descent statistics are [Num].
* My multiplier values at Y_r are [Num]. The exact transfer is the theory script's, which I reviewed line by line.

## Compute
About 15 CPU-minutes on 1 core.
