# Verifier report (localcert track)

The full notes are in `VERIFY.md`. In short:

* What I did:
  * read `lc.py` line by line against REPORT §2, THEORY Thm 5.2 and STATUS B.1′, B.6 and B.6′;
  * wrote an independent replay checker (`replay.py`: sympy enclosures, a different dual LP with an exact check, own
    Krawczyk, exact tiling, and exact vertex enumeration of the cell), an isolation checker (`iso_check.py`) and an
    exact circulant check (`v_circulant.py`);
  * reran every command of the track except the full 16-min n = 5 run, of which d = 7 and 8 were rerun at 120 s.
* Results:
  * No claim refuted.
  * Claims 1–3 ([P]) VERIFIED.
  * Claims 4–6 ([P+C]) VERIFIED: an independent replay of all 9 set-200 leaves at both thresholds gave 0 failures.
  * Claims 7–8 ([Num]) VERIFIED, with remarks.
  * Claim 9 VERIFIED exactly, so it can be [P+C].
* Corrections:
  * The claim-4 times are 9–19 s, not 6–7 s.
  * The d = 3 rows of `logs/sub4.log` came from an earlier `lc.py`.
  * *adjeut* fires on ζ's leaves without frame zeros, so the REPORT's explanation is wrong.
  * "≥ 10⁵ boxes" is an extrapolation, not a bound.
  * "Exactly one critical point" is per box.
* Next: a general-n replay checker that includes the McCormick LP, and exact ζ containment in ℚ(ζ).
