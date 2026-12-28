# Verifier report (numerics track): see VERIFY.md

What I did: an adversarial check of the 11 claims of `scripts/mas/small_index/numerics/REPORT.md`, using new
independent code here. The scripts are indep_vertex.py, indep_examples.py, indep_perturb.py, p18_point.py,
p18_second.py, p18_cone.py, p18_exact.py, n3_half.py and n3_half_exact.py. I also reran the track's gates
(known_answers.py, examples.py → examples_rerun.json).

Outcome:
* The main result stands. In n=5 there are strict local minima with p >= 5. The rational p=7 vertex is proved by
  fully independent exact code [P+C].
* The n=4 det-8/9 point is not a local minimum; this is now exact [P+C] (p18_exact.py).
* One claim is refuted. The n=3 det-3/2 stalls are KKT points with exact positive multipliers on a flat of constant
  det, apparently non-strict local minima with p=1. They are not "not KKT".
* One count error. The n=4 stratum-17 runs number 261, not 224, so 697 seeded runs, not 660.

Details, rerun commands and timings are in VERIFY.md. About 1.2 CPU-h used, on 1 core. No files outside verify/
were changed.
