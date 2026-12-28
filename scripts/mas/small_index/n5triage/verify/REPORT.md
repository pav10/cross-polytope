# REPORT: adversarial verification of n5triage

What I did: I checked the 10 claims of `../REPORT.md` with independent code (`indep.py`), reruns of the decisive
scripts, and line-by-line checks of the proofs. Full notes, with every number and rerun command, are in
`VERIFY.md`.

| # | claim (short) | tag | verdict | evidence (rerun) |
|---|---|---|---|---|
| 1 | 22 strata p ≤ 4, s5.json identical, types, no blocks | [P+C] | VERIFIED | `python3 indep.py` (56 s); `strata_n.py 5 120` + `cmp` (`regen.log`) |
| 2 | block rule excludes none | [P+C] | VERIFIED | `indep.py` (all single blocks) |
| 3 | facet layer / axis pair / coordinate sections exclude none | [P] | VERIFIED | hand check against COORDINATE_SECTIONS Lemma 1; triangles only in 8, 9 (`indep.py`) |
| 4 | circulant: 25 pairs, 781/2000, p = 3, 90 frames, stratum 7 | [P+C] | VERIFIED | `indep.py` (exact Bareiss, no float screen); face-equation rank 25 (sympy) |
| 5 | hd_best5 11 frames 7/2/2; stratum 17 by swap | [Num] | VERIFIED | `indep.py`; `../run5.py 17|18|20 --check-known` |
| 6 | generic Stage A = n = 4 stratum 11 exactly | [P+C] | VERIFIED | `../validate4.py 11 2000` (`validate4_rerun.log`) |
| 7 | n = 5 Stage-A estimates and rule statistics | [Num] | REFUTED (sub-claims) | `results/est5_*.json`: interior kills reach 6–11 % (strata 19, 21); valid-probe fraction 0.25 %–100 %, not 80–92 % |
| 8 | B1 estimates; 8× calibration; circulant leaf | [Num] | VERIFIED with caveats | logs match; `b1_check_circ.py` rerun; `calib_seed.py 11/12 300 420` gives 3.4× and 5.0×, not 8× |
| 9 | not cluster-feasible; ≥ 1e13 B1 nodes; 3–6+ orders | [Num] | UNCLEAR | qualitative conclusion is supported independently (n = 4: ~2 CPU-h/set × ≥ 10⁶ sets); the numbers are not bounds, and §5 has arithmetic and consistency slips |
| 10 | Theorem-0 generalisation kills all \|S\| = 15 sets | [Conj] | UNCLEAR | Theorem 0 uses the A_n cut structure (index one), not the count; a dimension count gives no generic rank-one direction |

New facts established here:
* [P+C] The circulant's 25 contacts have no zero coordinate, and their facet equations have rank 25: it is a
  determined face datum (`indep.py` / sympy one-liner in VERIFY §4).
* [P+C] The stratum-4 set has every 5-minor ≤ 1 and |G_S| = 240.
* [Num] The B1 calibration factor on ζ is 3.4–7.6× across three seeds.

What failed: nothing crashed. The first detached launch of `indep.py` produced an empty log, because the job was
killed by an earlier foreground timeout; it was rerun detached successfully.

Next steps:
1. Correct REPORT §3 and claim 7: the interior-kill share and the valid-probe fraction per stratum.
2. Fix the §5 arithmetic and use one consistent "orders of magnitude" statement. State the B1 figure as an order
   of magnitude estimate, not a lower bound.
3. Restate the Theorem-0 conjecture with its actual mechanism. Test it on stratum 4's unique set by checking
   whether every realizable facet choice admits a split of S into a part of rank ≤ 4 in c and a part of rank ≤ 4
   in σ_c.
