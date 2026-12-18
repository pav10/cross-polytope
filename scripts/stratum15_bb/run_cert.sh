#!/bin/bash
# Theorem 15 (docs/STRATUM15.md §6): rebuild and re-check the certified branch-and-bound that excludes stratum 15.
# Phase 1 (float, HiGHS) proposes leaves + certificates; phase 2 checks every leaf in exact Fractions (two
# independent checkers: bbcert15/cert15axis and indep15), and the cover replay checks that the leaves tile each root
# box. Only phase 2 decides.  Output: results/stratum15_bb/*.log (certificates *.pkl, ~130 MB, are not committed).
# Usage (from the repo root):  setsid nohup bash scripts/stratum15_bb/run_cert.sh > results/stratum15_bb/run.log 2>&1 < /dev/null &
# Cost: ~10 CPU-min build + ~60 CPU-min exact checks (4 parallel jobs: ~25 min wall).
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
S="$ROOT/scripts/stratum15_bb"; OUT="$ROOT/results/stratum15_bb"
mkdir -p "$OUT"; cd "$OUT"
J=${JOBS:-4}
run() { echo "[$(date +%T)] start $1"; shift; "$@"; }
# phase 1: build (5 cases)
run core+ python3 -u "$S/bbcert15.py" 1 build 1400 > build_core1.log 2>&1 &
run core- python3 -u "$S/bbcert15.py" -1 build 1400 > build_core-1.log 2>&1 &
run x1 python3 -u "$S/cert15axis.py" x1 0 build > build_x1.log 2>&1 &
run x40 python3 -u "$S/cert15axis.py" x4 0 build > build_x40.log 2>&1 &
wait
run x41 python3 -u "$S/cert15axis.py" x4 1 build > build_x41.log 2>&1
echo "[$(date +%T)] builds done"; tail -n 1 build_*.log
# phase 2a: exact check (original checker) + cover
for s in 1 -1; do python3 -u "$S/bbcert15.py" $s check 0 1 > check_core$s.log 2>&1 & done
for cp in "x1 0" "x4 0"; do set -- $cp; python3 -u "$S/cert15axis.py" $1 $2 check 0 1 > check_$1$2.log 2>&1 & done
wait
python3 -u "$S/cert15axis.py" x4 1 check 0 2 > check_x41_0.log 2>&1 &
python3 -u "$S/cert15axis.py" x4 1 check 1 2 > check_x41_1.log 2>&1 &
for s in 1 -1; do python3 -u "$S/bbcert15.py" $s cover > cover_core$s.log 2>&1; done
for cp in "x1 0" "x4 0" "x4 1"; do set -- $cp; python3 -u "$S/cert15axis.py" $1 $2 cover > cover_$1$2.log 2>&1; done
wait
echo "[$(date +%T)] original checks done"
# phase 2b: independent checker (own X(v), det, relaxation rows, Gamma membership, cover replay + exact volume)
for c in core1 core-1 x1 x40; do python3 -u "$S/indep15.py" $c -1 0 > indep_$c.log 2>&1 & done
wait
python3 -u "$S/indep15.py" x41 -2 0 > indep_x41_0.log 2>&1 &
python3 -u "$S/indep15.py" x41 -2 1 > indep_x41_1.log 2>&1 &
for c in core1 core-1 x1 x40 x41; do python3 -u "$S/indep15.py" $c 0 > indepcover_$c.log 2>&1; done
wait
echo "[$(date +%T)] all done"
grep -h "CHECKED\|COVER\|SAMPLE\|time cap" *.log
