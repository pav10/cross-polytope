#!/bin/bash
# Theorem 8 (docs/STRATUM8.md): the two certificate-based exact checkers, in addition to the LP-free
# gate verify/verify_stratum8.py.  ~10 min on 4 cores.  Logs: results/stratum8_bb/.
#  1. build + check (repo engine scripts/stratum15_bb/bbcertgen.py, Farkas/tangent-plane certificates in Fractions)
#     + exact cover replay:   scripts/mas/strategy_review/frontA/s8.py
#  2. independent re-check of every leaf certificate, own X(v), det, relaxation rows, cover by exact volume sum
#     and pairwise interior-disjointness:   scripts/mas/strategy_review/verA/v8check.py
set -e
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
LOG=$ROOT/results/stratum8_bb; mkdir -p "$LOG"
cd "$ROOT/scripts/mas/strategy_review/frontA"; mkdir -p s8cert
for k in 0 1 2 3; do python3 -u s8.py all $((k*28)) $((k*28+28)) > "$LOG/s8_build_$k.log" 2>&1 & done; wait
for k in 0 1 2 3; do python3 -u ../verA/v8check.py $((k*28)) $((k*28+28)) > "$LOG/s8_indep_$k.log" 2>&1 & done; wait
grep -h TOTAL "$LOG"/s8_build_*.log "$LOG"/s8_indep_*.log
