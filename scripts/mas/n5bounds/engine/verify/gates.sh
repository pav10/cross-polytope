#!/bin/bash
cd "$(dirname "$0")/.."
echo "=== n4 s8 81/25"; timeout 300 python3 -u run.py 4 8 81/25 --quiet --jobs 2 --out verify/out/s8.pkl | tail -1
timeout 300 python3 -u check.py verify/out/s8.pkl | grep -E "CASES|CHECK"
echo "=== n4 s8 control 17/5"; timeout 300 python3 -u run.py 4 8 17/5 --quiet --jobs 2 | grep -E "fail|TOTAL"
echo "=== mutate"; timeout 300 python3 -u mutate.py verify/out/s8.pkl | tail -5
echo "=== local circ 0.99 h8"; timeout 400 python3 -u local.py circ 99/100 8 --B 3 --out verify/out/loc_circ_99_h8.pkl | tail -2
timeout 400 python3 -u check.py verify/out/loc_circ_99_h8.pkl | grep -E "CHECK|LOCAL"
echo "=== local circ 1.00 h8"; timeout 200 python3 -u local.py circ 1 8 --B 3 | tail -2
echo "=== local min0 0.99 h4"; timeout 400 python3 -u local.py min 0 99/100 4 --B 3 --out verify/out/loc_min0_99_h4.pkl | tail -2
timeout 400 python3 -u check.py verify/out/loc_min0_99_h4.pkl | grep -E "CHECK|LOCAL"
echo "=== local min0 1.01 h4"; timeout 200 python3 -u local.py min 0 101/100 4 --B 3 | tail -2
echo DONE
