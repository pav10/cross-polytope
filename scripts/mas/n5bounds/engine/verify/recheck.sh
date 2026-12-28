#!/bin/bash
cd "$(dirname "$0")/.."
for s in 48 258 547; do
  echo "=== fresh build $s $(date +%T)"
  timeout 900 python3 -u run.py 5 $s pT --quiet --jobs 2 --adapt 20 --tcap 60 --out verify/out/s$s.pkl 2>&1 | tail -1
  timeout 900 python3 -u check.py verify/out/s$s.pkl --jobs 2 2>&1 | grep -E "CASES|CHECK (PASS|FAIL)|failures [1-9]|False"
done
for s in 57 139 299; do
  echo "=== recheck stored $s $(date +%T)"
  timeout 1500 python3 -u check.py out/d5/s$s.pkl --jobs 2 2>&1 | grep -E "CASES|CHECK (PASS|FAIL)|failures [1-9]|False"
done
echo DONE $(date +%T)
