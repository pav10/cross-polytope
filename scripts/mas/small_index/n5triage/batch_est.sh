#!/bin/bash
# Knuth estimates of the generic n = 5 Stage A for the 21 strata with 2 <= p <= 4 (seed $1), 150 s cap each.
SEED=${1:-1}
for sid in $(seq 1 21); do
  echo "=== stratum $sid seed $SEED $(date +%T)"
  timeout 200 python3 -u run5.py $sid --estimate 400 --seed $SEED --time-limit 150 2>&1 | grep -v heartbeat
done
echo "BATCH DONE $(date +%T)"
