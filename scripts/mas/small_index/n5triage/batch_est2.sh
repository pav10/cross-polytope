#!/bin/bash
# second seed for the strata with the fewest probes in seed 1 (heavy-tailed estimates)
for sid in 1 8 9 10 11 5; do
  echo "=== stratum $sid seed 2 $(date +%T)"
  timeout 200 python3 -u run5.py $sid --estimate 400 --seed 2 --time-limit 150 2>&1 | grep -v heartbeat
done
echo "BATCH DONE $(date +%T)"
