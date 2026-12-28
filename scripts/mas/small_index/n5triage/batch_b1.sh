#!/bin/bash
# B1 Knuth estimates in n = 5: circulant S (stratum 7), then 6 Stage-A-sampled sets of strata 7 and 3.
timeout 700 python3 -u b1_est5.py circ 200 600
timeout 1100 python3 -u b1_est5.py sample 7 6 40 150 11
timeout 1100 python3 -u b1_est5.py sample 3 4 40 150 13
echo "B1 BATCH DONE $(date +%T)"
