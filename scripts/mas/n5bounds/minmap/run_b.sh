#!/bin/bash
# core 2: restricted basin hopping from the 107 certified p>=5 minima, then circulant / hd_best5 blends
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
BH=4 timeout 3100 python3 -u minmap.py hop 21 3000 results/r5_hop.jsonl
SKIP=results/excluded_blocks.json SHUFFLE=1 BH=2 timeout 500 python3 -u minmap.py circ 22 450 results/r5_circ.jsonl
SKIP=results/excluded_blocks.json SHUFFLE=1 BH=2 timeout 500 python3 -u minmap.py hd 23 450 results/r5_hd.jsonl
echo ALLDONE
