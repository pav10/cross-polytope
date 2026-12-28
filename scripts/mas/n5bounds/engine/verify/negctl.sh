#!/bin/bash
# negative controls: engine at TH = 1.02*|det X| of a known admissible frame in the stratum; must NOT close
cd "$(dirname "$0")/.."
for job in "258 204/25" "736 408/25" "266 204/25" "547 306/25" "48 136/25" "53 68/15" "376 136/15"; do
  set -- $job
  echo "=== stratum $1 TH $2 $(date +%T)"
  timeout 900 python3 -u run.py 5 $1 $2 --quiet --jobs 2 --adapt 20 --tcap 30 2>&1 | tail -4
done
echo DONE
