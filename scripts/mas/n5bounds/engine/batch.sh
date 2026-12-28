#!/bin/bash
# usage: bash batch.sh LISTFILE TAG [extra run.py args]  -- one run.py per stratum (2 jobs), pickles in out/TAG/
L=$1; TAG=$2; shift 2
mkdir -p out/$TAG logs/$TAG
for s in $(cat $L); do
  echo "[$(date +%T)] stratum $s"
  timeout 1800 python3 -u run.py 5 $s pT --quiet --jobs 2 --out out/$TAG/s$s.pkl "$@" > logs/$TAG/s$s.log 2>&1
  tail -n 1 logs/$TAG/s$s.log
done
echo BATCH DONE
