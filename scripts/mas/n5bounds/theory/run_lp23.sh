#!/bin/bash
# rule R4' (blocklp, OBBT) on 2+3 strata with certificates; args: TLIM sid...  ; run from this directory
tl=$1; shift
for sid in "$@"; do
  echo "HEARTBEAT $(date -u +%T) sid=$sid"
  timeout $((tl+120)) python3 -u blocklp.py 5 $sid 781/2000 --obbt --tlim $tl --cert certs/n5lp_$sid.json.gz | grep -v heartbeat | tail -1 >> results/bb_23lp.jsonl
  tail -1 results/bb_23lp.jsonl | cut -c1-400
done
echo done
