#!/bin/bash
# rule R4' on 2+3 strata: certificate (blocklp --obbt) then independent replay (check_blocklp); args: TLIM sid...
tl=$1; shift
for sid in "$@"; do
  echo "HEARTBEAT $(date -u +%T) sid=$sid"
  if [ ! -f certs/n5lp_$sid.json.gz ]; then
    timeout $((tl+120)) python3 -u blocklp.py 5 $sid 781/2000 --obbt --tlim $tl --cert certs/n5lp_$sid.json.gz | grep -v heartbeat | tail -1 >> results/bb_23lp.jsonl
    tail -1 results/bb_23lp.jsonl | cut -c1-300
  fi
  [ -f certs/n5lp_$sid.json.gz ] && { s=$(date +%s); timeout 1800 python3 -u check_blocklp.py certs/n5lp_$sid.json.gz; echo "check secs $(( $(date +%s) - s ))"; }
done
echo done
