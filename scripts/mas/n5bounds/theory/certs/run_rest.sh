#!/bin/bash
# resume of run_all.sh after the usage-limit cut (28 Dec 2026): remaining strata, list given as args
for sid in "$@"; do
  echo "HEARTBEAT $(date -u +%T) sid=$sid"
  [ -f certs/n5_$sid.json.gz ] || timeout 900 python3 -u blockbb.py 5 $sid 781/2000 --maxbox 100000000 --cert certs/n5_$sid.json.gz | tail -1 | cut -c1-120
  timeout 900 python3 -u check_blockbb.py certs/n5_$sid.json.gz
done
echo done
