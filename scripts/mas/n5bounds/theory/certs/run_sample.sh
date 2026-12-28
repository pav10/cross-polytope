#!/bin/bash
# certificates + independent replay for a sample of rule-R4 strata (1+1+3) ; run from scripts/mas/n5bounds/theory
for sid in 775 413 258; do
  [ -f certs/n5_$sid.json.gz ] || timeout 900 python3 -u blockbb.py 5 $sid 781/2000 --maxbox 100000000 --cert certs/n5_$sid.json.gz | tail -1 | cut -c1-200
  s=$(date +%s); timeout 1800 python3 -u check_blockbb.py certs/n5_$sid.json.gz; echo "check secs $(( $(date +%s) - s ))"
done
echo done
