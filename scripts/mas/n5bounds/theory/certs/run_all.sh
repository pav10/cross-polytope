#!/bin/bash
# certificates + independent replay for every rule-R4 stratum ; run from scripts/mas/n5bounds/theory
for sid in 262 272 287 314 315 418 449 450 517 518 524 531 581 583 668 736 763 780 781 804 807 808 829 831 833 835 836 837 842 843 609 619 652 708 797 801 806 859; do
  [ -f certs/n5_$sid.json.gz ] || timeout 900 python3 -u blockbb.py 5 $sid 781/2000 --maxbox 100000000 --cert certs/n5_$sid.json.gz | tail -1 | cut -c1-120
  timeout 900 python3 -u check_blockbb.py certs/n5_$sid.json.gz
done
echo done
