#!/bin/bash
# exact checker on the 14 d<=5 strata closed by bbn.py but not covered by another rule (N5_BOUNDS §2)
for s in 89 701 712 728 744 754 756 779 787 803 805 830 834 853; do
  grep -qs "CHECK PASS" logs/d5/s$s.check && continue
  echo "HEARTBEAT $(date -u +%T) sid=$s"
  timeout 3600 python3 -u check.py out/d5/s$s.pkl --jobs 2 > logs/d5/s$s.check 2>&1
  echo "stratum $s: $(tail -n 1 logs/d5/s$s.check)"
done
echo CHECK14 DONE
