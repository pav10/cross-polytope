#!/bin/bash
# usage: bash checkall.sh TAG  -- exact checker on every out/TAG/s*.pkl, log logs/TAG/sSID.check
TAG=$1
for f in out/$TAG/s*.pkl; do
  s=$(basename $f .pkl); s=${s#s}
  [ -f logs/$TAG/s$s.check ] && grep -q "CHECK PASS" logs/$TAG/s$s.check && continue
  timeout 3600 python3 -u check.py $f --jobs 2 > logs/$TAG/s$s.check 2>&1
  echo "stratum $s: $(tail -n 1 logs/$TAG/s$s.check)"
done
echo CHECKALL DONE
