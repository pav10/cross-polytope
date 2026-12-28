#!/bin/bash
cd /home/user/cross-polytope/scripts/mas/n5bounds/theory
# wait for worker $1's old job to finish, then run new list
while pgrep -f "run_lp23.sh 600 $1" > /dev/null; do sleep 15; done
shift
./run_lp23c.sh 600 "$@"
