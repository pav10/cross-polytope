#!/bin/bash
# resumable chain: p <= 10 with 8/10 starts, then p > 10 with 5/6 starts (budget)
cd "$(dirname "$0")"
timeout 2400 python3 -u triage_run.py results/triage5.jsonl 8 10 2 2300 $(cat results/ids_lo.txt)
timeout 3600 python3 -u triage_run.py results/triage5.jsonl 5 6 2 3500 $(cat results/ids_hi.txt)
