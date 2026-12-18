#!/bin/bash
# Stage C over the B2-'deferred' leaves of one stratum (cell cover only; B2's elimination for these leaves exceeded
# its memory/time cap), as a job array with one leaf per task.  [Num]
# Prerequisites: results/stageB2_<SID>.json (the merged B2 run) and the B1 pickles results/stageB_<SID>/set_*.pkl.
# Submit from the campaign root; stratum 11 has 100 deferred leaves:
#   SID=11 sbatch --array=0-99 --export=ALL scripts/slurm_stageC_stratum.sbatch
# Task i decides the leaves j = i (mod NTASKS) of the deferred list sorted by (set, leaf) and writes
# results/stageC_<SID>_<STATUS>/task_<i>.json after every leaf.  Then merge (this also folds in an existing
# results/stageC_<SID>_deferred.json, e.g. the partial local run, keeping decided verdicts over 'open'):
#   python3 scripts/stageC_stratum.py 11 --status deferred --merge results/stageC_11_deferred \
#       --out results/stageC_11_deferred.json
# Steps per leaf: cover(BUDGET=20000) for at most 1800 s, then cover(BIG=2000000) for at most BIGSEC=36000 s
# (~55 boxes/s, so 2e6 boxes ~ 10 h; the 12 h wall time covers both).  Local run: 1 of 6 leaves (204/17) needed more
# than 4e5 boxes.  A leaf left 'open' with 'unexplored' > 0 ran out of budget: resubmit those tasks with a larger BIG
# (and BIGSEC); --resume skips only decided leaves.  'open' entries with open boxes at min width, or any 'SURVIVES',
# are for manual inspection.  Memory: each step runs in a child capped at 4 GB (--mem-gb).
# Window leaves of the msolve B2 pass (scripts/slurm_stageB2m_stratum.sbatch): STATUS=window,zeta
#   B2=results/stageB2m_<SID>.json; the output directory is then results/stageC_<SID>_window_zeta (merge with
#   --status window,zeta --b2 results/stageB2m_<SID>.json --merge results/stageC_<SID>_window_zeta --out results/stageC_<SID>_m.json).
# A second round after more B2 leaves arrive: SKIP=<merged Stage C json of the first round> leaves its decided
#   leaves out before the task split (otherwise the round-robin split shifts and tasks redo them), and use a new
#   directory with ROUND=2 (results/stageC_<SID>_<STATUS>_r2); merge with --out the same json to fold both rounds.
#SBATCH --partition=ffa
#SBATCH --mem=6G
#SBATCH --time=12:00:00
#SBATCH --job-name=cp4C
#SBATCH --output=results/stageC_%A_%a.log
SID=${SID:-11}
STATUS=${STATUS:-deferred}
NT=${NTASKS:-$SLURM_ARRAY_TASK_COUNT}
DIR=results/stageC_${SID}_${STATUS//,/_}${ROUND:+_r$ROUND}
mkdir -p $DIR
OUT=$(printf '%s/task_%04d.json' $DIR $SLURM_ARRAY_TASK_ID)
B2=${B2:-results/stageB2_${SID}.json}
python3 -u scripts/stageC_stratum.py $SID --b2 $B2 --status $STATUS --task $SLURM_ARRAY_TASK_ID --ntasks $NT --jobs 1 \
    --resume --out $OUT ${SKIP:+--skip $SKIP} --budget ${BUDGET:-20000} --step-seconds 1800 \
    --big-budget ${BIG:-2000000} --big-seconds ${BIGSEC:-36000} --mem-gb 4
