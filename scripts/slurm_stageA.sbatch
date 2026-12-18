#!/bin/bash
# Stage A (contact sets, frame-swap rule on) for one stratum per array task.  [Num] (float prunes)
# Strata 15 and 17 need hours (stratum 15: > 64 000 sets after 2.4e6 nodes, ~1 000 nodes/s) and do not finish in a
# cloud session.  Submit from the campaign root:
#   sbatch --array=15,17 scripts/slurm_stageA.sbatch
# Output results/stageA_<sid>.json (written at the end; no checkpoint - the 12 h wall time is the budget) and
# results/stageA_<sid>_<jobid>.log with a heartbeat every 20 000 nodes.  Then upload the json files.
#SBATCH --partition=ffa
#SBATCH --mem=8G
#SBATCH --time=12:00:00
#SBATCH --job-name=cp4A
#SBATCH --output=results/stageA_%a_%A.log
python3 -u scripts/stageA_run.py $SLURM_ARRAY_TASK_ID
