#!/bin/bash
# Stratum 17 by the certified box B&B (docs/STRATUM17_BB.md; plan pre-splits the 13 boxes with Knuth mean > 1e6 nodes).  Job array over results/stratum17_bb/todo.txt.
#   python3 scripts/stratum17_bb/s17.py plan            # first time: 3 x 64 boxes
#   sbatch --array=0-99 scripts/stratum17_bb/slurm_s17.sbatch
#   python3 scripts/stratum17_bb/s17.py plan            # after the array: timed-out boxes -> 8 children each
#   ... resubmit until  python3 scripts/stratum17_bb/s17.py status  prints STATUS done
# Each task runs its share of the todo lines with an 11.5 h budget; finished boxes are skipped on resubmission
# (one JSON per box in results/stratum17_bb/run/).  Heartbeat: the engine prints every 50 000 nodes.
#SBATCH --job-name=s17bb
#SBATCH --partition=ffa
#SBATCH --time=12:00:00
#SBATCH --mem=6G
#SBATCH --cpus-per-task=1
#SBATCH --output=results/stratum17_bb/slurm_%A_%a.log
NT=${SLURM_ARRAY_TASK_COUNT:-100}
python3 -u scripts/stratum17_bb/s17.py task "$SLURM_ARRAY_TASK_ID" "$NT" 41400
