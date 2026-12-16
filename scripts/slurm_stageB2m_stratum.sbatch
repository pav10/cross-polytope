#!/bin/bash
# Stage B2, msolve pass: the leaves the sympy pass left 'pending' (dim 4-6) or 'deferred' (sympy over its cap), as a
# job array.  [Num] (msolve's eliminant over Q is multi-modular, correct with high probability; gate G11 checks it
# against sympy).  Prerequisites: the sympy pass's per-set files results/stageB2_<SID>/set_*.json (complete) and the
# B1 pickles results/stageB_<SID>/set_*.pkl; msolve (apt-get install msolve, or conda-forge, or set MSOLVE=/path)
# and python-flint (pip install --user python-flint; certified root isolation, otherwise sympy's slow intervals).
# Submit from the campaign root; stratum 11 has 12 048 pending + 100 deferred leaves in 154 sets:
#   SID=11 sbatch --array=0-99 --export=ALL scripts/slurm_stageB2m_stratum.sbatch
# Task i handles the sets k = i (mod array size) that have such leaves; results results/stageB2m_<SID>/set_*.json
# (rewritten every 25 leaves, resumed).  RESUBMIT THE SAME COMMAND until complete, then merge:
#   python3 scripts/stageB2_stratum.py <SID> --msolve --merge      # -> results/stageB2m_<SID>.json
# The 'window' / 'zeta' leaves then go to Stage C:
#   SID=11 STATUS=window,zeta B2=results/stageB2m_11.json sbatch --array=0-299 --export=ALL scripts/slurm_stageC_stratum.sbatch
# Measured locally (set 1468, 202 pending leaves): 2.7 s per leaf, 92 'window'; so ~10 CPU-h for stratum 11.  A leaf
# whose msolve run exceeds 30 min / 3 GB is recorded as 'deferred'.
#SBATCH --partition=ffa
#SBATCH --mem=6G
#SBATCH --time=12:00:00
#SBATCH --job-name=cp4B2m
#SBATCH --output=results/stageB2m_%A_%a.log
SID=${SID:-11}
NT=${NTASKS:-$SLURM_ARRAY_TASK_COUNT}
python3 -u scripts/stageB2_stratum.py $SID --msolve --task $SLURM_ARRAY_TASK_ID --ntasks $NT --seconds 41400
