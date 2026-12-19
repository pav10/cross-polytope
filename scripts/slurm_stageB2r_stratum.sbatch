#!/bin/bash
# Stage B2, reduced pass (docs/RANK_ONE.md Theorem 4; cp4.rankone; gate G12): every leaf the earlier passes left
# 'pending', 'deferred', 'window' or 'zeta'.  A leaf whose direction space contains rank-one matrices (r > 0) gets the
# reduced ideal I_L on a (d - r)-slice: 'flat-empty' when I_L = (1) (exact sympy certificate, [P+C]), otherwise its
# msolve eliminant is classified ('clear' / 'window' / 'zeta', [Num]).  r = 0 leaves keep their earlier verdict ('r0').
# Prerequisites: results/stageB2_<SID>/set_*.json (sympy pass, complete), results/stageB2m_<SID>/set_*.json (msolve
# pass; leaves without a verdict there are recomputed), the B1 pickles results/stageB_<SID>/set_*.pkl, msolve,
# python-flint.  Submit from the campaign root:
#   SID=11 sbatch --array=0-99 --export=ALL scripts/slurm_stageB2r_stratum.sbatch
# RESUBMIT THE SAME COMMAND until every task log ends without 'time budget used up', then merge:
#   python3 scripts/stageB2_stratum.py <SID> --rankone --merge      # -> results/stageB2r_<SID>.json
# Stage C then takes the window/zeta rows and the r0 rows whose earlier verdict was window/zeta:
#   SID=11 STATUS=window,zeta B2=results/stageB2r_11.json sbatch --array=0-299 --export=ALL scripts/slurm_stageC_stratum.sbatch
# Measured locally (set 832, 248 dim-4..6 leaves): 58 s in all (r and the reduced ideal); 214 flat-empty, 34 clear.
# Expected for stratum 11 (~13 500 open leaves): a few CPU-hours, plus the full msolve B2 of r = 0 leaves without a
# verdict (the 6 unfinished msolve sets).
#SBATCH --partition=ffa
#SBATCH --mem=6G
#SBATCH --time=12:00:00
#SBATCH --job-name=cp4B2r
#SBATCH --output=results/stageB2r_%A_%a.log
SID=${SID:-11}
NT=${NTASKS:-$SLURM_ARRAY_TASK_COUNT}
python3 -u scripts/stageB2_stratum.py $SID --rankone --task $SLURM_ARRAY_TASK_ID --ntasks $NT --seconds 41400
