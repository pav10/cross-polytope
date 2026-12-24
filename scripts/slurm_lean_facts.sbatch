#!/bin/bash
# The run facts fact17 / fact9 / fact10 of Lean milestone 6e (docs/LEAN.md), one case per array task.
#   sbatch --array=0-46 scripts/slurm_lean_facts.sbatch
#   cat results/lean_facts/*.txt >> results/lean_facts.log
#   python3 scripts/lean_mass_data.py --facts 17 --facts 9 --facts 10   # runs nothing left, prints FACTS PASS
# Tasks 0-2: stratum 17 (masks 0, 1, 3); 3-20: stratum 9 (cases9); 21-46: stratum 10 (cases10).
# Needs lean/.lake/build/bin/massrun (cd lean && lake build massrun; it links only glibc), or MASSRUN=<path>.
# Longest case ~25 min; a finished task is skipped on resubmission.
#SBATCH --job-name=lean-facts
#SBATCH --partition=ffa
#SBATCH --cpus-per-task=1
#SBATCH --mem=2G
#SBATCH --time=02:00:00
#SBATCH --output=results/lean_facts/slurm_%A_%a.out
set -euo pipefail
cd "${SLURM_SUBMIT_DIR:-$(pwd)}"
MASSRUN=${MASSRUN:-lean/.lake/build/bin/massrun}
T=${SLURM_ARRAY_TASK_ID:?run as a job array}
if   [ "$T" -lt 3 ];  then SID=17; K=$T
elif [ "$T" -lt 21 ]; then SID=9;  K=$((T - 3))
else                       SID=10; K=$((T - 21))
fi
mkdir -p results/lean_facts
OUT=results/lean_facts/${SID}_${K}.txt
[ -s "$OUT" ] && { echo "done: $(cat "$OUT")"; exit 0; }
echo "task $T: stratum $SID case $K start $(date -u +%FT%TZ) on $(hostname)"
START=$(date +%s)
LINE=$("$MASSRUN" facts "$SID" "$K" | head -1)
echo "fact $SID $K ${LINE#* } $(( $(date +%s) - START ))s" > "$OUT"
cat "$OUT"
