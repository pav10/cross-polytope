#!/bin/bash
# The run facts fact17 / fact9 / fact10 of Lean milestone 6e (docs/LEAN.md), one case per array task.
#   sbatch --array=0-46 scripts/slurm_lean_facts.sbatch
#   cat results/lean_facts/*.txt >> results/lean_facts.log
#   python3 scripts/lean_mass_data.py --facts 17 --facts 9 --facts 10   # runs nothing left, prints FACTS PASS
# Tasks 0-2: stratum 17 (masks 0, 1, 3); 3-20: stratum 9 (cases9); 21-46: stratum 10 (cases10).
# Needs lean/.lake/build/bin/massrun (cd lean && lake build massrun; it links only glibc), or MASSRUN=<path>.
# Longest case ~25 min; a finished task is skipped on resubmission.
# Stratum 14 (milestone 6f, fact14, 2 677 cases: 0-2175 = 𝓔₁, 2176-2676 = 𝓔₂), strided over 100 tasks:
#   SID=14 sbatch --array=0-99 --export=ALL scripts/slurm_lean_facts.sbatch
#   cat results/lean_facts/14_*.txt >> results/lean_facts14.log
#   python3 scripts/lean_mass_data.py --facts 14 --log results/lean_facts14.log   # prints FACTS PASS
# (task T runs the cases T, T+100, ...; ≈ 4.5e8 nodes, ≈ 12 CPU-h in all.)
#SBATCH --job-name=lean-facts
#SBATCH --partition=ffa
#SBATCH --cpus-per-task=1
#SBATCH --mem=2G
#SBATCH --time=12:00:00
#SBATCH --output=results/lean_facts/slurm_%A_%a.out
set -euo pipefail
cd "${SLURM_SUBMIT_DIR:-$(pwd)}"
MASSRUN=${MASSRUN:-lean/.lake/build/bin/massrun}
T=${SLURM_ARRAY_TASK_ID:?run as a job array}
if [ "${SID:-}" = 14 ]; then
  mkdir -p results/lean_facts
  for ((K = T; K < 2677; K += 100)); do
    OUT=results/lean_facts/14_${K}.txt
    [ -s "$OUT" ] && continue
    echo "task $T: stratum 14 case $K start $(date -u +%FT%TZ) on $(hostname)"
    START=$(date +%s)
    LINE=$("$MASSRUN" facts 14 "$K" | head -1)
    echo "fact 14 $K ${LINE#* } $(( $(date +%s) - START ))s" > "$OUT"
    cat "$OUT"
  done
  exit 0
fi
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
