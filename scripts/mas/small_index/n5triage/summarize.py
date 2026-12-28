"""Table of the n = 5 Stage-A Knuth estimates (results/est5_<sid>_<seed>.json) with triage data.
Usage: python3 summarize.py [seed ...]"""
import sys, json, glob, math
from common5 import HERE
T5 = {r['id']: r for r in json.load(open(HERE + '/triage5.json'))['rows']}
seeds = sys.argv[1:] or ['1']
tot_n = tot_r = tot_c = 0.0
print(f"{'id':>3} {'p':>2} {'type':>10} {'pool':>5} {'swapX':>5} {'|stab|':>6} {'probes':>6} {'nodes':>9} {'±se':>8} "
      f"{'raw sets':>9} {'sets/|stab|':>11} {'final|S|':>8}")
for sid in range(1, 22):
    E = [json.load(open(f)) for sd in seeds for f in glob.glob(HERE + f'/results/est5_{sid}_{sd}.json')]
    if not E: continue
    w = [e['probes'] for e in E]; W = sum(w)
    nodes = sum(e['nodes_mean'] * e['probes'] for e in E) / W
    se = math.sqrt(sum((e['nodes_se'] * e['probes']) ** 2 for e in E)) / W
    res = sum(e['results_mean'] * e['probes'] for e in E) / W
    fs = sum(e['final_size_mean'] * e['probes'] for e in E) / W
    r = T5[sid]
    tot_n += nodes; tot_r += res; tot_c += res / r['stab']
    print(f"{sid:>3} {r['p']:>2} {r['typ']:>10} {r['pool']:>5} {E[0]['pool_swap_excluded']:>5} {r['stab']:>6} {W:>6} "
          f"{nodes:>9.2g} {se:>8.1g} {res:>9.2g} {res / r['stab']:>11.2g} {fs:>8.1f}")
print(f'total: Stage-A nodes ~{tot_n:.2g}, raw contact sets ~{tot_r:.2g}, canonical lower estimate ~{tot_c:.2g}')
