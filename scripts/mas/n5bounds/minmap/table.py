"""Per-stratum map of the lowest det found (n = 5, p >= 5) and its exact certification.
Inputs: results/r5_*.jsonl (this track) and ../../small_index/numerics/results/examples_p_ge5.json (107 certified
free minima).  A record counts for every stratum of its TRUE max-det frames (recomputed from all its contacts).
For each stratum the best record is exactified (exactify.exact_point): the exact det of an exact admissible lattice
whose exact max-det frames include one in that stratum is an upper bound [P+C] for the stratum minimum.
Writes results/minmap.json and results/minmap_table.md.  Usage: python3 table.py [--noexact]"""
import sys, os, json, glob
from fractions import Fraction as F
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
T = F(781, 2000)
info = {r['id']: r for r in json.load(open(os.path.join(HERE, 'results/strata_info.json')))}
recs = []
for fn in sorted(glob.glob(os.path.join(HERE, 'results/r5_*.jsonl'))):
    for line in open(fn):
        d = json.loads(line)
        if 'p' in d and d.get('frame_strata') and d.get('contacts'):
            d['src'] = os.path.basename(fn); recs.append(d)
for e in json.load(open(os.path.join(HERE, '../../small_index/numerics/results/examples_p_ge5.json'))):
    e = dict(e); e['src'] = 'numerics/examples_p_ge5'; e['status'] = 'CERTIFIED_localmin'; recs.append(e)
best = {}; hits = defaultdict(int); startbest = {}
for d in recs:
    for s in d['frame_strata']:
        s = int(s)
        if s < 0 or info[s]['p'] < 5:
            continue
        hits[s] += 1
        if s not in best or d['det'] < best[s]['det']:
            best[s] = d
    if 'sid' in d and d['sid'] is not None:
        sid = d['sid']
        if sid not in startbest or d['det'] < startbest[sid]:
            startbest[sid] = d['det']
rows = []
doexact = '--noexact' not in sys.argv
if doexact:
    from exactify import exact_point
for s in sorted(best, key=lambda s: best[s]['det']):
    d = best[s]
    row = {'sid': s, 'p': info[s]['p'], 'type': info[s]['type'], 'best_det': d['det'],
           'margin': d['det'] / float(T) - 1, 'hits': hits[s], 'src': d['src'], 'p_true': d['p'],
           'num_status': d.get('status'), 'frame_strata': d['frame_strata']}
    if doexact:
        ex = exact_point(d['contacts'], d['Y'])
        row['exact'] = ex['status']
        if ex['status'] == 'EXACT':
            row['exact_det'] = ex['det']; row['exact_det_float'] = ex['det_float']
            row['exact_strata'] = ex['frame_strata']; row['exact_p'] = ex['p']
            row['exact_ok'] = str(s) in ex['frame_strata'] and ex['p'] >= 5
            row['exact_margin'] = float(F(ex['det']) / T - 1)
            row['Y_exact'] = ex['Y_exact']
    rows.append(row)
    print(s, row['p'], row['type'], '%.8f' % row['best_det'], '%+.4f' % row['margin'], row['hits'],
          row.get('exact'), row.get('exact_ok'), flush=True)
json.dump({'T': str(T), 'rows': rows, 'start_best': {str(k): v for k, v in startbest.items()},
           'nrecords': len(recs)}, open(os.path.join(HERE, 'results/minmap.json'), 'w'))
with open(os.path.join(HERE, 'results/minmap_table.md'), 'w') as f:
    f.write('| stratum | p | type | best det | margin | hits | exact UB [P+C] | flag |\n|---|---|---|---|---|---|---|---|\n')
    for r in rows:
        ex = ('%.8f' % r['exact_det_float']) if r.get('exact_ok') else (r.get('exact') or '-')
        f.write(f"| {r['sid']} | {r['p']} | {r['type']} | {r['best_det']:.8f} | {100*r['margin']:+.2f} % | {r['hits']} | "
                f"{ex} | {'< 2 %' if r['margin'] < 0.02 else ''} |\n")
# distribution over p
byp = defaultdict(list)
for r in rows:
    byp[r['p']].append(r['best_det'])
print('\nbest det over strata of index p (min, median, #strata reached):')
for p in sorted(byp):
    L = sorted(byp[p]); print(p, '%.6f' % L[0], '%.6f' % L[len(L) // 2], len(L))
