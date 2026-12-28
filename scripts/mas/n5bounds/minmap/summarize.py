"""Summaries from results/minmap.json (after table.py, fallback.py): results/minmap_table.md (full table),
results/summary.json; prints the lowest strata, the per-p distribution, unreached strata, and two consistency checks:
(a) no record with a max-det frame in a block-excluded stratum has det < bP (that would contradict blocks_T);
(b) per stratum, best det of this track vs the 107 certified free minima (numerics/examples_p_ge5).
Usage: python3 summarize.py"""
import os, json, glob
from fractions import Fraction as F
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
T = F(781, 2000)
M = json.load(open(os.path.join(HERE, 'results/minmap.json'))); R = M['rows']
info = {r['id']: r for r in json.load(open(os.path.join(HERE, 'results/strata_info.json')))}
excl = set(json.load(open(os.path.join(HERE, 'results/excluded_blocks.json'))))
with open(os.path.join(HERE, 'results/minmap_table.md'), 'w') as f:
    f.write('| stratum | p | type | best det [Num] | margin | hits | exact UB [P+C] | exact margin | flag |\n'
            '|---|---|---|---|---|---|---|---|---|\n')
    for r in R:
        ex = ('%.8f' % r['exact_det_float']) if r.get('exact_ok') else 'none'
        em = ('%+.2f %%' % (100 * r['exact_margin'])) if r.get('exact_ok') else '-'
        f.write(f"| {r['sid']} | {r['p']} | {r['type']} | {r['best_det']:.8f} | {100*r['margin']:+.2f} % | {r['hits']} | "
                f"{ex} | {em} | {'< 2 %' if r['margin'] < 0.02 else ('< 5 %' if r['margin'] < 0.05 else '')} |\n")
print('rows', len(R), 'exact_ok', sum(1 for r in R if r.get('exact_ok')))
print('min float det', min(r['best_det'] for r in R), ' any < T:', any(r['best_det'] < float(T) for r in R))
print('min exact det', min(F(r['exact_det']) for r in R if r.get('exact_ok')) > T, '(all exact > T)')
print('flag <2%:', [r['sid'] for r in R if r['margin'] < 0.02], ' <5%:', [r['sid'] for r in R if r['margin'] < 0.05])
# (a) consistency
recs = []
for fn in sorted(glob.glob(os.path.join(HERE, 'results/r5_*.jsonl'))):
    for line in open(fn):
        d = json.loads(line)
        if 'p' in d and d.get('frame_strata'):
            recs.append(d)
bad = [(s, d['det'], info[int(s)]['bP']) for d in recs for s in d['frame_strata']
       if int(s) in excl and d['det'] < float(F(info[int(s)]['bP'])) - 1e-9]
print('(a) records in block-excluded strata below bP:', len(bad), bad[:5])
nin = sum(1 for d in recs for s in d['frame_strata'] if int(s) in excl)
print('    records touching block-excluded strata:', nin)
# (b)
known = defaultdict(lambda: 9.)
for e in json.load(open(os.path.join(HERE, '../../small_index/numerics/results/examples_p_ge5.json'))):
    for s in e['frame_strata']:
        known[int(s)] = min(known[int(s)], e['det'])
mine = defaultdict(lambda: 9.)
for d in recs:
    for s in d['frame_strata']:
        mine[int(s)] = min(mine[int(s)], d['det'])
print('(b) stratum: known certified free min | this track best')
for s in sorted(known, key=lambda s: known[s]):
    if info[s]['p'] >= 5:
        print('   ', s, info[s]['p'], '%.8f' % known[s], '%.8f' % mine[s], 'improved' if mine[s] < known[s] - 1e-9 else '')
newonly = sorted(s for s in mine if s not in known and info[s]['p'] >= 5)
print('    strata reached only by this track:', len(newonly))
# distribution over p
byp = defaultdict(list)
for r in R:
    byp[r['p']].append(r['best_det'])
rem = defaultdict(int)
for s, r in info.items():
    if r['p'] >= 5 and s not in excl:
        rem[r['p']] += 1
reached = {r['sid'] for r in R}
unreached = sorted(s for s, r in info.items() if r['p'] >= 5 and s not in excl and s not in reached)
print('\np | #strata remaining after blocks | #reached | min best det | median | max')
dist = []
for p in sorted(set(byp) | set(rem)):
    L = sorted(byp.get(p, []))
    row = (p, rem[p], len(L), L[0] if L else None, L[len(L) // 2] if L else None, L[-1] if L else None)
    dist.append(row)
    print(p, rem[p], len(L), *(('%.6f' % x) if x else '-' for x in row[3:]))
print('unreached p>=5 non-excluded strata:', len(unreached))
json.dump({'unreached': unreached, 'dist': dist, 'flag2': [r['sid'] for r in R if r['margin'] < 0.02],
           'reached_in_excluded': sorted(reached & excl)},
          open(os.path.join(HERE, 'results/summary.json'), 'w'))
print('reached strata that are block-excluded:', sorted(reached & excl))
