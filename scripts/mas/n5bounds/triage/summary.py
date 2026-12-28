"""Final triage summary from results/classes5.json (analyze.py), results/block_cond.json, results/locmin_seed.json.
Writes results/summary5.json and results/summary5.md (per-p class counts, B&B ranking, local-min strata)."""
import json, os
from collections import Counter, defaultdict
from common import HERE, T5
Tf = float(T5)
rows = json.load(open(f'{HERE}/results/classes5.json'))
bc = {o['id']: o for o in json.load(open(f'{HERE}/results/block_cond.json'))}
ls = json.load(open(f'{HERE}/results/locmin_seed.json')) if os.path.exists(f'{HERE}/results/locmin_seed.json') else []
LOC = [25, 26, 37, 39, 47, 45, 38, 79]
# correction by the local-minimum seeds (an admissible lattice and the SLP runs from it are feasible points of every
# list relaxation of its stratum): v_r <- min(v_r, seeded SLP value on L_r, det of the local minimum)
R0 = {r['id']: r for r in rows}
for x in ls:
    r = R0[x['sid']]
    for k in ('2', '5/2', '3'):
        r['v' + k] = min(v for v in (r.get('v' + k), x[k]['best'], x['det']) if v is not None)
for r in rows:
    if r['cls'] in ('a',) or r.get('v3') is None: continue
    v3 = r['v3']
    r['cls'] = 'e' if v3 < 1e-6 else ('d' if v3 <= Tf else ('c' if v3 < 1.02 * Tf else 'b'))
    r['r_clear'] = next((k for k in ('2', '5/2', '3') if r['v' + k] is not None and r['v' + k] > Tf), None)
json.dump(rows, open(f'{HERE}/results/summary5.json', 'w'), indent=0)
md = []
C = Counter(r['cls'] for r in rows)
md.append('## Class counts (p >= 5, 891 strata)\n')
md.append('| class | count |\n|---|---|')
for k in sorted(C): md.append(f'| {k} | {C[k]} |')
byp = defaultdict(Counter)
for r in rows: byp[r['p']][r['cls']] += 1
cl = sorted(C)
md.append('\n## Per p\n')
md.append('| p | ' + ' | '.join(cl) + ' | total |\n|' + '---|' * (len(cl) + 2))
for p in sorted(byp):
    md.append(f'| {p} | ' + ' | '.join(str(byp[p][k]) for k in cl) + f' | {sum(byp[p].values())} |')
cand = [r for r in rows if r['cls'] == 'b']
cand.sort(key=lambda r: (r['eff_dim'], -r['v3']))
md.append('\n## Class b ranked by effective dimension, then margin (first 40)\n')
md.append('| rank | id | p | type | blocks | eff dim | v_2 | v_3 | margin v_3 | r_clear | adaptive |\n|' + '---|' * 11)
f = lambda x: '-' if x is None else f'{x:.4f}'
for k, r in enumerate(cand[:40]):
    md.append(f"| {k+1} | {r['id']} | {r['p']} | {r['typ']} | {'+'.join(map(str, r['comps']))} | {r['eff_dim']} | {f(r.get('v2'))} | "
              f"{f(r['v3'])} | {100*(r['v3']/Tf-1):+.1f}% | {r.get('r_clear')} | {f(r.get('ada'))} |")
md.append('\n## Strata carrying certified p >= 5 local minima\n')
md.append('| id | p | type | eff dim | class | v_2 | v_5/2 | v_3 | adaptive | best local min | from-seed v_3 | from-seed v_5/2 | from-seed v_2 |\n|' + '---|' * 13)
R = {r['id']: r for r in rows}
for sid in LOC:
    r = R[sid]
    sd = [x for x in ls if x['sid'] == sid]
    g = lambda k: f(min(x[k]['best'] for x in sd)) if sd else '-'
    md.append(f"| {sid} | {r['p']} | {r['typ']} | {r['eff_dim']} | {r['cls']} | {f(r.get('v2'))} | {f(r.get('v5/2'))} | {f(r.get('v3'))} | "
              f"{f(r.get('ada'))} | {r.get('locmin')} | {g('3')} | {g('5/2')} | {g('2')} |")
newZ = [o for o in bc.values() if o['excl_condZ'] and not o['excl']]
md.append(f"\nBlock rule conditional on Theorem Z (D_4 >= 80822/100000): {len(newZ)} more strata excluded: "
          + ', '.join(f"{o['id']} (p={o['p']}, bound {o['b_condZ']})" for o in newZ))
for o in newZ:
    md.append(f"  - stratum {o['id']}: unconditional class {R[o['id']]['cls']}")
open(f'{HERE}/results/summary5.md', 'w').write('\n'.join(md) + '\n')
print('\n'.join(md))
# full per-stratum table (corrected values)
f4 = lambda x: '-' if x is None else ('0' if x < 1e-6 else f'{x:.4f}')
L = ['| id | p | type | blocks | eff dim | v_2 | v_5/2 | v_3 | margin v_3/T-1 | r_clear | adaptive m est. | class |',
     '|---|---|---|---|---|---|---|---|---|---|---|---|']
for r in sorted(rows, key=lambda r: (r['cls'], r['eff_dim'], r['id'])):
    mg = '-' if r.get('v3') is None or r['v3'] < 1e-6 else f"{100*(r['v3']/Tf-1):+.1f}%"
    L.append(f"| {r['id']} | {r['p']} | {r['typ']} | {'+'.join(map(str, r['comps']))} | {r['eff_dim']} | {f4(r.get('v2'))} | "
             f"{f4(r.get('v5/2'))} | {f4(r.get('v3'))} | {mg} | {r.get('r_clear')} | {f4(r.get('ada'))} | {r['cls']} |")
open(f'{HERE}/results/table5_final.md', 'w').write('\n'.join(L) + '\n')
