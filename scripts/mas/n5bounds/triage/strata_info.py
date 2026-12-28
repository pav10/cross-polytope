"""Exact structural triage data per stratum: shell, blocks, exact block bound vs T, list sizes |L_r|,
effective dimension from forced column sign patterns.  Usage: python3 strata_info.py n [T] -> results/info{n}.json
(T default 781/2000 for n = 5, 81/100 for n = 4)."""
import sys, json, time
from fractions import Fraction as F
from collections import Counter
from common import *

n = int(sys.argv[1])
T = F(sys.argv[2]) if len(sys.argv) > 2 else (T5 if n == 5 else F(81, 100))
S = load_strata(n)
t0 = time.time(); rows = []
for s in S:
    p, G = s['p'], s['residues']
    sh = shell(G, p, n)
    comps = blocks(sh, n)
    bb = block_bound(G, p, n, comps)
    pats = column_patterns(sh, n)
    ed, m, nmax = effective_dim(pats, n)
    maxsupp = max([sum(1 for x in c if x) for c in sh], default=0)
    typ = 'empty' if not sh else ('blocks' if len(comps) > 1 else ('facet>=3' if maxsupp >= 3 else 'pairs-only'))
    L = {str(r): len(points_upto(G, p, n, r)) - n for r in (F(2), F(5, 2), F(3))}   # minus the n frame rows
    rows.append(dict(id=s['id'], p=p, typ=typ, shell=len(sh), comps=[len(I) for I in comps], block_bound=str(bb),
                     block_excl=bool(bb > T), eff_dim=ed, col_max_support=m, n_max_patterns=nmax,
                     n_patterns=len(pats), L=L))
    if s['id'] % 100 == 0:
        print(f"[{time.time()-t0:.0f}s] stratum {s['id']}", flush=True)
json.dump({'n': n, 'T': str(T), 'strata': rows}, open(f'{HERE}/results/info{n}.json', 'w'))
ex = [r for r in rows if r['block_excl']]
print('n', n, 'T', T, 'strata', len(rows), 'block-excluded', len(ex),
      'of which p>=5:', sum(1 for r in ex if r['p'] >= 5))
print('types (not excluded, p>=5):', Counter(r['typ'] for r in rows if not r['block_excl'] and r['p'] >= 5))
print('eff dim (not excl, p>=5):', sorted(Counter(r['eff_dim'] for r in rows if not r['block_excl'] and r['p'] >= 5).items()))
