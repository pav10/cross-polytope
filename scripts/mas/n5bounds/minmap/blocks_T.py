"""[P+C] recheck of the block rule (HIGHER_DIM §1.5; common5.block_bounds, exact Fractions) at T = 781/2000 over the
913 n = 5 strata.  Writes results/strata_info.json (id, p, type, bP) and results/excluded_blocks.json (ids with
bP > T: det >= bP > T for every admissible lattice with a max-det frame there; bP uses only D_1 = D_2 = 2,
D_3 = 38/27 [Cite Minkowski], D_4 >= 2/3).  Usage: python3 blocks_T.py"""
import os, sys, json
from fractions import Fraction as F
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../small_index/n5triage'))
from common5 import load_strata, block_bounds
T = F(781, 2000)
S = load_strata(os.path.join(HERE, '../../strategy_review/frontD/s5.json'))
info = []
for i, s in enumerate(S):
    b = block_bounds(s['residues'], s['p'])
    info.append({'id': i, 'p': s['p'], 'type': b['typ'], 'bP': str(b['bP']), 'excl': b['bP'] > T})
ex = [r['id'] for r in info if r['excl']]
json.dump(info, open(os.path.join(HERE, 'results/strata_info.json'), 'w'))
json.dump(ex, open(os.path.join(HERE, 'results/excluded_blocks.json'), 'w'))
print('strata', len(info), 'p>=5', sum(r['p'] >= 5 for r in info))
print('excluded by blocks at T=781/2000:', len(ex), ' all p>=5:', all(info[i]['p'] >= 5 for i in ex))
print('types p>=5 remaining:', Counter(r['type'] for r in info if r['p'] >= 5 and not r['excl']))
print('remaining p>=5:', sum(1 for r in info if r['p'] >= 5 and not r['excl']))
