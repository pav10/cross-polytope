"""[P+C] exact block rule at T = 781/2000, unconditional (D_4 >= 2/3 [P]) and conditional on Theorem Z (D_4 = D*,
D* bounded below by the rational 80822/100000 < D*).  Usage: python3 block_cond.py -> results/block_cond.json"""
import json
from fractions import Fraction as F
from common import load_strata, shell, blocks, block_bound, B_P, T5, HERE
import common
S = load_strata(5); out = []
for s in S:
    if s['p'] < 5: continue
    sh = shell(s['residues'], s['p'], 5); comps = blocks(sh, 5)
    b0 = block_bound(s['residues'], s['p'], 5, comps)
    common.B_P[4] = F(80822, 100000)
    b1 = block_bound(s['residues'], s['p'], 5, comps)
    common.B_P[4] = F(2, 3)
    out.append(dict(id=s['id'], p=s['p'], comps=[len(I) for I in comps], b_uncond=str(b0), b_condZ=str(b1),
                    excl=b0 > T5, excl_condZ=b1 > T5))
json.dump(out, open(f'{HERE}/results/block_cond.json', 'w'))
print('p>=5:', len(out), 'excluded uncond:', sum(o['excl'] for o in out), 'cond Z:', sum(o['excl_condZ'] for o in out))
print('new under Z:', [(o['id'], o['p'], o['comps'], o['b_condZ']) for o in out if o['excl_condZ'] and not o['excl']])
