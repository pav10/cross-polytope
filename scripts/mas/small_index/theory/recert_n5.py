"""Re-certify (exactly) the n = 5 axis lattices with >= 15 pairs whose MILP descent direction failed the first exact
rounding: fix the facet choice of the MILP direction, re-solve an LP that pushes every contact off by a margin,
round, and check Y + tH exactly (admissible, smaller det).  Then the second-order search for stratum 890.
Usage: python3 recert_n5.py   (reads axis_test_n5.json, writes recert_n5.json)"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from axis_test import gamma_basis
from localmin import first_order_milp, sgn
from second_order import search
from cp4.exact import det, vecmat
from cp4.lattice import exact_short_vectors
n = 5
strata = json.load(open(os.path.join(HERE, 's5.json')))['strata']
R = json.load(open(os.path.join(HERE, 'axis_test_n5.json')))
todo = [r['sid'] for r in R if not r.get('certified_not_local_min') and r['pairs'] >= 15]
import re
done = {}
if os.path.exists(os.path.join(HERE, 'recert_n5_part1.log')):
    for line in open(os.path.join(HERE, 'recert_n5_part1.log')):
        m = re.match(r'(\d+) (?:\d+ )?(True|False)', line)
        if m: done[int(m.group(1))] = (m.group(2) == 'True')
todo = [t for t in todo if t not in done]
from cp4.lattice import coeff_bounds
out = {}
for sid in todo:
    s = strata[sid]; Y = [[2 * x for x in r] for r in gamma_basis(s['residues'], s['p'], n)]
    S = [list(q) for q, nn in exact_short_vectors(Y, 2, 16) if nn == 2]
    V = [vecmat(q, Y) for q in S]
    Yf = np.array([[float(x) for x in r] for r in Y]); Yi = np.linalg.inv(Yf); s0 = np.sign(np.linalg.det(Yf))
    c = Yi.T.ravel()
    if sid == 890:
        out[sid] = search(Y, S, tries=10, samples=20000, verbose=False); print(sid, out[sid].get('certified_not_local_min'), flush=True); continue
    fun, H, nz = first_order_milp(Y, S, time_limit=10)
    sig = [[sgn(V[k][j]) if V[k][j] != 0 else (1 if (np.array(S[k]) @ H)[j] >= 0 else -1) for j in range(n)] for k in range(len(S))]
    A = -np.array([[S[k][r] * sig[k][cc] for r in range(n) for cc in range(n)] for k in range(len(S))], float)
    res = linprog(c, A_ub=A, b_ub=-1e-3 * np.ones(len(S)), bounds=[(-1, 1)] * (n * n), method='highs')
    ok = False
    if res.status == 0 and res.fun < 0:
        for den in (100, 10 ** 4):
            Hq = [[F(x).limit_denominator(den) for x in res.x[i * n:(i + 1) * n]] for i in range(n)]
            for e in range(2, 12):
                t = F(1, 2 ** e); Yn = [[Y[i][j] + t * Hq[i][j] for j in range(n)] for i in range(n)]
                dn = abs(det(Yn))
                if dn == 0 or dn >= abs(det(Y)): continue
                b_ = coeff_bounds(Yn, F(2))
                if np.prod([2 * x + 1 for x in b_]) > 3 * 10 ** 5: continue      # too costly here: skip this t
                try: sv = exact_short_vectors(Yn, 2, 30)
                except (ValueError, ZeroDivisionError): continue
                if all(nn >= 2 for _, nn in sv):
                    ok = True; out[sid] = {'certified_not_local_min': True, 't': str(t), 'det_after': str(dn)}; break
            if ok: break
    if not ok: out[sid] = {'certified_not_local_min': False, 'lp': float(res.fun) if res.status == 0 else None}
    print(sid, s['p'], out[sid].get('certified_not_local_min'), flush=True)
out.update({str(k): {'certified_not_local_min': v, 'from': 'part1'} for k, v in done.items()})
json.dump(out, open(os.path.join(HERE, 'recert_n5.json'), 'w'), indent=1)
print('certified', sum(v['certified_not_local_min'] for v in out.values()), 'of', len(out))
