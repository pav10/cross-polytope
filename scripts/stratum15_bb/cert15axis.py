"""Certified stratum-15 axis cases.  usage: cert15axis.py x1|x4 PATTERN build|check|cover [part nparts]"""
import sys, pickle, time
import numpy as np
from fractions import Fraction as Fr
import bb15axis
from bbcertgen import Cert
from core15_lib import vectors
case, pat, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]
P, nc = bb15axis.problem(case, '2', 4.86, pat)
CVF = [c for c in vectors(Fr(2)) if not (c[0] == 0 and abs(sum(c[1:])) >= 1)]
assert np.allclose(np.array([[float(t) for t in c] for c in CVF]), P.CV)
Ei = P.E.astype(int); assert (Ei == P.E).all()
e0F = [[Fr(int(z)) for z in r] for r in P.e0]; assert (np.array(e0F, float) == P.e0).all()
A0F = [[Fr(int(z)) for z in r] for r in P.A0]; assert (np.array(A0F, float) == P.A0).all()
b0F = [Fr(int(z)) for z in P.b0]
C = Cert(P, Ei, e0F, CVF, A0F, b0F, [Fr(int(z)) for z in P.lo0], [Fr(int(z)) for z in P.hi0], Fr(486, 100))
fn = f'cert15{case}_{pat}.pkl'
if mode == 'build':
    L = C.build(1500)
    if L is not None: pickle.dump(L, open(fn, 'wb'))
elif mode == 'check':
    L = pickle.load(open(fn, 'rb')); part, np_ = int(sys.argv[4]), int(sys.argv[5]); bad = []; t0 = time.time(); cnt = {}
    for i, (lo, hi, ce) in enumerate(L):
        if i % np_ != part: continue
        cnt[ce[0]] = cnt.get(ce[0], 0) + 1
        if not C.check(lo, hi, ce): bad.append(i)
    print('CHECKED', case, pat, part, cnt, 'failed', len(bad), bad[:10], f'{time.time()-t0:.0f}s', flush=True)
else:
    L = pickle.load(open(fn, 'rb')); print('COVER', case, pat, C.cover(L), len(L))
