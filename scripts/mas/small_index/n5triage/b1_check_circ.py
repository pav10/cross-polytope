"""Known-answer test for the generic B1 in n = 5: the circulant's own face datum (stratum-7 coordinates) survives
every prefix LP and ends in a determined (dim-0) leaf, and its X is recovered.  Exact X; float LPs (search)."""
import sys, json, importlib.util
from fractions import Fraction as F
import numpy as np
from common5 import HERE, N
from b1_n import B1
sys.argv = ['run5.py', '7']
spec = importlib.util.spec_from_file_location('run5mod', HERE + '/run5.py'); m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
T5 = json.load(open(HERE + '/triage5.json'))
Qall = T5['circ_Q']; f = [f for f, sid in T5['circ_frames'] if sid == 7][0]
S = m.to_stratum_coords([Qall[j] for j in f], Qall)
c0 = (-1, -4, 4, 5, 6); Y = [[F(c0[(j - i) % 5]) for j in range(5)] for i in range(5)]
amb = [[sum(F(q[k]) * Y[k][j] for k in range(5)) / 10 for j in range(5)] for q in Qall]   # lambda_1 = 2
# raw (unsigned-canonical) stratum coordinates, same order as Qall
p = 3
X = [None] * 5
for c, v in zip(S, amb):
    pass
# recover X from the contacts: solve C X = V (exact) using the canonical-signed contacts and matching signs
Craw = []
for c, v, q in zip(S, amb, Qall):
    Craw.append((c, v))
# sign of each canonical contact relative to the ambient vector: try both, solve with the 5 frame-like ones
idx = [k for k, (c, v) in enumerate(Craw) if sorted(map(abs, c)) == [0, 0, 0, 0, p]]
assert len(idx) == 5
from itertools import product as _prod
base = {}
for k in idx:
    c, v = Craw[k]; i = [j for j in range(5) if c[j]][0]; base[i] = v
for sg in _prod((1, -1), repeat=5):
    X = [[sg[i] * x for x in base[i]] for i in range(5)]
    ok = True
    for c, v in Craw:
        w = [sum(F(c[i], p) * X[i][j] for i in range(5)) for j in range(5)]
        if w != v and w != [-x for x in v]:
            ok = False; break
    if ok:
        break
print('X recovered exactly, every contact c satisfies cX = ±v:', ok)
print('every contact has l1 norm 2 and no zero coordinate:', all(sum(abs(x) for x in v) == 2 and all(x != 0 for x in v) for _, v in Craw))
b = B1(N, S, p)
Xf = np.array([[float(x) for x in r] for r in X])
eqs, st, ns = [], [], []
order = b.C
feas = True
for k, c in enumerate(b.C):
    w = c @ Xf
    s = tuple(int(np.sign(x)) for x in w)
    if k < 5:
        e, a, bb = b.rows_face(k, s)
    else:
        e, a, bb = b.rows_facet(k, s)
    eqs += e; st += a; ns += bb
    if b.rank(eqs) == 25:
        print(f'determined after {k+1} contacts')
        break
    x = b.lp(eqs, st, ns, range(k + 1, len(b.C)))
    if x is None:
        feas = False; print('LP infeasible at contact', k); break
print('all prefix LPs feasible along the circulant datum:', feas)
node = (k + 1, [], eqs, st, ns)
print('children() at the determined node:', b.children(node)[0])
