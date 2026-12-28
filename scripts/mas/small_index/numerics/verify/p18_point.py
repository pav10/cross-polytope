"""Independent exact analysis of the n=4 det-8/9, p=18 end point (r4_s14.jsonl, seed 314, k 150).
Y rounded to thirds exactly. Checks lambda_1, contacts, zero coordinates; for each of the 2^z linear pieces P_u
(each P_u is, near Y*, a polyhedral subset of the admissible set): first-order descent inside P_u?
  - B_u nonsingular: lambda = B_u^{-T} g; a negative entry gives a descent direction in P_u.
  - B_u singular: g not orthogonal to ker B_u gives a descent direction (d or -d).
A first-order descent direction in some piece proves Y* is NOT a local minimum [P+C]."""
import json, itertools, math
import numpy as np, sympy as sp
from fractions import Fraction as F
d = [json.loads(l) for l in open('../results/r4_s14.jsonl') if json.loads(l).get('p') == 18][0]
n = 4
Y = sp.Matrix(n, n, lambda i, j: sp.Rational(round(d['Y'][i][j] * 3), 3))
print('Y*3 =', (3 * Y).tolist(), ' det =', Y.det())
Yi = Y.inv(); R = 2
bnd = [int(math.floor(R * max(abs(Yi[j, i]) for j in range(n)))) for i in range(n)]
Yn = np.array(3 * Y, dtype=np.int64)
grid = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
N = np.abs(grid @ Yn).sum(1)
m = np.abs(grid).sum(1) > 0
print('bounds', bnd, ' min 3||qY||_1 =', N[m].min(), ' (6 means lambda_1 = 2)')
mins = [tuple(int(x) for x in q) for q, x in zip(grid[m], N[m]) if x == 6 and next(c for c in q if c) > 0]
print('minimal pairs', len(mins), ' equals stored contacts:', set(mins) == set(map(tuple, d['contacts'])))
V = [[sum(q[r] * Yn[r][j] for r in range(n)) for j in range(n)] for q in mins]
zl = [(k, j) for k in range(len(mins)) for j in range(n) if V[k][j] == 0]
print('zero coordinates', len(zl), ' per contact', [sum(1 for (k, j) in zl if k == kk) for kk in range(len(mins))])
G = (Y.det() * Yi.T); sg = 1 if Y.det() > 0 else -1
g = np.array([float(sg * G[i, j]) for i in range(n) for j in range(n)])
gq = sp.Matrix([[sg * G[i, j] for i in range(n) for j in range(n)]])
# fractions for exactness via sympy per piece is slow (65536); use exact integer arithmetic with sympy only when needed
base = np.array([[np.sign(V[k][j]) for j in range(n)] for k in range(len(mins))])

stats = {'nonsing_neg': 0, 'nonsing_zero': 0, 'nonsing_pos': 0, 'sing_descent': 0, 'sing_orth': 0}
cands = []
for u in itertools.product((1, -1), repeat=len(zl)):
    S = base.copy()
    for (k, j), uu in zip(zl, u): S[k, j] = uu
    B = np.array([[mins[k][i] * S[k, j] for i in range(n) for j in range(n)] for k in range(len(mins))], float)
    sv = np.linalg.svd(B, compute_uv=False)
    if sv[-1] > 1e-9:
        lam = np.linalg.solve(B.T, g); mn = lam.min()
        key = 'nonsing_neg' if mn < -1e-9 else 'nonsing_zero' if mn < 1e-9 else 'nonsing_pos'
        stats[key] += 1
        if key == 'nonsing_neg': cands.append(u)
    else:
        _, s_, Vt = np.linalg.svd(B); K = Vt[s_.size - (s_ < 1e-9).sum():] if False else Vt[(np.r_[s_, np.zeros(16 - s_.size)] < 1e-9)]
        if np.abs(K @ g).max() > 1e-9: stats['sing_descent'] += 1; cands.append(u)
        else: stats['sing_orth'] += 1
print('[float scan]', stats, flush=True)
# exact confirmation of the first few candidates
for u in cands[:3]:
    S = base.copy()
    for (k, j), uu in zip(zl, u): S[k, j] = uu
    B = sp.Matrix([[int(mins[k][i] * S[k, j]) for i in range(n) for j in range(n)] for k in range(len(mins))])
    if B.det() != 0:
        lam = B.T.LUsolve(gq.T); print('exact piece', u, 'nonsingular, min multiplier', min(lam))
    else:
        K = B.nullspace(); print('exact piece', u, 'singular, max |g.k|', max(abs((gq * k)[0]) for k in K))
if not cands: print('no first-order descent piece: consistent with degenerate (second-order) behaviour')
