"""Exact local second-order non-minimality check for first-order-stationary axis lattices (claim 6: n=4 strata 34,
36, 37, 38).  Search (float): eutaxy LP for a facet choice sigma -> support; K0 = {l_{q,sigma}(H)=0 on support};
random H in K0.  Decisive check (exact): phi_q(H) >= 0 for all minimal q, tr(Y^-1 H) = 0, tr((Y^-1 H)^2) > 0
=> det(Y+tH) = det Y (1 - t^2 tr(M^2)/2 + O(t^3)) and Y+tH admissible for small t: not a local minimum [P+C].
Usage: python3 v_axis_second.py n sid[,sid..]"""
import os, sys, json, itertools
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from v_axis_first import fdet, finv, sg, minimal_vectors, phi, gamma_basis, TH
import numpy as np, sympy as sp
from scipy.optimize import linprog
n = int(sys.argv[1]); strata = json.load(open(os.path.join(TH, f's{n}.json')))['strata']
rng = np.random.default_rng(3)
for sid in [int(x) for x in sys.argv[2].split(',')]:
    s = strata[sid]; p = s['p']; Y = [[2 * x for x in r] for r in gamma_basis(s['residues'], p, n)]
    S = minimal_vectors(Y); Vs = [[sum(F(q[i]) * Y[i][j] for i in range(n)) for j in range(n)] for q in S]
    Yi = finv(Y); Yif = np.array([[float(x) for x in r] for r in Yi]); g = Yif.T.ravel()
    done = False
    for trial in range(300):
        sig = [[sg(v) if v != 0 else int(rng.choice([1, -1])) for v in V] for V in Vs]
        L = np.array([[q[r] * sg_[c] for r in range(n) for c in range(n)] for q, sg_ in zip(S, sig)], float)
        res = linprog(np.zeros(len(S)), A_eq=L.T, b_eq=g, bounds=[(0, None)] * len(S), method='highs')
        if res.status != 0: continue
        # prefer a relative-interior point: maximise min over... just take support of the LP vertex
        sup = [k for k in range(len(S)) if res.x[k] > 1e-9]
        Ls = sp.Matrix([[S[k][r] * sig[k][c] for r in range(n) for c in range(n)] for k in sup])
        K0 = [[F(int(sp.fraction(x)[0]), int(sp.fraction(x)[1])) for x in v] for v in Ls.nullspace()]
        if not K0: continue
        Kf = np.array([[float(x) for x in v] for v in K0])
        for it in range(3000):
            a = rng.normal(size=len(K0)); Hf = (a @ Kf).reshape(n, n); M = Yif @ Hf
            if np.trace(M @ M) <= 1e-6 * np.sum(Hf * Hf): continue
            for den in (4, 16, 64, 1000):
                aq = [F(x).limit_denominator(den) for x in a]
                Hm = [[sum(aq[i] * K0[i][n * r + c] for i in range(len(K0))) for c in range(n)] for r in range(n)]
                Mq = [[sum(Yi[i][k] * Hm[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
                t1 = sum(Mq[i][i] for i in range(n)); t2 = sum(Mq[i][k] * Mq[k][i] for i in range(n) for k in range(n))
                if t1 == 0 and t2 > 0 and min(phi(q, V, Hm, n) for q, V in zip(S, Vs)) >= 0:
                    print(f'sid {sid} (p={p}, {len(S)} pairs): exact second-order descent: tr M = 0, tr M^2 = {t2}, '
                          f'min phi = {min(phi(q, V, Hm, n) for q, V in zip(S, Vs))}  -> not a local minimum [P+C]')
                    done = True; break
            if done: break
        if done: break
    if not done: print(f'sid {sid}: no exact second-order descent found')
