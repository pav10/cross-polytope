"""[Num] probe of the reduced 3-dim problem of the 1+1+3 strata (two axis rows, one 3-block):
   minimise |det X3| over 3x3 X3 with rows of l1 norm 2 subject to ||y X3||_1 >= 2(1 - w(y)) for every lift y of every
   class of the block projection (w = exact min axis Lee weight over the fiber; integer y: w = 0).
   Floats only (search).  Usage: python3 probe113.py [restarts] [sid ...]"""
import sys, json, itertools
import numpy as np
from scipy.optimize import minimize
from fractions import Fraction as F
from n5common import load, shell, blocks, T

def reduced(sid):
    s = load()[sid]; p, G = s['p'], s['G']
    comps = blocks(shell(G, p, 2))
    R = [I[0] for I in comps if len(I) == 1]; B = [I for I in comps if len(I) > 1][0]
    w = {}
    for r in G:
        y = tuple(r[k] % p for k in B); v = sum(min(r[k] % p, p - r[k] % p) for k in R) / p
        w[y] = min(w.get(y, 9), v)
    Y, rhs = [], []
    for y, v in w.items():
        if v >= 1:
            continue
        for c in itertools.product(*[[x / p + k for k in (-2, -1, 0, 1)] for x in y]):
            c = np.array(c)
            if np.abs(c).sum() < 1e-12 or np.abs(c).sum() > 4.01:
                continue
            Y.append(c); rhs.append(2 * (1 - v))
    return p, len(R), np.array(Y), np.array(rhs)

def solve(sid, restarts=200, seed=0):
    p, nR, Y, rhs = reduced(sid)
    rng = np.random.default_rng(seed)
    def X_of(z):
        V = z.reshape(3, 3)
        return 2 * V / np.abs(V).sum(1, keepdims=True)
    def f(z):
        X = X_of(z)
        viol = np.maximum(rhs - np.abs(Y @ X).sum(1), 0).sum()
        return abs(np.linalg.det(X)) + 50 * viol
    best = (1e9, None)
    for _ in range(restarts):
        z0 = rng.normal(size=9)
        r = minimize(f, z0, method='Nelder-Mead', options=dict(maxiter=6000, xatol=1e-9, fatol=1e-11))
        r = minimize(f, r.x, method='Nelder-Mead', options=dict(maxiter=6000, xatol=1e-10, fatol=1e-12))
        X = X_of(r.x)
        viol = np.maximum(rhs - np.abs(Y @ X).sum(1), 0).max()
        if viol < 1e-7 and abs(np.linalg.det(X)) < best[0]:
            best = (abs(np.linalg.det(X)), X)
    need = float(p * T / 2 ** nR)
    return p, best[0], need, best[1]

if __name__ == '__main__':
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    sids = [int(a) for a in sys.argv[2:]]
    if not sids:
        R = json.load(open('r_blocks.json'))
        sids = [r['id'] for r in R if r['p'] >= 5 and not r['ex_u'] and r['pattern'] == [1, 1, 3]]
    for sid in sids:
        p, d, need, X = solve(sid, k)
        print(sid, p, 'min|detX3| ~ %.5f' % d, 'needed > %.5f' % need, 'ratio %.3f' % (d / need), flush=True)
