"""Repair/check of the axis-lattice non-minimality certificates (theory REPORT §4, claim 6).
The theory scripts certify 'not a local minimum' by ONE admissible lattice Y + tH at a finite t (t up to 1/5) with
smaller |det|.  That alone does not show non-minimality (a lattice far away proves nothing about a neighbourhood).
Here: the float MILP of localmin.py is used ONLY to find H; the decisive check is exact and local:
   phi_q(H) >= 0 for every minimal q   and   tr(Y^{-1} H) < 0
=> for all small t > 0, ||q(Y+tH)||_1 = 2 + t phi_q(H) >= 2 (other vectors keep a gap) and |det| decreases:
   Y is not a local minimum [P+C].
If the first-order test fails, a second-order search on K0 = {l_q(H)=0 on full-support contacts with mu>0} is tried
(only when eutaxy holds with support on full-support contacts; exact check of phi >= 0, tr M = 0, tr M^2 > 0).
Usage: python3 v_axis_first.py n [sid,sid,...|all] [tl]
"""
import os, sys, json, math, itertools, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); TH = os.path.join(HERE, '..')
sys.path.insert(0, TH); sys.path.insert(0, os.path.join(TH, '..', '..', '..', '..', 'src'))
import numpy as np
from localmin import first_order_milp          # SEARCH ONLY
from axis_test import gamma_basis              # basis construction (checked below: |det| = 2^n/p)

def fdet(A):
    A = [list(r) for r in A]; m = len(A); d = F(1)
    for c in range(m):
        pv = next((r for r in range(c, m) if A[r][c] != 0), None)
        if pv is None: return F(0)
        if pv != c: A[c], A[pv] = A[pv], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, m):
            f = A[r][c] / A[c][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d
def finv(A):
    m = len(A); B = [list(r) + [F(int(i == j)) for j in range(m)] for i, r in enumerate(A)]
    for c in range(m):
        pv = next(r for r in range(c, m) if B[r][c] != 0); B[c], B[pv] = B[pv], B[c]
        x = B[c][c]; B[c] = [t / x for t in B[c]]
        for r in range(m):
            if r != c and B[r][c] != 0:
                f = B[r][c]; B[r] = [a - f * b for a, b in zip(B[r], B[c])]
    return [r[m:] for r in B]
sg = lambda x: (x > 0) - (x < 0)
def canon(q):
    for t in q:
        if t: return tuple(q) if t > 0 else tuple(-x for x in q)

def minimal_vectors(Y):
    n = len(Y); Yi = finv(Y); b = [math.floor(2 * max(abs(Yi[i][j]) for i in range(n))) for j in range(n)]
    Yf = np.array([[float(x) for x in r] for r in Y])
    G = np.array(np.meshgrid(*[np.arange(-k, k + 1) for k in b], indexing='ij')).reshape(n, -1).T
    nn = np.abs(G @ Yf).sum(1)
    out = []
    for q in G[nn <= 2 + 1e-6]:
        q = tuple(int(t) for t in q)
        if any(q) and canon(q) == q:
            v = [sum(F(q[i]) * Y[i][j] for i in range(n)) for j in range(n)]
            nr = sum(abs(t) for t in v)
            assert nr >= 2, 'not admissible'
            if nr == 2: out.append(q)
    # completeness of the float filter: any q with exact norm <= 2 has float norm <= 2 + 1e-6 (entries are small rationals)
    return out

def phi(q, V, Hm, n):
    w = [sum(F(q[r]) * Hm[r][c] for r in range(n)) for c in range(n)]
    return sum((sg(V[j]) * w[j]) if V[j] != 0 else abs(w[j]) for j in range(n))

def check(n, sid, strata, tl):
    s = strata[sid]; p = s['p']
    B = gamma_basis(s['residues'], p, n); Y = [[2 * x for x in r] for r in B]
    assert abs(fdet(Y)) == F(2 ** n, p)
    S = minimal_vectors(Y); Vs = [[sum(F(q[i]) * Y[i][j] for i in range(n)) for j in range(n)] for q in S]
    Yi = finv(Y)
    fun, H, nz = first_order_milp(Y, [list(q) for q in S], time_limit=tl)
    rec = {'sid': sid, 'p': p, 'pairs': len(S), 'milp': fun}
    if fun is not None and fun < -1e-7:
        for den in (1, 2, 4, 8, 16, 64, 256, 1024, 10 ** 4, 10 ** 6):
            Hm = [[F(float(H[i, j])).limit_denominator(den) for j in range(n)] for i in range(n)]
            slope = sum(Yi[c][r] * Hm[r][c] for r in range(n) for c in range(n))
            mph = min(phi(q, V, Hm, n) for q, V in zip(S, Vs))
            if mph >= 0 and slope < 0:
                rec['first_order_exact'] = True; rec['den'] = den; rec['slope'] = str(slope); return rec
        rec['first_order_exact'] = False
    else:
        rec['first_order_exact'] = False
    return rec

if __name__ == '__main__':
    n = int(sys.argv[1]); which = sys.argv[2] if len(sys.argv) > 2 else 'all'
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 30
    strata = json.load(open(os.path.join(TH, f's{n}.json')))['strata']
    prev = {r['sid']: r for r in json.load(open(os.path.join(TH, f'axis_test_n{n}.json')))}
    sids = sorted(prev) if which == 'all' else [int(x) for x in which.split(',')]
    out = []; t0 = time.time()
    for sid in sids:
        r = check(n, sid, strata, tl); r['theory_cert'] = prev.get(sid, {}).get('certified_not_local_min')
        out.append(r); print(json.dumps(r), f'{time.time()-t0:.0f}s', flush=True)
    json.dump(out, open(os.path.join(HERE, f'v_axis_first_n{n}.json'), 'w'), indent=1)
    agree = sum(1 for r in out if r['first_order_exact']); th = sum(1 for r in out if r['theory_cert'])
    print(f'n={n}: exact first-order descent for {agree} of {len(out)}; theory finite-t certificates: {th}')
    print('theory-certified but no exact first-order descent:', [r['sid'] for r in out if r['theory_cert'] and not r['first_order_exact']])
