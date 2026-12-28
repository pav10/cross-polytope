"""Generic second-order descent search + exact certificate for a first-order stationary admissible lattice.

For a random facet choice sigma: float LP for KKT multipliers mu >= 0 of g = sum mu_q l_{q,sigma} maximising the
support; K0 = {H : l_{q,sigma}(H) = 0 for mu_q > 0}; sample H in K0 with phi_q(H) > 0 for all other contacts
(phi = first-order norm change, exact convex piecewise-linear), maximise tr((Y^{-1}H)^2)/|H|^2.  If > 0 and
g(H) = 0, det decreases to second order.  Certificate EXACT: rational H, Y + tH admissible
(cp4.lattice.exact_short_vectors) and |det| < |det Y| -> Lambda is not a local minimum [P+C].
Usage: python3 second_order.py n sid [tries]   (axis lattice 2*Gamma_sid of sN.json)
"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from vertex_cert import sgn
from cp4.exact import det, vecmat, inv
from cp4.lattice import exact_short_vectors


def search(Y, S, tries=30, samples=20000, seed=0, verbose=True):
    n = len(Y); V = [vecmat(q, Y) for q in S]
    Yf = np.array([[float(x) for x in r] for r in Y]); Yi = np.linalg.inv(Yf)
    g = Yi.T.ravel()                      # d log|det| = tr(Y^{-1} H)
    rng = np.random.default_rng(seed); d0 = abs(det(Y))
    Sf = [np.array(q, float) for q in S]
    def phi(H, k):
        w = Sf[k] @ H; v = V[k]
        return sum(sgn(v[j]) * w[j] if v[j] != 0 else abs(w[j]) for j in range(n))
    for tr in range(tries):
        sig = [[sgn(x) if x != 0 else int(rng.choice((1, -1))) for x in v] for v in V]
        L = np.array([[S[k][r] * sig[k][c] for r in range(n) for c in range(n)] for k in range(len(S))], float)
        # max t s.t. L^T mu = g, mu >= t (t <= 1): support of a relative-interior multiplier
        m = len(S)
        res = linprog(np.r_[np.zeros(m), -1], A_eq=np.c_[L.T, np.zeros(n * n)], b_eq=g,
                      A_ub=np.c_[-np.eye(m), np.ones(m)], b_ub=np.zeros(m),
                      bounds=[(0, None)] * m + [(None, 1)], method='highs')
        if res.status != 0:
            if verbose: print('try', tr, 'KKT infeasible for this choice (first-order descent exists)')
            continue
        # support: those mu that can be positive (iterate: maximise each)
        mu = res.x[:m]; pos = set(np.nonzero(mu > 1e-9)[0])
        for k in range(m):
            if k in pos: continue
            r2 = linprog(-np.eye(m)[k], A_eq=L.T, b_eq=g, bounds=[(0, None)] * m, method='highs')
            if r2.status == 0 and r2.x[k] > 1e-9: pos.add(k)
        A = L[sorted(pos)]
        _, sv, Vt = np.linalg.svd(A); K = Vt[np.sum(sv > 1e-9):]
        others = [k for k in range(m) if k not in pos]
        best = (0, None)
        for it in range(samples):
            H = (rng.normal(size=len(K)) @ K).reshape(n, n)
            if all(phi(H, k) > 1e-3 * np.abs(H).max() for k in others):
                M = Yi @ H; val = np.trace(M @ M) / np.sum(H * H)
                if val > best[0]: best = (val, H)
        if verbose: print('try', tr, '|support|', len(pos), 'dim K0', len(K), 'max tr(A^2)/|H|^2', best[0], flush=True)
        if best[1] is None: continue
        H = best[1]
        for den in (50, 200, 1000):
            Hq = [[F(x).limit_denominator(den) for x in r] for r in H]
            for e in range(2, 14):
                t = F(1, 2 ** e)
                Yn = [[Y[i][j] + t * Hq[i][j] for j in range(n)] for i in range(n)]
                dn = abs(det(Yn))
                if dn == 0 or dn >= d0: continue
                try:
                    sv2 = exact_short_vectors(Yn, 2, 24)
                except (ValueError, ZeroDivisionError):
                    continue
                if all(nn >= 2 for _, nn in sv2):
                    return {'certified_not_local_min': True, 't': str(t), 'det_before': str(d0),
                            'det_after': str(dn), 'det_after_float': float(dn),
                            'H': [[str(x) for x in r] for r in Hq]}
    return {'certified_not_local_min': False}


if __name__ == '__main__':
    from axis_test import gamma_basis
    n = int(sys.argv[1]); sid = int(sys.argv[2]); tries = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    s = json.load(open(os.path.join(HERE, f's{n}.json')))['strata'][sid]
    Y = [[2 * x for x in r] for r in gamma_basis(s['residues'], s['p'], n)]
    sv = exact_short_vectors(Y, 2, 16); S = [list(q) for q, nn in sv if nn == 2]
    r = search(Y, S, tries)
    r.update({'n': n, 'sid': sid, 'p': s['p'], 'pairs': len(S)})
    print(json.dumps(r))
