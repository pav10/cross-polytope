"""[Num] search: lowest det Lambda found for the reduced block problem (A) of a block stratum (floats, Nelder-Mead with
penalty, random restarts).  Search only; not a proof.  Usage: python3 probe_blocks.py RESTARTS SID [SID ...]"""
import sys, json
import numpy as np
from fractions import Fraction as F
from scipy.optimize import minimize
from blockbb import Problem
from n5common import load, T


def probe(sid, restarts=40, seed=1):
    s = load()[sid]
    P = Problem(5, s['G'], s['p'], T)
    Y = P.C / P.p; rhs = P.rhs / P.p
    sizes = [len(B) for B in P.Bs]; nv = sum(d * d for d in sizes)
    rng = np.random.default_rng(seed)
    def blocks_of(z):
        out, o = [], 0
        for d in sizes:
            V = z[o:o + d * d].reshape(d, d); o += d * d
            out.append(2 * V / np.abs(V).sum(1, keepdims=True))
        return out
    def val(z):
        Xs = blocks_of(z)
        lhs = 0; o = 0
        for X, d in zip(Xs, sizes):
            lhs = lhs + np.abs(Y[:, o:o + d] @ X).sum(1); o += d
        viol = np.maximum(rhs - lhs, 0).sum()
        det = 2 ** len(P.R) * np.prod([abs(np.linalg.det(X)) for X in Xs]) / P.p
        return det, viol
    best = 9.0
    for _ in range(restarts):
        z = rng.normal(size=nv)
        f = lambda z: val(z)[0] + 30 * val(z)[1]
        for _ in range(3):
            z = minimize(f, z, method='Nelder-Mead', options=dict(maxiter=8000, xatol=1e-10, fatol=1e-12)).x
        d, v = val(z)
        if v < 1e-9 and d < best:
            best = d
    return best


if __name__ == '__main__':
    k = int(sys.argv[1])
    for sid in map(int, sys.argv[2:]):
        print(sid, 'best det found %.5f' % probe(sid, k), 'T = %.5f' % float(T), flush=True)
