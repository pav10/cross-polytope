"""Stratum 15 core case (8 parameters): SOS (Lasserre) bounds vs the LP box bound of scripts/stratum15_bb.  [Num] only."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time, itertools
sys.path.insert(0, _os.path.join(_REPO, 'scripts/stratum15_bb'))
import numpy as np
from fractions import Fraction as Fr
import bbcert15 as bb
from sos import Mom, solve, multilinear_coeffs
TH = bb.TH
ROOT = {1: (np.zeros(8), np.array([1., 2, 2, 2, 2, 2, 2, 1])), -1: (np.array([-1., 0, 0, 0, 0, 0, 0, 0]), np.array([0., 2, 2, 2, 2, 2, 2, 1]))}
VSTAR = np.array([-2/5, 0, 1/5, 9/5, 3/5, 1, 1/5, 2/5])
MOM = {}
def mom(n, d):
    if (n, d) not in MOM: MOM[(n, d)] = Mom(n, d)
    return MOM[(n, d)]

def sos_bound(lo, hi, A, b, s, sg, d=2, products=False, tol=1e-7):
    """lower bound of sg*det over {A v <= b} cap [lo,hi]; returns (status, value)"""
    n = 8; M = mom(n, d); c = (lo + hi) / 2; W = (hi - lo) / 2
    f = multilinear_coeffs(M, lambda U: sg * bb.detX(bb.X_of(c[None] + U * W[None], s)))
    lins = []
    for j in range(n):
        e = np.zeros(n); e[j] = 1
        lins.append(M.lin(1, -e)); lins.append(M.lin(1, e))
    for i in range(len(b)):
        g0 = b[i] - A[i] @ c; g = -(A[i] * W); sc = max(abs(g0), np.abs(g).max(), 1e-12)
        if np.abs(g).max() < 1e-12:
            if g0 < -1e-9: return 'PrimalInfeasible', np.inf
            continue
        lins.append(M.lin(g0 / sc, g / sc))
    psd = [(g, d - 1) for g in lins]
    psd += [({0: 1.0, 2 * int(M.pw[j]): -1.0}, d - 1) for j in range(n)]
    nonneg = []
    if products:
        for i in range(len(lins)):
            for j in range(i, len(lins)):
                psd.append((Mom.mul(lins[i], lins[j]), d - 1))
    st, val, y = solve(M, f, psd=psd, nonneg=nonneg, tol=tol)
    return st, val

def cell_of(v, s):
    """sign pattern (9,4) of the coordinates of cX at v"""
    Lc, l0 = bb.LIN[s]; return np.sign(np.round(np.einsum('ckv,v->ck', Lc, v) + l0, 12))

def cell_polytope(sig, s, U=None):
    """A v <= b for: BASE, sign constraints sig[c,k]*L_ck >= 0 (sig != 0), norm constraints sum_k sig*L >= 2 - sum_free U"""
    Lc, l0 = bb.LIN[s]; A = [np.array(r, float) for r, _ in bb.BASE]; b = [float(q) for _, q in bb.BASE]
    for ci in range(9):
        row = np.zeros(8); const = 0.
        for k in range(4):
            sg = sig[ci, k]
            if sg != 0:
                row += sg * Lc[ci, k]; const += sg * l0[ci, k]
                if np.abs(Lc[ci, k]).max() > 0: A.append(-sg * Lc[ci, k]); b.append(sg * l0[ci, k])
            else: const += U[ci, k]
        A.append(-row); b.append(const - 2)
    return np.array(A), np.array(b)

if __name__ == '__main__':
    s = -1
    X = bb.X_of(VSTAR, s); print('X*=', X.tolist(), 'det', bb.detX(X), 'norms', np.abs(bb.CV @ X).sum(1))
    sig = cell_of(VSTAR, s); print('zeros in sign pattern at v*:', int((sig == 0).sum()))
    Lc, l0 = bb.LIN[s]
    const = (np.abs(Lc).max(2) == 0); print('identically-constant coordinates:', int(const.sum()))
    lo, hi = ROOT[s]
    # zero coordinates at v*: take both closed sides -> here choose +1 (and report)
    sgd = int(np.sign(bb.detX(X)))
    for fill in (1, -1):
        sg2 = np.where(sig == 0, fill, sig)
        A, b = cell_polytope(sg2, s)
        t = time.time(); st, val = sos_bound(lo, hi, A, b, s, sgd, d=2)
        print(f'cell of v* (zeros->{fill:+d}), order 2: {st} min(|det|) >= {val:.6f}  (X*: {3264/625:.6f}; TH {TH})  {time.time()-t:.1f}s', flush=True)
