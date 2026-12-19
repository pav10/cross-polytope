"""Front B pilot: generic 12-parameter frame B&B for any stratum (float explorer, [Num])."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, itertools, time
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, _os.path.join(_REPO, 'scripts/mas/core15_17'))
sys.path.insert(0, _os.path.join(_REPO, 'src'))
from bbgen import Problem
STRATA = json.load(open(_os.path.join(_REPO, 'data/strata.json')))
ZETA = 0.52397639708186596553
DSTAR = 0.80822000090353537
def gamma_vectors(sid, bound, R=None):
    st = STRATA[sid]; p = st['p']; bound = Fr(bound)
    R = int(bound) + 1 if R is None else R
    out = set()
    for res in st['residues']:
        off = [Fr(r, p) for r in res]
        for z in itertools.product(range(-R, R + 1), repeat=4):
            c = tuple(o + k for o, k in zip(off, z)); n = sum(abs(t) for t in c)
            if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                out.add(max(c, tuple(-t for t in c)))
    return sorted(out, key=lambda c: (sum(abs(t) for t in c), c))
def problem(sid, Sigma, bound, TH, lo=None, hi=None, extra=None, vecs=None):
    """rows X_i = Sigma_i * (u_i1,u_i2,u_i3, 2-sum)."""
    nv = 12; E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4))
    for r in range(4):
        sc = Sigma[r]
        for k in range(3): E[r, k, 3*r + k] = sc[k]
        E[r, 3, 3*r:3*r+3] = -sc[3]; e0[r, 3] = 2*sc[3]
    A0 = []; b0 = []
    for r in range(4):
        row = np.zeros(nv); row[3*r:3*r+3] = 1; A0.append(row); b0.append(2)
    if extra:
        for a, b in extra: A0.append(a); b0.append(b)
    V = gamma_vectors(sid, bound) if vecs is None else vecs
    CV = [[float(t) for t in c] for c in V]
    lo = np.zeros(nv) if lo is None else lo; hi = np.full(nv, 2.) if hi is None else hi
    return Problem(E, e0, CV, A0, b0, lo, hi, TH), V
def zeta_frame11():
    """zeta's max-det frame in canonical stratum-11 coordinates (float) - found by matching Gamma."""
    z = ZETA
    M = np.array([[2-2*z, 2+z, -2-z, -2], [2*z-4, -2*z, 2, -2], [-2*z, -2*z, 2*z-4, 4-2*z], [2-2*z, 2+z, 2, 2+z]]) / 4
    Q = np.array([[0, 0, 1, 1], [1, 0, 0, 1], [1, 0, 1, 0], [1, 2, 1, 1]], float)
    X = Q @ M
    g = np.array([.5, .25, .25, .25])
    for perm in itertools.permutations(range(4)):
        for sg in itertools.product([1, -1], repeat=4):
            Xp = np.array([sg[i] * X[perm[i]] for i in range(4)])
            # lattice = Z^4 M ; need g Xp in lattice: coefficients (g Xp) M^-1 integral
            co = (g @ Xp) @ np.linalg.inv(M)
            if np.abs(co - np.round(co)).max() < 1e-9: return Xp, M
    raise RuntimeError
