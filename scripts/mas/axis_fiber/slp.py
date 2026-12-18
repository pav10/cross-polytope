"""[Num] Sequential LP (inner, conservative linearisation) to minimise |det X| over a frame family.
Generic: X = X0 + sum v_j E_j (E_j given by mask), linear equalities/inequalities on v, constraints ||cX||_1 >= 2
for c in a list (linearised with the current signs: sum s_k (cX)_k >= 2 is an inner approximation)."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
sys.path.insert(0, _os.path.join(_ROOT, 'src'))
from cp4.lattice import fast_lambda1


def gamma_vectors(gens, bound, drop_units=True):
    """c in Z^4 + sum Z g with 0 < ||c||_1 <= bound, mod +-."""
    gens = [tuple(Fr(x) for x in g) for g in gens]
    # residues
    res = {(Fr(0),) * 4}
    changed = True
    while changed:
        changed = False
        for r in list(res):
            for g in gens:
                s = tuple((a + b) - ((a + b).numerator // (a + b).denominator) for a, b in zip(r, g))
                if s not in res:
                    res.add(s); changed = True
    R = int(bound) + 1
    out = set()
    for off in res:
        for z in itertools.product(range(-R - 1, R + 2), repeat=4):
            c = tuple(o + k for o, k in zip(off, z))
            n = sum(abs(x) for x in c)
            if 0 < n <= bound:
                if drop_units and sorted(map(abs, c)) == [0, 0, 0, 1]:
                    continue
                out.add(max(c, tuple(-x for x in c)))
    return sorted(out, key=lambda c: (sum(abs(x) for x in c), c)), res


def basis_of(res):
    """A basis (rows) of Gamma (numpy float) from residues: HNF via brute force using sympy."""
    import sympy as sp
    rows = [list(r) for r in res] + [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    den = 1
    for r in rows:
        for x in r:
            den = den * Fr(x).denominator // np.gcd(den, Fr(x).denominator)
    M = sp.Matrix([[int(Fr(x) * den) for x in r] for r in rows])
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(M.T).T  # columns style; fallback below
    return None


class Family:
    def __init__(self, X0, masks, Aeq=None, beq=None, lb=None, ub=None):
        self.X0 = np.array(X0, float); self.E = [np.array(m, float) for m in masks]
        self.n = len(masks); self.Aeq = Aeq; self.beq = beq
        self.lb = lb if lb is not None else [None] * self.n; self.ub = ub if ub is not None else [None] * self.n

    def X(self, v):
        return self.X0 + sum(vi * Ei for vi, Ei in zip(v, self.E))


def slp(fam, C, v0, iters=600, tr=0.2, W=20.0, verbose=False):
    C = np.array(C, float)
    v = np.array(v0, float)
    X = fam.X(v)
    sg = np.sign(np.linalg.det(X)) or 1.0
    m = len(C)
    def merit(v):
        X = fam.X(v)
        return sg * np.linalg.det(X) + W * np.maximum(0, 2 - np.abs(C @ X).sum(axis=1)).sum()
    cur = merit(v)
    for it in range(iters):
        X = fam.X(v); dX = np.linalg.det(X)
        cof = np.linalg.inv(X).T * dX * sg
        g = np.array([(cof * Ej).sum() for Ej in fam.E])
        V = C @ X
        S = np.sign(V)
        A = np.stack([((C @ Ej) * S).sum(axis=1) for Ej in fam.E], axis=1)
        b0 = ((C @ fam.X0) * S).sum(axis=1)
        # -A v - s <= b0 - 2
        Aub = np.hstack([-A, -np.eye(m)]); bub = b0 - 2
        bounds = []
        for j in range(fam.n):
            lo, hi = v[j] - tr, v[j] + tr
            if fam.lb[j] is not None: lo = max(lo, fam.lb[j])
            if fam.ub[j] is not None: hi = min(hi, fam.ub[j])
            bounds.append((lo, hi))
        bounds += [(0, None)] * m
        Aeq = None if fam.Aeq is None else np.hstack([fam.Aeq, np.zeros((len(fam.Aeq), m))])
        r = linprog(np.concatenate([g, W * np.ones(m)]), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=fam.beq,
                    bounds=bounds, method='highs')
        if r.status != 0:
            tr *= 0.5
            if tr < 1e-11: break
            continue
        vn = r.x[:fam.n]
        new = merit(vn)
        if new < cur - 1e-14:
            v, cur = vn, new
            tr = min(tr * 1.5, 0.3)
        else:
            tr *= 0.5
            if tr < 1e-11:
                break
    X = fam.X(v)
    viol = np.maximum(0, 2 - np.abs(C @ X).sum(axis=1)).max()
    return v, sg * np.linalg.det(X), viol
