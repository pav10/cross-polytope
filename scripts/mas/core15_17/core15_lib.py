"""Stratum 15 core case (|S4|=2): x on I={1,2}, p=P4 on J={3,4}; a=P2, b=P3 >=0 sum 2. [Num] explorer."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, _os.path.join(_ROOT, 'src'))
G3, G2 = (Fr(0), Fr(1, 3), Fr(1, 3), Fr(1, 3)), (Fr(1, 2), Fr(0), Fr(0), Fr(1, 2))

def frac(x): return x - (x.numerator // x.denominator)
def residues(): return {tuple(frac(a*u+b*v) for u, v in zip(G3, G2)) for a in range(3) for b in range(2)}
def vectors(bound, R=3):
    out = set()
    for off in residues():
        for z in itertools.product(range(-R, R+1), repeat=4):
            c = tuple(o+k for o, k in zip(off, z)); n = sum(abs(t) for t in c)
            if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                out.add(max(c, tuple(-t for t in c)))
    return sorted(out, key=lambda c: (sum(abs(t) for t in c), c))

VEC = vectors(Fr(2))
C = np.array([[float(t) for t in c] for c in VEC])

def xgrid(n):
    u = np.linspace(-2, 2, 2*n+1)
    return np.concatenate([np.stack([u, 2-abs(u)], 1), np.stack([u, -(2-abs(u))], 1)[1:-1]])

def evaluate(a, b, X, Pp, Cm=C):
    """a,b: 4-vectors. X: (nx,2) x-values; Pp: (np,2) p-values on J. returns det matrix (nx,np) and feasibility mask"""
    a = np.asarray(a, float); b = np.asarray(b, float)
    W = Cm[:, 1:2]*a + Cm[:, 2:3]*b           # (nc,4)
    F = np.abs(Cm[None, :, 0:1]*X[:, None, :] + W[None, :, :2]).sum(2)   # (nx,nc)
    G = np.abs(Cm[None, :, 3:4]*Pp[:, None, :] + W[None, :, 2:]).sum(2)  # (np,nc)
    ok = np.ones((len(X), len(Pp)), bool)
    for c in range(len(Cm)):
        ok &= (F[:, c][:, None] + G[:, c][None, :]) >= 2 - 1e-9
    wa = X[:, 0]*a[1] - X[:, 1]*a[0]; wb = X[:, 0]*b[1] - X[:, 1]*b[0]
    pa = a[2]*Pp[:, 1] - a[3]*Pp[:, 0]; pb = b[2]*Pp[:, 1] - b[3]*Pp[:, 0]
    D = wa[:, None]*pb[None, :] - wb[:, None]*pa[None, :]
    return D, ok

def fullX(x, a, b, p):
    return np.array([[x[0], x[1], 0, 0], list(a), list(b), [0, 0, p[0], p[1]]], float)
