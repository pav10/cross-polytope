"""Box B&B, mass parametrisation (box domain).  v = (t, al, ua, wa, be, ub, wb, p3)
x = (2 - s t, t); a = (al ua, al(1-ua), (2-al) wa, (2-al)(1-wa)); b likewise; p = (p3, 2-p3) on J.
det is multilinear in v -> exact range at vertices. Constraint c pruned if sum_k max_vert |(cX)_k| < 2 (valid upper bound)."""
import sys, time, itertools
import numpy as np
from milpsub import NAMED
TH = 4.86
CV = np.array([[float(t) for t in c] for c in NAMED.values()])
VERT = np.array(list(itertools.product([0, 1], repeat=8)), float)
def frames(P, s):
    t, al, ua, wa, be, ub, wb, p3 = np.moveaxis(P, -1, 0)
    z = np.zeros_like(t)
    x = np.stack([2 - s*t, t, z, z], -1)
    a = np.stack([al*ua, al*(1-ua), (2-al)*wa, (2-al)*(1-wa)], -1)
    b = np.stack([be*ub, be*(1-ub), (2-be)*wb, (2-be)*(1-wb)], -1)
    p = np.stack([z, z, p3, 2 - p3], -1)
    return np.stack([x, a, b, p], -2)
def detX(X):
    x, a, b, p = X[..., 0, :], X[..., 1, :], X[..., 2, :], X[..., 3, :]
    om = lambda r: x[..., 0]*r[..., 1] - x[..., 1]*r[..., 0]
    pi = lambda r: r[..., 2]*p[..., 3] - r[..., 3]*p[..., 2]
    return om(b)*pi(a) - om(a)*pi(b)
def process(lo, hi, s):
    B = len(lo); st = np.zeros(B, int)
    st[lo[:, 1] > hi[:, 4]] = 3
    P = lo[:, None, :] + VERT[None] * (hi - lo)[:, None, :]
    X = frames(P, s)
    Z = np.abs(np.einsum('ci,bvik->bvck', CV, X))          # B,256,9,4
    U = Z.max(1).sum(-1)                                    # B,9
    st[(st == 0) & (U < 2 - 1e-12).any(1)] = 1
    D = detX(X)
    st[(st == 0) & ((D.min(1) > TH) | (D.max(1) < -TH))] = 2
    return st
ROOT = {1: (np.array([0, 0, 0, 0, 0, 0, 0, 0.]), np.array([1, 2, 1, 1, 2, 1, 1, 1.])),
        -1: (np.array([-1, 0, 0, 0, 0, 0, 0, 0.]), np.array([0, 2, 1, 1, 2, 1, 1, 1.]))}
