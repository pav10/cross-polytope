"""[Num] Fixed-list relaxation of a stratum: minimise |det X|/p over frames X (rows ||X_i||_1 = 2) subject to
||c X||_1 >= 2 for every c in L_r = {c in Gamma : ||c||_1 <= r} (frame coordinates).  Sequential LP with a trust
region and an exact-penalty merit (elastic slacks), multi-start.  Floats only: every value is an UPPER estimate of the
relaxation minimum (a feasible point was found); it is not a lower bound.  An exact rational witness of
feasibility (rows exactly 2, list constraints exactly >= 2) is produced by exact_witness() for the record.
"""
import sys, os, json, time
import numpy as np
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'src'))
from cp4.lp import solve
from common import points_upto


def make_list(G, p, n, r):
    pts = points_upto(G, p, n, r)
    C = [c for c in pts if sum(1 for x in c if x) > 1 or sum(abs(x) for x in c) != p]  # drop the frame rows e_i
    return np.array(C, dtype=np.int64)


def viol(X, C):
    N = np.abs(C @ X).sum(1)
    return np.maximum(0, 2 - N).sum(), N


def renorm(X):
    return X * (2 / np.abs(X).sum(1))[:, None]


def slp(X, C, rng, M=60.0, iters=400, delta=0.25, margin=0.0, ztol=1e-10, cutter=None, every=15, deadline=None):
    """C: float list (c = num/p).  Returns X, |det|, violation (and the final list if cutter is given).
    cutter(X) -> array of new list rows (adaptive admissibility cuts) or None if it cannot decide."""
    n = X.shape[0]; nc = np.abs(C).sum(1)
    X = renorm(X)
    rounds = 0
    def merit(X):
        v, _ = viol(X, C)
        return abs(np.linalg.det(X)) + M * v, v
    f, v = merit(X)
    it = 0
    while True:
        if deadline is not None and time.time() > deadline:
            break
        if it >= iters or delta < 1e-9:
            if cutter is None or rounds > 40:
                break
            new = cutter(X)
            rounds += 1
            if new is None or len(new) == 0:
                break
            C = np.vstack([C, new]); nc = np.abs(C).sum(1); f, v = merit(X); it = 0; delta = max(delta, 1e-3)
            continue
        if False:
            new = cutter(X)
            if new is not None and len(new):
                C = np.vstack([C, new]); nc = np.abs(C).sum(1); f, v = merit(X)
        it += 1
        V = C @ X; N = np.abs(V).sum(1)
        inc = np.nonzero(N - 2 <= n * delta * nc + 1e-9)[0]
        d = np.linalg.det(X)
        if abs(d) < 1e-12 or np.linalg.cond(X) > 1e12:
            if cutter is None:
                break                              # (near-)singular frame: degenerate, det -> 0
            return X, abs(d), np.inf, C            # adaptive run: cannot certify a singular frame
        g = (np.sign(d) * d * np.linalg.inv(X).T).ravel()
        m = len(inc)
        nv = 2 * n * n + m + n                     # H, u, s_c, s_row
        A = []; b = []
        for j, ci in enumerate(inc):
            sg = np.sign(V[ci]); z = np.abs(V[ci]) < ztol
            sg[z] = rng.choice([-1.0, 1.0], size=int(z.sum()))
            row = np.zeros(nv); row[:n * n] = -np.outer(C[ci], sg).ravel(); row[2 * n * n + j] = -1
            A.append(row); b.append(sg @ V[ci] - 2 - margin)
        for i in range(n):
            sg = np.sign(X[i]); z = np.abs(X[i]) < ztol
            sg[z] = rng.choice([-1.0, 1.0], size=int(z.sum()))
            row = np.zeros(nv); row[i * n:(i + 1) * n] = -sg; row[2 * n * n + m + i] = -1
            A.append(row); b.append(sg @ X[i] - 2)
            row = np.zeros(nv); row[n * n + i * n:n * n + (i + 1) * n] = 1; A.append(row); b.append(2.0)
            for k in range(n):
                row = np.zeros(nv); row[i * n + k] = 1; row[n * n + i * n + k] = -1; A.append(row); b.append(-X[i, k])
                row = np.zeros(nv); row[i * n + k] = -1; row[n * n + i * n + k] = -1; A.append(row); b.append(X[i, k])
        cvec = np.r_[g, np.zeros(n * n), M * np.ones(m + n)]
        bounds = [(-delta, delta)] * (n * n) + [(0, None)] * (n * n + m + n)
        ok, x, fun = solve(cvec, np.array(A), np.array(b), None, None, bounds)
        if not ok:
            delta /= 2
            continue
        H = x[:n * n].reshape(n, n)
        pred = g @ x[:n * n] + M * x[2 * n * n:].sum() - M * v
        if pred > -1e-13 * max(1.0, f):
            delta /= 2
            continue
        acc = False
        for t in (1.0, 0.5, 0.25):
            Xn = renorm(X + t * H)
            fn, vn = merit(Xn)
            if fn < f - 1e-14:
                if cutter is not None:
                    new = cutter(Xn)
                    if new is None:
                        continue                   # enumeration box too large (near-degenerate): reject
                    if len(new):
                        C = np.vstack([C, new]); nc = np.abs(C).sum(1); f, v = merit(X)
                        fn, vn = merit(Xn)
                        if fn >= f - 1e-14:
                            continue
                X, f, v = Xn, fn, vn; acc = True; break
        if acc:
            delta = min(delta * 1.6, 0.5)
        else:
            delta /= 3
    if cutter is not None:
        return X, abs(np.linalg.det(X)), v, C
    return X, abs(np.linalg.det(X)), v


def polish_margin(X, C, rng, eta=1e-9):
    """Push to a strictly feasible point (margin eta) with a few LP steps; for exact witnesses."""
    X2, d2, v2 = slp(X, C, rng, iters=60, delta=1e-5, margin=4 * eta)
    return X2


def exact_witness(X, Cint, p, den=10 ** 12):
    """Round X to rationals, renormalise rows exactly to l1 = 2, check ||cX||_1 >= 2 exactly for all c in the list.
    Returns (ok, |det X| exact Fraction, min norm)."""
    n = X.shape[0]
    Xq = [[F(int(round(x * den)), den) for x in row] for row in X]
    Xq = [[x * 2 / sum(abs(y) for y in row) for x in row] for row in Xq]
    mn = None
    for c in Cint:
        v = sum(abs(sum(F(int(c[i]), p) * Xq[i][k] for i in range(n))) for k in range(n))
        if mn is None or v < mn: mn = v
    import sympy
    d = abs(sympy.Matrix(Xq).det())
    return bool(mn >= 2), F(int(d.p), int(d.q)), mn


def starts(rng, n, K):
    out = []
    for k in range(K):
        mode = k % 3
        if mode == 0:
            X = 2 * np.eye(n) + rng.normal(0, 0.6 * rng.random() + 0.05, (n, n))
        elif mode == 1:
            P = np.zeros((n, n)); P[np.arange(n), rng.permutation(n)] = rng.choice([-1, 1], n)
            X = 2 * P + rng.normal(0, 0.8 * rng.random() + 0.05, (n, n))
        else:
            X = rng.normal(size=(n, n))
        out.append(renorm(X))
    return out


def run_stratum(G, p, n, radii, K, seed, tlim):
    rng = np.random.default_rng(seed)
    t0 = time.time(); res = {}
    lists = {r: make_list(G, p, n, r) for r in radii}
    prev = []
    for r in sorted(radii, reverse=True):          # largest list first; its minimisers seed the smaller lists
        C = lists[r].astype(float) / p
        S = [x for x in prev] + starts(rng, n, K if not prev else max(2, K // 3))
        vals = []; best = None
        for X0 in S:
            if time.time() - t0 > tlim: break
            X, d, v = slp(X0, C, rng, deadline=time.time() + 5)
            if v > 1e-9:
                X, d, v = slp(X, C, rng, M=600.0, deadline=time.time() + 3)
            if v <= 1e-9:
                vals.append(d / p)
                if best is None or d < best[1]:
                    best = (X, d)
        res[str(r)] = {'best': (best[1] / p) if best else None, 'nfeas': len(vals), 'nstarts': len(S),
                       'vals': sorted(round(x, 6) for x in vals), 'X': best[0].tolist() if best else None,
                       'size': int(len(C))}
        prev = [best[0]] if best else []
        # add the 2 best distinct minimisers as seeds for the smaller list
    res['secs'] = round(time.time() - t0, 1)
    return res


# ---------------- adaptive (full admissibility) version ----------------
NUM = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'small_index', 'numerics')
sys.path.insert(0, NUM)
from sidescent import lll, short, gamma_basis


def make_cutter(Bm, p, cap=5e4):
    """Bm: basis of Gamma (frame coordinates).  Returns cutter(X): the c in Gamma (float, = num/p) with
    ||cX||_1 < 2 + 1e-9 that are not frame rows; None if the enumeration box is too large."""
    def cutter(X):
        Y = Bm @ X
        try:
            Yr = lll(Y)
        except Exception:
            return None
        r = short(Yr, 2.0 - 1e-9, cap=cap)
        if r is None:
            return None
        Q, N = r
        if len(Q) == 0:
            return np.zeros((0, X.shape[0]))
        V = Q @ Yr
        Cn = np.rint(V @ np.linalg.inv(X) * p) / p
        keep = [i for i in range(len(Cn)) if not (np.count_nonzero(np.abs(Cn[i]) > 1e-12) == 1 and abs(np.abs(Cn[i]).sum() - 1) < 1e-9)]
        return Cn[keep]
    return cutter


def adaptive_min(G, p, n, X0s, rng, C0):
    """Full-admissibility descent: start from the fixed list C0 (float rows) and add every violated lattice vector.
    Returns list of (|det|/p, X, admissible_float) per start."""
    Bm = gamma_basis(G, p, n)
    cut = make_cutter(Bm, p)
    out = []
    for X0 in X0s:
        X, d, v, C = slp(X0, C0, rng, cutter=cut, deadline=time.time() + 6)
        if not np.isfinite(v):
            out.append((None, X, False)); continue
        if v > 1e-9:
            X, d, v, C = slp(X, C, rng, M=600.0, cutter=cut, deadline=time.time() + 3)
        fin = cut(X) if np.isfinite(v) else None
        adm = fin is not None and len(fin) == 0 and v <= 1e-9
        out.append((d / p if adm else None, X, adm))
    return out
