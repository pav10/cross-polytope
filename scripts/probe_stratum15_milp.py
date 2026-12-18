"""[Num] Stratum 15, relaxed, with an exact inner minimum over X_1 (docs/STRATUM15.md §4c).

Relabelled frame coordinates: Gamma = Z^4 + Z(0,1/3,1/3,1/3) + Z(1/2,0,0,1/2); rows P_2, P_3, P_4 >= 0 with sum 2.
For fixed facet rows P, g(P) = min |det X| over x = X_1 with ||x||_1 = 2 and ||cX||_1 >= 2 for every c in the
chosen vector set with c_1 != 0 (a MILP: sign binaries for x and one binary per coordinate per vector for the
reverse-convex norm constraint; HiGHS via scipy.optimize.milp).  Constraints with c_1 = 0 involve P only and enter
the outer objective as a penalty.  The outer search is Nelder-Mead over P (9 parameters).

Usage: python3 scripts/probe_stratum15_milp.py BOUND [restarts] [seed] [--only c1;c2;...]
       BOUND e.g. 4/3, 5/3, 2.  Prints the best |det X|/6 and its frame; floats only (search, never a proof)."""
import sys, os, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, minimize
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from cp4.lattice import fast_lambda1

G3, G2 = (Fr(0), Fr(1, 3), Fr(1, 3), Fr(1, 3)), (Fr(1, 2), Fr(0), Fr(0), Fr(1, 2))
B = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1 / 2, 2 / 3, 2 / 3, 1 / 6]])


def vectors(bound):
    out = set()
    R = int(bound) + 1
    for a in range(3):
        for b in range(2):
            off = [a * g3 + b * g2 for g3, g2 in zip(G3, G2)]
            for z in itertools.product(range(-R - 1, R + 2), repeat=4):
                c = tuple(o - (o.numerator // o.denominator) + k for o, k in zip(off, z))
                n = sum(abs(x) for x in c)
                if 1 <= n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                    out.add(max(c, tuple(-x for x in c)))
    return sorted(out, key=lambda c: (sum(abs(x) for x in c), c))


def inner(P, C1, M=12.0):
    """min |a.x| over admissible x for facet rows P (3x4); returns (value, x) or (inf, None)."""
    n = len(C1)
    # variables: xp(4) xm(4) s(4) | per vector: t(4) sig(4)
    nv = 12 + 8 * n
    A, lo, hi = [], [], []

    def row(coefs, l, h):
        r = np.zeros(nv)
        for j, v in coefs:
            r[j] += v
        A.append(r); lo.append(l); hi.append(h)
    row([(k, 1) for k in range(8)], 2, 2)                           # ||x||_1 = 2
    for k in range(4):
        row([(k, 1), (8 + k, -2)], -np.inf, 0)                      # xp <= 2 s
        row([(4 + k, 1), (8 + k, 2)], -np.inf, 2)                   # xm <= 2 (1 - s)
    for i, c in enumerate(C1):
        c1 = float(c[0]); w = sum(float(c[r]) * P[r - 1] for r in (1, 2, 3))
        b = 12 + 8 * i
        for k in range(4):
            # z = c1 (xp - xm) + w_k;  t <= z + M(1 - sig),  t <= -z + M sig
            row([(b + k, 1), (k, -c1), (4 + k, c1), (b + 4 + k, M)], -np.inf, w[k] + M)
            row([(b + k, 1), (k, c1), (4 + k, -c1), (b + 4 + k, -M)], -np.inf, -w[k])
        row([(b + k, 1) for k in range(4)], 2, np.inf)
    X = np.vstack([np.zeros(4), P])
    a = np.array([((-1) ** j) * np.linalg.det(np.delete(X[1:], j, axis=1)) for j in range(4)])  # det = a.x
    integ = np.zeros(nv); integ[8:12] = 1
    for i in range(n):
        integ[12 + 8 * i + 4: 12 + 8 * i + 8] = 1
    lb = np.zeros(nv); ub = np.full(nv, np.inf); ub[:8] = 2; ub[8:12] = 1
    for i in range(n):
        lb[12 + 8 * i: 12 + 8 * i + 4] = -np.inf; ub[12 + 8 * i + 4: 12 + 8 * i + 8] = 1
    best, bx = np.inf, None
    for sgn in (1, -1):
        cobj = np.zeros(nv); cobj[:4] = sgn * a; cobj[4:8] = -sgn * a
        cons = [LinearConstraint(np.array(A), lo, hi), LinearConstraint(np.concatenate([sgn * a, -sgn * a, np.zeros(nv - 8)]), 0, np.inf)]
        r = milp(cobj, constraints=cons, integrality=integ, bounds=Bounds(lb, ub), options={'time_limit': 20})
        if r.x is not None and r.fun < best:
            best, bx = r.fun, r.x[:4] - r.x[4:8]
    return best, bx


MASK = np.ones((3, 4))                  # row 4 (= P[2]) is supported on S_4 only; set per run


def facet(v):
    P = (np.abs(v.reshape(3, 4)) + 1e-12) * MASK
    return 2 * P / P.sum(axis=1, keepdims=True)


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    bound = Fr(args[0]); restarts = int(args[1]) if len(args) > 1 else 10
    rng = np.random.default_rng(int(args[2]) if len(args) > 2 else 0)
    C = vectors(bound)
    if '--only' in sys.argv:
        C = [tuple(Fr(t) for t in s.split(',')) for s in sys.argv[sys.argv.index('--only') + 1].split(';')]
    C1 = [c for c in C if c[0] != 0]
    C0 = np.array([[float(t) for t in c[1:]] for c in C if c[0] == 0])
    print(f'{len(C)} vectors ({len(C1)} with c1 != 0)', flush=True)

    def obj(v):
        P = facet(v)
        pen = np.maximum(0, 2 - np.abs(C0 @ P).sum(axis=1)).sum() if len(C0) else 0
        if pen > 1e-9:
            return 2 + 50 * pen
        g, _ = inner(P, C1)
        return g / 6 if np.isfinite(g) else 3.0

    best = (np.inf, None)
    for it in range(restarts):
        perm = rng.permutation(4)
        S4 = perm[2:2 + 1 + it % 2]                  # |S_4| = 1 or 2, containing row 4's main coordinate
        MASK[:] = 1; MASK[2] = 0; MASK[2, S4] = 1
        P0 = (2 * np.eye(4)[perm[:3]] + np.abs(rng.normal(scale=0.12, size=(3, 4)))) * MASK
        print(f'run {it}: S_4 = {sorted(S4.tolist())}', flush=True)
        r = minimize(obj, P0.ravel(), method='Nelder-Mead', options={'maxiter': 1500, 'xatol': 1e-9, 'fatol': 1e-11})
        r = minimize(obj, r.x, method='Nelder-Mead', options={'maxiter': 1000, 'xatol': 1e-10, 'fatol': 1e-12})
        P = facet(r.x); g, x = inner(P, C1)
        X = np.vstack([x, P]) if x is not None else None
        l1 = fast_lambda1(B @ X, cap=20) if X is not None else None
        print(f'run {it}: {r.fun:.6f}  lambda1 {l1}', flush=True)
        if r.fun < best[0]:
            best = (r.fun, X)
    print('best', f'{best[0]:.6f}'); print(np.round(best[1], 5))


if __name__ == '__main__':
    main()
