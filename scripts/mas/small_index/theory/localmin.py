"""First-order local-minimum test for an exact rational lattice Lambda = Z^n Y (lambda_1 = 2).

Admissible directions to first order: for every minimal q with v = qY and zero set Z,
    phi_q(H) = sum_{j not in Z} sgn(v_j) (qH)_j + sum_{j in Z} |(qH)_j|  >= 0
(exact for small t: ||q(Y+tH)||_1 = 2 + t phi_q(H); the other vectors keep a gap, THEORY Lemma 5.0).
The relative det slope is tr(Y^{-1} H).  We minimise it over the (non-convex) first-order cone with a
MILP (float, SEARCH ONLY: one binary per zero coordinate, |w| linearised with big-M), box |H_ij| <= 1.
If the minimum is negative, we round H to a rational matrix and CERTIFY non-minimality exactly:
Y + tH is admissible (cp4.lattice.exact_short_vectors, rigorous coefficient box) with smaller |det|,
for some rational t -> then Lambda is NOT a local minimum [P+C].
Also reports the contact rank of the linearised constraints for the "generic" facet choice.
"""
import os, sys, itertools
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'src')); sys.path.insert(0, HERE)
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from cp4.exact import det, inv, vecmat
from cp4.lattice import exact_short_vectors, l1


def sgn(x):
    return (x > 0) - (x < 0)


def first_order_milp(Y, S, time_limit=60):
    n = len(Y)
    Yf = np.array([[float(x) for x in r] for r in Y])
    Yi = np.linalg.inv(Yf); s0 = np.sign(np.linalg.det(Yf))
    V = [vecmat(q, Y) for q in S]
    zeros = [(k, j) for k, v in enumerate(V) for j in range(n) if v[j] == 0]
    nz = len(zeros)
    # variables: H (n*n, index r*n+c), t_z (nz), b_z (nz binary)
    nv = n * n + 2 * nz
    c = np.zeros(nv)
    for r in range(n):
        for cc in range(n):
            c[r * n + cc] = Yi[cc, r]          # d log|det| = tr(Y^{-1} H), no sign factor
    rows = []; lo = []; hi = []
    Mbig = [sum(abs(x) for x in S[k]) + 1.0 for k, _ in zeros]
    for k, q in enumerate(S):
        row = np.zeros(nv)
        for j in range(n):
            if V[k][j] != 0:
                for r in range(n):
                    row[r * n + j] += sgn(V[k][j]) * q[r]
        for z, (kk, j) in enumerate(zeros):
            if kk == k:
                row[n * n + z] += 1.0
        rows.append(row); lo.append(0.0); hi.append(np.inf)
    for z, (k, j) in enumerate(zeros):
        q = S[k]; M = 2 * Mbig[z]
        # t <= w + M b ; t <= -w + M (1-b)
        row = np.zeros(nv); row[n * n + z] = 1
        for r in range(n): row[r * n + j] -= q[r]
        row[n * n + nz + z] = -M
        rows.append(row); lo.append(-np.inf); hi.append(0.0)
        row = np.zeros(nv); row[n * n + z] = 1
        for r in range(n): row[r * n + j] += q[r]
        row[n * n + nz + z] = M
        rows.append(row); lo.append(-np.inf); hi.append(M)
    lb = np.r_[-np.ones(n * n), np.zeros(nz), np.zeros(nz)]
    ub = np.r_[np.ones(n * n), np.full(nz, np.inf), np.ones(nz)]
    integ = np.r_[np.zeros(n * n + nz), np.ones(nz)]
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi), bounds=Bounds(lb, ub),
               integrality=integ, options={'time_limit': time_limit, 'disp': False})
    if res.x is None:
        return None, None, nz
    return res.fun, res.x[:n * n].reshape(n, n), nz


def certify_descent(Y, H, cap=14):
    """exact: find rational t with Y+tH admissible and |det| smaller. Returns (t, det_new) or None."""
    n = len(Y)
    d0 = abs(det(Y))
    Hq = [[F(H[i, j]).limit_denominator(64) for j in range(n)] for i in range(n)]
    for e in range(1, 9):
        t = F(1, 10 ** e) * 2 if e < 2 else F(1, 4 ** e)
        Yn = [[Y[i][j] + t * Hq[i][j] for j in range(n)] for i in range(n)]
        dn = abs(det(Yn))
        if dn == 0 or dn >= d0:
            continue
        try:
            sv = exact_short_vectors(Yn, 2, cap)
        except (ValueError, ZeroDivisionError):
            continue
        if all(nn >= 2 for _, nn in sv):
            return t, dn, Hq
    return None


def contact_rank_generic(Y, S):
    """rank of {q^T sigma_q} with sigma_q = sign(v), zeros -> +1 (one facet choice)."""
    n = len(Y); rows = []
    for q in S:
        v = vecmat(q, Y); s = [sgn(x) if x != 0 else 1 for x in v]
        rows.append([float(q[r] * s[c]) for r in range(n) for c in range(n)])
    return int(np.linalg.matrix_rank(np.array(rows)))
