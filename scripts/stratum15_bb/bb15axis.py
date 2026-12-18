"""Stratum 15 axis cases with the generic B&B [float].  Relabelled Gamma = Z^4 + Z(0,1/3,1/3,1/3) + Z(1/2,0,0,1/2).
case x1: X1 = 2e1, P4 = (0,p2,p3,p4); params v = (a1,a2,a3, b1,b2,b3, p2,p3); perms of cols 2-4 not used except p2>=p3>=p4? (kept simple: p2>=p3>=p4)
case x4: P4 = 2e4, x = sigma*(u1,u2,2-u1-u2,0) sorted, pattern 0 (+++) or 1 (++-); params (u1,u2, a1,a2,a3, b1,b2,b3)
Also a-mass symmetry X2<->X3: impose a1 <= b1 (any fixed linear functional)."""
import sys, numpy as np
from fractions import Fraction as Fr
from bbgen import Problem
from core15_lib import vectors
def problem(case, bound, TH=4.86, pattern=0):
    nv = 8; E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4)); A0 = []; b0 = []
    def row_simplex(r, off):
        for k in range(3): E[r, k, off + k] = 1
        E[r, 3, off:off+3] = -1; e0[r, 3] = 2
        z = np.zeros(nv); z[off:off+3] = 1; A0.append(z); b0.append(2)
    if case == 'x1':
        e0[0, 0] = 2
        row_simplex(1, 0); row_simplex(2, 3)
        E[3, 1, 6] = 1; E[3, 2, 7] = 1; E[3, 3, 6:8] = -1; e0[3, 3] = 2
        z = np.zeros(nv); z[6:8] = 1; A0.append(z); b0.append(2)
        z = np.zeros(nv); z[7] = 1; z[6] = -1; A0.append(z); b0.append(0)          # p3 <= p2
        z = np.zeros(nv); z[6] = -1; z[7] = -2; A0.append(z); b0.append(-2)        # p4 <= p3: 2-p2-p3 <= p3
        z = np.zeros(nv); z[0] = 1; z[3] = -1; A0.append(z); b0.append(0)          # a1 <= b1
        lo = np.zeros(nv); hi = np.full(nv, 2.)
    else:
        sig = [1, 1, 1] if pattern == 0 else [1, 1, -1]
        E[0, 0, 0] = sig[0]; E[0, 1, 1] = sig[1]; E[0, 2, 0:2] = -sig[2]; e0[0, 2] = 2 * sig[2]
        z = np.zeros(nv); z[0:2] = 1; A0.append(z); b0.append(2)
        z = np.zeros(nv); z[1] = 1; z[0] = -1; A0.append(z); b0.append(0)          # u2 <= u1
        if pattern == 0:
            z = np.zeros(nv); z[0] = -1; z[1] = -2; A0.append(z); b0.append(-2)    # u3 <= u2
        row_simplex(1, 2); row_simplex(2, 5); e0[3, 3] = 2
        z = np.zeros(nv); z[2] = 1; z[5] = -1; A0.append(z); b0.append(0)          # a1 <= b1
        lo = np.zeros(nv); hi = np.full(nv, 2.)
    CV = [[float(t) for t in c] for c in vectors(Fr(bound)) if not (c[0] == 0 and abs(sum(c[1:])) >= 1)]
    return Problem(E, e0, CV, A0, b0, lo, hi, TH), len(CV)
if __name__ == '__main__':
    case, bound, mode, arg = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4])
    pat = int(sys.argv[5]) if len(sys.argv) > 5 else 0; TH = float(sys.argv[6]) if len(sys.argv) > 6 else 4.86
    P, nc = problem(case, bound, TH, pat); print(case, 'pattern', pat, 'vectors', nc, 'TH', TH, flush=True)
    if mode == 'knuth': print(P.knuth(int(arg), np.random.default_rng(0)))
    else: P.run(arg)
