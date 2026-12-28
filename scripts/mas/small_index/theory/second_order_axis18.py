"""2*Gamma_18 (n = 4, p = 18, det 8/9) is NOT a local minimum: an exact det-decreasing admissible deformation
along the critical cone (first-order slope 0, second order -tr((Y^{-1}H)^2)/2 < 0).
Search by random sampling (float), certificate exact: H in K0 exactly (rational nullspace coefficients),
Y + tH admissible by cp4.lattice.exact_short_vectors, |det| < 8/9.  Usage: python3 second_order_axis18.py"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from vertex_cert import case, sgn
from cp4.exact import det, vecmat, nullspace
from cp4.lattice import exact_short_vectors
from fractions import Fraction as F
import numpy as np
Y, S = case('axis4_18'); V = [vecmat(q, Y) for q in S]
full = [k for k, v in enumerate(V) if all(x != 0 for x in v)]
zer = [k for k in range(len(S)) if k not in full]
rows = [[F(S[k][r] * sgn(V[k][c])) for r in range(4) for c in range(4)] for k in full]
N = nullspace(rows, 16)                     # exact basis of K0
Nf = np.array([[float(x) for x in v] for v in N])
Yf = np.array([[float(x) for x in r] for r in Y]); Yi = np.linalg.inv(Yf)
def phi(H):
    return min(sum(sgn(V[k][j]) * w[j] if V[k][j] != 0 else abs(w[j]) for j in range(4))
               for k in zer for w in [np.array(S[k], float) @ H])
rng = np.random.default_rng(1); best = (0, None)
for it in range(100000):
    a = rng.normal(size=len(N)); H = (a @ Nf).reshape(4, 4)
    if phi(H) > 1e-3 * np.abs(H).max():
        M = Yi @ H; val = np.trace(M @ M) / np.sum(H * H)
        if val > best[0]: best = (val, a)
print('dim K0', len(N), 'best tr(A^2)/|H|^2 with phi > 0 strictly:', best[0])
a = [F(x).limit_denominator(100) for x in best[1]]
Hq = [[sum(a[i] * N[i][4 * r + c] for i in range(len(N))) for c in range(4)] for r in range(4)]
# exact checks of the first-order data
assert all(sum(F(S[k][r]) * Hq[r][c] * sgn(V[k][c]) for r in range(4) for c in range(4)) == 0 for k in full)
d0 = abs(det(Y))
for e in range(2, 12):
    t = F(1, 2 ** e)
    Yn = [[Y[i][j] + t * Hq[i][j] for j in range(4)] for i in range(4)]
    dn = abs(det(Yn)); sv = exact_short_vectors(Yn, 2, 20); mn = min(nn for _, nn in sv)
    print(f't = {t}: det {dn} ({float(dn):.9f}) vs 8/9; lambda_1 = {mn} (>= 2: {mn >= 2})')
    if mn >= 2 and dn < d0:
        print('CERTIFIED [P+C]: 2*Gamma_18 is not a local minimum; admissible lattice with det', dn, '<', d0)
        print('H =', [[str(x) for x in r] for r in Hq]); break
