"""Independent check of the two claimed p = 6 strict local minima in R^5 (theory REPORT §5).
Uses only the stored rational centre Y_r and the contact list of cert_n5_rec{REC}.json; does NOT import the
theory scripts or cp4.  All decisions exact (fractions / sympy Rational); floats only as a conservative
pre-filter in the short-vector enumeration (margin 0.05 >> float error) and to print numbers.
Usage: python3 v_p6.py 26 ; python3 v_p6.py 1
"""
import json, sys, os, itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
REC = sys.argv[1] if len(sys.argv) > 1 else '26'
d = json.load(open(os.path.join(HERE, '..', f'cert_n5_rec{REC}.json')))
n = 5
Y = [[F(x) for x in r] for r in d['Y_r']]
C_claim = [tuple(q) for q in d['contacts']]

def finv(M):
    m = len(M); A = [list(r) + [F(int(i == j)) for j in range(m)] for i, r in enumerate(M)]
    for c in range(m):
        p = next(r for r in range(c, m) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(m):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[m:] for r in A]

def fdet(M):
    M = [list(r) for r in M]; m = len(M); s = F(1)
    for c in range(m):
        p = next((r for r in range(c, m) if M[r][c] != 0), None)
        if p is None: return F(0)
        if p != c: M[c], M[p] = M[p], M[c]; s = -s
        s *= M[c][c]
        for r in range(c + 1, m):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return s

def vm(q, M): return [sum(F(q[i]) * M[i][j] for i in range(n)) for j in range(n)]

# ---- 1. short vectors of norm <= 201/100, own enumeration
Yi = finv(Y); R = F(201, 100)
bnd = [math.floor(R * max(abs(Yi[i][j]) for i in range(n))) for j in range(n)]
print('coefficient box', bnd)
Yf = np.array([[float(x) for x in r] for r in Y])
rng = [np.arange(-b, b + 1) for b in bnd]
cand = []
# enumerate first coordinate >= 0 half (canonical sign handled after)
for q0 in range(0, bnd[0] + 1):
    G = np.array(np.meshgrid(*([np.array([q0])] + rng[1:]), indexing='ij')).reshape(n, -1).T
    nn = np.abs(G @ Yf).sum(1)
    for q in G[nn <= 2.06]:
        q = tuple(int(t) for t in q)
        if any(q): cand.append(q)
def canon(q):
    for t in q:
        if t: return q if t > 0 else tuple(-x for x in q)
S = {}
for q in cand:
    c = canon(q); v = vm(c, Y); nr = sum(abs(t) for t in v)
    if nr <= R: S[c] = nr
assert all(v == 2 for v in S.values()), 'a vector of norm < 2 or in (2, 2.01]'
assert set(S) == set(canon(q) for q in C_claim), 'contact set differs'
signs = {}
gam = None
for q in S:
    v = vm(q, Y); assert all(t != 0 for t in v); signs[q] = [1 if t > 0 else -1 for t in v]
    g = min(abs(t) for t in v); gam = g if gam is None else min(gam, g)
Cs = sorted(S)
print(f'1. PASS: exactly {len(Cs)} pairs of norm <= 201/100, all of norm exactly 2, no zero coordinate, min|coord| {float(gam):.4f}')

# ---- 2. p from exact integer minors (Bareiss-free: Fraction det of integer matrices)
dist = {}
for T in itertools.combinations(Cs, n):
    m = abs(int(fdet([[F(x) for x in q] for q in T]))); dist[m] = dist.get(m, 0) + 1
p = max(dist); print('2. minor distribution', dict(sorted(dist.items())), ' p =', p, ' #frames =', dist[p])

# ---- 3. dir A, Hessian of |det| on dir A, projected gradient, existence of the critical point
L = sp.Matrix([[q[r] * signs[q][c] for r in range(n) for c in range(n)] for q in Cs])
rk = L.rank(); NS = L.nullspace(); print('rank', rk, 'dim A', len(NS))
NS = [[F(int(sp.fraction(x)[0]), int(sp.fraction(x)[1])) for x in v] for v in NS]
Nm = [[[v[r * n + c] for c in range(n)] for r in range(n)] for v in NS]
D = fdet(Y); sg = 1 if D > 0 else -1; aD = abs(D)
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def tr(A): return sum(A[i][i] for i in range(n))
Ms = [mm(Yi, H) for H in Nm]
k = len(Nm)
Hs = [[aD * (tr(Ms[i]) * tr(Ms[j]) - tr(mm(Ms[i], Ms[j]))) for j in range(k)] for i in range(k)]
grad = [aD * tr(Ms[i]) for i in range(k)]     # d|det|(Y)[N_i] = |det| tr(Y^-1 N_i)
# lower eigenvalue bound mu: largest 1/2^e with Hs - mu I positive definite (Sylvester, exact)
def pd(M):
    return all(fdet([r[:j] for r in M[:j]]) > 0 for j in range(1, len(M) + 1))
mu = None
for e in range(0, 40):
    m_ = F(1, 2 ** e)
    if pd([[Hs[i][j] - (m_ if i == j else 0) for j in range(k)] for i in range(k)]): mu = m_; break
assert mu is not None
g2 = sum(t * t for t in grad)
# third-derivative bound: |D^3 det(Z)[H1,H2,H3]| <= n(n-1)(n-2) * Rz^(n-3) * h1 h2 h3 (Hadamard on row norms)
rown = lambda M: max(math.sqrt(sum(float(x) ** 2 for x in r)) for r in M)
cN = math.sqrt(sum(rown(M) ** 2 for M in Nm)) * 1.000001     # row-norm bound of sum u_k N_k, |u|_2 = 1
r = 1e-20
Rz = rown(Y) * 1.000001 + cN * r
K3 = n * (n - 1) * (n - 2) * Rz ** (n - 3) * cN ** 3
ok = K3 * r < float(mu) / 2 and math.sqrt(float(g2)) < float(mu) / 2 * r * 0.999
print(f'3. mu = {mu} (Hess|det| on dir A >= mu I at Y_r, exact Sylvester); |grad| = {math.sqrt(float(g2)):.2e};'
      f' K3 = {K3:.3g}; K3 r = {K3*r:.2e} < mu/2 and |grad| < mu r/2 with r = 1e-20: {ok}')
assert ok
# => on the ball |a - a_r| <= r (a = coordinates in the basis NS) Hess >= mu/2 I and the gradient is < (mu/2) r,
#    so a unique critical point a* with |a* - a_r| < r; Hess f(a*) >= mu/2 > 0.

# ---- 4. multipliers: Y^{-T} = sum lam_q q^T s_q (KKT for log|det|), at Y_r, high precision LS + 1-dim LP in tau
import mpmath as mpm
mpm.mp.dps = 60
Lm = mpm.matrix([[mpm.mpf(q[r] * signs[q][c]) for q in Cs] for r in range(n) for c in range(n)])   # 25 x m
g = mpm.matrix([mpm.mpf(Yi[c][r].numerator) / Yi[c][r].denominator for r in range(n) for c in range(n)])
# least squares via normal equations on the range: use SVD
U, Sv, V = mpm.svd_r(Lm)
rkn = sum(1 for s in Sv if s > mpm.mpf(10) ** -30)
lam0 = mpm.matrix(len(Cs), 1)
for i in range(rkn):
    coef = sum(U[j, i] * g[j] for j in range(25)) / Sv[i]
    for j in range(len(Cs)): lam0[j] += coef * V[i, j]
res = Lm * lam0 - g
print('   residual of LS', mpm.nstr(mpm.norm(res), 5), ' rank', rkn)
if rkn < len(Cs):
    kv = [V[rkn, j] for j in range(len(Cs))]
    lo = max([-lam0[j] / kv[j] for j in range(len(Cs)) if kv[j] > 0] + [-1e9])
    hi = min([-lam0[j] / kv[j] for j in range(len(Cs)) if kv[j] < 0] + [1e9])
    tau = (lo + hi) / 2; lam = [lam0[j] + tau * kv[j] for j in range(len(Cs))]
    print('   tau interval', mpm.nstr(lo, 6), mpm.nstr(hi, 6))
else:
    lam = [lam0[j] for j in range(len(Cs))]
print('4. min multiplier', mpm.nstr(min(lam), 6), ' sum', mpm.nstr(sum(lam), 12), '(n/2 = 2.5 expected) [Num, LS at Y_r]')
print('   det(Y_r) =', mpm.nstr(mpm.mpf(aD.numerator) / aD.denominator, 30), ' ratio to 781/2000:',
      mpm.nstr(mpm.mpf(aD.numerator) / aD.denominator / (mpm.mpf(781) / 2000), 6))
