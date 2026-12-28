"""Independent exact check of the rational p=7 vertex example (no use of certify.py / cp4).
Y = M/79. Checks: det, lambda_1 = 2 (full box enumeration with a rigorous coefficient bound), minimal pairs,
contact rank, p and #frames, zero coordinates, and strictly positive multipliers on every linear piece
(exact rational linear algebra), plus spanning of the constraint normals (=> first-order strict local min)."""
import itertools, math
from fractions import Fraction as F
import sympy as sp
M = [[-21,40,27,-38,-32],[31,20,36,14,-57],[-37,-42,37,-28,14],[39,-17,34,-54,-14],[-42,-56,-28,12,-20]]
n = 5; D = 79
Ms = sp.Matrix(M)
detM = Ms.det(); print('det M =', detM, ' det Y =', sp.Rational(abs(detM), D**5), float(abs(detM))/D**5)
Mi = Ms.inv()   # q = (79 v) M^{-1}; |q_i| <= ||79 v||_1 * max_j |Mi[j,i]|
R = 2*D   # ||qM||_1 <= 158 for ||v||_1 <= 2
bnd = [int(math.floor(R*max(abs(Mi[j,i]) for j in range(n)))) for i in range(n)]
print('coefficient bounds', bnd)
import numpy as np
Mn = np.array(M, dtype=np.int64)
# enumerate q in box, half-space q>0 lexicographically
rng = [np.arange(-b, b+1) for b in bnd]
grid = np.array(np.meshgrid(*rng, indexing='ij')).reshape(n, -1).T
V = grid @ Mn
nr = np.abs(V).sum(1)
mask = (nr <= R) & (np.abs(grid).sum(1) > 0)
short = grid[mask]; shn = nr[mask]
print('min ||qM||_1 over nonzero box points =', shn.min(), ' (need 158)')
mins = [tuple(q) for q, s in zip(short, shn) if s == R]
mins = [q for q in mins if next(x for x in q if x) > 0]
print('minimal pairs', len(mins), ' any shorter:', (shn < R).any())
# zero coordinates
Vm = [[sum(q[r]*M[r][j] for r in range(n)) for j in range(n)] for q in mins]
zeros = [(k, j) for k in range(len(mins)) for j in range(n) if Vm[k][j] == 0]
print('zero coordinates', zeros)
# normals b_q for linear pieces: d/dY of s.(qY) = q^T s (as n x n) ; scaled by 79 irrelevant
def normals(useq):
    B = []
    for k, q in enumerate(mins):
        s = [ (1 if x > 0 else -1 if x < 0 else None) for x in Vm[k]]
        for (kk, j), u in zip(zeros, useq):
            if kk == k: s[j] = u
        B.append([q[i]*s[j] for i in range(n) for j in range(n)])
    return sp.Matrix(B)
# gradient of |det Y| wrt Y: |det| * Y^{-T} = positive multiple of M^{-T}
sg = 1  # grad |det Y| = |det Y| Y^{-T}, a positive multiple of M^{-T}
G = sg * Mi.T
g = sp.Matrix([[G[i, j] for i in range(n) for j in range(n)]])
print('contact rank (sign pattern piece 1):', normals((1,)*len(zeros)).rank())
for useq in itertools.product((1, -1), repeat=len(zeros)):
    B = normals(useq)
    rk = B.rank()
    # find lambda > 0 with lambda^T B = g : LP-free: particular sol + left kernel
    sol, params = B.T.gauss_jordan_solve(g.T)
    lk = B.T.nullspace()
    print('piece', useq, 'rank', rk, 'left kernel dim', len(lk), 'free params', params.shape)
    # with 1-dim left kernel: lambda = lam0 + t k ; find interval of t with all > 0
    lam0 = sol.subs({p: 0 for p in params})
    if len(lk) == 0:
        print('  lambda min', min(lam0), all(x > 0 for x in lam0))
    elif len(lk) == 1:
        k = lk[0]
        lo, hi = -sp.oo, sp.oo
        for a, b in zip(lam0, k):
            if b > 0: lo = max(lo, -a/b)
            elif b < 0: hi = min(hi, -a/b)
            elif a <= 0: lo, hi = 1, 0
        print('  feasible t interval', lo, hi, ' strictly positive solution exists:', lo < hi)
        if lo < hi:
            t = (lo+hi)/2 if lo != -sp.oo and hi != sp.oo else (lo+1 if hi == sp.oo else hi-1)
            lam = lam0 + t*k
            print('  lambda min at midpoint', min(lam), float(min(lam)), ' check residual zero:', (lam.T*B - g) == sp.zeros(1, n*n))
# index
best = 0; cnt = 0
for T in itertools.combinations(mins, n):
    d = abs(sp.Matrix(T).det())
    if d > best: best, cnt = d, 1
    elif d == best: cnt += 1
print('p =', best, ' frames =', cnt)
