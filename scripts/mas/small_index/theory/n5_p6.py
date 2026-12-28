"""n = 5 descent end point with p = 6 (explore.py 5 1500 7, record 2: det 0.412374, 23 pairs, rank 22).
Is it a local minimum?  Float first-order MILP + second-order search on a rational snap of its contact family,
exact certificate if a descent is found.  Usage: python3 n5_p6.py [record_index]"""
import json, sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from fractions import Fraction as F
from localmin import first_order_milp, certify_descent
from second_order import search
from frames import analyse
from cp4.exact import det, vecmat, solve_affine
from cp4.lattice import exact_short_vectors
idx = int(sys.argv[1]) if len(sys.argv) > 1 else 1
R = [json.loads(l) for l in open(os.path.join(HERE, 'explore_n5_s7.jsonl'))]
r = R[idx]; B = np.array(r['B']); n = 5
print('record', {k: r[k] for k in ('det', 'pairs', 'rank', 'p', 'zero_coords', 'start_sid')})
Bi = np.linalg.inv(B); bnd = np.floor(2.01 * np.abs(Bi).max(0)).astype(int)
Qs = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
Nn = np.abs(Qs @ B).sum(1)
C = [tuple(q) for q, nn in zip(Qs, Nn) if abs(nn - 2) < 1e-6 and tuple(q) > tuple(-q)]
print('float contacts', len(C), 'min norm', Nn[np.any(Qs != 0, 1)].min())
rows = []; rhs = []
for q in C:
    v = np.array(q) @ B
    s = [int(np.sign(x)) if abs(x) > 1e-6 else 0 for x in v]
    rows.append([F(int(q[a]) * s[c]) for a in range(n) for c in range(n)]); rhs.append(F(2))
    for c in range(n):
        if s[c] == 0:
            rows.append([F(int(q[a])) if cc == c else F(0) for a in range(n) for cc in range(n)]); rhs.append(F(0))
sol = solve_affine(rows, rhs)
x0, N = sol if isinstance(sol, tuple) else (sol, [])
print('contact family dimension', len(N))
Nf = np.array([[float(t) for t in v] for v in N]).T
a = np.linalg.lstsq(Nf, B.ravel() - np.array([float(t) for t in x0]), rcond=None)[0]
print('residual of the float point in the family', np.linalg.norm(Nf @ a + np.array([float(t) for t in x0]) - B.ravel()))
# det restricted to the family, its gradient at a (float)
import sympy as sp
syms = sp.symbols('a0:%d' % len(N))
ys = [sp.Rational(x0[i].numerator, x0[i].denominator) + sum(syms[k] * sp.Rational(N[k][i].numerator, N[k][i].denominator)
      for k in range(len(N))) for i in range(n * n)]
Dt = sp.expand(sp.Matrix(n, n, ys).det())
print('det on family (factored):', sp.factor(Dt))
grad = [sp.diff(Dt, s_) for s_ in syms]
print('gradient at the float point', [float(gk.subs(dict(zip(syms, a)))) for gk in grad])
Yf = [[float(t) for t in row] for row in B]
Sq = [list(map(int, q)) for q in C]
Yfr = [[F(x).limit_denominator(10 ** 9) for x in row] for row in B]   # only for the float MILP below
fun, H, nz = first_order_milp(Yfr, [q for q in Sq], time_limit=60)
print('float first-order MILP min slope (contacts fixed from float):', fun, 'zero coords', nz)

# ---- refine the critical point of det on the family (mpmath Newton, 60 digits), Hessian, multipliers
import mpmath as mp
mp.mp.dps = 60
fD = sp.lambdify(syms, Dt, 'mpmath'); fg = sp.lambdify(syms, grad, 'mpmath')
Hs = [[sp.diff(gk, s_) for s_ in syms] for gk in grad]; fH = sp.lambdify(syms, Hs, 'mpmath')
x = mp.matrix([mp.mpf(t) for t in a])
for it in range(30):
    gv = mp.matrix(fg(*x)); Hv = mp.matrix(fH(*x))
    dx = mp.lu_solve(Hv, gv); x = x - dx
    if mp.norm(dx) < mp.mpf(10) ** -50: break
gv = fg(*x); Hv = mp.matrix(fH(*x)); dval = fD(*x)
sgnD = 1 if dval > 0 else -1
print('critical point a* =', [mp.nstr(t, 20) for t in x], ' |grad| =', mp.nstr(mp.norm(mp.matrix(gv)), 3))
print('det at a* =', mp.nstr(abs(dval), 25))
ev = mp.eigsy(sgnD * Hv)[0]
print('eigenvalues of the Hessian of |det| on the family:', [mp.nstr(e, 8) for e in ev])
# multipliers: sum lambda_q l_q = g = sgn * det * Y^{-T} (unnormalised), lambda family = particular + t * kernel
Ym = mp.matrix(n, n)
for i in range(n * n):
    Ym[i // n, i % n] = mp.mpf(x0[i].numerator) / x0[i].denominator + sum(x[k] * mp.mpf(N[k][i].numerator) / N[k][i].denominator for k in range(len(N)))
Yinv = Ym ** -1
L = mp.matrix(n * n, len(C)); gvec = mp.matrix(n * n, 1)
for k, q in enumerate(C):
    v = [sum(q[aa] * Ym[aa, c] for aa in range(n)) for c in range(n)]
    for rr in range(n):
        for c in range(n):
            L[rr * n + c, k] = q[rr] * mp.sign(v[c])
for rr in range(n):
    for c in range(n):
        gvec[rr * n + c] = Yinv[c, rr]
# solve least squares via SVD-free normal equations on a basis: use numpy at double for the structure, mp for values
Ln = np.array(L.tolist(), dtype=float); gn = np.array(gvec.tolist(), dtype=float).ravel()
lam0, *_ = np.linalg.lstsq(Ln, gn, rcond=None)
_, sv_, Vt = np.linalg.svd(Ln); kern = Vt[-1] if sv_[-1] < 1e-9 or len(sv_) < len(C) else None
print('lstsq residual', np.linalg.norm(Ln @ lam0 - gn), 'sum lambda (should be n/2 = 2.5):', lam0.sum())
if kern is not None:
    # range of t with lam0 + t kern >= 0
    lo = max([-lam0[i] / kern[i] for i in range(len(C)) if kern[i] > 1e-12] + [-np.inf])
    hi = min([-lam0[i] / kern[i] for i in range(len(C)) if kern[i] < -1e-12] + [np.inf])
    tm = (lo + hi) / 2 if np.isfinite(lo) and np.isfinite(hi) else (lo + 1 if np.isfinite(lo) else hi - 1)
    lamc = lam0 + tm * kern
    print('t-range for lambda >= 0:', lo, hi, ' min lambda at the centre:', lamc.min())
else:
    print('min lambda (unique):', lam0.min())
# exact check at a rational point very close to a*
aq = [F(str(mp.nstr(t, 45))) for t in x]
y = [x0[i] + sum(aq[k] * N[k][i] for k in range(len(N))) for i in range(n * n)]
Yr = [y[i * n:(i + 1) * n] for i in range(n)]
sv2 = exact_short_vectors(Yr, F(201, 100), 20)
nm = sorted(set(nn for _, nn in sv2))
S2 = [list(q) for q, nn in sv2 if nn == 2]
print('exact at the rational point: lambda_1 =', nm[0], ' #pairs at 2 =', len(S2), ' next norm =', float(nm[1]) if len(nm) > 1 else None)
print(json.dumps(analyse('n5_p6_point', S2, 5, *__import__('frames').load_strata(5), verbose=False)))
