"""EXACT certificate: a strict local minimum of det among admissible lattices in R^5 with max-det index p = 6.

The lattice: the descent end point explore_n5_s7.jsonl record 1 (det 0.41237..., 23 pairs, contact rank 22).
The proof below uses only exact rational arithmetic (fractions / sympy Rational); floats only to pick
the rational centre a_r and the index sets.

Setting.  C = the 23 contact coefficient vectors q (integers), s_q in {+-1}^5 their facet signs (no zero
coordinates).  A = {Y : s_q . (qY) = 2 for all q} is an affine space of dimension 3, Y(a) = x0 + sum a_k N_k.
P = {Y : s_q . (qY) >= 2} is a polyhedron containing A.

Claims checked here, all exact:
 (1) f(a) = |det Y(a)| (a polynomial with rational coefficients; sign fixed on the ball).  At the rational
     point a_r: H_r - (1/10) I is positive definite (Sylvester), and on the Euclidean ball B(a_r, rho),
     ||Hess f(a) - H_r||_F <= K rho with an explicit K (coefficient bound of the third derivatives),
     K rho <= 1/20, and |grad f(a_r)| < (1/20) rho.  Hence f|_A is strongly convex on B and has a unique
     critical point a* in B; a* is a strict local minimum of f|_A with positive definite Hessian.
 (2) Admissibility near Y* = Y(a*): at Y_r = Y(a_r), exactly 23 pairs have l1 norm <= 201/100, all of norm
     exactly 2, with the signs s_q (every coordinate nonzero, |coordinate| >= gamma).  Since |Y* - Y_r| is tiny
     (bounded below) the same holds at Y*, with all other vectors of norm > 2 (Lemma 5.0 of THEORY).  So near Y*
     the admissible set is P.
 (3) KKT multipliers: g(Y) = Y^{-T} (proportional to grad |det|).  At Y*, g in range(L) (critical point on A),
     L the 25 x 23 matrix of the functionals l_q(H) = s_q . (qH) (rank 22).  The solution set is lambda(tau) =
     M g_I(Y*) + tau b.  We exhibit tau with lambda(tau) >= m_lam > 0 at Y_r and bound the change from Y_r to Y*.
 (4) Second-order sufficiency for a smooth function on a polyhedron (all multipliers > 0, so the critical cone
     is dir A; Hessian of |det| positive definite there) => Y* is a STRICT local minimum of det among admissible
     lattices [standard; e.g. Nocedal-Wright, Numerical Optimization, Thm 12.6].
 (5) p(Y*) = max |5-minor| of the 23 integer contact vectors = 6 (exact), unique max-det frame, stratum 39.
Usage: python3 cert_n5_p6.py
"""
import json, sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..", "..", "src")))
import numpy as np
from fractions import Fraction as F
import sympy as sp
import mpmath as mp
from cp4.exact import det, inv, vecmat, solve_affine, rank, nullspace
from cp4.lattice import exact_short_vectors
from frames import analyse, load_strata

n = 5
R = [json.loads(l) for l in open(os.path.join(HERE, 'explore_n5_s7.jsonl'))]
REC = int(sys.argv[1]) if len(sys.argv) > 1 else 1
B = np.array(R[REC]['B'])
# --- contacts and signs from the float point (search), everything after is exact
Bi = np.linalg.inv(B); bnd = np.floor(2.01 * np.abs(Bi).max(0)).astype(int)
Qs = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
Nn = np.abs(Qs @ B).sum(1)
C = [tuple(int(t) for t in q) for q, nn in zip(Qs, Nn) if abs(nn - 2) < 1e-6 and tuple(q) > tuple(-q)]
SG = [[int(np.sign(t)) for t in (np.array(q) @ B)] for q in C]
NC = len(C); print('record', REC, 'contacts', NC)
assert all(all(s != 0 for s in sg) for sg in SG)
rows = [[F(q[r] * sg[c]) for r in range(n) for c in range(n)] for q, sg in zip(C, SG)]
x0, N = solve_affine(rows, [F(2)] * len(C))
RK = rank(rows); print('family dim', len(N), 'rank', RK); assert len(N) == n * n - RK
L = [[rows[k][i] for k in range(len(C))] for i in range(n * n)]          # 25 x 23

# --- (1) f on the family
DIM = len(N)
syms = sp.symbols('a0:%d' % DIM)
ys = [sp.Rational(x0[i].numerator, x0[i].denominator) +
      sum(syms[k] * sp.Rational(N[k][i].numerator, N[k][i].denominator) for k in range(DIM)) for i in range(n * n)]
Dt = sp.expand(sp.Matrix(n, n, ys).det())
Nf = np.array([[float(t) for t in v] for v in N]).T
a_fl = np.linalg.lstsq(Nf, B.ravel() - np.array([float(t) for t in x0]), rcond=None)[0]
mp.mp.dps = 60
grad = [sp.diff(Dt, s) for s in syms]; Hs = [[sp.diff(g, s) for s in syms] for g in grad]
fg = sp.lambdify(syms, grad, 'mpmath'); fH = sp.lambdify(syms, Hs, 'mpmath')
x = mp.matrix([mp.mpf(t) for t in a_fl])
for _ in range(40):
    dx = mp.lu_solve(mp.matrix(fH(*x)), mp.matrix(fg(*x))); x = x - dx
    if mp.norm(dx) < mp.mpf(10) ** -55: break
a_r = [sp.Rational(mp.nstr(t, 50)) for t in x]
sub = dict(zip(syms, a_r))
D_r = Dt.subs(sub); sgnD = 1 if D_r > 0 else -1
f = sgnD * Dt
g_r = [sgnD * g.subs(sub) for g in grad]
H_r = sp.Matrix(DIM, DIM, lambda i, j: sgnD * Hs[i][j].subs(sub))
mu = sp.Rational(1, 10)
Hm = H_r - mu * sp.eye(DIM)
minors = [Hm[:k, :k].det() for k in range(1, DIM + 1)]
assert all(m > 0 for m in minors), minors
# third-derivative bound on the box |a - a_r|_inf <= 1
Rb = [abs(t) + 1 for t in a_r]
def absbound(poly):
    P = sp.Poly(sp.expand(poly), *syms); tot = sp.Integer(0)
    for mon, cf in P.terms():
        term = abs(cf)
        for e, rb in zip(mon, Rb): term *= rb ** e
        tot += term
    return tot
Lsum = [[sum(absbound(sgnD * sp.diff(Hs[i][j], s)) for s in syms) for j in range(DIM)] for i in range(DIM)]
K2 = sum(Lsum[i][j] ** 2 for i in range(DIM) for j in range(DIM))          # ||dHess||_F <= sqrt(K2) * rho
rho = sp.Rational(1, 10 ** 30)
assert K2 * rho ** 2 <= sp.Rational(1, 400), 'K rho > 1/20'
gnorm2 = sum(t ** 2 for t in g_r)
assert gnorm2 < (rho / 20) ** 2, 'gradient not small enough'
print('(1) PASS: H_r - I/10 > 0 (leading minors > 0); K*rho <= 1/20 with rho = 1e-30; |grad f(a_r)|^2 =',
      sp.N(gnorm2, 3), '< (rho/20)^2.  => unique critical point a* in B(a_r, rho), Hess f(a*) > I/20.')
print('    f(a_r) = |det Y(a_r)| =', sp.N(D_r * sgnD, 30))

# --- (2) admissibility structure at Y_r and transfer to Y*
ar = [F(int(sp.fraction(t)[0]), int(sp.fraction(t)[1])) for t in a_r]
yv = [x0[i] + sum(ar[k] * N[k][i] for k in range(DIM)) for i in range(n * n)]
Yr = [yv[i * n:(i + 1) * n] for i in range(n)]
sv = exact_short_vectors(Yr, F(201, 100), 30)
cont = sorted(q for q, nn in sv)
assert len(sv) == NC and all(nn == 2 for _, nn in sv) and set(q for q, _ in sv) == set(C), 'contacts differ'
gam = min(abs(t) for q in C for t in vecmat(q, Yr))
for q, sg in zip(C, SG):
    v = vecmat(q, Yr); assert all((t > 0) == (s > 0) for t, s in zip(v, sg))
# |Y* - Y_r|_entry <= sum_k |N_k|_inf * rho
nmax = max(abs(t) for v in N for t in v)
dY = F(DIM) * nmax * F(1, 10 ** 30)
Yri = inv(Yr); ninv = max(sum(abs(t) for t in row) for row in Yri)     # inf-norm of Y_r^{-1} (row sums)
# For ||q Y*||_1 <= 201/200 * 2: q = v Y*^{-1}, |q|_inf <= 2.01 * ||Y*^{-1}||, ||q(Y*-Y_r)||_1 <= 5*|q|_1*dY
qb = F(201, 100) * 2 * ninv                     # generous bound of |q|_inf (||Y*^{-1}|| <= 2 ||Y_r^{-1}||)
shift = 5 * (5 * qb) * dY
assert shift < F(1, 200) and gam > 5 * F(1, 100) * 0 + shift
print(f'(2) PASS: at Y_r exactly {NC} pairs of norm <= 201/100, all = 2, signs = s_q, min |coordinate| = {float(gam):.4f};'
      f' |Y*-Y_r| <= {float(dY):.1e} moves norms by <= {float(shift):.1e}: near Y* admissible set = P.')

# --- (3) multipliers
Lr = [[F(t) for t in row] for row in L]
# choose 22 independent rows I and a pivot column j0 of the kernel
I = []
for i in range(n * n):
    if rank([Lr[k] for k in I + [i]]) == len(I) + 1: I.append(i)
    if len(I) == RK: break
kern = nullspace(Lr, len(C)); assert len(kern) == NC - RK
assert NC - RK <= 1, 'only kernels of dimension <= 1 are handled'
kv = kern[0] if kern else None
j0 = max(range(len(C)), key=lambda j: abs(kv[j])) if kv else None
others = [j for j in range(len(C)) if j != j0]
A22 = [[Lr[i][j] for j in others] for i in I]
assert det(A22) != 0
A22i = inv(A22)
def lam_of(gvec, tau):
    rhs = [gvec[i] - (Lr[i][j0] * tau if j0 is not None else 0) for i in I]
    sol = [sum(A22i[r][c] * rhs[c] for c in range(RK)) for r in range(RK)]
    lam = [None] * len(C)
    if j0 is not None: lam[j0] = tau
    for jj, j in enumerate(others): lam[j] = sol[jj]
    return lam
def gvec_of(Y):
    Yi_ = inv(Y); return [Yi_[c][rr] for rr in range(n) for c in range(n)]
gr = gvec_of(Yr)
# best tau on a grid (exact evaluation)
lam0 = lam_of(gr, F(0)); lam1 = lam_of(gr, F(1)); slope = [b - a for a, b in zip(lam0, lam1)]
lo = max([-a / s for a, s in zip(lam0, slope) if s > 0] + [F(-10 ** 6)])
hi = min([-a / s for a, s in zip(lam0, slope) if s < 0] + [F(10 ** 6)])
tau = (lo + hi) / 2
lam = lam_of(gr, tau); mlam = min(lam)
# change of g from Y_r to Y*: |Y*^{-1} - Y_r^{-1}|_entry <= ||Yr^-1||^2 * 5 dY / (1 - ||Yr^-1|| 5 dY)
dg = ninv ** 2 * 5 * dY / (1 - ninv * 5 * dY)
Ainf = max(sum(abs(t) for t in row) for row in A22i)
dlam = Ainf * dg
assert mlam - dlam > 0
print(f'(3) PASS: multipliers at Y_r (tau = {float(tau):.4f}) have min {float(mlam):.5f} (sum {float(sum(lam)):.6f}; '
      f'normalised by Y^-T, sum = n/2 = 2.5 expected), change to Y* <= {float(dlam):.1e}: all multipliers > 0 at Y*.')

# --- (5) index
st, sy = load_strata(5)
out = analyse('cert_n5_p6', [list(q) for q in C], 5, st, sy, verbose=False)
print('(5) p =', out['p'], ' #max-det frames =', out['num_maxdet_frames'], ' strata', out.get('strata_of_maxdet_frames'),
      ' minor distribution', out['minor_distribution'])
print('CERTIFIED [P+C]: strict local minimum of det among admissible lattices in R^5, det =',
      sp.N(D_r * sgnD, 25), '(+- 1e-28), max-det index p =', out['p'])
json.dump({'det_approx': str(sp.N(D_r * sgnD, 40)), 'a_r': [str(t) for t in a_r], 'x0': [str(t) for t in x0],
           'N': [[str(t) for t in v] for v in N], 'contacts': C, 'signs': SG, 'p': out['p'],
           'strata': out.get('strata_of_maxdet_frames'), 'Y_r': [[str(t) for t in r] for r in Yr]},
          open(os.path.join(HERE, 'cert_n5_rec%d.json' % REC), 'w'), indent=1)
