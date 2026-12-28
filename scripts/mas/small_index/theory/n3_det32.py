"""n = 3 descent end point with det 3/2, 7 pairs, contact rank 6, p = 3 (explore.py 3 200 3).  Snap it to an exact
rational lattice in its contact family (same contact coefficients and facet signs), check admissibility, det and
contacts exactly, then search for first/second-order descent with exact certificates.
Usage: python3 n3_det32.py"""
import json, sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from fractions import Fraction as F
from localmin import first_order_milp, certify_descent
from second_order import search
from frames import analyse
from cp4.exact import det, vecmat, solve_affine, nullspace
from cp4.lattice import exact_short_vectors
R = [json.loads(l) for l in open(os.path.join(HERE, 'explore_n3_s3.jsonl'))]
r = [x for x in R if x['p'] == 3][0]; B = np.array(r['B']); n = 3
Bi = np.linalg.inv(B); bnd = np.floor(2.01 * np.abs(Bi).max(0)).astype(int)
Q = [q for q in itertools.product(*[range(-b, b + 1) for b in bnd]) if any(q) and q > tuple(-x for x in q)]
C = [q for q in Q if abs(np.abs(np.array(q) @ B).sum() - 2) < 1e-6]
print('float contacts', len(C))
rows = []; rhs = []
for q in C:
    v = np.array(q) @ B
    s = [int(np.sign(x)) if abs(x) > 1e-6 else 0 for x in v]
    rows.append([F(q[a] * s[c]) for a in range(n) for c in range(n)]); rhs.append(F(2))
    for c in range(n):
        if s[c] == 0:
            rows.append([F(q[a]) if cc == c else F(0) for a in range(n) for cc in range(n)]); rhs.append(F(0))
sol = solve_affine(rows, rhs)
x0, N = sol if isinstance(sol, tuple) else (sol, [])
print('family dimension', len(N))
# nearest rational point: x0 + sum a_i N_i with a_i = rounded least squares
Nf = np.array([[float(t) for t in v] for v in N]).T if N else np.zeros((9, 0))
a = np.linalg.lstsq(Nf, B.ravel() - np.array([float(t) for t in x0]), rcond=None)[0] if N else []
aq = [F(t).limit_denominator(20) for t in a]
y = [x0[i] + sum(aq[k] * N[k][i] for k in range(len(N))) for i in range(9)]
Y = [y[0:3], y[3:6], y[6:9]]
print('Y =', [[str(t) for t in row] for row in Y], 'det', det(Y))
sv = exact_short_vectors(Y, 2, 20); m = min(nn for _, nn in sv)
S = [list(q) for q, nn in sv if nn == 2]
print('exact lambda_1', m, 'pairs', len(S))
analyse('n3_det3/2', S, 3)
fun, H, nz = first_order_milp(Y, S)
print('first-order MILP min slope', fun, 'zero coords', nz)
print(json.dumps(search(Y, S, tries=8, samples=20000)))

# exact critical point of det on the contact family (the descent stops at a stationary point of det|_A)
import sympy as sp
syms = sp.symbols('a0:%d' % len(N))
ys = [sp.Rational(x0[i].numerator, x0[i].denominator) + sum(syms[k] * sp.Rational(N[k][i].numerator, N[k][i].denominator)
      for k in range(len(N))) for i in range(9)]
Dt = sp.Matrix(3, 3, ys).det()
grad = [sp.diff(Dt, s_) for s_ in syms]
solc = sp.solve(grad, syms, dict=True)
print('critical points of det on the family:', len(solc))
best = None
for so in solc:
    if not all(v.is_real for v in so.values()): continue
    if any(v.free_symbols for v in so.values()): print('positive-dimensional critical set', so); continue
    pt = [float(so[s_]) for s_ in syms]
    dist = np.linalg.norm(np.array(pt) - a)
    if best is None or dist < best[0]: best = (dist, so)
print('nearest critical point', best)
if best and all(v.is_rational for v in best[1].values()):
    aq = [F(int(sp.fraction(best[1][s_])[0]), int(sp.fraction(best[1][s_])[1])) for s_ in syms]
    y = [x0[i] + sum(aq[k] * N[k][i] for k in range(len(N))) for i in range(9)]
    Y = [y[0:3], y[3:6], y[6:9]]
    print('Y* =', [[str(t) for t in row] for row in Y], 'det', det(Y))
    sv = exact_short_vectors(Y, 2, 20); m = min(nn for _, nn in sv)
    S = [list(q) for q, nn in sv if nn == 2]
    print('exact lambda_1', m, 'pairs', len(S))
    analyse('n3_det3/2_critical', S, 3)
    fun, H, nz = first_order_milp(Y, S)
    print('first-order MILP min slope', fun, 'zero coords', nz)
    print(json.dumps(search(Y, S, tries=8, samples=20000)))
