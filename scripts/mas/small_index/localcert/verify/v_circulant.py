"""Independent check of the n = 5 circulant data (claim 9) and the eutaxy-sum constant (claim 3).
Exact: rational arithmetic, rigorous coefficient bound |q_i| <= R * max_j |(Y^-1)_{ji}|."""
import itertools, sys
from fractions import Fraction as Fr
import sympy as sp

c = (-1, -4, 4, 5, 6); n = 5
Y = sp.Matrix(n, n, lambda i, j: c[(j - i) % n])
Yi = Y.inv()
detY = Y.det()
l1 = lambda v: sum(abs(x) for x in v)
R0 = min(l1(Y.row(i)) for i in range(n))          # upper bound on the minimum
bnd = [int(sp.floor(R0 * max(abs(Yi[j, i]) for j in range(n)))) for i in range(n)]
print('detY', detY, 'R0', R0, 'coefficient bounds', bnd)
vecs = {}
for q in itertools.product(*[range(-b, b + 1) for b in bnd]):
    if not any(q): continue
    v = sp.Matrix([q]) * Y
    vecs[q] = l1(v)
m = min(vecs.values())
mins = [q for q, v in vecs.items() if v == m]
pairs = []
for q in mins:
    if tuple(-x for x in q) not in pairs: pairs.append(q)
print('min l1 norm', m, 'minimal pairs', len(pairs))
sc = sp.Rational(2, m)
V = [list(sp.Matrix([q]) * Y * sc) for q in pairs]
print('zero coordinates among minimal vectors:', sum(1 for v in V for x in v if x == 0))
best, bi = 0, None
for T in itertools.combinations(range(len(pairs)), n):
    dq = abs(sp.Matrix([pairs[i] for i in T]).det())
    if dq > best: best, bi = dq, T
print('max-det frame index p =', best, 'frame', bi)
X = sp.Matrix([V[i] for i in bi])
print('det X =', X.det(), ' det Lambda =', abs(sc**n * detY), '=', sp.Rational(781, 2000) == abs(sc**n * detY))
# eutaxy: sum lam_q sigma_q^T v_q = I, sigma_q = sign(v_q) (no zeros)
lam = sp.symbols('l0:%d' % len(V))
M = sp.zeros(n, n)
for l, v in zip(lam, V):
    s = sp.Matrix([[sp.sign(x) for x in v]])
    M += l * s.T * sp.Matrix([v])
eqs = [M[i, j] - (1 if i == j else 0) for i in range(n) for j in range(n)]
sol = sp.solve(eqs, lam, dict=True)
print('eutaxy linear system solutions:', len(sol))
if sol:
    s = sol[0]
    free = [l for l in lam if l not in s]
    vals = [s.get(l, l) for l in lam]
    print('free params', free)
    if not free:
        print('multipliers min', min(vals), 'all positive', all(v > 0 for v in vals), 'sum', sum(vals))
