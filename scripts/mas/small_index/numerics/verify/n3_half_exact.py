"""Exact look at the n=3 det-3/2 face: contacts and sign pattern from one stalled run; face parametrised exactly;
det polynomial on the face; exact rational point on the det-3/2 critical set; exact KKT multipliers there."""
import json, numpy as np, sympy as sp, itertools, math
n = 3
d = [json.loads(l) for l in open('../results/r3_random.jsonl') if json.loads(l).get('p') == 1][0]
C = d['contacts']; Yf = np.array(d['Y']); V = np.array(C) @ Yf; S = np.sign(V).astype(int)
ys = sp.symbols('y0:9'); Y = sp.Matrix(3, 3, ys)
eqs = [sum(S[k][j] * sum(C[k][r] * Y[r, j] for r in range(n)) for j in range(n)) - 2 for k in range(len(C))]
sol = sp.solve(eqs, ys, dict=True)[0]
free = [y for y in ys if y not in sol]; print('free params', free)
Yp = Y.subs(sol); f = sp.factor(Yp.det()); print('det on face =', f)
crit = sp.solve([sp.diff(f, x) for x in free], free, dict=True); print('critical set', crit)
# exact rational point on the flat near the run's point
vals = {free[0]: sp.Rational(-1, 2)}
for x in free[1:]:
    vals[x] = sp.Rational(round(float(Yf.ravel()[ys.index(x)]) * 64), 64)
Ye = Yp.subs(vals); print('Y exact =', Ye.tolist(), ' det =', Ye.det())
Yi = Ye.inv(); R = 2
bnd = [int(math.floor(R * max(abs(Yi[j, i]) for j in range(n)))) for i in range(n)]
pts = [q for q in itertools.product(*[range(-b, b + 1) for b in bnd]) if any(q)]
norms = {q: sum(abs(sum(q[r] * Ye[r, j] for r in range(n))) for j in range(n)) for q in pts}
print('coefficient bounds', bnd, ' lambda_1 =', min(norms.values()), ' #vectors of norm 2:', sum(1 for v in norms.values() if v == 2))
mins = [q for q, v in norms.items() if v == 2 and next(c for c in q if c) > 0]
print('contacts', sorted(mins), ' same as run:', sorted(map(tuple, C)) == sorted(mins))
B = sp.Matrix([[q[i] * sp.sign(sum(q[r] * Ye[r, j] for r in range(n))) for i in range(n) for j in range(n)] for q in mins])
g = sp.Matrix([[abs(Ye.det()) * Yi.T[i, j] for i in range(n) for j in range(n)]])
print('rank B', B.rank())
lam = (B * B.T).inv() * B * g.T
print('exact multipliers (B full row rank, unique):', list(lam), ' residual zero:', (lam.T * B - g) == sp.zeros(1, 9))
