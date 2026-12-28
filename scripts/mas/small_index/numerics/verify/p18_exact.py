"""Exact proof that the n=4 det-8/9 p=18 point is NOT a local minimum (independent of sidescent.py):
a piece P_u (polyhedral subset of the admissible set near Y*) and a rational direction d with B_u d >= 0,
g.d = 0 and |det(Y*+td)| = 8/9 - c t^2 + O(t^3), c > 0."""
exec(open('p18_cone.py').read().split('rng = np.random')[0])
u = (1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1)
S = base.copy()
for (k, j), uu in zip(zl, u): S[k, j] = uu
Bf = np.array([[mins[k][i] * S[k, j] for i in range(n) for j in range(n)] for k in range(len(mins))], float)
Bi = np.linalg.inv(Bf); lam = Bi.T @ g; Z = np.nonzero(np.abs(lam) < 1e-9)[0]
Q = Bi[:, Z].T @ H @ Bi[:, Z]
# minimise w^T Q w on the simplex by random search + projected steps
rng = np.random.default_rng(1); best = (np.inf, None)
for _ in range(20000):
    w = np.abs(rng.normal(size=len(Z))) * (rng.random(len(Z)) < 0.6)
    if w.sum() == 0: continue
    w /= w.sum(); v = w @ Q @ w
    if v < best[0]: best = (v, w)
print('min w^T Q w on simplex (sampled):', best[0])
w = best[1]
B = sp.Matrix([[int(mins[k][i] * S[k, j]) for i in range(n) for j in range(n)] for k in range(len(mins))])
lamx = B.T.LUsolve(gq.T)
print('exact multipliers: min', min(lamx), ' zeros at', [i for i in range(16) if lamx[i] == 0], ' float Z', list(Z))
W = sp.zeros(16, 1)
for a, i in enumerate(Z): W[int(i)] = sp.Rational(round(w[a] * 100), 100)
D = B.LUsolve(W)
assert all(x >= 0 for x in B * D) and (gq * D)[0] == 0
t = sp.Symbol('t'); Dm = sp.Matrix(4, 4, list(D))
pol = sp.Poly(sp.expand(sg * (Y + t * Dm).det()), t)
print('exact |det(Y*+tD)| coefficients t^0..t^4:', pol.all_coeffs()[::-1])
print('B D >= 0:', all(x >= 0 for x in B * D), ' g.D =', (gq * D)[0])
# other lattice vectors: exact enumeration to radius 7/3
R = sp.Rational(7, 3)
bnd = [int(math.floor(R * max(abs(Yi[j, i]) for j in range(n)))) for i in range(n)]
grid = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
N3 = np.abs(grid @ Yn).sum(1); mm = np.abs(grid).sum(1) > 0
print('3||qY*||_1 values <= 7 (radius 7/3 box):', sorted(set(int(x) for x in N3[mm] if x <= 7)), ' count with 6:', int((N3[mm] == 6).sum()))
