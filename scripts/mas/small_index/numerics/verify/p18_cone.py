"""Critical-cone second-order test at the n=4 8/9 point, nonsingular zero-multiplier pieces:
d = B^{-1} w, w >= 0, w_i = 0 where lambda_i > 0. Copositivity of Q = (B^{-T} H B^{-1}) on that orthant face:
report the most negative value over extreme rays, pairs, and random simplex points."""
exec(open('p18_second.py').read().split('found = None')[0])
rng = np.random.default_rng(0)
worst = (np.inf, None); zcounts = {}
for u in itertools.product((1, -1), repeat=len(zl)):
    S = base.copy()
    for (k, j), uu in zip(zl, u): S[k, j] = uu
    B = np.array([[mins[k][i] * S[k, j] for i in range(n) for j in range(n)] for k in range(len(mins))], float)
    if np.linalg.svd(B, compute_uv=False)[-1] < 1e-9: continue
    Bi = np.linalg.inv(B); lam = Bi.T @ g
    Z = np.nonzero(np.abs(lam) < 1e-9)[0]; zcounts[len(Z)] = zcounts.get(len(Z), 0) + 1
    Q = (Bi[:, Z]).T @ H @ Bi[:, Z]
    W = np.abs(rng.normal(size=(200, len(Z)))); W = np.r_[np.eye(len(Z)), W]
    W /= np.linalg.norm(Bi[:, Z] @ W.T, axis=0)[:, None]
    vals = np.einsum('ij,jk,ik->i', W, Q, W)
    if vals.min() < worst[0]: worst = (vals.min(), u)
print('zero-multiplier counts per piece', zcounts)
print('most negative d^T H d (unit d) over sampled critical-cone points:', worst)
