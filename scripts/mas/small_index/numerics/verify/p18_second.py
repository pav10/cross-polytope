"""Second-order test at the n=4 8/9 point: search singular pieces P_u (g orthogonal to ker B_u) for a kernel
direction d with d^T H d < 0 (H = Hessian of |det|). Then Y*+td stays in P_u (B_u d = 0) for all t, det is a cubic
... polynomial in t with zero linear term and negative quadratic term: det(Y*+td) < 8/9 for all small t > 0.
Confirmed exactly with sympy for one rational d (exact det polynomial + exact admissibility margin argument)."""
exec(open('p18_point.py').read().split('stats = {')[0])
def hess(Yf):
    # Hessian of det at Yf as a 16x16 matrix, by exact formula d2 det = sum_{i!=k} det(row i -> e, row k -> f)
    H = np.zeros((16, 16))
    for a in range(16):
        for b in range(16):
            i, j = divmod(a, 4); k, l = divmod(b, 4)
            if i == k: continue
            M = Yf.copy(); M[i] = 0; M[i, j] = 1; M[k] = 0; M[k, l] = 1
            H[a, b] = np.linalg.det(M)
    return H
Yf = np.array(Y, float); H = sg * hess(Yf)
found = None; cnt = 0; negs = 0
for u in itertools.product((1, -1), repeat=len(zl)):
    S = base.copy()
    for (k, j), uu in zip(zl, u): S[k, j] = uu
    B = np.array([[mins[k][i] * S[k, j] for i in range(n) for j in range(n)] for k in range(len(mins))], float)
    _, s_, Vt = np.linalg.svd(B)
    K = Vt[s_ < 1e-9]
    if len(K) == 0: continue
    cnt += 1
    ev, evec = np.linalg.eigh(K @ H @ K.T)
    if ev[0] < -1e-9:
        negs += 1
        if found is None: found = (u, ev[0], K.T @ evec[:, 0])
print('singular pieces', cnt, ' with negative curvature on the kernel', negs)
if found:
    u, e, dv = found; print('piece', u, 'min eig', e)
    S = base.copy()
    for (k, j), uu in zip(zl, u): S[k, j] = uu
    B = sp.Matrix([[int(mins[k][i] * S[k, j]) for i in range(n) for j in range(n)] for k in range(len(mins))])
    K = B.nullspace()
    # rational d in exact kernel: least squares coefficients rounded
    Km = np.array([[float(x) for x in k] for k in K]).T
    c = np.linalg.lstsq(Km, dv, rcond=None)[0]
    cr = [sp.Rational(round(x * 1000), 1000) for x in c]
    D = sum((cr[i] * K[i] for i in range(len(K))), sp.zeros(16, 1))
    assert B * D == sp.zeros(16, 1)
    t = sp.Symbol('t')
    Dm = sp.Matrix(4, 4, list(D))
    pol = sp.expand(sp.Abs(1) * sg * (Y + t * Dm).det())
    print('exact |det(Y*+tD)| =', sp.Poly(pol, t).all_coeffs()[::-1], ' (coeffs t^0, t^1, ...)')
    # admissibility of Y*+tD for small t: contacts satisfy ||qY||_1 >= piece-linear = 2 exactly (B D = 0);
    # every other lattice vector has 3||qY*||_1 >= 7 (next norm) so stays > 2 for small t.
    rest = sorted(set(int(x) for x in N[m]) - {6})[:3]
    print('next values of 3||qY*||_1 in the box:', rest)
