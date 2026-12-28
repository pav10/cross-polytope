"""Independent replay checker for localcert covers (n = 4, set 200 leaves).

Uses lc.Cover ONLY to produce the list of closed boxes (record=True) and the initial box.  Everything that decides
is re-derived here with separate code: the leaf family is rebuilt with sympy from the pickle, enclosures are exact
centred Taylor forms computed by sympy (not flint), the LP certificates are produced by a different dual LP and
checked exactly here, the Krawczyk operator is reimplemented, and the cell bounding box is checked by exact vertex
enumeration.  Usage: python3 replay.py LEAF T_EPS_SIGN   e.g.  python3 replay.py 4 -1/10000
"""
import sys, os, pickle, itertools, time
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
LC = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(LC, '..', '..', '..', '..'))
sys.path.insert(0, LC)

DS = Fr('0.80822000090353537300824717153')
li = int(sys.argv[1]); eps = Fr(sys.argv[2])
T = 4 * (DS + eps)
n, p = 4, 4
R = pickle.load(open(ROOT + '/results/stageB_11/set_00200.pkl', 'rb'))
lf = R['leaves'][li]
idx = sorted(lf['signs'])
C = [[Fr(x, p) for x in R['S'][k]] for k in idx]
SG = [lf['signs'][k] for k in idx]
d = len(lf['basis'])
ts = sp.symbols('t0:%d' % d)
X = sp.Matrix(n, n, lambda i, j: sp.Rational(Fr(lf['x0'][i * n + j])) +
              sum(sp.Rational(Fr(lf['basis'][k][i * n + j])) * ts[k] for k in range(d)))
f = sp.expand(X.det())
# leaf identities and cell rows (affine in t)
rows = []
for c, s in zip(C, SG):
    v = (sp.Matrix([[sp.Rational(x) for x in c]]) * X)
    assert sp.expand(sum(s[j] * v[j] for j in range(n)) - 2) == 0
    for j in range(n):
        if s[j] == 0:
            assert sp.expand(v[j]) == 0
        else:
            e = sp.Poly(sp.expand(s[j] * v[j]), *ts)
            g0 = Fr(str(e.coeff_monomial(1)))
            g = [Fr(str(e.coeff_monomial(ts[k]))) for k in range(d)]
            rows.append((g0, g))
tau = [[s if s else 1 for s in sg] for sg in SG]
lowW = Fr(2 ** n * p, 24)


def taylor(expr, c):
    """coefficients of expr(c + h) as {monomial: Fraction}."""
    sub = sp.expand(expr.subs({ts[k]: ts[k] + sp.Rational(c[k]) for k in range(d)}, simultaneous=True))
    P = sp.Poly(sub, *ts)
    return {m: Fr(str(a)) for m, a in P.terms()}


def encl(coefs, r):
    a0 = coefs.get((0,) * d, Fr(0))
    rem = sum(abs(a) * np.prod([r[k] ** m[k] for k in range(d)], dtype=object) for m, a in coefs.items() if any(m))
    return a0 - rem, a0 + rem


def window_out(lo, hi):
    return not ((hi >= lowW and lo < T) or (lo <= -lowW and hi > -T))


grads = [sp.diff(f, t) for t in ts]
hess = [[sp.diff(grads[k], ts[l]) for l in range(d)] for k in range(d)]
adjX = X.adjugate()


def farkas(A, b, U):
    """A x <= b, |x_i| <= U_i.  Own dual LP: min z.b + U.s, -s <= A^T z <= s, z >= 0, sum z = 1.  Exact check."""
    m, N = len(A), len(U)
    Af = np.array([[float(x) for x in r] for r in A]); bf = np.array([float(x) for x in b]); Uf = np.array([float(u) for u in U])
    # vars z (m), s (N)
    cvec = np.concatenate([bf, Uf])
    Aub = np.block([[Af.T, -np.eye(N)], [-Af.T, -np.eye(N)]])
    res = linprog(cvec, A_ub=Aub, b_ub=np.zeros(2 * N), A_eq=np.concatenate([np.ones(m), np.zeros(N)])[None, :],
                  b_eq=[1.0], bounds=[(0, None)] * (m + N), method='highs')
    if res.status != 0 or res.fun >= 0:
        return False
    for den in (2 ** 20, 2 ** 30, 2 ** 40):
        z = [Fr(round(x * den), den) for x in res.x[:m]]
        z = [max(Fr(0), x) for x in z]
        rr = [sum(z[i] * A[i][j] for i in range(m)) for j in range(N)]
        if sum(zi * bi for zi, bi in zip(z, b)) < -sum(abs(x) * u for x, u in zip(rr, U)):
            return True
    return False


def cell_lp(lo, hi):
    A, b = [], []
    for g0, g in rows:
        A.append([-x for x in g]); b.append(g0)
    for k in range(d):
        e = [Fr(0)] * d; e[k] = Fr(1); A.append(e); b.append(hi[k])
        e = [Fr(0)] * d; e[k] = Fr(-1); A.append(e); b.append(-lo[k])
    return farkas(A, b, [max(abs(lo[k]), abs(hi[k])) for k in range(d)])


def adjeut(c, r, flo, fhi):
    s = 1 if flo > 0 else -1
    N = len(C)
    A, b = [], []
    for a in range(n):
        for bb in range(n):
            elo, ehi = encl(taylor(s * adjX[a, bb], c), r)
            row = [Fr(tau[q][a]) * C[q][bb] for q in range(N)]
            A.append(row); b.append(ehi)
            A.append([-x for x in row]); b.append(-elo)
    mn, mx = min(abs(flo), abs(fhi)), max(abs(flo), abs(fhi))
    A.append([Fr(1)] * N); b.append(Fr(n, 2) * mx)
    A.append([Fr(-1)] * N); b.append(-Fr(n, 2) * mn)
    for q in range(N):
        e = [Fr(0)] * N; e[q] = Fr(-1); A.append(e); b.append(Fr(0))
    return farkas(A, b, [Fr(n, 2) * mx] * N)


def hess_test(c, r, flo, fhi, u=None):
    if not (flo > 0 or fhi < 0):
        return False
    s = 1 if flo > 0 else -1
    if u is None:
        H = np.array([[float(hess[k][l].subs({ts[m]: sp.Rational(c[m]) for m in range(d)})) for l in range(d)] for k in range(d)])
        w, V = np.linalg.eigh(s * H)
        if w[0] >= 0:
            return False
        u = [Fr(round(x * 4096), 4096) for x in V[:, 0] / np.abs(V[:, 0]).max()]
    Q = sp.expand(sum(sp.Rational(u[k]) * sp.Rational(u[l]) * hess[k][l] for k in range(d) for l in range(d)))
    qlo, qhi = encl(taylor(Q, c), r)
    return (s > 0 and qhi < 0) or (s < 0 and qlo > 0)


def krawczyk(lo, hi):
    """own Krawczyk: returns ('empty'|'in'|'none', Klo, Khi)."""
    c = [(a + b) / 2 for a, b in zip(lo, hi)]; r = [(b - a) / 2 for a, b in zip(lo, hi)]
    sub = {ts[m]: sp.Rational(c[m]) for m in range(d)}
    g0 = [Fr(str(gk.subs(sub))) for gk in grads]
    H = np.array([[float(hess[k][l].subs(sub)) for l in range(d)] for k in range(d)])
    if np.linalg.cond(H) > 1e12:
        return 'none', None, None
    Yf = np.linalg.inv(H)
    Y = [[Fr(x).limit_denominator(2 ** 24) for x in row] for row in Yf]
    HI = [[encl(taylor(hess[k][l], c), r) for l in range(d)] for k in range(d)]
    Klo, Khi = [], []
    for i in range(d):
        ctr = c[i] - sum(Y[i][k] * g0[k] for k in range(d))
        rad = Fr(0)
        for j in range(d):
            mlo = mhi = Fr(int(i == j))
            for k in range(d):
                a, b = HI[k][j]
                if Y[i][k] >= 0:
                    mlo -= Y[i][k] * b; mhi -= Y[i][k] * a
                else:
                    mlo -= Y[i][k] * a; mhi -= Y[i][k] * b
            rad += max(abs(mlo), abs(mhi)) * r[j]
        Klo.append(ctr - rad); Khi.append(ctr + rad)
    if any(Klo[i] > hi[i] or Khi[i] < lo[i] for i in range(d)):
        return 'empty', Klo, Khi
    return 'none', Klo, Khi


def recheck(lo, hi, reason, data):
    c = [(a + b) / 2 for a, b in zip(lo, hi)]; r = [(b - a) / 2 for a, b in zip(lo, hi)]
    if reason == 'outside':
        g0, g = rows[data]
        return g0 + sum(g[k] * c[k] + abs(g[k]) * r[k] for k in range(d)) < 0
    if reason == 'cell_lp':
        return cell_lp(lo, hi)
    fl, fh = encl(taylor(f, c), r)
    if reason == 'window':
        return window_out(fl, fh)
    if reason == 'grad':
        lo_, hi_ = encl(taylor(grads[data], c), r)
        return lo_ > 0 or hi_ < 0
    if reason == 'hess':
        return hess_test(c, r, fl, fh, data)
    if reason == 'adjeut':
        return (fl > 0 or fh < 0) and adjeut(c, r, fl, fh)
    if reason == 'krawczyk':
        return krawczyk(lo, hi)[0] == 'empty'
    if reason == 'newton':
        blo, bhi = list(lo), list(hi)
        for it in range(12):
            kind, Klo, Khi = krawczyk(blo, bhi)
            if kind == 'empty':
                return True
            if Klo is None:
                return False
            E = 2 ** 64
            nlo = [Fr((max(a, b) * E).__floor__(), E) for a, b in zip(blo, Klo)]
            nhi = [Fr((min(a, b) * E).__ceil__(), E) for a, b in zip(bhi, Khi)]
            if any(a > b for a, b in zip(nlo, nhi)):
                return True
            blo, bhi = nlo, nhi
            c2 = [(a + b) / 2 for a, b in zip(blo, bhi)]; r2 = [(b - a) / 2 for a, b in zip(blo, bhi)]
            fl2, fh2 = encl(taylor(f, c2), r2)
            if window_out(fl2, fh2) or hess_test(c2, r2, fl2, fh2):
                return True
        return False
    return None


def cell_bbox():
    """exact bounding box of the cell (a bounded polytope) by vertex enumeration over d-subsets of rows."""
    lo = [None] * d; hi = [None] * d; nv = 0
    for sub in itertools.combinations(range(len(rows)), d):
        M = sp.Matrix([[sp.Rational(x) for x in rows[i][1]] for i in sub])
        if M.det() == 0:
            continue
        v = M.solve(sp.Matrix([-sp.Rational(rows[i][0]) for i in sub]))
        v = [Fr(str(x)) for x in v]
        if all(g0 + sum(g[k] * v[k] for k in range(d)) >= 0 for g0, g in rows):
            nv += 1
            for k in range(d):
                lo[k] = v[k] if lo[k] is None else min(lo[k], v[k])
                hi[k] = v[k] if hi[k] is None else max(hi[k], v[k])
    return lo, hi, nv


if __name__ == '__main__':
    from lc import Leaf, Cover, tight_box
    t0 = time.time()
    L = Leaf(n, p, [tuple(c) for c in C], SG, lf['x0'], lf['basis'])
    box = tight_box(L)[:2]
    cv = Cover(L, T, record=True, max_boxes=20000); cv.iso = eps > 0
    ok = cv.run(box=box)
    print('lc verdict', ok, 'isolated', cv.isolated, cv.stats, flush=True)
    # 1. cell inside the initial box (exact vertex enumeration)
    clo, chi, nv = cell_bbox()
    print('cell vertices', nv, 'cell bbox inside initial box:',
          all(box[0][k] <= clo[k] and chi[k] <= box[1][k] for k in range(d)), flush=True)
    # 2. tiling: closed boxes + iso boxes inside the box, interior-disjoint, total volume = box volume
    allb = [(lo, hi) for lo, hi, _, _ in cv.cert] + [(lo, hi) for lo, hi, _ in cv.iso_boxes] + list(cv.open_boxes)
    vol = lambda lo, hi: np.prod([b - a for a, b in zip(lo, hi)], dtype=object)
    inside = all(box[0][k] <= lo[k] <= hi[k] <= box[1][k] for lo, hi in allb for k in range(d))
    disj = all(any(a[1][k] <= b[0][k] or b[1][k] <= a[0][k] for k in range(d))
               for a, b in itertools.combinations(allb, 2))
    print('boxes', len(allb), 'inside', inside, 'pairwise interior-disjoint', disj,
          'volume sum == box volume', sum(vol(*b) for b in allb) == vol(*box), flush=True)
    # 3. recheck every closure with own code
    bad, cnt = [], {}
    for lo, hi, reason, data in cv.cert:
        okb = recheck(lo, hi, reason, data)
        cnt[(reason, okb)] = cnt.get((reason, okb), 0) + 1
        if not okb:
            bad.append((reason, [float(x) for x in lo], [float(x) for x in hi]))
    print('recheck', cnt, 'failures', len(bad), flush=True)
    for b in bad[:10]:
        print('  FAIL', b)
    print('iso boxes', len(cv.iso_boxes), 'open', len(cv.open_boxes), 'seconds', round(time.time() - t0, 1))
