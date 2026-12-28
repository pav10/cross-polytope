"""Local per-leaf certificates (track "localcert", 28 Dec 2026).

A B1 leaf L is an affine family X(t) = X0 + sum_k t_k N_k (n x n frame matrices, t in R^d) with a fixed contact set
S (frame coordinates q, contacts v_q = q X), fixed supporting facets sigma_q (frame rows: exact faces) and the
closed cell P = {t : sigma_qj (q X(t))_j >= 0 for sigma_qj != 0}.  The leaf equations hold identically in t.

Necessary conditions at a critical frame X = X(t*) lying in L (all [P], see REPORT.md section 2):
  (W)  2p/3 <= |f(t*)|, f = det X(t)                          (THEORY Cor 1.8; critical lattices are admissible)
  (G)  grad f(t*) = 0                                          (STATUS Thm B.1': local minimum of |det| on A')
  (H)  sign(f) * Hess f(t*) is positive semidefinite           (same; second order, cf. RANK_ONE Lemma 6)
  (E)  exists lambda >= 0, sum lambda = n/2, sum_q lambda_q tau_q^T (q X) = I and sum_q lambda_q X tau_q^T q = I
       for any facet choice tau_q in {+-1}^n supporting q X   (THEORY Thm 5.2 + STATUS Lemma B.6')
  (P)  t* in P.
A box B (rational centre c, radius r) is closed if on B one of these fails identically, decided in exact rational
arithmetic: interval enclosures of polynomials by the centred Taylor form (exact Taylor shift in flint.fmpq_mpoly,
remainder = sum |a_alpha| r^alpha), and Farkas certificates checked in integers for the LPs.
A leaf is certified for the threshold T if a finite family of closed boxes covers B0 (an a-priori box containing P):
then L contains no critical frame with |det X| < T.
"""
import itertools, math, time
from fractions import Fraction as Fr
import numpy as np
import flint
from scipy.optimize import linprog

fq = flint.fmpq


def to_fq(x):
    x = Fr(x)
    return fq(x.numerator, x.denominator)


def fq_to_fr(x):
    return Fr(int(x.p), int(x.q))


# ----------------------------------------------------------------------------------------------------------------
# exact linear algebra helpers
def rref_solve_left_inverse(B):
    """B: list of d vectors of length m (Fractions), independent. Returns P (d x m) with P B^T = I exactly."""
    d, m = len(B), len(B[0])
    # P = (B B^T)^{-1} B
    G = [[sum(B[i][k] * B[j][k] for k in range(m)) for j in range(d)] for i in range(d)]
    # invert G by Gauss-Jordan
    A = [row[:] + [Fr(int(i == j)) for j in range(d)] for i, row in enumerate(G)]
    for c in range(d):
        piv = next(r for r in range(c, d) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(d):
            if r != c and A[r][c] != 0:
                fct = A[r][c]
                A[r] = [x - fct * y for x, y in zip(A[r], A[c])]
    Gi = [row[d:] for row in A]
    return [[sum(Gi[i][j] * B[j][k] for j in range(d)) for k in range(m)] for i in range(d)]


# ----------------------------------------------------------------------------------------------------------------
class Leaf:
    def __init__(self, n, p, C, sigma, x0, basis, name='leaf', check=True):
        """C: contacts in frame coordinates (tuples of Fractions); sigma: their sign vectors (frame rows may have 0 =
        exact face); x0 (n*n), basis (d vectors of n*n): the affine family, row-major X."""
        self.n, self.p, self.name = n, p, name
        self.C = [tuple(Fr(x) for x in c) for c in C]
        self.sigma = [tuple(int(s) for s in sg) for sg in sigma]
        self.x0 = [Fr(x) for x in x0]
        self.basis = [[Fr(x) for x in b] for b in basis]
        self.d = d = len(self.basis)
        self.ctx = flint.fmpq_mpoly_ctx.get(('t', max(d, 1)), 'lex')
        g = self.ctx.gens() if d else ()
        self.X = [[self.ctx.from_dict({(0,) * max(d, 1): to_fq(self.x0[i * n + j])}) +
                   sum((to_fq(self.basis[k][i * n + j]) * g[k] for k in range(d)), self.ctx.from_dict({}))
                   for j in range(n)] for i in range(n)]
        self.f = self._det(self.X)
        # affine contact coordinates: v_qj(t) = const + vec . t
        self.vaff = []
        for q in self.C:
            row = []
            for j in range(n):
                c0 = sum(q[i] * self.x0[i * n + j] for i in range(n))
                vec = [sum(q[i] * self.basis[k][i * n + j] for i in range(n)) for k in range(d)]
                row.append((c0, vec))
            self.vaff.append(row)
        # cell rows g0 + g.t >= 0
        self.rows = []
        for qi, (q, sg) in enumerate(zip(self.C, self.sigma)):
            for j in range(n):
                c0, vec = self.vaff[qi][j]
                if sg[j] != 0:
                    self.rows.append((sg[j] * c0, [sg[j] * x for x in vec]))
                elif check:
                    assert c0 == 0 and all(x == 0 for x in vec), 'exact-face zero not identical'
            if check:
                s0 = sum(sg[j] * self.vaff[qi][j][0] for j in range(n))
                sv = [sum(sg[j] * self.vaff[qi][j][1][k] for j in range(n)) for k in range(d)]
                assert s0 == 2 and all(x == 0 for x in sv), 'facet equation not identical in t'
        # facet choice tau for eutaxy: zeros -> +1 (any supporting facet is allowed by THEORY Thm 5.2)
        self.tau = [tuple(s if s else 1 for s in sg) for sg in self.sigma]

    def adj(self):
        """adj X(t) as n x n flint polynomials: adj_ij = (-1)^(i+j) det(X without row j and column i)."""
        if not hasattr(self, '_adj'):
            n = self.n
            A = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    sub = [[self.X[r][c] for c in range(n) if c != i] for r in range(n) if r != j]
                    m = self._det(sub) if n > 1 else self.ctx.from_dict({(0,) * max(self.d, 1): fq(1)})
                    A[i][j] = m if (i + j) % 2 == 0 else -m
            self._adj = A
        return self._adj

    def _det(self, M):
        n = len(M)
        memo = {}

        def minor(r, cols):          # det of rows r.., columns cols (tuple)
            if r == n:
                return self.ctx.from_dict({(0,) * max(self.d, 1): fq(1)})
            key = (r, cols)
            if key in memo:
                return memo[key]
            tot = self.ctx.from_dict({})
            for idx, c in enumerate(cols):
                e = M[r][c]
                if e.is_zero():
                    continue
                sub = minor(r + 1, cols[:idx] + cols[idx + 1:])
                tot = tot + e * sub if idx % 2 == 0 else tot - e * sub
            memo[key] = tot
            return tot
        return minor(0, tuple(range(n)))

    # a-priori box B0 [P]: t = P (x - x0) for x in the affine span; each frame row has ||X_i||_1 = 2 on the closed cell
    def apriori_box(self):
        n, d = self.n, self.d
        P = rref_solve_left_inverse(self.basis)
        lo, hi = [], []
        for k in range(d):
            ctr = -sum(P[k][m] * self.x0[m] for m in range(n * n))
            rad = sum(2 * max(abs(P[k][i * n + j]) for j in range(n)) for i in range(n))
            lo.append(ctr - rad); hi.append(ctr + rad)
        return lo, hi

    def Xnum(self, t):
        n = self.n
        x = np.array([float(v) for v in self.x0]) + (np.array(t, float) @ np.array([[float(v) for v in b] for b in self.basis]) if self.d else 0)
        return x.reshape(n, n)


# ----------------------------------------------------------------------------------------------------------------
# interval enclosure of a polynomial on a box by the centred Taylor form (exact)
def shift(P, ctx, c):
    g = ctx.gens()
    return P.compose(*[g[k] + to_fq(c[k]) for k in range(len(c))])


def enclose_shifted(F, ctx, r):
    """F already shifted to the box centre; r radii (fmpq list). Returns (lo, hi) exact fmpq."""
    d = F.to_dict()
    z = tuple([0] * ctx.nvars())
    a0 = d.pop(z, fq(0))
    if not d:
        return a0, a0
    A = ctx.from_dict({m: abs(v) for m, v in d.items()})
    rem = A(*r)
    return a0 - rem, a0 + rem


def rat_round(x, den=2 ** 20):
    return Fr(round(x * den), den)


# ----------------------------------------------------------------------------------------------------------------
# exact Farkas check (integers). System: A_eq x = b_eq, A_ub x <= b_ub, |x_i| <= U_i (implied by the system).
def farkas_check(Aeq, beq, Aub, bub, U, y, z):
    """Aeq, Aub: lists of rows (lists of Fractions); y (eq multipliers, any sign), z (ub multipliers, >= 0): Fractions.
    Returns True iff y.beq + z.bub < -sum |r_i| U_i with r = y Aeq + z Aub (exact): then the system is infeasible."""
    if any(v < 0 for v in z):
        return False
    m = len(U)
    r = [Fr(0)] * m
    val = Fr(0)
    for yi, row, b in zip(y, Aeq, beq):
        if yi:
            val += yi * b
            for i, a in row.items() if isinstance(row, dict) else enumerate(row):
                if a:
                    r[i] += yi * a
    for zi, row, b in zip(z, Aub, bub):
        if zi:
            val += zi * b
            for i, a in row.items() if isinstance(row, dict) else enumerate(row):
                if a:
                    r[i] += zi * a
    slack = sum(abs(ri) * Ui for ri, Ui in zip(r, U))
    return val < -slack


def lp_farkas(Aeq, beq, Aub, bub, U, den=2 ** 24):
    """Float phase-1 LP; if infeasible, return rational multipliers (y, z) passing farkas_check, else None.
    Rows are dicts {var: Fraction}.  Only the exact check decides."""
    m = len(U)
    ne, nu = len(Aeq), len(Aub)
    # variables: x (m, bounded by U), e+ e- (ne), s (nu)
    from scipy.sparse import coo_matrix
    N = m + 2 * ne + nu
    c = np.zeros(N); c[m:] = 1.0
    def coo(rows, nr, extra):
        I, J, Vv = [], [], []
        for i, row in enumerate(rows):
            for j, a in row.items():
                I.append(i); J.append(j); Vv.append(float(a))
        for i, j, v in extra:
            I.append(i); J.append(j); Vv.append(v)
        return coo_matrix((Vv, (I, J)), shape=(nr, N)).tocsr()
    AE = coo(Aeq, ne, [(i, m + i, 1.0) for i in range(ne)] + [(i, m + ne + i, -1.0) for i in range(ne)]) if ne else None
    AU = coo(Aub, nu, [(i, m + 2 * ne + i, -1.0) for i in range(nu)]) if nu else None
    bounds = [(-float(u), float(u)) for u in U] + [(0, None)] * (2 * ne + nu)
    res = linprog(c, A_ub=AU, b_ub=np.array([float(b) for b in bub]) if nu else None,
                  A_eq=AE, b_eq=np.array([float(b) for b in beq]) if ne else None,
                  bounds=bounds, method='highs')
    if res.status != 0 or res.fun < 1e-9:
        return None
    ye = res.eqlin.marginals if ne else np.zeros(0)
    zu = res.ineqlin.marginals if nu else np.zeros(0)
    # normalise and try both sign conventions; the exact check is the only judge
    sc = max(np.abs(ye).max() if ne else 0, np.abs(zu).max() if nu else 0, 1e-12)
    for sgn in (1, -1):
        y = [rat_round(sgn * v / sc, den) for v in ye]
        z = [max(Fr(0), rat_round(-sgn * v / sc, den)) for v in zu]
        if farkas_check(Aeq, beq, Aub, bub, U, y, z):
            return y, z
    return None


# ----------------------------------------------------------------------------------------------------------------
def eutaxy_box_system(L, lo, hi, cell_rows=True):
    key = ('_eut_static', cell_rows)
    if not hasattr(L, '_cache'):
        L._cache = {}
    if key not in L._cache:
        L._cache[key] = _eutaxy_static(L, cell_rows)
    Aeq, beq, Aub0, bub0 = L._cache[key]
    n, d, N = L.n, L.d, len(L.C)
    Lam = Fr(n, 2)
    lam = lambda q: q
    W = lambda q, k: N + q * d + k
    Aub, bub = list(Aub0), list(bub0)
    tv = lambda k: N + N * d + k               # explicit t variables, Lam t_k = sum_q W_qk (static equality)
    for k in range(d):
        a_, b_ = lo[k], hi[k]
        Aub.append({tv(k): Fr(1)}); bub.append(b_)
        Aub.append({tv(k): Fr(-1)}); bub.append(-a_)
        for q in range(N):
            # lambda_q (t_k - a) >= 0 ; lambda_q (b - t_k) >= 0
            Aub.append({W(q, k): Fr(-1), lam(q): a_} if a_ else {W(q, k): Fr(-1)}); bub.append(Fr(0))
            Aub.append({W(q, k): Fr(1), lam(q): -b_} if b_ else {W(q, k): Fr(1)}); bub.append(Fr(0))
            # (Lam - lambda_q)(t_k - a) >= 0:  -Lam t + W - a lam <= -Lam a
            row = {tv(k): -Lam, W(q, k): Fr(1)}
            if a_:
                row[lam(q)] = -a_
            Aub.append(row); bub.append(-Lam * a_)
            # (Lam - lambda_q)(b - t_k) >= 0:  Lam t + b lam - W <= Lam b
            row = {tv(k): Lam, W(q, k): Fr(-1)}
            if b_:
                row[lam(q)] = b_
            Aub.append(row); bub.append(Lam * b_)
    U = ([Lam] * N + [Lam * max(abs(lo[k]), abs(hi[k])) for q in range(N) for k in range(d)]
         + [max(abs(lo[k]), abs(hi[k])) for k in range(d)])
    return Aeq, beq, Aub, bub, U


def _eutaxy_static(L, cell_rows=True):
    """Linear relaxation of (E) on the box [lo, hi]: variables lambda_q (index q) and W_qk = lambda_q t_k
    (index N + q*d + k).  Returns (Aeq, beq, Aub, bub, U) with dict rows."""
    n, d, N = L.n, L.d, len(L.C)
    lam = lambda q: q
    W = lambda q, k: N + q * d + k
    m = N + N * d
    Aeq, beq, Aub, bub = [], [], [], []
    # X(t) entries: X_ab = x0[ab] + sum_k t_k N_k[ab]
    x0 = L.x0; B = L.basis
    for a in range(n):
        for b in range(n):
            # left identity: sum_q tau_qa (q X)_b = delta_ab
            row = {}
            for qi, q in enumerate(L.C):
                ta = L.tau[qi][a]
                c0, vec = L.vaff[qi][b]
                if c0:
                    row[lam(qi)] = row.get(lam(qi), 0) + ta * c0
                for k in range(d):
                    if vec[k]:
                        row[W(qi, k)] = row.get(W(qi, k), 0) + ta * vec[k]
            Aeq.append(row); beq.append(Fr(int(a == b)))
            # right identity: sum_q (X tau_q^T)_a q_b = sum_q (sum_j X_aj tau_qj) q_b
            row = {}
            for qi, q in enumerate(L.C):
                if q[b] == 0:
                    continue
                c0 = sum(x0[a * n + j] * L.tau[qi][j] for j in range(n)) * q[b]
                if c0:
                    row[lam(qi)] = row.get(lam(qi), 0) + c0
                for k in range(d):
                    ck = sum(B[k][a * n + j] * L.tau[qi][j] for j in range(n)) * q[b]
                    if ck:
                        row[W(qi, k)] = row.get(W(qi, k), 0) + ck
            Aeq.append(row); beq.append(Fr(int(a == b)))
    Lam = Fr(n, 2)                       # trace of the identity: sum lambda_q = n/2 (= 2 for n = 4)
    Aeq.append({lam(q): Fr(1) for q in range(N)}); beq.append(Lam)
    for q in range(N):
        Aub.append({lam(q): Fr(-1)}); bub.append(Fr(0))                    # lambda >= 0
        if cell_rows:
            for g0, g in L.rows:                                             # lambda_q * (g0 + g.t) >= 0
                row = {lam(q): -g0} if g0 else {}
                for k in range(d):
                    if g[k]:
                        row[W(q, k)] = -g[k]
                if row:
                    Aub.append(row); bub.append(Fr(0))
    tv = lambda k: N + N * d + k
    for k in range(d):
        row = {W(q, k): Fr(1) for q in range(N)}; row[tv(k)] = -Lam
        Aeq.append(row); beq.append(Fr(0))
    for g0, g in L.rows:
        row = {tv(k): -g[k] for k in range(d) if g[k]}
        if row:
            Aub.append(row); bub.append(g0)
    for row in Aeq + Aub:
        for key in [k for k, v in row.items() if v == 0]:
            del row[key]
    return Aeq, beq, Aub, bub


def cell_box_system(L, lo, hi):
    """box intersect cell, variables t."""
    d = L.d
    Aub, bub = [], []
    for g0, g in L.rows:
        row = {k: -g[k] for k in range(d) if g[k]}
        if row:
            Aub.append(row); bub.append(g0)
    for k in range(d):
        Aub.append({k: Fr(1)}); bub.append(hi[k])
        Aub.append({k: Fr(-1)}); bub.append(-lo[k])
    U = [max(abs(lo[k]), abs(hi[k])) for k in range(d)]
    return [], [], Aub, bub, U


def tight_box(L, margin=Fr(1, 2 ** 10)):
    """Shrink the a-priori box to the cell's bounding box.  Each new bound b is accepted only with an exact Farkas
    certificate that {cell, B0, t_k >= b} (resp. <= b) is empty.  Returns (lo, hi, n_certified) or None if the cell
    itself is certified empty."""
    lo, hi = L.apriori_box()
    d = L.d
    _, _, Aub, bub, U = cell_box_system(L, lo, hi)
    if lp_farkas([], [], Aub, bub, U) is not None:
        return None
    A = np.zeros((len(Aub), d)); bb = np.array([float(x) for x in bub])
    for i, row in enumerate(Aub):
        for j, a in row.items():
            A[i, j] = float(a)
    ncert = 0
    nlo, nhi = list(lo), list(hi)
    for k in range(d):
        for sgn in (1, -1):
            c = np.zeros(d); c[k] = -sgn
            res = linprog(c, A_ub=A, b_ub=bb, bounds=[(None, None)] * d, method='highs')
            if res.status != 0:
                continue
            v = -res.fun * sgn                     # max t_k (sgn=1) or min t_k (sgn=-1)
            b = rat_round(v + sgn * float(margin), 2 ** 12)
            if (sgn == 1 and b >= hi[k]) or (sgn == -1 and b <= lo[k]):
                continue
            # certify {cell, box, sgn*t_k >= sgn*b} empty
            extra = ({k: Fr(-1)}, -b) if sgn == 1 else ({k: Fr(1)}, b)
            if lp_farkas([], [], Aub + [extra[0]], bub + [extra[1]], U) is not None:
                ncert += 1
                if sgn == 1:
                    nhi[k] = b
                else:
                    nlo[k] = b
    return nlo, nhi, ncert


# ----------------------------------------------------------------------------------------------------------------
class Cover:
    """Interval cover of a leaf for the threshold T (exact).  reasons: outside, cell_lp, window, grad, hess, eutaxy."""

    def __init__(self, L, T, max_boxes=20000, eutaxy_every=1, use=('cell', 'window', 'grad', 'hess', 'adjeut', 'krawczyk', 'eutaxy'),
                 time_limit=None, record=False):
        self.L, self.T = L, Fr(T)
        self.lowW = Fr(2 ** L.n * L.p, math.factorial(L.n))   # |det X| = p det(Lambda) >= p vol(C_n) [P]
        self.max_boxes, self.eutaxy_every, self.use = max_boxes, eutaxy_every, set(use)
        self.time_limit = time_limit
        self.stats = {k: 0 for k in ('outside', 'cell_lp', 'window', 'grad', 'adjeut', 'krawczyk', 'newton', 'hess', 'eutaxy', 'split', 'open')}
        self.record = record
        self.cert = []
        self.iso = False
        self.stats['iso'] = 0
        d = L.d
        self.grad = [L.f.derivative(k) for k in range(d)]

    # -- building blocks (all exact) ------------------------------------------------------------------------------
    def _shifted(self, lo, hi):
        L = self.L
        c = [(a + b) / 2 for a, b in zip(lo, hi)]
        r = [(b - a) / 2 for a, b in zip(lo, hi)]
        return c, r, [to_fq(x) for x in r], shift(L.f, L.ctx, c)

    def _window_out(self, flo, fhi):
        """True iff [flo, fhi] misses [w, T) and (-T, -w], w = p 2^n / n!."""
        T, w = self.T, self.lowW
        return not ((fhi >= w and flo < T) or (flo <= -w and fhi > -T))

    def _hess(self, F, rq, flo, fhi):
        """(H): a rational u with sign(f) u^T Hess f u < 0 on the whole box, or None."""
        L, d = self.L, self.L.d
        if d < 1 or not (flo > 0 or fhi < 0):
            return None
        s = 1 if flo > 0 else -1
        Gs = [F.derivative(k) for k in range(d)]
        z0 = tuple([0] * L.ctx.nvars())
        H = np.array([[float(fq_to_fr(Gs[k].derivative(l).to_dict().get(z0, fq(0)))) for l in range(d)]
                      for k in range(d)])
        w_, V = np.linalg.eigh(s * H)
        if w_[0] >= 0:
            return None
        u = V[:, 0] / np.abs(V[:, 0]).max()
        uq = [to_fq(rat_round(x, 2 ** 12)) for x in u]
        Gu = sum((uq[l] * Gs[l] for l in range(d)), L.ctx.from_dict({}))
        Qu = sum((uq[k] * Gu.derivative(k) for k in range(d)), L.ctx.from_dict({}))
        qlo, qhi = enclose_shifted(Qu, L.ctx, rq)
        if (s > 0 and qhi < 0) or (s < 0 and qlo > 0):
            return [fq_to_fr(x) for x in uq]
        return None

    def _krawczyk(self, F, c, rq):
        """Krawczyk operator for grad f on the box (centre c, radii rq).  Every zero t* of grad f in B lies in
        K(B) = c - Y grad f(c) + M (B - c), M = I - Y Hess f(B) with Hess entries enclosed separately (mean value
        theorem row by row) [P].  Returns ('empty', None) if K(B) misses B; ('unique', (Klo, Khi)) if moreover
        ||diag(r)^-1 M diag(r)||_inf < 1 and K(B) in int B (exactly one zero in B: uniqueness by contraction, existence
        by Brouwer for t -> t - Y grad f(t), which maps B into K(B)); ('none', (Klo, Khi)) otherwise; (None, None) if
        Hess f(c) is too ill-conditioned."""
        L, d = self.L, self.L.d
        Gs = [F.derivative(k) for k in range(d)]
        Hs = [[None] * d for _ in range(d)]
        for k in range(d):
            for l in range(k, d):
                Hs[k][l] = Hs[l][k] = Gs[k].derivative(l)
        z0 = tuple([0] * L.ctx.nvars())
        H = np.array([[float(fq_to_fr(Hs[k][l].to_dict().get(z0, fq(0)))) for l in range(d)] for k in range(d)])
        if not np.isfinite(H).all() or np.linalg.cond(H) > 1e10:
            return None, None
        Yf = np.linalg.inv(H)
        Yq = [[to_fq(Fr(Yf[i, j]).limit_denominator(2 ** 30)) for j in range(d)] for i in range(d)]
        g0 = [Gs[k].to_dict().get(z0, fq(0)) for k in range(d)]
        Hint = [[None] * d for _ in range(d)]
        for k in range(d):
            for l in range(k, d):
                Hint[k][l] = Hint[l][k] = enclose_shifted(Hs[k][l], L.ctx, rq)
        rowsum = []
        for i in range(d):
            acc = fq(0)
            for j in range(d):
                mlo = mhi = fq(1) if i == j else fq(0)
                for k in range(d):
                    y = Yq[i][k]
                    a_, b_ = Hint[k][j]
                    if y >= 0:
                        mlo -= y * b_; mhi -= y * a_
                    else:
                        mlo -= y * a_; mhi -= y * b_
                acc += max(abs(mlo), abs(mhi)) * rq[j]
            rowsum.append(acc)
        kis = [-sum((Yq[i][k] * g0[k] for k in range(d)), fq(0)) for i in range(d)]
        Klo = [kis[i] - rowsum[i] for i in range(d)]
        Khi = [kis[i] + rowsum[i] for i in range(d)]
        if any(Klo[i] > rq[i] or Khi[i] < -rq[i] for i in range(d)):
            return 'empty', None
        uniq = all(rowsum[i] < rq[i] and -rq[i] < Klo[i] and Khi[i] < rq[i] for i in range(d))
        cK = [to_fq(x) for x in c]
        return ('unique' if uniq else 'none'), ([fq_to_fr(cK[i] + Klo[i]) for i in range(d)],
                                                  [fq_to_fr(cK[i] + Khi[i]) for i in range(d)])

    def _adjeut(self, c, rq, flo, fhi):
        L, n, N = self.L, self.L.n, len(self.L.C)
        s = 1 if flo > 0 else -1
        A = L.adj()
        Aeq, beq, Aub, bub = [], [], [], []
        for a in range(n):
            for b in range(n):
                elo, ehi = enclose_shifted(shift(A[a][b], L.ctx, c) * s, L.ctx, rq) if L.d else (A[a][b].to_dict().get((0,), fq(0)) * s,) * 2
                elo, ehi = fq_to_fr(elo), fq_to_fr(ehi)
                row = {q: L.tau[q][a] * L.C[q][b] for q in range(N) if L.tau[q][a] * L.C[q][b] != 0}
                Aub.append(row); bub.append(ehi)
                Aub.append({k: -v for k, v in row.items()}); bub.append(-elo)
        absf = (min(abs(flo), abs(fhi)), max(abs(flo), abs(fhi)))
        Lam = Fr(n, 2)
        Aub.append({q: Fr(1) for q in range(N)}); bub.append(Lam * absf[1])
        Aub.append({q: Fr(-1) for q in range(N)}); bub.append(-Lam * absf[0])
        for q in range(N):
            Aub.append({q: Fr(-1)}); bub.append(Fr(0))
        U = [Lam * absf[1]] * N
        return lp_farkas(Aeq, beq, Aub, bub, U)

    def _closed_by(self, lo, hi, depth):
        L, d = self.L, self.L.d
        c, r, rq, F = self._shifted(lo, hi)
        # (P) interval test on cell rows
        if 'cell' in self.use:
            for idx, (g0, g) in enumerate(L.rows):
                mx = g0 + sum(g[k] * c[k] + abs(g[k]) * r[k] for k in range(d))
                if mx < 0:
                    return 'outside', idx
        flo, fhi = (fq_to_fr(x) for x in enclose_shifted(F, L.ctx, rq))
        # (W) window
        if 'window' in self.use and self._window_out(flo, fhi):
            return 'window', (flo, fhi)
        # (G) a partial derivative of constant sign
        if 'grad' in self.use:
            for k in range(d):
                glo, ghi = enclose_shifted(F.derivative(k), L.ctx, rq)
                if glo > 0 or ghi < 0:
                    return 'grad', k
        # (H) second order
        if 'hess' in self.use:
            u = self._hess(F, rq, flo, fhi)
            if u is not None:
                return 'hess', u
        # (A) adjugate eutaxy: at a critical X, X^-1 = sum_q lambda_q tau_q^T q with lambda >= 0 (Thm 5.2), so
        # nu = |det X| lambda >= 0 solves sum_q nu_q tau_q^T q = sign(f) adj X(t), sum nu = (n/2)|f|.  Enclose adj X and
        # |f| on the box; an exact Farkas certificate of infeasibility closes the box.
        if 'adjeut' in self.use and (flo > 0 or fhi < 0):
            fk = self._adjeut(c, rq, flo, fhi)
            if fk is not None:
                return 'adjeut', fk
        # (K) Krawczyk exclusion / unique zero, then interval-Newton contraction of the unique zero
        uniq_box = None
        if 'krawczyk' in self.use and d >= 1:
            kind, K = self._krawczyk(F, c, rq)
            if kind == 'empty':
                return 'krawczyk', None
            if kind == 'unique':
                # every critical point of B lies in B' = K(B) cap B; iterate on B' (quadratic contraction)
                E = 2 ** 64
                blo = [Fr(math.floor(max(a, b) * E), E) for a, b in zip(lo, K[0])]
                bhi = [Fr(math.ceil(min(a, b) * E), E) for a, b in zip(hi, K[1])]
                for it in range(8):
                    c2, r2, rq2, F2 = self._shifted(blo, bhi)
                    f2lo, f2hi = (fq_to_fr(x) for x in enclose_shifted(F2, L.ctx, rq2))
                    if self._window_out(f2lo, f2hi):
                        return 'newton', ('window', it)
                    if self._hess(F2, rq2, f2lo, f2hi) is not None:
                        return 'newton', ('hess', it)
                    kind2, K2 = self._krawczyk(F2, c2, rq2)
                    if kind2 == 'empty':
                        return 'newton', ('empty', it)
                    if kind2 is None:
                        break
                    E = 2 ** 64          # outward dyadic rounding keeps the box a superset of K2 cap B'
                    nlo = [Fr(math.floor(max(a, b) * E), E) for a, b in zip(blo, K2[0])]
                    nhi = [Fr(math.ceil(min(a, b) * E), E) for a, b in zip(bhi, K2[1])]
                    if max(b - a for a, b in zip(nlo, nhi)) < Fr(1, 2 ** 50):
                        blo, bhi = nlo, nhi
                        c2, r2, rq2, F2 = self._shifted(blo, bhi)
                        f2lo, f2hi = (fq_to_fr(x) for x in enclose_shifted(F2, L.ctx, rq2))
                        if self._window_out(f2lo, f2hi):
                            return 'newton', ('window', it)
                        break
                    blo, bhi = nlo, nhi
                uniq_box = (blo, bhi, f2lo, f2hi)
        # (P) exact LP: box misses the cell
        if 'cell' in self.use and L.rows:
            fk = lp_farkas(*cell_box_system(L, lo, hi))
            if fk is not None:
                return 'cell_lp', fk
        # (E) eutaxy relaxation on the box
        if 'eutaxy' in self.use and depth % self.eutaxy_every == 0:
            fk = lp_farkas(*eutaxy_box_system(L, lo, hi))
            if fk is not None:
                return 'eutaxy', fk
        if uniq_box is not None and self.iso:
            return 'iso', (uniq_box[2], uniq_box[3])
        return None, None

    def run(self, box=None):
        L, d = self.L, self.L.d
        t0 = time.time()
        self.open_boxes, self.iso_boxes = [], []
        self.isolated = False
        if d == 0:
            return self._run_vertex(t0)
        if box is None:
            tb = tight_box(L)
            if tb is None:
                self.stats['cell_lp'] += 1; self.stats['boxes'] = 1; self.closed = True
                self.stats['seconds'] = round(time.time() - t0, 2)
                return True
            box = tb[:2]
        stack = [(list(box[0]), list(box[1]), 0)]
        self.open_boxes, self.iso_boxes = [], []
        vol0 = float(np.prod([float(b - a) for a, b in zip(box[0], box[1])])) or 1.0
        self.stats['vol_closed'] = 0.0
        self.trace = []
        tnext = t0 + 30
        nb = 0
        while stack:
            lo, hi, depth = stack.pop()
            nb += 1
            if nb > self.max_boxes or (self.time_limit and time.time() - t0 > self.time_limit):
                self.open_boxes.append((lo, hi)); self.open_boxes += [(a, b) for a, b, _ in stack]
                self.stats['open'] = len(self.open_boxes)
                break
            reason, data = self._closed_by(lo, hi, depth)
            if reason == 'iso':
                self.stats['iso'] += 1; self.iso_boxes.append((lo, hi, data))
                continue
            if time.time() > tnext:
                tnext += 30
                self.trace.append((round(time.time() - t0), nb, self.stats['vol_closed'], depth))
            if reason:
                self.stats['vol_closed'] += float(np.prod([float(b - a) for a, b in zip(lo, hi)])) / vol0
                self.stats[reason] += 1
                if self.record:
                    self.cert.append((lo, hi, reason, data))
                continue
            if d == 0:
                self.open_boxes.append((lo, hi)); self.stats['open'] += 1
                continue
            self.stats['split'] += 1
            k = max(range(d), key=lambda i: hi[i] - lo[i])
            mid = (lo[k] + hi[k]) / 2
            mid = Fr(mid).limit_denominator(2 ** 40) if Fr(mid).denominator > 2 ** 40 else mid
            hi1 = hi[:]; hi1[k] = mid
            lo2 = lo[:]; lo2[k] = mid
            stack.append((lo2, hi, depth + 1)); stack.append((lo, hi1, depth + 1))
        self.stats['boxes'] = nb
        self.stats['seconds'] = round(time.time() - t0, 2)
        self.closed = (self.stats['open'] == 0 and self.stats['iso'] == 0)
        self.isolated = (self.stats['open'] == 0 and self.stats['iso'] > 0)   # all closed except unique-critical-point boxes
        return self.closed


def _run_vertex(self, t0):
    """d = 0: X = X0 is a single frame; window test and exact eutaxy LP in lambda alone."""
    L = self.L
    f0 = fq_to_fr(L.f.to_dict().get((0,), fq(0)))
    T, w = self.T, self.lowW
    if not ((f0 >= w and f0 < T) or (f0 <= -w and f0 > -T)):
        self.stats['window'] += 1
    else:
        fk = lp_farkas(*eutaxy_box_system(L, [], []))
        if fk is not None:
            self.stats['eutaxy'] += 1
        else:
            self.stats['open'] += 1
    self.stats['boxes'] = 1; self.stats['seconds'] = round(time.time() - t0, 2)
    self.closed = self.stats['open'] == 0
    return self.closed


Cover._run_vertex = _run_vertex
