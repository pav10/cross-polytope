"""Dimension-generic certified box branch-and-bound for stratum-wide determinant bounds (producer).

Claim proved per stratum (when every case closes and the checker passes): every frame X (n x n, rows of l1 norm 2)
with Gamma X admissible (||cX||_1 >= 2 for c in Gamma \\ 0) has |det X| > p * T.  The max-det property is not used.

Reduction to cases [P] (THEORY_REVIEW §2, dimension-free): a shell vector c in Gamma (||c||_1 = 1) has
||cX||_1 <= 2, so admissibility forces equality: in every column k the numbers c_i X_ik (i in supp c) have one weak
sign.  These constraints act column by column, so the sign pattern M in {-1,0,1}^{n x n} of X has every column in
the set U of allowed column vectors.  Every X lies in the closed face of its pattern, which is contained in the
closed face of any pattern obtained by replacing zeros by signs; hence it suffices to treat patterns all of whose
columns are maximal elements of U (and whose rows are nonzero).  Ambient symmetry (column signed permutations)
and frame symmetry (signed row permutations T with Gamma T = Gamma, X -> TX) preserve admissibility and |det X|;
cases are orbit representatives.  Row i on the closed face F(T_i, s_i) is parametrised by the absolute values of
its first |T_i| - 1 entries; parameters are integers over N in [0, 2N]; det X is affine in each parameter.

Box tests (certificates, all re-checked exactly by check.py):
  dom   : lower corners of one row's parameters sum to > 2N (box misses the domain);
  vdet  : all vertex determinants have one sign and |det| > p T (multi-affine => extreme at vertices);
  vinf  : some c in Gamma has sum_k max_box |(cX)_k| < 2 (interval of each affine entry);
  vvec  : some c has ||cX||_1 < 2 at every vertex (convex => max at a vertex);
  lpinf : Farkas combination of the linear relaxation rows (secant upper bounds of |(cX)_k|) and domain rows;
  lpdet : sgn det >= m + g.(v - centre) on the box (m = vertex minimum of the multi-affine difference) and an LP
          dual bound for min g.v over the relaxation.
Floats only choose tests; the decision is the exact checker.  Vectors c may come from a fixed list (Gamma, norm
<= B) or adaptively (short vectors of Gamma X_centre); each certificate stores c itself.
"""
import itertools, json, os, sys, time, pickle
from fractions import Fraction as Fr
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
try:
    import highspy
    _H = highspy.Highs(); _H.setOptionValue('output_flag', False)
except Exception:  # pragma: no cover
    highspy = None


# ------------------------------------------------------------------ strata
def load_stratum(n, sid):
    if n == 4:
        D = json.load(open(os.path.join(REPO, 'data/strata.json')))
        s = [x for x in D if x['id'] == sid][0]
    else:
        D = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/n5triage/s5.json')))['strata']
        s = D[sid]
    return s['p'], [tuple(int(x) for x in r) for r in s['residues']]


def shell(G, p, n):
    out = set()
    for r in G:
        opts = [[r[k], r[k] - p] if r[k] else [0] for k in range(n)]
        for num in itertools.product(*opts):
            if sum(abs(x) for x in num) == p and sum(1 for x in num if x) >= 2:
                m = tuple(-x for x in num); out.add(max(tuple(num), m))
    return sorted(out)


def in_gamma(a, G, p):
    """a: integer numerators over p."""
    return tuple(x % p for x in a) in G


def gamma_vectors(G, p, n, B):
    """All c in Gamma with p < ||pc||_1 <= B p (numerators), one per sign; norm-1 vectors are excluded (shell
    vectors give exactly 2 inside a case, e_i give exactly 2)."""
    out = set(); lim = int(B * p)
    for r in G:
        opts = []
        for k in range(n):
            v = []; z = -((lim + r[k]) // p) - 1
            while r[k] + p * z <= lim:
                a = r[k] + p * z
                if abs(a) <= lim:
                    v.append(a)
                z += 1
            opts.append(v)
        for a in itertools.product(*opts):
            s = sum(abs(x) for x in a)
            if p < s <= lim:
                out.add(max(a, tuple(-x for x in a)))
    return sorted(out, key=lambda a: (sum(abs(x) for x in a), a))


# ------------------------------------------------------------------ cases
def allowed_columns(sh, n):
    def ok(u):
        for c in sh:
            sg = {(1 if c[i] > 0 else -1) * u[i] for i in range(n) if c[i] and u[i]}
            if len(sg) > 1:
                return False
        return True
    U = [u for u in itertools.product((-1, 0, 1), repeat=n) if any(u) and ok(u)]
    Us = set(U)
    maxi = []
    for u in U:
        ext = False
        for i in range(n):
            if u[i] == 0:
                for s in (1, -1):
                    w = list(u); w[i] = s
                    if tuple(w) in Us:
                        ext = True
        if not ext:
            maxi.append(u)
    norm = sorted({u if [x for x in u if x][0] > 0 else tuple(-x for x in u) for u in maxi})
    return norm


def frame_automorphisms(G, p, n):
    Gs = set(G); out = []
    for perm in itertools.permutations(range(n)):
        for sg in itertools.product((1, -1), repeat=n):
            T = np.zeros((n, n), dtype=int)
            for i in range(n):
                T[i, perm[i]] = sg[i]
            ok = all(tuple(int(x) % p for x in (np.array(r) @ T)) in Gs for r in G)
            if ok:
                out.append(T)
    return out


def canon_cols(M):
    """M: n x n int array (rows = frame rows).  Canonical form under column signed permutations."""
    cols = []
    for k in range(M.shape[1]):
        u = M[:, k]; nz = u[u != 0]
        if len(nz) and nz[0] < 0:
            u = -u
        cols.append(tuple(int(x) for x in u))
    return tuple(sorted(cols))


def cases(G, p, n):
    sh = shell(G, p, n)
    U = allowed_columns(sh, n)
    auts = frame_automorphisms(G, p, n)
    seen = set(); reps = []
    for combo in itertools.combinations_with_replacement(range(len(U)), n):
        M = np.array([U[j] for j in combo]).T            # rows = frame rows
        if not all(M[i].any() for i in range(n)):
            continue
        key = min(canon_cols(T @ M) for T in auts)
        if key in seen:
            continue
        seen.add(key)
        reps.append(np.array(key).T)
    return sh, U, auts, reps


# ------------------------------------------------------------------ one case
class Case:
    def __init__(self, M, G, p, n, TH, N, vecs):
        """M: pattern (rows = frame rows); TH = threshold for |det X| (Fraction); vecs: list of numerator tuples."""
        self.M = np.array(M, dtype=int); self.G = set(G); self.p = p; self.n = n; self.N = N; self.TH = Fr(TH)
        rows = []
        for i in range(n):
            Ti = [k for k in range(n) if self.M[i, k]]
            rows.append((Ti, [int(self.M[i, k]) for k in Ti]))
        self.rows = rows
        d = sum(len(T) - 1 for T, _ in rows); self.d = d
        E = np.zeros((n, n, d), dtype=np.int64); e0 = np.zeros((n, n), dtype=np.int64); groups = []; j = 0
        for i, (Ti, si) in enumerate(rows):
            m = len(Ti); idx = list(range(j, j + m - 1)); groups.append(idx)
            for t in range(m - 1):
                E[i, Ti[t], j + t] = si[t]
            e0[i, Ti[-1]] = si[-1]
            for jj in idx:
                E[i, Ti[-1], jj] = -si[-1]
            j += m - 1
        self.E, self.e0, self.groups = E, e0, groups
        self.VERT = np.array(list(itertools.product((0, 1), repeat=d)), dtype=np.int64).reshape(-1, d)
        self.perms = np.array(list(itertools.permutations(range(n))), dtype=np.int64)
        self.psign = np.array([round(np.linalg.det(np.eye(n)[list(q)])) for q in self.perms], dtype=np.int64)
        self.vmax = 10 if (2 * N) ** n * len(self.perms) < 2 ** 62 else -1     # int64 vertex dets only if exact
        assert 2 * N * n * 4 * N < 2 ** 62
        # threshold in integer units: |det Xint| > TH * N^n
        self.thn, self.thd = self.TH.numerator * N ** n, self.TH.denominator
        import math
        self.nfact = math.factorial(n); self.mink = p * 2 ** n * N ** n
        self.vecs = []; self.vset = set(); self.Lc = np.zeros((0, n, d), np.int64); self.l0 = np.zeros((0, n), np.int64)
        self.add_vecs(vecs)

    def taylor(self, lo, hi):
        """Float version of the row-Hadamard expansion (check.py does it exactly): sgn*det(v) >= f0 + g.(v - c) - Bd
        on the box, with f0 = sgn*det(X_c), g = sgn*grad det(X_c) and Bd = prod(R_i + r_i) - prod R_i
        - sum_i r_i prod_{j != i} R_j, R_i = ||X_c,i||_2, r_i = max_box ||Delta_i||_2."""
        c = (lo + hi) / 2.0; n = self.n
        Xc = np.einsum('ikj,j->ik', self.E.astype(float), c) + self.e0 * 2.0 * self.N
        f = np.linalg.det(Xc); sg = 1 if f >= 0 else -1
        try:
            C = np.linalg.inv(Xc).T * f                      # cofactor matrix
        except np.linalg.LinAlgError:
            return (sg, 0.0, np.zeros(self.d), np.inf)
        g = sg * np.einsum('ikj,ik->j', self.E.astype(float), C)
        h = (hi - lo) / 2.0
        R = np.sqrt((Xc ** 2).sum(1))
        r = np.array([np.sqrt((h[gr] ** 2).sum() + h[gr].sum() ** 2) if gr else 0.0 for gr in self.groups])
        Bd = np.prod(R + r) - np.prod(R) - sum(r[i] * np.prod(np.delete(R, i)) for i in range(n))
        return (sg, sg * f, g, Bd)

    def add_vecs(self, vecs):
        new = [tuple(int(x) for x in a) for a in vecs if tuple(a) not in self.vset]
        if not new:
            return 0
        for a in new:
            self.vset.add(a); self.vecs.append(a)
        A = np.array(new, dtype=np.int64)
        Lc = np.einsum('ci,ikj->ckj', A, self.E); l0 = np.einsum('ci,ik->ck', A, self.e0) * 2 * self.N
        self.Lc = np.concatenate([self.Lc, Lc]); self.l0 = np.concatenate([self.l0, l0])
        return len(new)

    def Xint(self, V):
        """V: (m, d) integer parameter points -> (m, n, n) int64."""
        return np.einsum('ikj,mj->mik', self.E, V) + self.e0[None] * 2 * self.N

    def detint(self, X):
        n = self.n; ar = np.arange(n)
        P = X[:, ar[None, :], self.perms]                  # (m, n!, n)
        return (np.prod(P, axis=2) * self.psign[None]).sum(1)

    # ---- tests
    def test(self, lo, hi, use_lp=True):
        N, n, d = self.N, self.n, self.d
        for gi, g in enumerate(self.groups):
            if g and sum(lo[j] for j in g) > 2 * N:
                return ('dom', gi)
        if d <= self.vmax:
            V = lo[None] + self.VERT * (hi - lo)[None]
            Dv = self.detint(self.Xint(V))
            if (Dv > 0).all() and (self.thd * Dv > self.thn).all():
                return ('vdet', 1)
            if (Dv < 0).all() and (-self.thd * Dv > self.thn).all():
                return ('vdet', -1)
            # Minkowski [P]: admissible => det(Gamma X) >= vol(2 C_n)/2^n = 2^n/n!, i.e. |det X| >= p 2^n/n!
            if (np.abs(Dv) * self.nfact < self.mink).all():
                return ('mink',)
        else:
            V = Dv = None
        tay = self.taylor(lo, hi)
        thf = float(self.TH) * N ** n
        if np.isfinite(tay[3]):
            sg, f0, g, Bd = tay
            lin = np.minimum(g * (lo - (lo + hi) / 2.0), g * (hi - (lo + hi) / 2.0)).sum()
            if f0 + lin - Bd > thf * (1 + 1e-9):
                return ('tdet', sg)
            if (abs(f0) - lin + Bd) * self.nfact < float(self.mink) * (1 - 1e-9):
                return ('tmink',)
        # interval test on every vector
        pos = np.maximum(self.Lc, 0); neg = np.minimum(self.Lc, 0)
        lk = self.l0 + pos @ lo + neg @ hi; hk = self.l0 + pos @ hi + neg @ lo
        tot = np.maximum(np.abs(lk), np.abs(hk)).sum(1)
        lim = 2 * self.p * N
        if (tot < lim).any():
            return ('vinf', self.vecs[int(np.argmin(tot))])
        # vertex test on the vectors shortest at the centre
        c2 = (lo + hi) / 2.0
        cen = np.abs(self.l0 + self.Lc @ c2).sum(1)
        for ci in np.argsort(cen)[:4]:
            if cen[ci] >= lim * 1.02 or V is None:
                break
            vals = np.abs(self.l0[ci][None] + V @ self.Lc[ci].T).sum(1)
            if (vals < lim).all():
                return ('vvec', self.vecs[ci])
        if not use_lp or highspy is None:
            return None
        return self.lptest(lo, hi, V, Dv, lk, hk, cen, tay)

    def relax_rows(self, lo, hi, lk, hk, sel):
        """Float rows a.v <= b of the linear relaxation for the vectors sel (same formulas as check.py)."""
        A = []; b = []
        lim = 2 * self.p * self.N
        for ci in sel:
            row = np.zeros(self.d); const = 0.0
            for k in range(self.n):
                l, h = lk[ci, k], hk[ci, k]; a = self.Lc[ci, k].astype(float); a0 = float(self.l0[ci, k])
                if l >= 0:
                    row += a; const += a0
                elif h <= 0:
                    row -= a; const -= a0
                else:
                    s = (h + l) / (h - l); t = -2.0 * h * l / (h - l)
                    row += s * a; const += s * a0 + t
            A.append(-row); b.append(const - lim)
        for g in self.groups:
            if g:
                r = np.zeros(self.d); r[g] = 1; A.append(r); b.append(2.0 * self.N)
        return np.array(A).reshape(-1, self.d), np.array(b)

    def lptest(self, lo, hi, V, Dv, lk, hk, cen, tay):
        lim = 2 * self.p * self.N
        sel = [int(i) for i in np.argsort(cen)[:60] if cen[i] < 3.0 * lim]
        A, b = self.relax_rows(lo, hi, lk, hk, sel)
        ngr = sum(1 for g in self.groups if g)
        c = (lo + hi) / 2.0
        sgn, f0, g, Bd = tay
        if V is not None:
            # vertex remainder (multi-affine difference), sharper than the Hadamard remainder
            rem = (sgn * Dv.astype(float) - (V.astype(float) - c) @ g).min(); kind = 'lpdet'
        else:
            rem = f0 - Bd; kind = 'lpdetH'
        fun, y, st = lpsolve(g, A, b, lo.astype(float), hi.astype(float))
        if st == 'infeasible':
            m = len(A)
            fun1, y1, st1 = lpsolve(np.r_[np.zeros(self.d), 1.0], np.hstack([A, -np.ones((m, 1))]), b,
                                    np.r_[lo, 0.0], np.r_[hi, 1e9])
            if st1 == 'ok' and fun1 > 1e-7 * lim:
                return ('lpinf', [(self.vecs[sel[i]], y1[i]) for i in range(len(sel)) if y1[i] > 0],
                        [y1[len(sel) + t] for t in range(ngr)])
            return None
        if st != 'ok':
            return None
        lb = rem + fun - g @ c
        if lb > float(self.TH) * self.N ** self.n * (1 + 1e-9):
            return (kind, sgn, g.copy(), [(self.vecs[sel[i]], y[i]) for i in range(len(sel)) if y[i] > 0],
                    [y[len(sel) + t] for t in range(ngr)])
        return None

    # ---- adaptive cuts: short vectors of Gamma X at the box centre (float search; validity is exact later)
    def adaptive(self, lo, hi, cap=3000000):
        c = (lo + hi) / 2.0
        X = (np.einsum('ikj,j->ik', self.E.astype(float), c) + self.e0 * 2.0 * self.N) / self.N
        try:
            Xi = np.linalg.inv(X)
        except np.linalg.LinAlgError:
            return 0
        bnd = 2.0 * np.abs(Xi).max(0) * 1.0001
        p = self.p
        cnt = len(self.G) * np.prod(2 * bnd + 1)
        if cnt > cap:
            return 0
        found = []
        for r in self.G:
            rngs = [np.arange(np.ceil(-bnd[k] - r[k] / p), np.floor(bnd[k] - r[k] / p) + 1) for k in range(self.n)]
            Z = np.stack(np.meshgrid(*rngs, indexing='ij'), -1).reshape(-1, self.n)
            A = Z * p + np.array(r)
            Y = (A / p) @ X
            nr = np.abs(Y).sum(1)
            for a in A[(nr < 2 - 1e-12) & (np.abs(A).sum(1) > 0)]:
                a = tuple(int(x) for x in a)
                found.append(max(a, tuple(-x for x in a)))
        return self.add_vecs(sorted(set(found)))


def lpsolve(cost, A, b, lo, hi):
    inf = highspy.kHighsInf; m, nv = A.shape
    L = highspy.HighsLp(); L.num_col_, L.num_row_ = nv, m
    L.col_cost_ = np.asarray(cost, float); L.col_lower_ = np.asarray(lo, float); L.col_upper_ = np.asarray(hi, float)
    L.row_lower_ = np.full(m, -inf); L.row_upper_ = np.asarray(b, float)
    L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    mask = A != 0
    L.a_matrix_.start_ = np.concatenate([[0], np.cumsum(mask.sum(1))]).astype(np.int32)
    rr, cc = np.nonzero(mask); L.a_matrix_.index_ = cc.astype(np.int32); L.a_matrix_.value_ = A[rr, cc].astype(float)
    _H.clearModel(); _H.passModel(L); _H.run()
    st = _H.getModelStatus()
    if st == highspy.HighsModelStatus.kInfeasible:
        return None, None, 'infeasible'
    if st != highspy.HighsModelStatus.kOptimal:
        return None, None, 'other'
    return _H.getInfo().objective_function_value, np.maximum(-np.array(_H.getSolution().row_dual), 0), 'ok'


def split_dim(lo, hi):
    w = [int(h - l) for l, h in zip(lo, hi)]
    j = w.index(max(w))
    return j, w[j]


def solve(case, node_cap=10 ** 7, time_cap=1e9, use_lp=True, adapt_depth=None, keep=True, log=None, root=None):
    """Depth-first bisection (deterministic split: widest dimension, lowest index; integer midpoint).  Returns
    dict(status, nodes, leaves=[(lo, hi, cert)] in DFS order, stats)."""
    d = case.d; N = case.N
    if root is None:
        root = (np.zeros(d, np.int64), np.full(d, 2 * N, np.int64))
    else:
        root = (np.array(root[0], np.int64), np.array(root[1], np.int64))
    stack = [(root[0], root[1], 0)]; leaves = []; nodes = 0; st = {}; t0 = time.time(); maxdepth = 0
    while stack:
        lo, hi, dep = stack.pop(); nodes += 1; maxdepth = max(maxdepth, dep)
        cert = case.test(lo, hi, use_lp)
        if cert is None and adapt_depth is not None and dep >= adapt_depth:
            if case.adaptive(lo, hi):
                cert = case.test(lo, hi, use_lp)
        if cert is not None:
            st[cert[0]] = st.get(cert[0], 0) + 1
            if keep:
                leaves.append((lo.copy(), hi.copy(), cert))
            continue
        if d == 0:
            return dict(status='open', nodes=nodes, leaves=leaves, stats=st, where=(lo, hi), depth=maxdepth)
        j, w = split_dim(lo, hi)
        if w <= 1:
            return dict(status='fail_width', nodes=nodes, leaves=leaves, stats=st, where=(lo, hi), depth=maxdepth)
        mid = (lo[j] + hi[j]) // 2
        h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
        stack.append((l3, hi, dep + 1)); stack.append((lo, h2, dep + 1))   # left child popped first
        if nodes >= node_cap or time.time() - t0 > time_cap:
            return dict(status='cap', nodes=nodes, leaves=leaves, stats=st, where=(lo, hi), depth=maxdepth,
                        stack=len(stack))
        if log and nodes % 20000 == 0:
            print(f'  nodes {nodes} stack {len(stack)} depth {dep} {time.time()-t0:.0f}s {st}', file=log, flush=True)
    return dict(status='closed', nodes=nodes, leaves=leaves, stats=st, depth=maxdepth)
