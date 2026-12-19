"""Minimal Lasserre moment-relaxation engine (float, [Num] only) on top of Clarabel.
Variables u in R^n; relaxation order d (moments up to degree 2d).  Polynomials: dict {key:int -> coef}, key = sum e_j B^j."""
import itertools, time
import numpy as np, scipy.sparse as sp, clarabel

class Mom:
    def __init__(s, n, d):
        s.n, s.d = n, d; s.B = 2 * d + 1
        s.pw = np.array([s.B ** j for j in range(n)], dtype=np.int64)
        keys = []; degs = []
        for deg in range(2 * d + 1):
            for comb in itertools.combinations_with_replacement(range(n), deg):
                k = 0
                for j in comb: k += int(s.pw[j])
                keys.append(k); degs.append(deg)
        s.keys = np.array(keys, dtype=np.int64); s.degs = np.array(degs)
        s.idx = {int(k): i for i, k in enumerate(keys)}
        s.N = len(keys)
        s.basis = {k: s.keys[s.degs <= k] for k in range(d + 1)}
        s.tri = {}
        for k in range(d + 1):
            b = s.basis[k]; m = len(b)
            jj, ii = np.meshgrid(np.arange(m), np.arange(m))      # column-major upper triangle: for col j, rows i<=j
            mask = ii <= jj
            I = ii.T[mask.T]; J = jj.T[mask.T]                     # iterate columns outer
            s.tri[k] = (b[I] + b[J], np.where(I == J, 1.0, np.sqrt(2.0)), m)
    def lin(s, g0, g):
        p = {0: float(g0)}
        for j, c in enumerate(g):
            if c != 0: p[int(s.pw[j])] = float(c)
        return p
    @staticmethod
    def mul(p, q):
        r = {}
        for a, x in p.items():
            for b, y in q.items(): r[a + b] = r.get(a + b, 0.0) + x * y
        return r
    def block(s, g, k):
        """rows of svec( L(g * b_k b_k^T) ): returns (rows, cols, vals, const, m) with cols = moment index"""
        ent, sc, m = s.tri[k]; ne = len(ent)
        R = []; C = []; V = []
        for gk, gc in g.items():
            idx = np.fromiter((s.idx[int(e) + gk] for e in ent), dtype=np.int64, count=ne)
            R.append(np.arange(ne)); C.append(idx); V.append(gc * sc)
        return np.concatenate(R), np.concatenate(C), np.concatenate(V), ne, m

def solve(M, f, psd=(), nonneg=(), eqs=(), verbose=False, tol=1e-8, max_iter=200):
    """min L(f) s.t. M_d>=0, L(g b_k b_k^T) >= 0 for (g,k) in psd, L(h)>=0 for h in nonneg, L(g b_k b_k^T)=0 for (g,k) in eqs.
    returns (status, value, y)"""
    N = M.N
    rows = []; cols = []; vals = []; cones = []; nrow = 0
    def add(R, C, V, ne):
        nonlocal nrow
        rows.append(R + nrow); cols.append(C); vals.append(V); nrow += ne
    # equalities first (zero cone)
    neq = 0
    for g, k in eqs:
        R, C, V, ne, m = M.block(g, k); add(R, C, V, ne); neq += ne
    if neq: cones.append(clarabel.ZeroConeT(neq))
    nn = 0
    for h in nonneg:
        ks = np.array([M.idx[k] for k in h], dtype=np.int64); add(np.zeros(len(ks), dtype=np.int64), ks, np.array(list(h.values())), 1); nn += 1
    if nn: cones.append(clarabel.NonnegativeConeT(nn))
    R, C, V, ne, m = M.block({0: 1.0}, M.d); add(R, C, V, ne); cones.append(clarabel.PSDTriangleConeT(m))
    for g, k in psd:
        R, C, V, ne, m = M.block(g, k); add(R, C, V, ne); cones.append(clarabel.PSDTriangleConeT(m))
    R = np.concatenate(rows); C = np.concatenate(cols); V = np.concatenate(vals)
    G = sp.coo_matrix((V, (R, C)), shape=(nrow, N)).tocsc()
    b = np.asarray(G[:, 0].todense()).ravel()          # constant part (y_0 = 1):  s = G[:,1:] y + b  in K
    A = (-G[:, 1:]).tocsc()
    q = np.zeros(N); 
    for k, c in f.items(): q[M.idx[k]] += c
    f0 = q[0]; q = q[1:]
    P = sp.csc_matrix((N - 1, N - 1))
    st = clarabel.DefaultSettings(); st.verbose = verbose; st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol; st.max_iter = max_iter
    sol = clarabel.DefaultSolver(P, q, A, b, cones, st).solve()
    return str(sol.status), sol.obj_val + f0, np.r_[1.0, np.array(sol.x)]

def multilinear_coeffs(M, fun, maxdeg=4):
    """coefficients (in u) of a multilinear polynomial of degree <= maxdeg, fun: (m,n) array -> (m,) values"""
    n = M.n; p = {}
    c0 = float(fun(np.zeros((1, n)))[0])
    if abs(c0) > 1e-13: p[0] = c0
    for k in range(1, maxdeg + 1):
        subs = list(itertools.combinations(range(n), k))
        if not subs: continue
        eps = np.array(list(itertools.product([-1.0, 1.0], repeat=k))).reshape(-1, k)   # (2^k,k)
        S = np.array(subs, dtype=np.int64).reshape(len(subs), k)
        pts = np.zeros((len(subs), eps.shape[0], n))
        for a in range(k): pts[np.arange(len(subs))[:, None], np.arange(eps.shape[0])[None, :], S[:, a][:, None]] = eps[None, :, a]
        vals = fun(pts.reshape(-1, n)).reshape(len(subs), eps.shape[0])
        co = (vals * eps.prod(1)[None, :]).sum(1) / eps.shape[0]
        for sub, c in zip(subs, co):
            if abs(c) > 1e-13: p[int(sum(int(M.pw[j]) for j in sub))] = float(c)
    return p

if __name__ == '__main__':
    # known answers: (1) min x^4 - x^2 on [-1,1] = -1/4 ; (2) min x1*x2*x3*x4 on [-1,1]^4 = -1 ; (3) Motzkin-like bilinear
    M = Mom(1, 2); f = {4: 1.0, 2: -1.0}
    print(solve(M, f, psd=[({0: 1.0, 2: -1.0}, 1)])[:2])
    M = Mom(4, 2); f = {int(M.pw.sum()): 1.0}
    box = [({0: 1.0, 2 * int(M.pw[j]): -1.0}, 1) for j in range(4)]
    print(solve(M, f, psd=box)[:2])
    rng = np.random.default_rng(1); A = rng.normal(size=(4, 4)); 
    fun = lambda U: np.linalg.det(A[None] + U.reshape(-1, 4, 4)[:, :, :] * 0.3)
    M = Mom(16, 2); t = time.time(); p = multilinear_coeffs(M, fun); print(len(p), time.time() - t)
    u = rng.uniform(-1, 1, 16); val = sum(c * np.prod([u[j] ** ((k // int(M.pw[j])) % M.B) for j in range(16)]) for k, c in p.items())
    print(val, fun(u[None])[0])
