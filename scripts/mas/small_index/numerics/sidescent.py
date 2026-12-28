"""[Num] randomized descent to local minima of det over admissible lattices for C_n (l1, lambda_1 >= 2),
with a polish/classification step per local minimum.  Search tool of the small-index track.

Usage:  python3 -u sidescent.py n NSEEDS TLIM SEED MODE OUT.jsonl
  MODE = random     : Gaussian random basis, rescaled to lambda_1 = 2
         strata     : Lambda = Gamma X, Gamma a stratum with p >= PMIN (env PMIN, default 5), X = 2I + noise
         stratum:ID : as strata, one fixed stratum id (n=4: data/strata.json ids)
Every result line: start data, det, #contact pairs, contact rank, zero coordinates, max-det index p,
#max-det frames, KKT / second-order status (float), and the reduced basis.  Exact certification is
done separately (certify.py) on the distinct minima.
Conventions: rows of Y are a basis, v = qY (STATUS §0)."""
import sys, os, json, time, itertools
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))


def lll(B, delta=0.99):
    B = B.copy(); n = len(B)
    def gso(B):
        Bs = np.zeros_like(B); mu = np.zeros((n, n))
        for i in range(n):
            v = B[i].copy()
            for j in range(i):
                mu[i, j] = B[i] @ Bs[j] / (Bs[j] @ Bs[j]); v -= mu[i, j] * Bs[j]
            Bs[i] = v
        return Bs, mu
    Bs, mu = gso(B); k = 1; it = 0
    while k < n and it < 10000:
        it += 1
        for j in range(k - 1, -1, -1):
            r = np.round(mu[k, j])
            if r != 0:
                B[k] -= r * B[j]; Bs, mu = gso(B)
        if Bs[k] @ Bs[k] >= (delta - mu[k, k - 1] ** 2) * (Bs[k - 1] @ Bs[k - 1]):
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]; Bs, mu = gso(B); k = max(k - 1, 1)
    return B


def short(B, R, cap=4e6):
    """All q != 0 (both signs) with ||qB||_1 <= R; rigorous box |q_i| <= R max_j |Binv_{ji}| (float)."""
    n = len(B)
    Bi = np.linalg.inv(B)
    bnd = np.floor(R * np.abs(Bi).max(0) + 1e-9).astype(int)
    if np.prod(2 * bnd + 1.0) > cap:
        return None
    Q = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
    Q = Q[np.any(Q != 0, 1)]
    V = Q @ B; N = np.abs(V).sum(1)
    m = N <= R
    return Q[m], N[m]


def normalise(B):
    B = lll(B)
    r = short(B, max(np.abs(B).sum(1).min(), 1e-9) + 1e-9)
    if r is None or len(r[1]) == 0:
        return None
    return B * 2 / r[1].min()


def descend(B, rng, iters=3000, step=0.1, ztol=1e-7, smax=0.2):
    n = len(B)
    B = lll(B); best = abs(np.linalg.det(B)); nstall = 0
    for it in range(iters):
        if it % 10 == 0:
            B = lll(B)
        r = short(B, 2.0 + 2 * n * step * 2)
        if r is None:
            B = lll(B); r = short(B, 2.0 + 2 * n * step * 2)
            if r is None:
                return B, best, 'box'
        Q, N = r
        keep = [i for i in range(len(Q)) if next(x for x in Q[i] if x != 0) > 0
                and N[i] <= 2.0 + n * step * np.abs(Q[i]).sum() + 1e-9]
        Q, N = Q[keep], N[keep]
        A = []; b = []
        for q in Q:
            v = q @ B
            sig = np.sign(v); z = np.abs(v) < ztol * 10
            sig[z] = rng.choice([-1, 1], size=z.sum())
            A.append(-np.outer(q, sig).ravel()); b.append(sig @ v - 2)
        d = np.linalg.det(B)
        c = (np.sign(d) * d * np.linalg.inv(B).T).ravel()
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(-step, step)] * (n * n), method='highs')
        if res.status != 0:
            step /= 2
            if step < 1e-10: break
            continue
        if res.fun > -1e-14 * best:
            nstall += 1
            step /= 2
            if step < 1e-10: break
            continue
        H = res.x.reshape(n, n)
        acc = False
        for t in (1, .5, .25, .125):
            Bn = B + t * H
            r2 = short(Bn, 2.0)
            if r2 is None: continue
            if len(r2[1]) == 0 or r2[1].min() >= 2 - 1e-11:
                dn = abs(np.linalg.det(Bn))
                if dn < best - 1e-15:
                    B, best = Bn, dn; acc = True; break
        if acc:
            step = min(step * 1.5, smax)
        else:
            step /= 2
            if step < 1e-10: break
    return lll(B), best, 'ok'


def maxdet_index(Qc):
    """Qc: k x n integer contact coefficients (one per pair). Returns (p, #frames with |det| = p)."""
    Qc = np.array(Qc); n = Qc.shape[1]; best = 0; cnt = 0
    for T in itertools.combinations(range(len(Qc)), n):
        d = abs(int(round(np.linalg.det(Qc[list(T)].astype(float)))))
        if d > best: best, cnt = d, 1
        elif d == best: cnt += 1
    return best, cnt


def analyse(B, tol=1e-6):
    """Contacts, rank, zeros, index, KKT multipliers, Newton polish on the face, Hessian on the face."""
    n = len(B)
    r = short(B, 2 + 1e-3)
    Q, N = r
    keep = [i for i in range(len(Q)) if next(x for x in Q[i] if x != 0) > 0]
    Q, N = Q[keep], N[keep]
    gap = N[N > 2 + tol].min() if np.any(N > 2 + tol) else 2 + 1e-3
    C = Q[N <= 2 + tol]
    out = {'pairs': int(len(C)), 'gap_next': float(gap - 2)}
    if len(C) < n:
        out['status'] = 'few'; return out, B
    # face equations
    def eqs(B, C):
        rows = []; rhs = []; zinfo = []
        for k, q in enumerate(C):
            v = q @ B; s = np.sign(v); z = np.abs(v) < 1e-6
            s[z] = 0
            rows.append(np.outer(q, s).ravel()); rhs.append(2.0); zinfo.append(int(z.sum()))
            for j in np.where(z)[0]:
                e = np.zeros((n, n)); e[:, j] = q; rows.append(e.ravel()); rhs.append(0.0)
        return np.array(rows), np.array(rhs), zinfo
    A, bb, zinfo = eqs(B, C)
    out['zeros'] = int(sum(zinfo))
    rk = np.linalg.matrix_rank(A, tol=1e-8)
    out['rank'] = int(rk); out['facedim'] = int(n * n - rk)
    # Newton on the face: critical point of det on {A y = bb}
    y = B.ravel().copy()
    U, S, Vt = np.linalg.svd(A)
    K = Vt[rk:].T                                   # null space basis (n^2 x d)
    for it in range(30):
        # project onto affine space
        y = y - np.linalg.pinv(A) @ (A @ y - bb)
        Y = y.reshape(n, n); d = np.linalg.det(Y); Yi = np.linalg.inv(Y)
        if K.shape[1] == 0: break
        g = (d * Yi.T).ravel()
        Ks = [K[:, k].reshape(n, n) for k in range(K.shape[1])]
        gr = np.array([g @ K[:, k] for k in range(K.shape[1])])
        M = [Yi @ E for E in Ks]
        Hs = np.array([[d * (np.trace(Mi) * np.trace(Mj) - np.trace(Mi @ Mj)) for Mj in M] for Mi in M])
        if np.linalg.norm(gr) < 1e-15 * abs(d): break
        try:
            y = y - K @ np.linalg.solve(Hs, gr)
        except np.linalg.LinAlgError:
            break
    Y = y.reshape(n, n)
    moved = float(np.abs(Y - B).max())
    out['polish_moved'] = moved
    # re-check admissibility and contact set after polish
    r = short(Y, 2 + 1e-3)
    if r is None:
        out['status'] = 'polish_box'; return out, B
    Q2, N2 = r
    out['polish_min'] = float(N2.min())
    npairs2 = int((N2 <= 2 + tol).sum() // 2)
    out['polish_pairs'] = npairs2
    d = np.linalg.det(Y); Yi = np.linalg.inv(Y)
    out['det'] = float(abs(d))
    if N2.min() < 2 - 1e-9 or npairs2 != len(C):
        out['status'] = 'polish_changed'
        # fall back to unpolished
        Y = B; d = np.linalg.det(Y); Yi = np.linalg.inv(Y); out['det'] = float(abs(d))
    g = np.sign(d) * (d * Yi.T).ravel()             # gradient of |det|
    # multipliers: g = sum_q lam_q a_q + sum_{zero rows} mu ; lam >= t maximal (LP), |mu_qj| <= lam_q
    A, bb, zinfo = eqs(Y, C)
    m = A.shape[0]
    # identify which rows are contact rows
    kind = []
    for k, q in enumerate(C):
        kind.append(('c', k)); kind += [('z', k)] * zinfo[k]
    nv = m + 1
    Aeq = np.c_[A.T, np.zeros(n * n)]
    Aub = []; bub = []
    for i, (t, k) in enumerate(kind):
        if t == 'c':
            row = np.zeros(nv); row[i] = -1; row[-1] = 1; Aub.append(row); bub.append(0)
    ci = {k: i for i, (t, k) in enumerate(kind) if t == 'c'}
    for i, (t, k) in enumerate(kind):
        if t == 'z':
            for sg in (1, -1):
                row = np.zeros(nv); row[i] = sg; row[ci[k]] = -1; row[-1] = 1; Aub.append(row); bub.append(0)
    scale = np.abs(g).max()
    res = linprog(np.r_[np.zeros(m), -1], A_eq=Aeq, b_eq=g / scale, A_ub=np.array(Aub), b_ub=np.array(bub),
                  bounds=[(None, None)] * m + [(None, 1)], method='highs')
    if res.status == 0:
        out['kkt_minslack'] = float(-res.fun)
        out['kkt_resid'] = float(np.abs(A.T @ res.x[:m] - g / scale).max())
    else:
        out['kkt_minslack'] = None
    # Hessian of |det| on the face directions
    rk = np.linalg.matrix_rank(A, tol=1e-8)
    U, S, Vt = np.linalg.svd(A); K = Vt[rk:].T
    if K.shape[1]:
        M = [Yi @ K[:, k].reshape(n, n) for k in range(K.shape[1])]
        Hs = np.sign(d) * d * np.array([[np.trace(Mi) * np.trace(Mj) - np.trace(Mi @ Mj) for Mj in M] for Mi in M])
        ev = np.linalg.eigvalsh((Hs + Hs.T) / 2)
        out['hess_min'] = float(ev.min()); out['face_grad'] = float(np.abs(K.T @ g).max())
    else:
        out['hess_min'] = None; out['face_grad'] = 0.0
    p, cnt = maxdet_index(C)
    out['p'] = int(p); out['nframes'] = int(cnt)
    ok_kkt = out['kkt_minslack'] is not None and out['kkt_minslack'] > 1e-7 and out['kkt_resid'] < 1e-8
    ok_2 = out['hess_min'] is None or out['hess_min'] > 1e-8
    out['status'] = 'strict_num' if (ok_kkt and ok_2 and out.get('status') != 'polish_changed') else \
        ('kkt_degenerate' if out['kkt_minslack'] is not None and out['kkt_minslack'] > -1e-9 else 'not_kkt')
    out['contacts'] = C.tolist()
    out['Y'] = Y.tolist()
    return out, Y


def gamma_basis(res, p, n):
    import sympy
    from sympy.matrices.normalforms import hermite_normal_form
    gens = [list(r) for r in res] + [[p if i == j else 0 for j in range(n)] for i in range(n)]
    H = hermite_normal_form(sympy.Matrix(gens).T).T
    Bm = np.array(H.tolist(), float) / p
    Bm = Bm[np.abs(Bm).sum(1) > 0]
    assert len(Bm) == n and abs(abs(np.linalg.det(Bm)) - 1 / p) < 1e-9
    return Bm


def main():
    n, nseeds, tlim, seed, mode, outf = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), \
        sys.argv[5], sys.argv[6]
    rng = np.random.default_rng(seed)
    strata = None
    if mode.startswith('strat'):
        if n == 4:
            S = json.load(open(os.path.join(REPO, 'data', 'strata.json')))
        else:
            S = json.load(open(os.path.join(REPO, 'scripts/mas/strategy_review/frontD/s%d.json' % n)))['strata']
            for i, s in enumerate(S): s.setdefault('id', i)
        if mode.startswith('stratum:'):
            strata = [s for s in S if s['id'] == int(mode.split(':')[1])]
        else:
            pmin = int(os.environ.get('PMIN', 5))
            strata = [s for s in S if pmin <= s['p'] <= int(os.environ.get('PMAX', 10 ** 6))]
    t0 = time.time(); k = 0; best = 1e9
    fo = open(outf, 'a')
    while k < nseeds and time.time() - t0 < tlim:
        info = {'n': n, 'seed': seed, 'k': k, 'mode': mode}
        if strata is None:
            B = normalise(rng.normal(size=(n, n)))
        else:
            s = strata[rng.integers(len(strata))]
            info['start_stratum'] = s['id']; info['start_p'] = s['p']
            G = gamma_basis(s['residues'], s['p'], n)
            sig = float(os.environ.get('SIGMA', 0.1)) * rng.random()
            X = 2 * np.eye(n) + rng.normal(0, sig, (n, n))
            X = X * 2 / np.abs(X).sum(1)[:, None]
            B = normalise(G @ X)
        if B is None:
            k += 1; continue
        info['start_det'] = float(abs(np.linalg.det(B)))
        ts = time.time()
        B, d, st = descend(B, rng)
        info['descent'] = st; info['secs'] = round(time.time() - ts, 2)
        try:
            out, Y = analyse(B)
        except Exception as e:
            out = {'status': 'analyse_error', 'err': repr(e), 'det': float(d)}
        info.update(out)
        fo.write(json.dumps(info) + '\n'); fo.flush()
        best = min(best, info.get('det', 9))
        print(f"[{time.time()-t0:.0f}s] k={k} start_p={info.get('start_p')} det={info.get('det',0):.9f} "
              f"pairs={info.get('pairs')} rank={info.get('rank')} p={info.get('p')} {info['status']} best={best:.9f}",
              flush=True)
        k += 1
    print('done', k, 'best', best, flush=True)


if __name__ == '__main__':
    main()
