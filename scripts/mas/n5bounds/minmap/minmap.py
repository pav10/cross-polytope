"""[Num] map of the lowest determinants per n = 5 stratum with p >= 5 (search tool; floats only to search).

Two descents:
  * FREE   descent (sidescent.descend): local minima of det over all admissible lattices.
  * STRAT  restricted descent inside a fixed stratum Gamma: minimise |det X|/p over frames X with
           ||X_i||_1 = 2 (rows on the l1 sphere, retraction X_i <- 2 X_i/||X_i||_1) and Lambda = Gamma X admissible.
           The frame rows e_i X are kept as contacts.  Any end point has true index p_true >= p(Gamma)
           (its contacts contain a frame of index p(Gamma)), so it is an admissible lattice of index >= 5 and
           its det is an upper bound for inf det over index->=5 lattices with a max-det frame in the strata
           of its TRUE max-det frames (recomputed from all contacts, never assumed).
End points are classified by sidescent.analyse (contacts, p, frames, KKT) and the strata of every max-det frame.
Exact upper bounds: exactify.py.

Usage: python3 -u minmap.py MODE SEED TLIM OUT.jsonl [args]
  MODE hop      : basin hopping (restricted) from the 107 certified p>=5 minima, in each of their frame strata
  MODE hopfree  : basin hopping (free descent) from perturbed p>=5 minima
  MODE axis     : restricted descent from 2*Gamma (+ noise) ; strata list from env SIDS (comma) or PMIN/PMAX
  MODE circ     : restricted descent from the blend (1-s)*2I + s*X_circ (largest admissible s), X_circ a
                  max-det frame of the circulant, Gamma over SIDS / PMIN..PMAX ; MODE hd : same with hd_best5 frames
"""
import sys, os, json, time, itertools
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'scripts/mas/small_index/numerics'))
sys.path.insert(0, os.path.join(REPO, 'scripts/mas/higher_dim'))
sys.path.insert(0, os.path.join(REPO, 'scripts/mas/small_index/n5triage'))
from sidescent import lll, short, descend, analyse, gamma_basis          # noqa: E402
from strata_n import Sym                                                  # noqa: E402
import sympy as sp                                                       # noqa: E402

N = int(os.environ.get('NDIM', 5))
if N == 5:
    S5 = json.load(open(os.path.join(REPO, 'scripts/mas/strategy_review/frontD/s5.json')))['strata']
else:   # n = 4 validation: data/strata.json ids (list index == id is checked)
    S5 = json.load(open(os.path.join(REPO, 'data', 'strata.json')))
    S5 = S5['strata'] if isinstance(S5, dict) else S5
    assert all(s.get('id', i) == i for i, s in enumerate(S5))
_sym = Sym(N); _canon = {}


def int_det(M):
    return int(round(np.linalg.det(np.array(M, float))))


def stratum_of(T):
    """stratum id of Gamma = Z^n T^{-1} (T integer frame rows in a basis), exact group, canonical key."""
    n = len(T)
    p = abs(int(sp.Matrix(T).det()))
    Ti = sp.Matrix(T).inv()
    gens = [[int((Ti[i, j] * p) % p) for j in range(n)] for i in range(n)]
    G = {tuple([0] * n)}; fr = list(G)
    while fr:
        new = []
        for g in fr:
            for h in gens:
                x = tuple((a + b) % p for a, b in zip(g, h))
                if x not in G:
                    G.add(x); new.append(x)
        fr = new
    assert len(G) == p
    key = _sym.canon(np.array(sorted(G)), p)
    if p not in _canon:
        _canon[p] = {_sym.canon(np.array(s['residues']), p): i for i, s in enumerate(S5) if s['p'] == p}
    return _canon[p].get(key)


def frame_strata(C, p):
    out = {}
    for T in itertools.combinations(C, N):
        if abs(int_det(T)) == p:
            s = stratum_of([list(r) for r in T])
            out[str(s)] = out.get(str(s), 0) + 1
    return out


# ------------------------------------------------------------------ restricted descent in frame coordinates
def retract(X):
    return X * 2 / np.abs(X).sum(1)[:, None]


def vecs(X, G, R):
    """lattice vectors of Gamma X with ||v||_1 <= R (one per +- pair): frame coords c (rows), norms."""
    B = lll(G @ X)
    r = short(B, R)
    if r is None:
        return None
    Q, Nn = r
    keep = [i for i in range(len(Q)) if next(x for x in Q[i] if x != 0) > 0]
    V = Q[keep] @ B
    Cc = V @ np.linalg.inv(X)
    return Cc, Nn[keep]


def admissible(X, G, tol=1e-11):
    r = vecs(X, G, 2.0)
    if r is None:
        return False
    return len(r[1]) == 0 or r[1].min() >= 2 - tol


def is_frame(c):
    a = np.abs(c)
    return abs(a.max() - 1) < 1e-7 and a.sum() < 1 + 1e-7


def lp_step(X, G, rng, step, obj=None):
    n = N
    r = vecs(X, G, 2.0 + 2 * n * step * 2)
    if r is None:
        return None
    Cc, Nn = r
    A = []; b = []
    for c, nv in zip(Cc, Nn):
        if is_frame(c):
            continue
        if nv > 2.0 + n * step * np.abs(c).sum() * 2 + 1e-9:
            continue
        v = c @ X
        sig = np.sign(v); z = np.abs(v) < 1e-7
        sig[z] = rng.choice([-1, 1], size=z.sum())
        A.append(-np.outer(c, sig).ravel()); b.append(sig @ v - 2)
    Aeq = []; bnds = [(-step, step)] * (n * n)
    for i in range(n):
        sig = np.sign(X[i]); z = np.abs(X[i]) < 1e-7
        sig[z] = rng.choice([-1, 1], size=z.sum())
        for j in np.where(z)[0]:          # zero coordinate of a frame row: move only in the chosen sign (or not)
            u = rng.random()
            bnds[i * n + j] = (0, 0) if u < 0.25 else ((0, step) if sig[j] > 0 else (-step, 0))
        row = np.zeros((n, n)); row[i] = sig; Aeq.append(row.ravel())
    d = np.linalg.det(X)
    c = (np.sign(d) * d * np.linalg.inv(X).T).ravel() if obj is None else obj
    res = linprog(c, A_ub=np.array(A) if A else None, b_ub=np.array(b) if b else None,
                  A_eq=np.array(Aeq), b_eq=np.zeros(n), bounds=bnds, method='highs')
    return res


RETRY = int(os.environ.get('RETRY', 8))


def sdescend(X, G, rng, iters=1500, step=0.1, smax=0.2):
    best = abs(np.linalg.det(X)); retry = 0
    for it in range(iters):
        res = lp_step(X, G, rng, step)
        if res is None:
            return X, best, 'box'
        if res.status != 0 or res.fun > -1e-14 * best:
            retry += 1
            if retry < RETRY:            # new random signs on zero coordinates before shrinking the step
                continue
            retry = 0
            step /= 2
            if step < 1e-10:
                break
            continue
        H = res.x.reshape(N, N); acc = False
        for t in (1, .5, .25, .125):
            Xn = retract(X + t * H)
            if admissible(Xn, G):
                dn = abs(np.linalg.det(Xn))
                if dn < best - 1e-15:
                    X, best, acc = Xn, dn, True
                    break
        if acc:
            step = min(step * 1.5, smax)
        else:
            step /= 2
            if step < 1e-10:
                break
    return X, best, 'ok'


def sdescend_multi(X, G, rng, rounds=6):
    """repeat sdescend (new random zero-coordinate signs, fresh step) until it stops improving"""
    best = abs(np.linalg.det(X)); st = 'ok'
    for r in range(rounds):
        X, d, st = sdescend(X, G, rng, step=0.05 if r else 0.1)
        if d > best - 1e-12 * best and r > 0:
            best = min(best, d); break
        best = d
    return X, best, st


def hop(X, G, rng, sigma):
    """random first-order feasible move of size <= sigma (LP with a random objective), backtracked."""
    obj = rng.normal(size=N * N)
    res = lp_step(X, G, rng, sigma, obj=obj)
    if res is None or res.status != 0:
        return None
    H = res.x.reshape(N, N)
    for t in (1, .5, .25, .125, .0625):
        Xn = retract(X + t * H)
        if admissible(Xn, G):
            return Xn
    return None


# ------------------------------------------------------------------ helpers
def gamma_of_sid(sid):
    s = S5[sid]
    return gamma_basis(s['residues'], s['p'], N)     # rows: basis of Gamma (det 1/p)


def finish(info, X, G, fo, t0, tag=''):
    B = lll(G @ X)
    info['sdet'] = float(abs(np.linalg.det(B)))
    try:
        out, Y = analyse(B)
    except Exception as e:
        out = {'status': 'analyse_error', 'err': repr(e)}
    info.update(out)
    if 'p' in out and out.get('contacts'):
        try:
            info['frame_strata'] = frame_strata([tuple(q) for q in out['contacts']], out['p'])
        except Exception as e:
            info['frame_strata_err'] = repr(e)
    fo.write(json.dumps(info) + '\n'); fo.flush()
    print(f"[{time.time()-t0:.0f}s] {tag} sid={info.get('sid')} det={info.get('det', info['sdet']):.9f} "
          f"pairs={info.get('pairs')} p={info.get('p')} strata={info.get('frame_strata')} {info.get('status')}",
          flush=True)


def chain(info, X, d, G, rng, fo, t0):
    """monotone basin hopping inside the stratum: BH (env) cycles of hop + restricted descent from the best point"""
    for c in range(int(os.environ.get('BH', 0))):
        sigma = float(rng.choice([0.02, 0.05, 0.1, 0.2]))
        Xh = hop(X, G, rng, sigma)
        if Xh is None:
            continue
        Xn, dn, st = sdescend_multi(Xh, G, rng)
        if dn < d - 1e-12:
            X, d = Xn, dn
            inf2 = dict(info); inf2['bh_cycle'] = c; inf2['sigma'] = sigma
            for k in ('det', 'p', 'pairs', 'contacts', 'Y', 'frame_strata', 'status'):
                inf2.pop(k, None)
            finish(inf2, X, G, fo, t0, 'bh%d' % c)
    return X, d


def main():
    mode, seed, tlim, outf = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
    rng = np.random.default_rng(seed)
    fo = open(outf, 'a'); t0 = time.time()
    if os.environ.get('SIDS'):
        sids = [int(x) for x in os.environ['SIDS'].split(',')]
    else:
        pmin, pmax = int(os.environ.get('PMIN', 5)), int(os.environ.get('PMAX', 10 ** 6))
        sids = [i for i, s in enumerate(S5) if pmin <= s['p'] <= pmax]
        if os.environ.get('SKIP'):
            skip = set(json.load(open(os.environ['SKIP'])))
            sids = [i for i in sids if i not in skip]
    reps = int(os.environ.get('REPS', 1))
    if mode in ('hop', 'hopfree'):
        E = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/numerics/results/examples_p_ge5.json')))
        jobs = []
        for e in E:
            C = [tuple(q) for q in e['contacts']]
            for T in itertools.combinations(C, N):
                if abs(int_det(T)) == e['p']:
                    jobs.append((e, [list(r) for r in T]))
        k = 0
        while time.time() - t0 < tlim:
            e, T = jobs[rng.integers(len(jobs))]
            Y = np.array(e['Y'])
            sigma = float(rng.choice([0.01, 0.03, 0.1, 0.2]))
            info = {'mode': mode, 'seed': seed, 'k': k, 'from_det': e['det'], 'from_p': e['p'], 'sigma': sigma}
            if mode == 'hop':
                X = np.array(T, float) @ Y; G = np.linalg.inv(np.array(T, float))
                info['sid'] = stratum_of(T)
                Xh = hop(X, G, rng, sigma)
                if Xh is None:
                    k += 1; continue
                for _ in range(int(rng.integers(1, 4)) - 1):
                    Xn = hop(Xh, G, rng, sigma)
                    Xh = Xn if Xn is not None else Xh
                X, d, st = sdescend_multi(Xh, G, rng)
                info['descent'] = st
                finish(info, X, G, fo, t0, 'hop')
                chain(info, X, d, G, rng, fo, t0)
            else:
                B = Y + rng.normal(0, sigma, Y.shape) * np.abs(Y).mean()
                r = short(lll(B), 4.0)
                if r is None or len(r[1]) == 0:
                    k += 1; continue
                B = lll(B) * 2 / r[1].min()
                B, d, st = descend(B, rng)
                info['descent'] = st
                finish(info, np.eye(N), B, fo, t0, 'hopfree')
            k += 1
    else:
        Xref = None
        if mode == 'circ':
            from fractions import Fraction as Fr
            c = [-1, -4, 4, 5, 6]
            Yc = np.array([[c[(j - i) % 5] for j in range(5)] for i in range(5)], float) / 10
            Xrefs = []
            r = short(Yc, 2.0 + 1e-9); Qc = [q for q, nv in zip(*r) if nv <= 2 + 1e-9]
            for T in itertools.combinations(Qc, N):
                if abs(int_det(T)) == 3:
                    Xrefs.append(np.array(T, float) @ Yc)
        elif mode == 'hd':
            H = json.load(open(os.path.join(REPO, 'scripts/mas/higher_dim/hd_best5_exact.json')))
            Yh = np.array(H['numerators'], float) / H['denominator']
            r = short(lll(Yh), 2.0 + 2e-3); Bh = lll(Yh)
            Qh = [q for q, nv in zip(*r) if nv <= 2 + 2e-3]
            Xrefs = []
            for T in itertools.combinations(Qh, N):
                if abs(int_det(T)) == 4:
                    Xrefs.append(retract(np.array(T, float) @ Bh))
        order = [s for s in sids for _ in range(reps)]
        rng.shuffle(order) if os.environ.get('SHUFFLE') else None
        for k, sid in enumerate(order):
            if time.time() - t0 > tlim:
                break
            G = gamma_of_sid(sid)
            info = {'mode': mode, 'seed': seed, 'k': k, 'sid': sid, 'p_strat': S5[sid]['p']}
            if mode == 'axis':
                sig = float(os.environ.get('SIGMA', 0.15)) * rng.random()
                X = None
                for _ in range(12):
                    Xt = retract(2 * np.eye(N) + rng.normal(0, sig, (N, N)))
                    if admissible(Xt, G):
                        X = Xt; break
                    sig /= 2
                if X is None:
                    X = 2.0 * np.eye(N)
                info['sigma'] = sig
                for _ in range(int(os.environ.get('NHOP0', 3))):     # leave the degenerate axis point
                    Xh = hop(X, G, rng, 0.1)
                    X = Xh if Xh is not None else X
            else:
                Xr = Xrefs[rng.integers(len(Xrefs))]
                P = np.array(list(itertools.permutations(range(N)))[rng.integers(120)])
                Xr = Xr[:, P] * rng.choice([-1, 1], size=N)[None, :]
                lo, hi = 0.0, 1.0
                for _ in range(14):
                    m = (lo + hi) / 2
                    if admissible(retract((1 - m) * 2 * np.eye(N) + m * Xr), G): lo = m
                    else: hi = m
                X = retract((1 - lo) * 2 * np.eye(N) + lo * Xr); info['blend'] = lo
            info['start_det'] = float(abs(np.linalg.det(X))) / S5[sid]['p']
            X, d, st = sdescend_multi(X, G, rng)
            info['descent'] = st
            finish(info, X, G, fo, t0, mode)
            chain(info, X, d, G, rng, fo, t0)
    print('done', time.time() - t0, flush=True)


if __name__ == '__main__':
    main()
