"""Local gate (n = 5): a box of half-width h (in units 1/N) around a known frame X0 of a known admissible lattice,
mapped into the s5.json representative of its stratum.  The box contains X0, so at TH >= |det X0| it can never close
(soundness); at TH a little below it should close if the engine is sharp near X0.

Usage: python3 local.py circ  TH_factor h [--N 1024] [--out f.pkl]      (circulant, stratum 7, p = 3)
       python3 local.py min K TH_factor h [...]                          (K-th p >= 5 minimum of sum5.json, by det)
TH = TH_factor * |det X0| (rational approximation for floats)."""
import sys, json, os, itertools, time, pickle, argparse
from fractions import Fraction as Fr
import numpy as np
import bbn

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = bbn.REPO
sys.path.insert(0, os.path.join(REPO, 'src'))
from cp4.exact import det as edet, inv as einv  # noqa: E402


def circ(c):
    n = len(c); return [[c[(j - i) % n] for j in range(n)] for i in range(n)]


def group_of(Q):
    """Residue group of Gamma = Z^n Q^{-1} (Q integer coefficient rows of the frame), numerators mod p."""
    n = len(Q); Qf = [[Fr(x) for x in r] for r in Q]
    p = abs(edet(Qf)); assert p.denominator == 1; p = int(p)
    Qi = einv(Qf); gens = [tuple(int(x * p) % p for x in r) for r in Qi]
    seen = {tuple([0] * n)}; todo = list(seen)
    while todo:
        v = todo.pop()
        for g in gens:
            w = tuple((a + b) % p for a, b in zip(v, g))
            if w not in seen:
                seen.add(w); todo.append(w)
    return p, seen


def to_stratum(Q, X, sid, n=5):
    """Find a signed row permutation T with Gamma_X T^{-1} = G_sid; return T X (float or Fraction rows) and p."""
    p, G = group_of(Q)
    ps, Gs = bbn.load_stratum(n, sid)
    assert p == ps, (p, ps)
    Gs = set(Gs)
    for perm in itertools.permutations(range(n)):
        for sg in itertools.product((1, -1), repeat=n):
            T = np.zeros((n, n), int)
            for i in range(n):
                T[i, perm[i]] = sg[i]
            Ti = T.T                                         # inverse of a signed permutation
            if {tuple(int(x) % p for x in np.array(r) @ Ti) for r in G} == Gs:
                Xn = [[sum(T[i][k] * X[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
                return Xn, p
    return None, p


def frames(Qall, n=5):
    A = np.array(Qall, float); best = 0; out = []
    for idx in itertools.combinations(range(len(Qall)), n):
        d = abs(round(np.linalg.det(A[list(idx)])))
        if d > best:
            best, out = d, [idx]
        elif d == best:
            out.append(idx)
    return best, out


def stratum_id_of(Q, n=5):
    p, G = group_of(Q)
    D = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/n5triage/s5.json')))['strata']
    for sid, s in enumerate(D):
        if s['p'] != p:
            continue
        X, _ = to_stratum(Q, np.eye(n, dtype=int).tolist(), sid)
        if X is not None:
            return sid
    return None


def pattern_and_params(X, N, h):
    """Maximal pattern (zeros get sign +; fine for empty-shell strata, checked by the caller) and the root box."""
    n = len(X)
    M = [[(1 if float(x) >= 0 else -1) for x in r] for r in X]
    lo, hi = [], []
    for i in range(n):
        for k in range(n - 1):
            x = abs(float(X[i][k])) * N
            lo.append(max(0, int(np.floor(x - h)))); hi.append(min(2 * N, int(np.ceil(x + h))))
    return M, lo, hi


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('which'); ap.add_argument('rest', nargs='+')
    ap.add_argument('--N', type=int, default=1024); ap.add_argument('--out', default=None)
    ap.add_argument('--cap', type=int, default=200000); ap.add_argument('--tcap', type=float, default=600)
    ap.add_argument('--B', default='2'); ap.add_argument('--adapt', type=int, default=None)
    a = ap.parse_args()
    n = 5
    if a.which == 'circ':
        fac, h = Fr(a.rest[0]), float(a.rest[1])
        Yi = circ((-1, -4, 4, 5, 6))
        from cp4.lattice import exact_min_and_minimal  # noqa
        # exact minimal vectors of the integer circulant (lambda_1 = 20), 25 pairs
        lam, Qall = exact_min_and_minimal([[Fr(x) for x in r] for r in Yi])
        Y = [[Fr(x, 10) for x in r] for r in Yi]
        best, fr = frames(Qall)
        Q = [list(Qall[j]) for j in fr[0]]
        X0 = [[sum(Fr(q[k]) * Y[k][j] for k in range(n)) for j in range(n)] for q in Q]
        sid = 7; d0 = abs(edet(X0))
    else:
        K, fac, h = int(a.rest[0]), Fr(a.rest[1]), float(a.rest[2])
        S = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/numerics/results/sum5.json')))
        ms = sorted([m for m in S['minima'] if m['p'] >= 5], key=lambda m: m['det'])
        m = ms[K]; Y = np.array(m['Y']); Qall = [tuple(c) for c in m['contacts']]
        best, fr = frames(Qall)
        Q = [list(Qall[j]) for j in fr[0]]
        sid = stratum_id_of(Q)
        X0 = (np.array(Q, float) @ Y).tolist()
        d0 = Fr(abs(np.linalg.det(np.array(X0)))).limit_denominator(10 ** 12)
        print(f'minimum #{K}: det {m["det"]} p {m["p"]} pairs {m["pairs"]} frames {len(fr)} -> stratum {sid}')
    Xs, p = to_stratum(Q, X0, sid)
    assert Xs is not None
    TH = fac * d0
    M, lo, hi = pattern_and_params(Xs, a.N, h)
    G = bbn.load_stratum(n, sid)[1]
    sh = bbn.shell(G, p, n)
    assert not sh, 'local gate implemented for empty-shell strata only'
    vecs = bbn.gamma_vectors(G, p, n, Fr(a.B))
    case = bbn.Case(M, G, p, n, TH, a.N, vecs)
    print(f'stratum {sid} p={p} |det X0| = {float(d0):.8f} (det Lambda {float(d0) / p:.8f}); TH = {fac} * |det X0| '
          f'= {float(TH):.8f}; h = {h}/N, N = {a.N}, d = {case.d}, vectors {len(vecs)}', flush=True)
    t0 = time.time()
    r = bbn.solve(case, node_cap=a.cap, time_cap=a.tcap, root=(lo, hi), keep=a.out is not None,
                  adapt_depth=a.adapt)
    print(f"LOCAL {r['status']} nodes {r['nodes']} depth {r['depth']} {time.time()-t0:.1f}s "
          f"({1e3 * (time.time()-t0) / r['nodes']:.2f} ms/node) {r['stats']}", flush=True)
    if a.out:
        r.update(case=0, d=case.d, M=M, root=(lo, hi))
        if 'where' in r:
            r['where'] = tuple(np.asarray(w).tolist() for w in r['where'])
        meta = dict(n=n, sid=sid, p=p, G=G, TH=TH, N=a.N, B=a.B, ncases=1, local=True)
        pickle.dump(dict(meta=meta, res=[r]), open(a.out, 'wb'))


if __name__ == '__main__':
    main()
