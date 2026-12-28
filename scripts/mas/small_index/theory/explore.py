"""[Num] Where do local minima live?  Sequential polyhedral descent (higher_dim/descent5.py, validated there on
D* and 38/27) from random starts in ALL strata; for each end point record det, contact pairs (tolerance 1e-7
relative), contact rank (generic facet choice), and the max-det index p = max |n-minor| of the integer contact
coefficients (exact integers once the contacts are fixed).  SEARCH ONLY: nothing here is a certificate.
Usage: python3 explore.py n seconds seed [noise] > log ; writes explore_n{n}_s{seed}.jsonl
"""
import numpy as np, itertools, sys, json, time, os
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from frames import idet
n = int(sys.argv[1]); tlim = float(sys.argv[2]); seed = int(sys.argv[3])
noise = float(sys.argv[4]) if len(sys.argv) > 4 else 0.25
rng = np.random.default_rng(seed)


def short(B, R):
    Bi = np.linalg.inv(B)
    bnd = np.floor(R * np.abs(Bi).max(0) + 1e-9).astype(int)
    if np.prod(2 * bnd + 1) > 2e6: return None
    Q = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
    Q = Q[np.any(Q != 0, 1)]
    N = np.abs(Q @ B).sum(1); m = N <= R
    return Q[m], N[m]


def descend(B, iters=600, step=0.05):
    best = abs(np.linalg.det(B))
    for it in range(iters):
        r = short(B, 2.0 + 4 * step)
        if r is None: return B, best
        Q, N = r
        if len(N) == 0 or N.min() < 2 - 1e-9: return B, best
        A = []; b = []
        for q in Q:
            v = q @ B; sig = np.sign(v); sig[sig == 0] = 1
            A.append(-np.outer(q, sig).ravel()); b.append(sig @ v - 2)
        c = np.sign(np.linalg.det(B)) * (np.linalg.inv(B).T * np.linalg.det(B)).ravel()
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(-step, step)] * (n * n), method='highs')
        if res.status != 0: step /= 2; continue
        H = res.x.reshape(n, n); acc = False
        for t in (1, .5, .25, .125):
            Bn = B + t * H; r2 = short(Bn, 2.0)
            if r2 is None: continue
            if len(r2[1]) == 0 or r2[1].min() >= 2 - 1e-9:
                d = abs(np.linalg.det(Bn))
                if d < best - 1e-12: B, best = Bn, d; acc = True; break
        if not acc:
            step /= 2
            if step < 1e-8: break
    return B, best


def gamma_basis_f(res, p):
    import sympy
    from sympy.matrices.normalforms import hermite_normal_form
    gens = [list(r) for r in res] + [[p if i == j else 0 for j in range(n)] for i in range(n)]
    H = hermite_normal_form(sympy.Matrix(gens).T).T
    rows = [list(H.row(i)) for i in range(H.rows) if any(H.row(i))]
    return np.array(rows, float) / p


def summarise(B):
    r = short(B, 2.0 + 1e-6)
    Q, N = r
    m = N.min(); C = Q[N <= m * (1 + 1e-7)]
    C = np.array([c for c in C if tuple(c) > tuple(-c)], dtype=np.int64)
    p = 0
    for T in itertools.combinations(range(len(C)), n):
        p = max(p, abs(idet(C[list(T)].tolist())))
    rows = []
    for c in C:
        v = c @ B; s = np.sign(v); s[np.abs(v) < 1e-7] = 1
        rows.append(np.outer(c, s).ravel())
    rank = int(np.linalg.matrix_rank(np.array(rows), tol=1e-7)) if len(rows) else 0
    zeros = int(sum((np.abs(c @ B) < 1e-7).sum() for c in C))
    return {'det': float(abs(np.linalg.det(B)) * (2 / m) ** n), 'pairs': len(C), 'p': int(p), 'rank': rank,
            'zero_coords': zeros, 'B': (B * 2 / m).tolist()}


strata = json.load(open(os.path.join(HERE, f's{n}.json')))['strata']
out = open(os.path.join(HERE, f'explore_n{n}_s{seed}.jsonl'), 'a')
t0 = time.time(); k = 0
while time.time() - t0 < tlim:
    sid = int(rng.integers(len(strata))); s = strata[sid]
    B0 = 2 * gamma_basis_f(s['residues'], s['p'])
    for _ in range(50):
        B = B0 + rng.normal(0, noise, (n, n)); r = short(B, 4.0)
        if r is not None and len(r[1]): break
    else:
        continue
    B = B * 2 / r[1].min()
    B, d = descend(B)
    try:
        rec = summarise(B)
    except Exception as e:
        continue
    rec.update({'start_sid': sid, 'start_p': s['p'], 'k': k}); k += 1
    out.write(json.dumps(rec) + '\n'); out.flush()
    print(f"{k} sid {sid} (p0={s['p']}) -> det {rec['det']:.6f} pairs {rec['pairs']} rank {rec['rank']} p {rec['p']} "
          f"t={time.time()-t0:.0f}s", flush=True)
