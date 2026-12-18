"""[Num] sequential polyhedral descent for lattice packings of C_n (min l1 = 2), exploration only."""
import numpy as np, itertools, sys, json, time
from scipy.optimize import linprog
n = int(sys.argv[1]); seeds = int(sys.argv[2]); tlim = float(sys.argv[3])
rng = np.random.default_rng(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
def short(B, R):
    Bi = np.linalg.inv(B)
    bnd = np.floor(R * np.abs(Bi).max(0) + 1e-9).astype(int)
    rngs = [np.arange(-b, b + 1) for b in bnd]
    if np.prod([len(r) for r in rngs]) > 3e6: return None
    Q = np.array(np.meshgrid(*rngs, indexing='ij')).reshape(n, -1).T
    Q = Q[np.any(Q != 0, 1)]
    V = Q @ B; N = np.abs(V).sum(1)
    m = N <= R
    return Q[m], N[m]
def basis_from_gamma(G, p):
    # rows: generators of Gamma = Z^n + G, then HNF-ish via lattice reduction by integer row ops (use float LLL-lite)
    gens = [np.array(r) / p for r in G] + list(np.eye(n))
    M = np.array(gens)
    # pick n independent combos generating: use Smith-like via sympy
    import sympy
    Mi = sympy.Matrix([[sympy.Rational(int(round(x * p)), p) for x in row] for row in M])
    H = (Mi * p).applyfunc(int)
    from sympy.matrices.normalforms import hermite_normal_form
    Hn = hermite_normal_form(H.T).T  # rows generate
    Bm = np.array(Hn.tolist(), float) / p
    Bm = Bm[np.abs(Bm).sum(1) > 0][:n]
    return Bm
def descend(B, iters=400, step=0.05):
    best = abs(np.linalg.det(B))
    for it in range(iters):
        r = short(B, 2.0 + 4 * step)
        if r is None: return B, best
        Q, N = r
        if len(N) == 0 or N.min() < 2 - 1e-9: return B, best
        A = []; b = []
        for q in Q:
            v = q @ B
            sig = np.sign(v); sig[sig == 0] = 1
            # constraint sigma.(q(B+H)) >= 2  ->  -sigma.(qH) <= sigma.(qB) - 2
            A.append(-np.outer(q, sig).ravel()); b.append(sig @ v - 2)
        g = np.linalg.inv(B).T * np.linalg.det(B)   # grad of det
        c = np.sign(np.linalg.det(B)) * g.ravel()
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(-step, step)] * (n * n), method='highs')
        if res.status != 0: step /= 2; continue
        H = res.x.reshape(n, n)
        accepted = False
        for t in (1, .5, .25, .125):
            Bn = B + t * H
            r2 = short(Bn, 2.0)
            if r2 is None: continue
            if len(r2[1]) == 0 or r2[1].min() >= 2 - 1e-9:
                d = abs(np.linalg.det(Bn))
                if d < best - 1e-12:
                    B, best = Bn, d; accepted = True; break
        if not accepted:
            step /= 2
            if step < 1e-7: break
    return B, best
t0 = time.time(); results = []
S5 = json.load(open('s%d.json' % n))['strata']
big = sorted(S5, key=lambda s: -s['p'])[:int(sys.argv[5]) if len(sys.argv)>5 else 40]
k = 0
while time.time() - t0 < tlim and k < seeds:
    s = big[k % len(big)]
    B0 = 2 * basis_from_gamma(s['residues'], s['p'])
    # random orthant-preserving perturbation, rescale to admissible
    B = B0 + rng.normal(0, 0.15, (n, n))
    r = short(B, 2.0)
    while r is None:
        B = B0 + rng.normal(0, 0.05, (n, n)); r = short(B, 2.0)
    mn = r[1].min() if len(r[1]) else 2.0
    B = B * 2 / mn
    B, d = descend(B)
    results.append((d, s['p'])); k += 1
    if d <= min(r[0] for r in results): np.save('best%d.npy' % n, B)
    print(f'{k} start p={s["p"]} -> det {d:.6f}  (t={time.time()-t0:.0f}s)', flush=True)
results.sort(); print('best', results[:5])
