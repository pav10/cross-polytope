"""[Num] adversarial search (verify track), independent of the block reduction: for a stratum Gamma = Z^5 + G, minimise
|det X| over full 5x5 frames X (rows rescaled to ||X_i||_1 = 2) under a penalty for every c in Gamma with entries in
[-2, 2] (numerators over p) and ||cX||_1 < 2.  Powell from random starts near signed permutations of 2I (the axis
lattice 2Gamma is admissible in every stratum).  Reports the lowest det |det X|/p of a point with max violation < 1e-6.
A value <= 781/2000 in a claimed-excluded stratum would be a candidate refutation (then to be checked exactly)."""
import sys, json, time, itertools
import numpy as np
from scipy.optimize import minimize
H = '/home/user/cross-polytope/scripts/mas/small_index/theory/s5.json'
S5 = json.load(open(H))['strata']
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
tlim = float(sys.argv[3]) if len(sys.argv) > 3 else 60

def cands(G, p):
    out = set()
    for g in G:
        opts = [[x % p + p * k for k in (-2, -1, 0, 1) if -2 * p <= x % p + p * k <= 2 * p] for x in g]
        for c in itertools.product(*opts):
            if any(c):
                m = tuple(-x for x in c); out.add(max(tuple(c), m))
    return np.array(sorted(out), dtype=float) / p

def norm_rows(X):
    return 2 * X / np.abs(X).sum(1, keepdims=True)

for sid in [int(s) for s in sys.argv[1].split(',')]:
    p = S5[sid]['p']; C = cands(S5[sid]['residues'], p)
    def viol(X):
        return np.maximum(0, 2 - np.abs(C @ X).sum(1))
    def f(x, mu):
        X = norm_rows(x.reshape(5, 5))
        return abs(np.linalg.det(X)) + mu * viol(X).sum()
    best = 99; t0 = time.time(); runs = 0
    while time.time() - t0 < tlim:
        P = np.eye(5)[rng.permutation(5)] * rng.choice([-1, 1], 5)
        x = (2 * P + rng.normal(0, rng.choice([0.2, 0.5, 1.0]), (5, 5))).ravel()
        for mu in (10, 100, 1000):
            x = minimize(f, x, args=(mu,), method='Powell', options={'maxiter': 20000, 'xtol': 1e-9, 'ftol': 1e-12}).x
        X = norm_rows(x.reshape(5, 5)); runs += 1
        if viol(X).max() < 1e-6:
            best = min(best, abs(np.linalg.det(X)) / p)
    print(json.dumps(dict(sid=sid, p=p, ncand=len(C), runs=runs, best_feasible_det=float(best), below_T=bool(best <= 0.3905))), flush=True)
