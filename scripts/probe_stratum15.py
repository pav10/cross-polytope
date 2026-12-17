"""[Num] Stratum 15 triage: minimise det Lambda = |det X|/6 over frames X (rows of l1 norm 2) such that
Lambda = Gamma X is admissible (lambda_1 >= 2), Gamma = Z^4 + Z(0,0,1/2,1/2) + Z(1/3,1/3,0,1/3) (p = 6).
No max-det condition on X: a lower bound for this relaxation bounds the whole stratum.  Penalty + Nelder-Mead,
random restarts.  Exploration only (DEAD_ENDS B17 for the pair-problem version).
Usage: python3 scripts/probe_stratum15.py [seed] [restarts] [--pattern AB]
  --pattern AB: start X_3, X_4 with supports of sizes A and B (disjoint), e.g. 22, 13, 12, 11; default random."""
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from cp4.lattice import fast_lambda1
from scipy.optimize import minimize
args = [a for a in sys.argv[1:] if not a.startswith('--')]
pat = next((sys.argv[i + 1] for i, a in enumerate(sys.argv) if a == '--pattern'), None)
seed = int(args[0]) if args else 0
restarts = int(args[1]) if len(args) > 1 else 100
rng = np.random.default_rng(seed)
G = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [2 / 3, 2 / 3, 1 / 2, 1 / 6]])   # basis of Gamma, det 1/6


def frame(p):
    X = p.reshape(4, 4)
    return 2 * X / np.abs(X).sum(axis=1, keepdims=True)


def obj(p):
    X = frame(p)
    d = abs(np.linalg.det(X)) / 6
    if d < 1e-3:
        return 10.0
    l = fast_lambda1(G @ X, cap=20)
    return 10.0 if l is None else d + 30 * max(0.0, 2 - l)   # starts near 2*(signed permutation): admissible


def start():
    X = 2 * np.eye(4)[rng.permutation(4)] * rng.choice([-1, 1], size=(4, 1)) + rng.normal(scale=0.6, size=(4, 4))
    if pat:
        a, b = int(pat[0]), int(pat[1]); perm = rng.permutation(4)
        X[2] = 0; X[3] = 0
        X[2, perm[:a]] = rng.normal(size=a); X[3, perm[a:a + b]] = rng.normal(size=b)
    return X.ravel()


best = 9
for it in range(restarts):
    r = minimize(obj, start(), method='Nelder-Mead', options={'maxiter': 20000, 'xatol': 1e-10, 'fatol': 1e-12})
    for _ in range(3):
        r = minimize(obj, r.x, method='Nelder-Mead', options={'maxiter': 20000, 'xatol': 1e-11, 'fatol': 1e-13})
    X = frame(r.x); l = fast_lambda1(G @ X, cap=20)
    if r.fun < best:
        best = r.fun
        print(f"it {it}: det {abs(np.linalg.det(X))/6:.5f} lambda1 {l:.5f}\n{np.round(X, 4)}", flush=True)
    elif it % 10 == 0:
        print(f"it {it}: (best {best:.5f})", flush=True)
print('done, best objective', best)
