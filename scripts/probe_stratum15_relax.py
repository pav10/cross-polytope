"""[Num] Stratum 15, relaxed: which short vectors force det >= 0.81?  Frame coordinates relabelled as in
docs/STRATUM15.md: Gamma = Z^4 + Z(0,1/3,1/3,1/3) + Z(1/2,0,0,1/2); rows 2-4 >= 0 with sum 2 (common facet),
all rows of l1 norm 2.  Minimises |det X|/6 subject to ||cX||_1 >= 2 for the c in Gamma with ||c||_1 <= BOUND
(penalty, Nelder-Mead, random starts near 2*(permutation)); reports the full lambda_1 of the minimiser too.
Usage: python3 scripts/probe_stratum15_relax.py BOUND [seed] [restarts]   (BOUND e.g. 4/3, 3/2, 2)"""
import sys, os, itertools
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from cp4.lattice import fast_lambda1
from scipy.optimize import minimize
bound = Fr(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
restarts = int(sys.argv[3]) if len(sys.argv) > 3 else 40
rng = np.random.default_rng(seed)
G3, G2 = (Fr(0), Fr(1, 3), Fr(1, 3), Fr(1, 3)), (Fr(1, 2), Fr(0), Fr(0), Fr(1, 2))
B = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1 / 2, 2 / 3, 2 / 3, 1 / 6]])   # basis of Gamma, det 1/6
assert abs(abs(np.linalg.det(B)) - 1 / 6) < 1e-12


def vectors(bound):
    out = set()
    R = int(bound) + 1
    for a in range(3):
        for b in range(2):
            off = [a * g3 + b * g2 for g3, g2 in zip(G3, G2)]
            for z in itertools.product(range(-R - 1, R + 2), repeat=4):
                c = tuple(o - (o.numerator // o.denominator) + k for o, k in zip(off, z))
                n = sum(abs(x) for x in c)
                if 1 <= n <= bound:                            # norm-1 shell vectors kept; e_i dropped below
                    out.add(max(c, tuple(-x for x in c)))
    return sorted(out, key=lambda c: (sum(abs(x) for x in c), c))


C = vectors(bound)
C = [c for c in C if sum(abs(x) for x in c) > 1 or sorted(map(abs, c)) != [0, 0, 0, 1]]   # drop +-e_i
Cf = np.array([[float(x) for x in c] for c in C])
print(f'{len(C)} vectors with 1 <= ||c|| <= {bound} (mod +-, without e_i)', flush=True)


def frame(v):
    X = v.reshape(4, 4).copy(); X[1:] = np.abs(X[1:])
    return 2 * X / np.abs(X).sum(axis=1, keepdims=True)


def obj(v):
    X = frame(v); d = abs(np.linalg.det(X)) / 6
    viol = np.maximum(0.0, 2 - np.abs(Cf @ X).sum(axis=1)).sum()
    return d + 30 * viol


best = 9
for it in range(restarts):
    X0 = 2 * np.eye(4)[rng.permutation(4)] + rng.normal(scale=0.5, size=(4, 4))
    r = minimize(obj, X0.ravel(), method='Nelder-Mead', options={'maxiter': 30000, 'xatol': 1e-11, 'fatol': 1e-13})
    for _ in range(3):
        r = minimize(obj, r.x, method='Nelder-Mead', options={'maxiter': 30000, 'xatol': 1e-12, 'fatol': 1e-14})
    if r.fun < best:
        best = r.fun; X = frame(r.x)
        try:
            l = fast_lambda1(B @ X, cap=20)
        except np.linalg.LinAlgError:
            l = None
        print(f'it {it}: relaxed det {abs(np.linalg.det(X)) / 6:.5f} (penalty {r.fun - abs(np.linalg.det(X)) / 6:.2e}),'
              f' true lambda1 {l}\n{np.round(X, 4)}', flush=True)
print(f'BOUND {bound}: best relaxed det {best:.5f}', flush=True)
