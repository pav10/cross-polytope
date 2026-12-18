import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, numpy as np
sys.path.insert(0, _HERE)
from slp import *
from fractions import Fraction as Fr
G = [(0, Fr(1,3), Fr(1,3), Fr(1,3)), (Fr(1,2), 0, 0, Fr(1,2))]
bound = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(2)
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
nrest = int(sys.argv[3]) if len(sys.argv) > 3 else 30
C, res = gamma_vectors(G, bound)
Cf = [[float(x) for x in c] for c in C]
B = np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[.5,2/3,2/3,1/6]])
X0 = np.zeros((4,4)); X0[0,0] = 2
cells = [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]
masks = []
for (i,k) in cells:
    m = np.zeros((4,4)); m[i,k] = 1; masks.append(m)
Aeq = np.zeros((3, len(cells)))
for j,(i,k) in enumerate(cells): Aeq[i-1, j] = 1
fam = Family(X0, masks, Aeq, np.array([2.,2,2]), lb=[0]*len(cells))
rng = np.random.default_rng(seed)
best = (9, None)
for t in range(nrest):
    perm = rng.permutation([1,2,3])
    X = 2*np.eye(4)[[0]+list(perm)] + np.abs(rng.normal(scale=0.4, size=(4,4)))
    X[0] = [2,0,0,0]; X[3,0] = 0
    X[1:] = 2 * X[1:] / X[1:].sum(axis=1, keepdims=True)
    v0 = [X[i,k] for (i,k) in cells]
    v, d, viol = slp(fam, Cf, v0)
    Xs = fam.X(v)
    l = fast_lambda1(B @ Xs, cap=20)
    print(f'{t}: det/6={abs(d)/6:.5f} viol={viol:.1e} lam1={l}', flush=True)
    if viol < 1e-7 and abs(d)/6 < best[0]:
        best = (abs(d)/6, Xs)
print('best', best[0]); np.set_printoptions(precision=5, suppress=True); print(best[1])
