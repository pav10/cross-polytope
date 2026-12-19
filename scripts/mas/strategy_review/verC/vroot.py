import os, numpy as np
os.environ['K'] = '0'; os.environ['SGN'] = '-1'
import signtree as T
from c15 import bb
from scipy.optimize import linprog
s = -1
sig, U = T.determine(np.zeros((9, 4)), T.root_U()); A, b = T.poly(sig, U)
rng = np.random.default_rng(5); ok = np.abs(A).sum(1) > 1e-12; mn = np.inf; mx = -np.inf
for it in range(4000):
    c = rng.normal(size=8); r = linprog(c, A_ub=A[ok], b_ub=b[ok], bounds=list(zip(T.lo0, T.hi0)), method='highs')
    d = bb.detX(bb.X_of(r.x[None], s))[0]; mn = min(mn, d); mx = max(mx, d)
print('root relaxed polytope (s=-1): det over 4000 random LP vertices: min', mn, 'max', mx)
