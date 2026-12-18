import os, pickle, numpy as np
os.environ['K'] = '0'; os.environ['SGN'] = '1'
import signtree as T
from c15 import bb, sos_bound
from scipy.optimize import minimize, linprog
s = 1
closed, openc = pickle.load(open('vhand_1_4.86.pkl', 'rb'))
sig, U, sg, val = openc[0]
A, b = T.poly(sig, U); lo, hi = T.bbox(A, b)
print('sig', sig.astype(int).tolist()); print('bbox lo', np.round(lo, 6)); print('bbox hi', np.round(hi, 6)); print('widths', np.round(hi - lo, 8))
# Chebyshev radius
m = len(b); nrm = np.abs(A).sum(1); ok = nrm > 1e-12
res = linprog(np.r_[np.zeros(8), -1.], A_ub=np.hstack([A[ok], np.linalg.norm(A[ok], axis=1)[:, None]]), b_ub=b[ok], bounds=[(l, h) for l, h in zip(T.lo0, T.hi0)] + [(0, 10)], method='highs')
print('Chebyshev radius (ignoring root box faces):', res.x[-1])
f = lambda v: sg * bb.detX(bb.X_of(v[None], s))[0]
rng = np.random.default_rng(3); best = np.inf; verts = []
for it in range(300):
    c = rng.normal(size=8); r = linprog(c, A_ub=A[ok], b_ub=b[ok], bounds=list(zip(T.lo0, T.hi0)), method='highs'); verts.append(r.x)
    best = min(best, f(r.x))
V = np.unique(np.round(np.array(verts), 9), axis=0); print('distinct vertices', len(V), 'min sg*det over vertices', best)
for it in range(100):
    w = rng.dirichlet(np.ones(len(V))); v0 = w @ V
    o = minimize(f, v0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': lambda v: b[ok] - A[ok] @ v, 'jac': lambda v: -A[ok]}], bounds=list(zip(T.lo0, T.hi0)), options={'ftol': 1e-14, 'maxiter': 300})
    if (b[ok] - A[ok] @ o.x).min() > -1e-9: best = min(best, o.fun)
print('local-search min of sg*det on the cell:', best)
for tol in (1e-7, 1e-6):
    st, v = sos_bound(lo, hi, A, b, s, sg, d=2, tol=tol); print('SOS-2 tol', tol, st, v)
