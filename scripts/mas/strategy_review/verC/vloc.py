"""Verifier: cheap refutation attempts by local search (float).  (1) zeta box: min -det M s.t. 15 linear contact
inequalities, |M-Mz|<=0.02.  (2) L14 full sign cell: min |det X|."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import json, numpy as np, time
from scipy.optimize import minimize, linprog
rng = np.random.default_rng(7)
z = 0.52397639708186596553
Mz = np.array([[2-2*z, 2+z, -2-z, -2], [2*z-4, -2*z, 2, -2], [-2*z, -2*z, 2*z-4, 4-2*z], [2-2*z, 2+z, 2, 2+z]])
J = json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
Q = np.array(J['minimal_pairs_basis_coords'], float); SG = np.array(J['facet_signs_at_z_131_250'], float)
G = np.array([np.outer(q, s).ravel() for q, s in zip(Q, SG)]); g0 = (SG * (Q @ Mz)).sum(1) - 8
r = 0.02; target = -np.linalg.det(Mz)
f = lambda u: -np.linalg.det(Mz + u.reshape(4, 4))
best = np.inf; t = time.time()
for it in range(300):
    # random vertex-ish feasible start: LP with random objective over the polytope
    c = rng.normal(size=16); res = linprog(c, A_ub=-G, b_ub=g0, bounds=[(-r, r)] * 16, method='highs')
    u0 = res.x * rng.uniform(0, 1)
    val0 = f(res.x); best = min(best, val0)
    o = minimize(f, u0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': lambda u: G @ u + g0, 'jac': lambda u: G}], bounds=[(-r, r)] * 16, options={'ftol': 1e-14, 'maxiter': 300})
    if (G @ o.x + g0).min() > -1e-10: best = min(best, o.fun)
print('zeta box: best -det found', best, 'target', target, 'diff', best - target, f'{time.time()-t:.0f}s')
import g14
from g14 import Lc, l0, VST, poly, C, nv, det, lo0, hi0
Lv = np.round(np.einsum('ckv,v->ck', Lc, VST) + l0, 12); sig = np.sign(Lv); sig = np.where(sig == 0, 1, sig)
A, b = poly(sig, np.zeros((C, 4))); sgd = 1 if det(VST[None])[0] > 0 else -1
f2 = lambda v: sgd * det(v[None])[0]
best = np.inf; t = time.time(); mn = np.inf
for it in range(300):
    c = rng.normal(size=nv); res = linprog(c, A_ub=A, b_ub=b, bounds=list(zip(lo0, hi0)), method='highs')
    mn = min(mn, f2(res.x)); w = rng.uniform(0, 1); v0 = w * res.x + (1 - w) * VST
    o = minimize(f2, v0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': lambda v: b - A @ v, 'jac': lambda v: -A}], bounds=list(zip(lo0, hi0)), options={'ftol': 1e-14, 'maxiter': 300})
    if (b - A @ o.x).min() > -1e-9: best = min(best, o.fun)
print('L14 cell: best sg*det found', best, ' /5 =', best / 5, ' min over random vertices', mn, ' 14.R value*5', 5 * (3214 - 91 * 91 ** .5) / 2700, f'{time.time()-t:.0f}s')
