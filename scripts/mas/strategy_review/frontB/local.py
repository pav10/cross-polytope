"""[Num] size of an explicit neighbourhood of Lambda_zeta in which  admissible => det >= D*  follows from
(first-order KKT with positive multipliers on the 13-dim contact span) + (positive definite 2nd order on the 3-dim kernel)."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import json, itertools, numpy as np
from scipy.optimize import linprog, nnls
z = 0.52397639708186596553
Y0 = np.array([[2-2*z, 2+z, -2-z, -2], [2*z-4, -2*z, 2, -2], [-2*z, -2*z, 2*z-4, 4-2*z], [2-2*z, 2+z, 2, 2+z]]) / 4
Z = json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
Qs = np.array(Z['minimal_pairs_basis_coords'], float); V = Qs @ Y0; S = np.sign(V)
print('contact norms', np.abs(V).sum(1).round(12).tolist()); print('min |entry| of contacts', np.abs(V).min())
A = np.array([np.outer(q, s).ravel() for q, s in zip(Qs, S)])           # a_i(H) = s_i . (q_i H) = <q_i^T s_i, H>
print('rank A', np.linalg.matrix_rank(A))
f0 = -np.linalg.det(Y0); grad = (f0 * np.linalg.inv(Y0).T).ravel()        # grad of f = -det at Y0
lam, res = nnls(A.T, grad); print('f0', f0, 'KKT residual', res, 'lambda min/max', lam.min(), lam.max(), 'sum lam*2/f0', 2*lam.sum()/f0)
U_, s_, Vt = np.linalg.svd(A); K = Vt[13:]; print('kernel dim', K.shape[0], 'sing', s_[12], s_[13] if len(s_) > 13 else 0)
# Hessian of f = -det : numeric (exact polynomial of degree 4 -> central differences are exact up to rounding for 2nd order with h small)
def f(H): return -np.linalg.det(Y0 + H.reshape(4, 4))
n = 16; Hs = np.zeros((n, n)); h = 1e-3
E = np.eye(n)
for i in range(n):
    for j in range(i, n):
        Hs[i, j] = Hs[j, i] = (f(h*(E[i]+E[j])) - f(h*(E[i]-E[j])) - f(h*(-E[i]+E[j])) + f(-h*(E[i]+E[j]))) / (4*h*h)
Q2 = Hs / 2
QK = K @ Q2 @ K.T; ev = np.linalg.eigvalsh(QK); print('Q2 on kernel eig', ev)
mu = ev.min(); op = np.abs(np.linalg.eigvalsh(Q2)).max(); print('||Q2||_op', op)
# m_inf: min sum lam_i a_i(N), a_i(N) >= 0, K N = 0, |N|_inf <= 1, some N_k = +-1
c = lam @ A; best = np.inf
for k in range(n):
    for sgn in (1, -1):
        bnds = [(-1, 1)] * n; bnds[k] = (sgn, sgn)
        r = linprog(c, A_ub=-A, b_ub=np.zeros(len(A)), A_eq=K, b_eq=np.zeros(3), bounds=bnds, method='highs')
        if r.status == 0: best = min(best, r.fun)
m2 = best / 4; print('m_inf', best, ' => m_F >=', m2)
c3 = 0.77 * np.linalg.norm(Y0); c4 = 1/16
rs = min(abs(V[i, j]) / np.linalg.norm(Qs[i]) for i in range(15) for j in range(4)); print('sign-stable radius (Frobenius, Y-space)', rs)
# need for ||H||_F <= r:  m2 - (3*op) r - (c3+c4 r) * 4 r^2 > 0  (N-terms)  and  mu - (c3 + c4 r) * 4 r > 0 (pure K terms, (a+b)^3 <= 4(a^3+b^3))
rr = None
for r in np.geomspace(1e-5, 1, 2000):
    if m2 - 3*op*r - 4*(c3 + c4*r)*r*r > 0 and mu - 4*(c3 + c4*r)*r > 0 and r <= rs: rr = r
print('explicit radius r_loc (Frobenius, basis-matrix space) ~', rr)
Qf = np.array(Z['maxdet_frame_basis_coords'], float); print('max-det frame: ||Q^-1||_2', np.linalg.norm(np.linalg.inv(Qf), 2), ' frame-space radius ~', rr / np.linalg.norm(np.linalg.inv(Qf), 2))
gain = mu * rr**2 / 2; print('margin at the edge in the worst (kernel) direction ~ mu r^2 =', mu*rr*rr, ' relative', mu*rr*rr/f0)
