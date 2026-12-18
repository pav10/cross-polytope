"""Is the order-2 Lasserre relaxation tight at Lambda_zeta (an algebraic cubic point)?  [Num]
min -det M over { M : sigma_q.(q M) >= 8 for zeta's 15 contacts, |M - M(zeta)|_inf <= r }, 16 variables.
Known answer: -det M(zeta) = 256 D* = 206.9043202313..."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, time, itertools
import numpy as np
from sos import Mom, solve, multilinear_coeffs
z = 0.52397639708186596553
Mz = np.array([[2-2*z, 2+z, -2-z, -2], [2*z-4, -2*z, 2, -2], [-2*z, -2*z, 2*z-4, 4-2*z], [2-2*z, 2+z, 2, 2+z]])
J = json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
Q = np.array(J['minimal_pairs_basis_coords'], float); SG = np.array(J['facet_signs_at_z_131_250'], float)
W = Q @ Mz; print('contact norms', np.round(np.abs(W).sum(1), 12).tolist())
print('sigma.qM - 8 :', np.round((SG * W).sum(1) - 8, 10).tolist())
nz = np.abs(W) > 1e-9; print('zero coordinates among the 15x4:', int((~nz).sum()), ' smallest nonzero |coordinate|:', np.abs(W)[nz].min())
target = -np.linalg.det(Mz); print('known answer 256 D* =', target, 16 * (16 - 12*z + 12*z*z - z**4))
rcell = np.abs(W)[nz].min() / np.abs(Q).sum(1).max()
M = Mom(16, 2)
for r in [float(a) for a in sys.argv[1:]] or [rcell]:
    t = time.time()
    f = multilinear_coeffs(M, lambda U: -np.linalg.det(Mz[None] + r * U.reshape(-1, 4, 4)))
    psd = []
    for j in range(16):
        e = np.zeros(16); e[j] = 1
        psd += [(M.lin(1, -e), 1), (M.lin(1, e), 1), ({0: 1.0, 2 * int(M.pw[j]): -1.0}, 1)]
    for q, sg in zip(Q, SG):
        g = np.outer(q, sg).ravel(); g0 = (sg * (q @ Mz)).sum() - 8
        psd.append((M.lin(g0 / r / np.abs(g).max(), g / np.abs(g).max()), 1))
    st, val, y = solve(M, f, psd=psd, tol=1e-9)
    print(f'r = {r:.4f} (sign-valid radius {rcell:.4f}): {st}  SOS-2 bound {val:.9f}   target {target:.9f}   gap {target - val:.2e}   first moments max |y_1| {np.abs(y[1:17]).max():.2e}   {time.time()-t:.0f}s', flush=True)
