"""Exact B1 postprocessing. See docs/EXACT_B1.md."""

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import eye, hstack, kron

from .faces import contact_action, frame_stabilizer, _frame_order, _rows_for
from .exact import solve_affine
from fractions import Fraction


def sign_rows(masks):
    return 1 - 2 * ((np.asarray(masks, dtype=np.int64)[:, None] >> np.arange(4)) & 1)


def orbit_key(masks, actions):
    """Normalize each column by its first bit, then sort the four columns."""
    return min(tuple(sorted(tuple((masks[i] >> j & 1) ^ neg ^
                                  (masks[action[0][0]] >> j & 1) ^ action[0][1]
                                  for i, neg in action) for j in range(4)))
               for action in actions)


def reduce_orbits(S, st, masks):
    acts = [tuple((i, int(e < 0)) for i, e in contact_action(S, g))
            for g in frame_stabilizer(S, st['residues'], st['p'])]
    # Simultaneously negating every row is already an ambient symmetry.
    acts = [a for a in acts if not a[0][1]]
    seen = set()
    for row in masks:
        key = orbit_key(row, acts)
        if key not in seen:
            seen.add(key)
            yield row


def matrices(C, s):
    """Integer coefficient matrices for two-sided eutaxy in Y=X/(2p)."""
    n = len(C)
    M = s[:, :, None] * C[:, None, :]
    I = np.eye(4, dtype=np.int64)
    L = np.kron(M, I).transpose(1, 0, 2).reshape(16, -1)
    R = np.kron(I, M.transpose(0, 2, 1)).transpose(1, 0, 2).reshape(16, -1)
    K = M.transpose(0, 2, 1).reshape(n, 16)
    F = K[1:] - K[0]
    G = -(C[:, :, None, None] * I[None, None, :, :] *
          s[:, None, :, None]).transpose(0, 2, 1, 3).reshape(-1, 16)
    return np.vstack([L, R]), np.tile(I.ravel(), 2), F, G


def excludes(C, s):
    """Return True only on a verified integer dual separation."""
    return eutaxy_certificate(C, s) is not None


def eutaxy_certificate(C, s):
    """Integer multipliers (y, z) proving the §4 eutaxy exclusion, or None.

    y has 32 entries for the two identities (rows (a,b) of sum M_i Z_i = I, then of sum Z_i M_i = I),
    followed by n(n-1) entries u (block i: the equalities c_j Z_i s_j - c_0 Z_i s_0 = 0, j = 1..n-1);
    z has 4n*n entries <= 0 (block i: rows (j,k) of -s_jk (c_j Z_i)_k <= 0). Checked independently by
    verify/audit_b1_filter.py."""
    n = len(C)
    A, b, F, G = matrices(C, s)
    # Numerical proposal. Project out F and recover its multipliers below.
    _, sv, V = np.linalg.svd(F, full_matrices=True)
    U = V[(sv > 1e-8).sum():].T
    H = np.column_stack(((A.reshape(32, n, 16) @ U).reshape(32, -1), b))
    J = hstack([kron(eye(n), G @ U, format='csr'), np.zeros((4*n*n, 1))], format='csr')
    size = n * U.shape[1]
    result = linprog([0]*size + [1], J, np.zeros(4*n*n), H, b,
                     bounds=[(None, None)]*size + [(0, 1.1)], options={'presolve': False})
    if not result.success or result.fun < .99:
        return None
    y, z = result.eqlin.marginals, result.ineqlin.marginals
    err = (y @ A).reshape(n, 16) + z.reshape(n, -1) @ G
    y = np.r_[y, (-err @ np.linalg.pinv(F)).ravel()]
    if not (np.abs(y).max() < 1e6 and np.abs(z).max() < 1e6):
        return None
    y = np.rint(y * 10**7).astype(np.int64)
    z = np.minimum(0, np.rint(z * 10**7).astype(np.int64))
    # No projected matrices or floating-point values enter this decision.
    residual = ((y[:32] @ A).reshape(n, 16) + y[32:].reshape(n, -1) @ F
                + z.reshape(n, -1) @ G)
    if y[:32] @ b > 4 * abs(residual).sum(axis=1).max():
        return y, z
    return None


def leaf(S, p, masks):
    """Convert to the existing B2 format, using closed cells after symmetry."""
    order = _frame_order(S, p)
    signs = {i: tuple(map(int, row)) for i, row in zip(order, sign_rows(masks))}
    eqs = [_rows_for(tuple(Fraction(x, p) for x in S[i]), signs[i])[0][0] for i in order]
    x0, basis = solve_affine([r for r, _ in eqs], [v for _, v in eqs])
    return dict(signs=signs, rho=signs.copy(), x0=x0, basis=basis, dim=len(basis))


def filter_masks(S, st, masks):
    """Input S in original order, masks in frame-first order."""
    p = st['p']
    C = np.array([S[i] for i in _frame_order(S, p)], dtype=np.int64)
    if C.shape[0] > 16 or abs(C).max() > 4 or p < 1 or p > 4:
        raise ValueError('input outside exact B1 bounds')
    counts = dict(orbits=0, eutaxy=0, rank=0)
    kept = []
    for row in reduce_orbits(list(map(tuple, C)), st, masks):
        counts['orbits'] += 1
        if excludes(C, sign_rows(row)):
            counts['eutaxy'] += 1
        elif leaf(S, p, row)['dim'] > 6:
            counts['rank'] += 1
        else:
            kept.append(row)
    return kept, counts
