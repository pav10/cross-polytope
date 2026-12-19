import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time; sys.path.insert(0, _os.path.join(_REPO, 'scripts/mas/strategy_review/frontB'))
from genbb import *
from bbgen import Problem
from chord import P2, knuth
sid = 10; bound = sys.argv[1]; tl = float(sys.argv[2])
X = np.load(_os.path.join(_REPO, 'scripts/mas/heavy_strata/hsX_10_2_5.npy')); X[np.abs(X) < 1e-9] = 0
np.set_printoptions(precision=4, suppress=True); print(X, abs(np.linalg.det(X)) / 4)
assert np.abs(X[2] * X[3]).max() == 0
parts = []
for r in range(4):
    if r < 2: T = tuple(range(4))
    else:
        T = tuple(int(k) for k in np.nonzero(X[r])[0])
    parts.append((T, tuple(1 if X[r, k] >= 0 else -1 for k in T)))
# make rows 3,4 supports a partition
used = set(parts[2][0]) | set(parts[3][0]); free = [k for k in range(4) if k not in used]
if free: parts[3] = (tuple(sorted(parts[3][0] + tuple(free))), None); parts[3] = (parts[3][0], tuple(1 if X[3, k] >= 0 else -1 for k in parts[3][0]))
print(parts)
nv = sum(len(T) - 1 for T, s in parts); E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4)); A0 = []; b0 = []; k = 0
for r, (T, s) in enumerate(parts):
    m = len(T)
    for i in range(m - 1): E[r, T[i], k + i] = s[i]
    E[r, T[-1], k:k + m - 1] = -s[-1]; e0[r, T[-1]] = 2 * s[-1]
    if m > 1: row = np.zeros(nv); row[k:k + m - 1] = 1; A0.append(row); b0.append(2.)
    k += m - 1
V = gamma_vectors(sid, bound, R=4); CV = [[float(t) for t in c] for c in V]
P = Problem(E, e0, CV, np.array(A0), np.array(b0), np.zeros(nv), np.full(nv, 2.), 3.24)
print('nv', nv, 'nvec', len(V), knuth(P2(P, True, 'widest'), tl, 7), flush=True)
