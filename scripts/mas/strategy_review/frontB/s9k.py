import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time; sys.path.insert(0, '.')
from genbb import *
from bbgen import Problem
from chord import P2, knuth
X = np.load(_os.path.join(_REPO, 'scripts/mas/heavy_strata/hsX_9_2_5.npy')); X[np.abs(X) < 1e-9] = 0
np.set_printoptions(precision=4, suppress=True); print(X)
assert np.abs(X[2] * X[3]).max() == 0
parts = []
for r in range(4):
    T = tuple(range(4)) if r < 2 else tuple(int(k) for k in np.nonzero(X[r])[0])
    parts.append((T, tuple(1 if X[r, k] >= 0 else -1 for k in T)))
print(parts)
nv = sum(len(T) - 1 for T, s in parts); E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4)); A0 = []; b0 = []; k = 0
for r, (T, s) in enumerate(parts):
    m = len(T)
    for i in range(m - 1): E[r, T[i], k + i] = s[i]
    E[r, T[-1], k:k + m - 1] = -s[-1]; e0[r, T[-1]] = 2 * s[-1]
    row = np.zeros(nv); row[k:k + m - 1] = 1; A0.append(row); b0.append(2.); k += m - 1
V = gamma_vectors(9, '2'); CV = [[float(t) for t in c] for c in V]
for TH in (3.24,):
    P = Problem(E, e0, CV, np.array(A0), np.array(b0), np.zeros(nv), np.full(nv, 2.), TH)
    print('nv', nv, 'nvec', len(V), 'TH', TH, knuth(P2(P, True, 'widest'), 45, 7), flush=True)
