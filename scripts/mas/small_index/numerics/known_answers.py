"""Gate for certify.py on known answers (independent of the descent output):
  n=3  circ(3,-2,1)/3 : det 38/27, p = 2   (Minkowski)
  n=4  B(zeta)        : det D*, 15 pairs, rank 13, p = 4, one max-det frame (STATUS 1.4, 1.7)
  n=5  circ(-1,-4,4,5,6)/10 : det 781/2000, 25 pairs, rank 25, p = 3, 90 max-det frames (STRATEGY_REVIEW §4)
and a negative control (drop one contact of B(zeta): must not certify).  Prints PASS/FAIL."""
import sys, os, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(REPO, 'src'))
from certify import certify_line
from sidescent import short
from cp4.lattice import B_of_z as Bz, ZETA, DSTAR


def contacts(Y):
    Q, N = short(np.array(Y, float), 2 + 1e-6)
    return [q.tolist() for q, nn in zip(Q, N) if abs(nn - 2) < 1e-9 and next(x for x in q if x) > 0]


def circ(c, s):
    n = len(c); return np.array([[c[(j - i) % n] for j in range(n)] for i in range(n)], float) / s


ok = True
cases = [('n=3 38/27', circ((3, -2, 1), 3), dict(p=2, det=38 / 27)),
         ('n=4 zeta', np.array(Bz(float(ZETA)), float), dict(p=4, det=float(DSTAR), pairs=15, rank=13, nframes=1)),
         ('n=5 circulant', circ((-1, -4, 4, 5, 6), 10), dict(p=3, det=0.3905, pairs=25, rank=25, nframes=90))]
for name, Y, exp in cases:
    C = contacts(Y)
    r = certify_line({'n': len(Y), 'contacts': C, 'Y': Y.tolist()})
    good = r['status'] == 'CERTIFIED' and all(abs(r[k] - v) < 1e-12 if k == 'det' else r[k] == v for k, v in exp.items())
    ok &= good
    print(name, 'PASS' if good else 'FAIL', {k: r.get(k) for k in ('status', 'det', 'p', 'pairs', 'rank', 'facedim', 'nframes')})
Y = np.array(Bz(float(ZETA)), float); C = contacts(Y)
r = certify_line({'n': 4, 'contacts': C[1:], 'Y': Y.tolist()})
good = r['status'] != 'CERTIFIED'; ok &= good
print('negative control (zeta minus one contact)', 'PASS' if good else 'FAIL', r['status'])
print('ALL PASS' if ok else 'SOME FAIL')
