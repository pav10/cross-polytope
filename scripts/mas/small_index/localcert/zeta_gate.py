"""Soundness gate on zeta's leaves (set 200 of stratum 11, leaves 4 and 6, dim 3):
T = 4(D* - eps) must close; T = 4(D* + eps) must not close: with the isolation test on, every remaining box is an
'iso' box (at most one critical point) and contains the numerical zeta critical point."""
import sys, time
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, '.')
from load4 import *
from lc import Cover, to_fq
from scipy.optimize import minimize
DS = Fr('0.80822000090353537300824717153')
eps = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(1, 10**4)
Ls, R = leaves_from_pickle(ROOT + '/results/stageB_11/set_00200.pkl')
for i in (4, 6):
    L = Ls[i]
    cv = Cover(L, 4 * (DS - eps), max_boxes=20000); ok = cv.run()
    print(L.name, 'T=4(D*-eps)', 'closed' if ok else 'OPEN', cv.stats, flush=True)
    cv = Cover(L, 4 * (DS + eps), max_boxes=20000); cv.iso = True; ok = cv.run()
    print(L.name, 'T=4(D*+eps)', 'closed' if ok else ('ISOLATED' if cv.isolated else 'OPEN'), cv.stats, flush=True)
    for lo, hi, fr_ in cv.iso_boxes:
        print('   unique-critical-point box', [(float(a), float(b)) for a, b in zip(lo, hi)], 'f range',
              (float(fr_[0]) / 4, float(fr_[1]) / 4), 'x 4', flush=True)
    # numerical zeta critical point: Newton on grad f from the centre of the first iso box
    import numpy as np
    def num(t):
        tq = [to_fq(Fr(x).limit_denominator(10**15)) for x in t]
        g = np.array([float(L.f.derivative(k)(*tq)) for k in range(L.d)])
        H = np.array([[float(L.f.derivative(k).derivative(l)(*tq)) for l in range(L.d)] for k in range(L.d)])
        return g, H, float(L.f(*tq))
    boxes = [b[:2] for b in cv.iso_boxes] + cv.open_boxes
    if boxes:
        lo, hi = boxes[0]
        t = np.array([float((a + b) / 2) for a, b in zip(lo, hi)])
        for _ in range(30):
            g, H, fv = num(t); t = t - np.linalg.solve(H, g)
        g, H, fv = num(t)
        cont = [all(float(a) <= x <= float(b) for x, a, b in zip(t, lo, hi)) for lo, hi in boxes]
        print('   numerical critical point t =', t, 'f/4 =', fv / 4, '|grad| =', np.abs(g).max(),
              '; iso/open boxes:', len(boxes), 'containing it:', sum(cont), flush=True)
