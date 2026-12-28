"""All 15 B1 leaves of zeta's own contact set (G6S pickle; B2 verdicts: 8 clear, 2 zeta, 5 eutaxy2).
T = 4(D* - eps): every leaf must close.  T = 4(D* + eps), isolation on: the 2 zeta leaves must not close."""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from load4 import *
from lc import Cover
DS = Fr('0.80822000090353537300824717153'); eps = Fr(1, 10**4)
Ls, R = leaves_from_pickle(ROOT + '/results/stageB_faces_zeta_supporting_ball.pkl', S=zeta_S())
print('zeta_hits', R['zeta_hits'])
for i, L in enumerate(Ls):
    for lab, T in (('below', 4 * (DS - eps)), ('above', 4 * (DS + eps))):
        cv = Cover(L, T, max_boxes=20000); cv.iso = (lab == 'above'); ok = cv.run()
        st = 'closed' if ok else ('ISOLATED' if cv.isolated else 'OPEN')
        print(json.dumps({'leaf': i, 'd': L.d, 'T': lab, 'verdict': st, 'stats': cv.stats,
                          'iso_f_over_4': [[float(b[2][0]) / 4, float(b[2][1]) / 4] for b in cv.iso_boxes]}), flush=True)
