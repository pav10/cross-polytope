import sys, time
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from load4 import *
from lc import Cover
DS = Fr('0.80822000090353537300824717153')
eps = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(1, 10**4)
which = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else None
mb = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
Ls, R = leaves_from_pickle(ROOT + '/results/stageB_11/set_00200.pkl')
for i, L in enumerate(Ls):
    if which and i not in which: continue
    for lab, T in (('below', 4 * (DS - eps)), ('above', 4 * (DS + eps))):
        cv = Cover(L, T, max_boxes=mb)
        ok = cv.run()
        print(L.name, 'd', L.d, lab, 'closed' if ok else 'OPEN', cv.stats, flush=True)
