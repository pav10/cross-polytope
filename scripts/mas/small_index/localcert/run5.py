"""n = 5 scaling test: sub-leaves of the circulant leaf (frame + random subsets of the non-frame contacts), dim d.
Threshold T = p * 781/2000 (the circulant's own |det X|).  Usage: run5.py DIMS PER_DIM SECONDS SEED"""
import sys, time, random, json
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from build5 import circulant_data, make_leaf
from lc import Cover
dims = [int(x) for x in sys.argv[1].split(',')]
per, secs, seed = int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
n, p, X, C, V, fr = circulant_data()
nonf = [i for i in range(len(V)) if i not in fr]
T = Fr(781 * p, 2000)
rng = random.Random(seed)
for d in dims:
    for j in range(per):
        keep = sorted(rng.sample(nonf, 20 - d))
        L = make_leaf(n, p, X, C, V, fr, keep, f'circ5_d{d}_{j}')
        cv = Cover(L, T, max_boxes=10**7, time_limit=secs)
        ok = cv.run()
        print(json.dumps({'leaf': L.name, 'd': L.d, 'keep': keep, 'closed': ok, 'stats': cv.stats, 'trace': cv.trace}), flush=True)
