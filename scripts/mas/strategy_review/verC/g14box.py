"""Knuth estimate of the LP box B&B (the stratum-15 engine, scripts/stratum15_bb/bbgen.py) for 14.R on L14's row-facet pattern. [Num]"""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time, numpy as np
sys.path.insert(0, _os.path.join(_REPO, 'scripts/stratum15_bb'))
import g14
from bbgen import Problem
P = Problem(g14.E, g14.e0, g14.CV, g14.A0, g14.b0, g14.lo0, g14.hi0, g14.TH)
rng = np.random.default_rng(int(__import__('os').environ.get('SEED','1'))); t0 = time.time(); K = int(sys.argv[1]); TL = float(sys.argv[2]); ests = []; nt = 0
scale = P.hi0 - P.lo0
for p in range(K):
    if time.time() - t0 > TL: break
    lo, hi = P.lo0.copy(), P.hi0.copy(); tot = 1.; wgt = 1.; d = 0; st = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0)
    while d < 300:
        w = (hi - lo) / scale; j = w.argmax(); mid = (lo[j] + hi[j]) / 2
        h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
        alive = [bx for bx in [(lo, h2), (l3, hi)] if not P.test(bx[0], bx[1], st)]; nt += 2
        tot += 2 * wgt
        if not alive: break
        wgt *= len(alive); d += 1
        lo, hi = alive[rng.integers(len(alive))]
    ests.append(tot); print(f'probe {p}: depth {d} est {tot:.3g}  [{nt} tests, {time.time()-t0:.0f}s]', flush=True)
e = np.array(ests); print('BOX-LP Knuth, 14.R on L14 pattern, TH 0.81: mean %.3g +- %.2g, median %.3g, max %.3g, probes %d, rate %.0f tests/s' % (e.mean(), e.std() / np.sqrt(len(e)), np.median(e), e.max(), len(e), nt / (time.time() - t0)))
