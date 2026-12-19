import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys; sys.path.insert(0,_os.path.join(_REPO, 'scripts/mas/strategy_review/frontB'))
from genbb import *
from chord import P2, knuth
from multiprocessing import Pool
def job(a):
    seed, TH = a
    X11,_ = zeta_frame11(); Sg = np.where(X11>=0,1,-1); P,V = problem(11, Sg, '2', TH)
    o = knuth(P2(P, True, 'widest'), 50, seed); o.pop('st'); return (seed, TH, len(V)), o
if __name__=='__main__':
    with Pool(2) as pool:
        for n,o in pool.imap(job, [(3, 4*0.79), (101, 4*0.79)]): print(n, {k:(float('%.3g'%v) if isinstance(v,float) else v) for k,v in o.items()}, flush=True)
