import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, glob; sys.path.insert(0, '.')
from genbb import *
from chord import P2, knuth
from multiprocessing import Pool
def job(a):
    sid, X, bound, TH, tlim, rule = a
    Sg = np.where(X >= 0, 1, -1); P, V = problem(sid, Sg, bound, TH)
    n = np.abs(np.array(V, float) @ X).sum(1).min()
    return (sid, rule, len(V), TH, 'det/p', abs(np.linalg.det(X))/STRATA[sid]['p'], 'minnorm', n), knuth(P2(P, True, rule), tlim, 3)
if __name__ == '__main__':
    best = None
    for f in glob.glob(_os.path.join(_REPO, 'scripts/mas/heavy_strata/hsX_9_*.npy')):
        X = np.load(f); d = abs(np.linalg.det(X))/4
        if best is None or d < best[0]: best = (d, X, f)
    print('L9 file', best[2], best[0]); X9 = best[1]
    X11, _ = zeta_frame11()
    jobs = [(9, X9, '2', 4*0.81, 60, 'widest'), (9, X9, '2', 4*0.81, 60, 'amb'), (11, X11, '2', 4*0.79, 60, 'widest'), (11, X11, '2', 4*0.79, 60, 'amb')]
    with Pool(4) as pool:
        for name, out in pool.imap(job, jobs): print(name, out, flush=True)
