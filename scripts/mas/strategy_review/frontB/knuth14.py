import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time; sys.path.insert(0, '.')
from genbb import *
from patterns import orbits
from multiprocessing import Pool
def knuth(P, tlim, seed, maxd=600):
    rng = np.random.default_rng(seed); ests = []; t0 = time.time(); scale = P.hi0 - P.lo0; depths = []; st = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0); trunc = 0
    while time.time() - t0 < tlim:
        lo, hi = P.lo0.copy(), P.hi0.copy(); tot = 1.; wgt = 1.; d = 0
        if P.test(lo, hi, st): ests.append(1.); depths.append(0); continue
        while d < maxd:
            w = (hi - lo) / scale; j = w.argmax(); mid = (lo[j] + hi[j]) / 2
            h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
            alive = [bx for bx in [(lo, h2), (l3, hi)] if not P.test(bx[0], bx[1], st)]
            tot += 2 * wgt
            if not alive: break
            wgt *= len(alive); d += 1
            lo, hi = alive[rng.integers(len(alive))]
        else: trunc += 1
        ests.append(tot); depths.append(d)
    e = np.array(ests)
    return dict(probes=len(e), mean=e.mean(), median=float(np.median(e)), max=e.max(), sem=e.std()/np.sqrt(len(e)), depth_mean=float(np.mean(depths)), depth_max=int(max(depths)), trunc=trunc, tests=sum(st[k] for k in ('vdet','vinf','lp')), st=st)
def job(a):
    sid, Sg, bound, TH, tlim, seed, name = a
    P, V = problem(sid, Sg, bound, TH)
    return name, len(V), knuth(P, tlim, seed)
if __name__ == '__main__':
    sid = int(sys.argv[1]); bound = sys.argv[2]; TH = float(sys.argv[3]); tlim = float(sys.argv[4]); npat = int(sys.argv[5])
    jobs = []
    if sid == 14:
        X = np.load(_os.path.join(_REPO, 'scripts/mas/heavy_strata/hsX_14_2_3.npy')); print('L14 rownorms', np.abs(X).sum(1), 'det/5', abs(np.linalg.det(X))/5, 'min entry', np.abs(X).min())
        V = gamma_vectors(14, 2); print('min norm of 36 vecs at L14', np.abs(np.array(V, float) @ X).sum(1).min())
        print(np.round(X, 4))
        Sg = np.where(X >= 0, 1, -1); jobs.append((sid, Sg, bound, TH, tlim, 1, 'L14pattern'))
    reps, ns = orbits(sid); rng = np.random.default_rng(5); idx = rng.permutation(len(reps))[:npat]
    for i in idx: jobs.append((sid, reps[i][0], bound, TH, tlim, 2 + int(i), 'orbit%d(size %d)' % (i, reps[i][1])))
    with Pool(4) as pool:
        for name, nv, out in pool.imap(job, jobs): print(sid, name, 'nvec', nv, out, flush=True)
