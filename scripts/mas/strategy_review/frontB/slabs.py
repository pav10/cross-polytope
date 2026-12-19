import sys, time; sys.path.insert(0, '.')
from genbb import *
from funnel import run
from multiprocessing import Pool
r = float(sys.argv[1]); cap = float(sys.argv[2]); sel = sys.argv[3] if len(sys.argv) > 3 else 'all'
X, M = zeta_frame11(); Sig = np.sign(X); v0 = np.abs(X[:, :3]).ravel()
def one(js):
    j, s = js
    lo = v0 - 2*r; hi = v0 + 2*r
    lo[:j] = v0[:j] - r; hi[:j] = v0[:j] + r
    if s > 0: lo[j] = v0[j] + r
    else: hi[j] = v0[j] - r
    P, V = problem(11, Sig, '2', 4*DSTAR*(1 - 1e-9), np.maximum(lo, 0), hi)
    out = run(P, cap)
    return j, s, out['done'], out['nodes'], out.get('vol', 1.0), out['st']
if __name__ == '__main__':
    jobs = [(j, s) for j in range(12) for s in (1, -1)]
    if sel != 'all': jobs = jobs[::int(sel)]
    tot = 0; nd = 0
    with Pool(4) as pool:
        for j, s, d, n, vol, st in pool.imap(one, jobs):
            print(j, s, 'done' if d else 'CAP vol=%.3g' % vol, n, st, flush=True); tot += n; nd += d
    print('r', r, 'slabs', len(jobs), 'completed', nd, 'total nodes', tot)
