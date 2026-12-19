import sys, time; sys.path.insert(0, '.')
from genbb import *
def run(P, tlim, skip=None, minw=1e-5):
    stack = [(P.lo0.copy(), P.hi0.copy())]; n = 0; t0 = time.time(); st = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0, skip=0)
    scale = P.hi0 - P.lo0; bad = 0; done_vol = 0.0; hist = {}
    while stack:
        lo, hi = stack.pop(); n += 1
        if skip is not None and skip(lo, hi): st['skip'] += 1; done_vol += np.prod((hi-lo)/scale); continue
        if P.test(lo, hi, st):
            done_vol += np.prod((hi-lo)/scale); d = int(round(-np.log2(np.prod((hi-lo)/scale)))); hist[d] = hist.get(d, 0) + 1; continue
        w = (hi - lo) / scale
        if w.max() < minw: bad += 1; continue
        j = w.argmax(); mid = (lo[j] + hi[j]) / 2
        h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
        stack.append((lo, h2)); stack.append((l3, hi))
        if time.time() - t0 > tlim: return dict(done=False, nodes=n, stack=len(stack), st=st, t=time.time()-t0, vol=done_vol, est_nodes=n/max(done_vol,1e-300), hist=sorted(hist.items()))
    return dict(done=True, nodes=n, bad=bad, st=st, t=time.time()-t0, hist=sorted(hist.items()))
if __name__ == '__main__':
    rho = float(sys.argv[1]); r = float(sys.argv[2]); delta = float(sys.argv[3]); tlim = float(sys.argv[4]); bound = sys.argv[5] if len(sys.argv) > 5 else '2'
    X, M = zeta_frame11(); Sig = np.sign(X); v0 = np.abs(X[:, :3]).ravel()
    lo = np.maximum(v0 - rho, 0); hi = v0 + rho
    P, V = problem(11, Sig, bound, 4*DSTAR*(1 - delta), lo, hi)
    assert abs(P.det(v0[None])[0]) - 4*DSTAR < 1e-9
    skip = (lambda l, h: np.all(l >= v0 - r) and np.all(h <= v0 + r)) if r > 0 else None
    print('rho', rho, 'r', r, 'delta', delta, 'nvec', len(V), run(P, tlim, skip), flush=True)
