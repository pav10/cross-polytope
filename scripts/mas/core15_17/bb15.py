"""Box B&B for the stratum-15 core case [float prototype; exact replay planned].
params v=(t,a1,a2,a3,b1,b2,b3,p3); x=(2-s*t, t) on t-range of sign s; a4,b4,p4 by mass 2.
det is multilinear in v (on each root box) -> exact range at the 256 vertices; ||cX|| convex -> exact max at vertices."""
import sys, time, itertools
import numpy as np
from milpsub import NAMED
TH = float(sys.argv[1]) if len(sys.argv) > 1 else 4.86
CV = np.array([[float(t) for t in c] for c in NAMED.values()])   # 9 x 4
VERT = np.array(list(itertools.product([0, 1], repeat=8)), float)  # 256 x 8

def frames(P, s):
    """P: (...,8) -> X rows as (...,4,4)"""
    t, a1, a2, a3, b1, b2, b3, p3 = np.moveaxis(P, -1, 0)
    z = np.zeros_like(t)
    x = np.stack([2 - s*t, t, z, z], -1)
    a = np.stack([a1, a2, a3, 2 - a1 - a2 - a3], -1)
    b = np.stack([b1, b2, b3, 2 - b1 - b2 - b3], -1)
    p = np.stack([z, z, p3, 2 - p3], -1)
    return np.stack([x, a, b, p], -2)

def detX(X):
    x, a, b, p = X[..., 0, :], X[..., 1, :], X[..., 2, :], X[..., 3, :]
    om = lambda r: x[..., 0]*r[..., 1] - x[..., 1]*r[..., 0]
    pi = lambda r: r[..., 2]*p[..., 3] - r[..., 3]*p[..., 2]
    return om(b)*pi(a) - om(a)*pi(b)

def process(lo, hi, s):
    """lo,hi: (B,8). returns status array: 0 keep(split), 1 pruned infeasible, 2 pruned det, 3 pruned domain"""
    B = len(lo)
    st = np.zeros(B, int)
    # domain: simplex
    dom = (lo[:, 1] + lo[:, 2] + lo[:, 3] > 2) | (lo[:, 4] + lo[:, 5] + lo[:, 6] > 2) | (lo[:, 1] + lo[:, 2] > hi[:, 4] + hi[:, 5])
    st[dom] = 3
    P = lo[:, None, :] + VERT[None] * (hi - lo)[:, None, :]          # B,256,8
    X = frames(P, s)                                                 # B,256,4,4
    N = np.abs(np.einsum('ci,bvik->bvck', CV, X)).sum(-1)            # B,256,9
    infeas = (N.max(1) < 2 - 1e-12).any(1)
    st[(st == 0) & infeas] = 1
    D = detX(X)
    good = (D.min(1) > TH) | (D.max(1) < -TH)
    st[(st == 0) & good] = 2
    return st, D

def run(s, maxboxes, tlim):
    lo0 = np.array([0, 0, 0, 0, 0, 0, 0, 0.]); hi0 = np.array([1, 2, 2, 2, 2, 2, 2, 1.])
    if s == -1: lo0[0], hi0[0] = -1, 0
    stack = [(lo0[None], hi0[None])]
    cnt = np.zeros(4, int); n = 0; t0 = time.time(); minw = 9; leaves = []
    while stack:
        lo, hi = stack.pop()
        st, D = process(lo, hi, s)
        cnt += np.bincount(st, minlength=4); n += len(lo)
        keep = st == 0
        if keep.any():
            lo, hi = lo[keep], hi[keep]
            w = hi - lo
            j = w.argmax(1)
            minw = min(minw, w.max(1).min())
            if w.max() < 1e-4:
                leaves.append((lo, hi)); continue
            mid = (lo[np.arange(len(lo)), j] + hi[np.arange(len(lo)), j]) / 2
            lo2, hi2 = lo.copy(), hi.copy()
            hi2[np.arange(len(lo)), j] = mid
            lo3 = lo.copy(); lo3[np.arange(len(lo)), j] = mid
            L = np.concatenate([lo2, lo3]); H = np.concatenate([hi2, hi.copy()])
            for k in range(0, len(L), 4096):
                stack.append((L[k:k+4096], H[k:k+4096]))
        if n > maxboxes or time.time() - t0 > tlim:
            print('STOP', n, cnt, len(stack), flush=True); return
        if n % 200000 < len(lo) + 1:
            print(n, cnt, len(stack), f'{time.time()-t0:.0f}s minw {minw:.4g}', flush=True)
    print('DONE s=', s, 'boxes', n, 'counts [split,infeas,det,domain]', cnt, 'unresolved tiny', len(leaves), f'{time.time()-t0:.0f}s', flush=True)

if __name__ == '__main__':
    s = int(sys.argv[2]); run(s, int(float(sys.argv[3])), float(sys.argv[4]))
