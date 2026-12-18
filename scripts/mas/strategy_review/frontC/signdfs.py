"""Full DFS of the sign-branching tree (stratum 15 core) with order-2 SOS bounds at every node.  [Num]"""
import os, sys, time, pickle
import numpy as np
os.environ['K'] = '0'
import signtree as T
from c15 import bb, sos_bound, TH
TH = float(os.environ.get('TH', TH)); CAP = int(os.environ.get('CAP', '60'))
s = T.s; TLIM = float(os.environ.get('TLIM', '300')); INTERNAL = int(os.environ.get('INTERNAL', '1'))
t0 = time.time(); st = dict(nodes=0, lp_dead=0, sos_internal=0, sos_leaf=0, open_leaf=0, full_cells=0, split_sdps=0, unresolved=0)
cells = []
def sos_poly(A, b, sg):
    lo, hi = T.bbox(A, b); T.NSDP[0] += 1
    stt, val = sos_bound(lo, hi, A, b, s, sg, d=2)
    return (np.inf if 'Infeasible' in stt else val), lo, hi
def subdivide(A, b, sg, cap=60):
    """box bisection inside one sign cell, SOS-2 at each sub-box; returns number of SDPs or None if cap reached"""
    lo, hi = T.bbox(A, b); stack = [(lo, hi)]; n = 0
    while stack:
        lo, hi = stack.pop(); 
        j = int(np.argmax(hi - lo)); mid = (lo[j] + hi[j]) / 2
        for (l2, h2) in ((lo, np.where(np.arange(8) == j, mid, hi)), (np.where(np.arange(8) == j, mid, lo), hi)):
            A2 = np.vstack([A, np.eye(8), -np.eye(8)]); b2 = np.r_[b, h2, -l2]
            if T.lpmin(np.zeros(8), A2, b2) is None: continue
            n += 1; T.NSDP[0] += 1
            stt, val = sos_bound(l2, h2, A2, b2, s, sg, d=2)
            if 'Infeasible' in stt or val > TH + 1e-5: continue
            if n >= cap: return None
            stack.append((l2, h2))
    return n
def rec(sig, U, depth):
    if time.time() - t0 > TLIM: st['unresolved'] += 1; return
    st['nodes'] += 1
    d = T.determine(sig, U)
    if d is None: st['lp_dead'] += 1; return
    sig, U = d; A, b = T.poly(sig, U)
    full = not (sig == 0).any()
    v = T.feas_point(A, b); sg = 1 if bb.detX(bb.X_of(v, s)) > 0 else -1
    if full or INTERNAL:
        val, lo, hi = sos_poly(A, b, sg)
        if val > TH + 1e-5:
            st['sos_leaf' if full else 'sos_internal'] += 1
            if full: st['full_cells'] += 1; cells.append((sig, val, sg, 'closed'))
            return
    if full:
        st['full_cells'] += 1; st['open_leaf'] += 1
        n = subdivide(A, b, sg, CAP); st['split_sdps'] += (n or 0)
        cells.append((sig, val, sg, f'open: closed by {n} sub-box SDPs' if n else 'open: NOT closed within cap'))
        print(f'  open full cell at depth {depth}: SOS-2 {val:.4f}, subdivision SDPs: {n}', flush=True)
        return
    ci, k = T.choose(sig, U)
    for sgn in (1, -1):
        s2 = sig.copy(); s2[ci, k] = sgn; rec(s2, U, depth + 1)
rec(np.zeros((9, 4)), T.root_U(), 0)
print('RESULT s', s, 'internal SOS', INTERNAL, st, 'LPs', T.NLP[0], 'SDPs', T.NSDP[0], f'{time.time()-t0:.0f}s')
for sig, val, sg, tag in cells: print('  cell: SOS-2 bound %.4f sign %+d %s' % (val, sg, tag))
