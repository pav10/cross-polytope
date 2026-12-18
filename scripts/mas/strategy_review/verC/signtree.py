"""Sign-branching tree for the stratum-15 core case (9 vectors, 8 parameters), Knuth probes.  [Num]
LP tree: branch on the sign of one coordinate (cX)_k; LP feasibility + LP sign determination at every node.
SOS: order-2 Lasserre lower bound of |det| over the node polytope; along each probe path, bisect for the first node
that SOS closes at TH (monotone along a path).  Unbiased Knuth-type estimates of both tree sizes."""
import sys, time
import numpy as np
import c15
from c15 import bb, sos_bound, TH, ROOT
import os
s = int(os.environ.get('SGN', '-1')); K = int(os.environ.get('K', '0')); TLIM = float(os.environ.get('TLIM', '100')); seed = int(os.environ.get('SEED', '0'))
Lc, l0 = bb.LIN[s]; lo0, hi0 = ROOT[s]
NLP = [0]; NSDP = [0]
def lpmin(cost, A, b):
    NLP[0] += 1
    st, fun, y = bb.lp(cost, A, b, lo0, hi0); return None if st != 'opt' else fun
def poly(sig, U):
    return c15.cell_polytope(sig, s, U)
def root_U():
    rad = np.einsum('ckv,v->ck', np.abs(Lc), (hi0 - lo0) / 2); mid = np.einsum('ckv,v->ck', Lc, (hi0 + lo0) / 2) + l0
    return np.maximum(np.abs(mid - rad), np.abs(mid + rad))
def determine(sig, U):
    """returns (sig, U) tightened, or None if LP-infeasible"""
    sig = sig.copy(); U = U.copy()
    for rnd in range(3):
        A, b = poly(sig, U)
        if lpmin(np.zeros(8), A, b) is None: return None
        ch = False
        for ci in range(9):
            for k in range(4):
                if sig[ci, k] != 0: continue
                mn = lpmin(Lc[ci, k], A, b); mx = lpmin(-Lc[ci, k], A, b)
                if mn is None or mx is None: return None
                mn += l0[ci, k]; mx = -mx + l0[ci, k]
                if mn >= -1e-9: sig[ci, k] = 1; ch = True
                elif mx <= 1e-9: sig[ci, k] = -1; ch = True
                else:
                    u = max(-mn, mx)
                    if u < U[ci, k] - 1e-7: U[ci, k] = u; ch = True
        if not ch: break
    A, b = poly(sig, U)
    if lpmin(np.zeros(8), A, b) is None: return None
    return sig, U
def choose(sig, U):
    free = (sig == 0); nf = free.sum(1)
    cand = [ci for ci in range(9) if nf[ci] > 0]
    ci = min(cand, key=lambda c: (nf[c], -(U[c] * free[c]).sum()))
    k = int(np.argmax(np.where(free[ci], U[ci], -1)))
    return ci, k
def bbox(A, b):
    lo = np.array([lpmin(np.eye(8)[j], A, b) for j in range(8)]); hi = -np.array([lpmin(-np.eye(8)[j], A, b) for j in range(8)])
    return lo, np.maximum(hi, lo + 1e-6)
def feas_point(A, b):
    # analytic-centre-ish: maximise the minimum slack
    m = len(b); A2 = np.hstack([A, np.ones((m, 1))]); 
    st, fun, y = bb.lp(np.r_[np.zeros(8), -1.], A2, b, np.r_[lo0, 0.], np.r_[hi0, 10.])
    sol = bb._h.getSolution(); return np.array(sol.col_value)[:8]
def sos_node(sig, U, sg):
    A, b = poly(sig, U); lo, hi = bbox(A, b); NSDP[0] += 1
    st, val = sos_bound(lo, hi, A, b, s, sg, d=2)
    if 'Infeasible' in st: return np.inf
    return val
rng = np.random.default_rng(seed); t0 = time.time()
SAVE = []
r = determine(np.zeros((9, 4)), root_U())
print('root: free coords', int((r[0] == 0).sum()), 'of 36', flush=True)
est_lp = []; est_cells = []; est_sos = []; est_open = []; depths = []; dstar = []; leafvals = []; rootval = None
for p in range(K):
    if time.time() - t0 > TLIM: break
    sig, U = r; path = [(sig, U)]; w = [1.0]
    while (sig == 0).any():
        ci, k = choose(sig, U); kids = []
        for sgn in (1, -1):
            s2 = sig.copy(); s2[ci, k] = sgn; d = determine(s2, U)
            if d is not None: kids.append(d)
        if not kids: break
        sig, U = kids[rng.integers(len(kids))]; path.append((sig, U)); w.append(w[-1] * len(kids))
    w = np.array(w); D = len(path) - 1; full = not (sig == 0).any()
    est_lp.append(w.sum()); est_cells.append(w[-1] if full else 0.0); depths.append(D)
    A, b = poly(sig, U); v = feas_point(A, b); sg = 1 if bb.detX(bb.X_of(v, s)) > 0 else -1
    vals = {}
    def closed(d):
        if d not in vals: vals[d] = sos_node(path[d][0], path[d][1], sg)
        return vals[d] > TH + 1e-5
    if not closed(D):
        est_sos.append(w.sum()); est_open.append(w[-1]); dstar.append(-1); leafvals.append(vals[D])
    else:
        a, c = 0, D                       # invariant: closed(c) true; find the first closed depth
        if closed(0): c = 0
        else:
            while c - a > 1:
                m = (a + c) // 2
                if closed(m): c = m
                else: a = m
        est_sos.append(w[:c + 1].sum()); est_open.append(0.0); dstar.append(c); leafvals.append(vals[D])
    if rootval is None and 0 in vals: rootval = vals[0]
    SAVE.append((path, w, sg, dict(vals)))
    print(f'probe {p}: depth {D} w_leaf {w[-1]:.0f} lp-tree-est {w.sum():.0f} sg {sg:+d} leaf SOS {vals[D]:.4f} first closed depth {dstar[-1]} '
          f'sos-est {est_sos[-1]:.0f}  [{NLP[0]} LPs, {NSDP[0]} SDPs, {time.time()-t0:.0f}s]', flush=True)
if K > 0:
    import pickle; pickle.dump(SAVE, open(f'probes_{s}_{seed}.pkl', 'wb'))
    n = len(est_lp); f = lambda x: (np.mean(x), np.std(x) / np.sqrt(len(x)))
    print('SUMMARY s', s, 'probes', n, 'root SOS-2 bound', rootval)
    print(' LP sign tree nodes: mean %.3g +- %.2g' % f(est_lp), '; feasible full sign cells: mean %.3g +- %.2g' % f(est_cells), '; mean depth', np.mean(depths))
    print(' SOS-2 sign tree nodes: mean %.3g +- %.2g' % f(est_sos), '; open (unclosed) full cells: mean %.3g +- %.2g' % f(est_open))
    print(' fraction of sampled leaf cells closed by SOS-2 (unweighted):', np.mean(np.array(dstar) >= 0), ' first-closed depths:', sorted(dstar))
    print(' leaf SOS values (min, median):', np.min(leafvals), np.median(leafvals), ' time', time.time() - t0, 'LPs', NLP[0], 'SDPs', NSDP[0])
