"""LP-strengthened box B&B for the stratum-15 core case [float prototype].
v = (t,a1,a2,a3,b1,b2,b3,p3) linear param; root s=+1: t in [0,1], x=(2-t,t); s=-1: t in [-1,0], x=(2+t,t).
Prune a box if: LP(box, simplex, alpha<=beta, relaxed constraints) infeasible, or det > TH on its feasible part
(det >= f(c)+g.(v-c)-R with R = max_vertices |f - tangent| (multilinear => exact), LP min of g.v)."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, time, itertools, json
import numpy as np
sys.path.insert(0, _os.path.join(_ROOT, 'src'))
from cp4.lp import solve
from milpsub import NAMED
TH = 4.86
CV = np.array([[float(t) for t in c] for c in NAMED.values()])
VERT = np.array(list(itertools.product([0, 1], repeat=8)), float)

def affine_X(s):
    """X entries as affine maps: E (4,4,8), e0 (4,4) with X = E.v + e0"""
    E = np.zeros((4, 4, 8)); e0 = np.zeros((4, 4))
    e0[0, 0] = 2; E[0, 0, 0] = -s; E[0, 1, 0] = 1
    for k in range(3): E[1, k, 1 + k] = 1; E[2, k, 4 + k] = 1
    e0[1, 3] = 2; E[1, 3, 1:4] = -1; e0[2, 3] = 2; E[2, 3, 4:7] = -1
    E[3, 2, 7] = 1; e0[3, 3] = 2; E[3, 3, 7] = -1
    return E, e0
AFF = {s: affine_X(s) for s in (1, -1)}
# constraint forms L_{c,k}(v) = (cX)_k = Lc[c,k].v + l0[c,k]
LIN = {}
for s in (1, -1):
    E, e0 = AFF[s]
    LIN[s] = (np.einsum('ci,ikv->ckv', CV, E), np.einsum('ci,ik->ck', CV, e0))

def X_of(P, s):
    E, e0 = AFF[s]; return np.einsum('ikv,...v->...ik', E, P) + e0
def detX(X):
    x, a, b, p = X[..., 0, :], X[..., 1, :], X[..., 2, :], X[..., 3, :]
    om = lambda r: x[..., 0]*r[..., 1] - x[..., 1]*r[..., 0]
    pi = lambda r: r[..., 2]*p[..., 3] - r[..., 3]*p[..., 2]
    return om(b)*pi(a) - om(a)*pi(b)

def grad(c, s, h=1e-6):
    # det multilinear: exact central difference (degree 1 in each var)
    g = np.zeros(8)
    for j in range(8):
        e = np.zeros(8); e[j] = 0.5
        g[j] = (detX(X_of(c + e, s)) - detX(X_of(c - e, s)))
    return g

BASE_A = [np.array([0, 1, 1, 1, 0, 0, 0, 0.]), np.array([0, 0, 0, 0, 1, 1, 1, 0.]), np.array([0, 1, 1, 0, -1, -1, 0, 0.])]
BASE_b = [2, 2, 0]

def test_box(lo, hi, s, stats):
    c = (lo + hi) / 2; w = hi - lo
    P = lo[None] + VERT * w[None]
    X = X_of(P, s); D = detX(X)
    if D.min() > TH or D.max() < -TH:
        stats['vdet'] += 1; return True
    Lc, l0 = LIN[s]
    Lv = np.einsum('ckv,v->ck', Lc, c) + l0
    rad = np.einsum('ckv,v->ck', np.abs(Lc), w / 2)
    lo_k, hi_k = Lv - rad, Lv + rad
    A = list(BASE_A); b = list(BASE_b)
    for ci in range(len(CV)):
        row = np.zeros(8); const = 0.
        for k in range(4):
            if lo_k[ci, k] >= 0: row += Lc[ci, k]; const += l0[ci, k]
            elif hi_k[ci, k] <= 0: row -= Lc[ci, k]; const -= l0[ci, k]
            else: const += max(-lo_k[ci, k], hi_k[ci, k])
        if not row.any():
            if const < 2 - 1e-12: stats['vinf'] += 1; return True
            continue
        A.append(-row); b.append(const - 2)      # row.v + const >= 2
    A = np.array(A); b = np.array(b)
    bounds = list(zip(lo, hi))
    fc = detX(X_of(c, s)); g = grad(c, s)
    R = np.abs(D - fc - (P - c) @ g).max()
    dirs = [1] if fc > 0 else [-1]
    ok, xv, fun = solve(g * dirs[0], A_ub=A, b_ub=b, bounds=bounds)
    stats['lp'] += 1
    if not ok:
        stats['lpinf'] += 1; return True
    val = dirs[0] * (fc - g @ c) + fun          # min of dirs*tangent
    if val - R > TH:
        stats['lpdet'] += 1; return True
    return False

def run(s, lo0, hi0, tlim, minw=1e-5):
    stack = [(lo0.copy(), hi0.copy())]; n = 0; t0 = time.time()
    stats = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0); bad = []
    scale = hi0 - lo0
    while stack:
        lo, hi = stack.pop(); n += 1
        if test_box(lo, hi, s, stats): continue
        w = (hi - lo) / scale
        if w.max() < minw: bad.append((lo, hi)); continue
        j = w.argmax(); mid = (lo[j] + hi[j]) / 2
        h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
        stack.append((lo, h2)); stack.append((l3, hi))
        if n % 20000 == 0: print(n, len(stack), stats, f'{time.time()-t0:.0f}s', flush=True)
        if time.time() - t0 > tlim: print('TIMEOUT', n, len(stack), stats); return n, stack, bad
    print('DONE s', s, 'nodes', n, stats, 'unresolved', len(bad), f'{time.time()-t0:.0f}s', flush=True)
    return n, stack, bad

if __name__ == '__main__':
    s = int(sys.argv[1]); TH = float(sys.argv[2]); tl = float(sys.argv[3])
    lo0 = np.array([0, 0, 0, 0, 0, 0, 0, 0.]); hi0 = np.array([1, 2, 2, 2, 2, 2, 2, 1.])
    if s == -1: lo0[0], hi0[0] = -1, 0
    if len(sys.argv) > 4: lo0, hi0 = [np.array(z, float) for z in json.loads(sys.argv[4])]
    run(s, lo0, hi0, tl)
