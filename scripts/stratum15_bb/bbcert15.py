"""Stratum 15 core case: certified box branch-and-bound.  Phase 1 (float) builds the tree and a certificate per leaf;
phase 2 (exact, Fractions/ints) re-checks every leaf.  Only phase 2 decides.  [P+C] if phase 2 passes.

Domain (after the symmetries of STRATUM15 §1/§4d): v = (t,a1,a2,a3,b1,b2,b3,p3),
  s=+1: t in [0,1], x=(2-t,t,0,0);  s=-1: t in [-1,0], x=(2+t,t,0,0)      (x1 >= |x2|, via c1->-c1 and swap cols 1,2)
  a=(a1,a2,a3,2-a1-a2-a3), b likewise (>=0), p=(0,0,p3,2-p3), p3 in [0,1]  (swap cols 3,4),  a1+a2 <= b1+b2 (swap X2,X3).
Claim: every v in the domain satisfying ||cX||_1 >= 2 for the 9 vectors of NAMED has |det X| > TH = 486/100.
Leaf certificates:
  'vdet': det multilinear in v => its range over the box is attained at the 256 vertices; all > TH (or all < -TH).
  'vinf': for one c, every coordinate (cX)_k is affine in v; sum_k max_box |(cX)_k| < 2.
  'lp'  : relaxed polyhedron A v <= b (simplex, a-mass<=b-mass, each c: sign-fixed coordinates linear, the others
          replaced by their max over the box).  Given y >= 0 (rational) and rational g:
            infeasible if min_box (A^T y).v - y.b > 0;
            else det(v) >= f(c) + g.(v-c) - R on the box, R = max_vertices |f - f(c) - g.(v-c)| (multilinear),
            and min over the polyhedron of g.v >= min_box (g + A^T y).v - y.b ; prune if the total > TH
            (mirror for det < -TH with -g)."""
import sys, time, itertools, pickle
import numpy as np
from fractions import Fraction as Fr
import highspy
from named15 import NAMED
TH_F = Fr(486, 100); TH = float(TH_F)
CVF = [tuple(Fr(t) for t in c) for c in NAMED.values()]
CV = np.array([[float(t) for t in c] for c in CVF])
VERT = np.array(list(itertools.product([0, 1], repeat=8)), float)
VERT_I = list(itertools.product([0, 1], repeat=8))

def affine_X(s):
    E = np.zeros((4, 4, 8), int); e0 = np.zeros((4, 4), int)
    e0[0, 0] = 2; E[0, 0, 0] = -s; E[0, 1, 0] = 1
    for k in range(3): E[1, k, 1 + k] = 1; E[2, k, 4 + k] = 1
    e0[1, 3] = 2; E[1, 3, 1:4] = -1; e0[2, 3] = 2; E[2, 3, 4:7] = -1
    E[3, 2, 7] = 1; e0[3, 3] = 2; E[3, 3, 7] = -1
    return E, e0
AFF = {s: affine_X(s) for s in (1, -1)}
LINF = {}   # exact: Lc[ci][k] = list of 8 Fractions, l0[ci][k] Fraction
for s in (1, -1):
    E, e0 = AFF[s]
    LINF[s] = ([[[sum(c[i] * int(E[i, k, j]) for i in range(4)) for j in range(8)] for k in range(4)] for c in CVF],
               [[sum(c[i] * int(e0[i, k]) for i in range(4)) for k in range(4)] for c in CVF])
LIN = {s: (np.array([[[float(z) for z in r] for r in M] for M in LINF[s][0]]), np.array([[float(z) for z in r] for r in LINF[s][1]])) for s in (1, -1)}

def X_of(P, s):
    E, e0 = AFF[s]; return np.einsum('ikv,...v->...ik', E, P) + e0
def detX(X):
    x, a, b, p = X[..., 0, :], X[..., 1, :], X[..., 2, :], X[..., 3, :]
    om = lambda r: x[..., 0]*r[..., 1] - x[..., 1]*r[..., 0]
    pi = lambda r: r[..., 2]*p[..., 3] - r[..., 3]*p[..., 2]
    return om(b)*pi(a) - om(a)*pi(b)
def det_exact(v, s):
    E, e0 = AFF[s]
    X = [[sum(int(E[i, k, j]) * v[j] for j in range(8) if E[i, k, j]) + int(e0[i, k]) for k in range(4)] for i in range(4)]
    x, a, b, p = X
    om = lambda r: x[0]*r[1] - x[1]*r[0]
    pi = lambda r: r[2]*p[3] - r[3]*p[2]
    return om(b)*pi(a) - om(a)*pi(b)

BASE = [([0, 1, 1, 1, 0, 0, 0, 0], 2), ([0, 0, 0, 0, 1, 1, 1, 0], 2), ([0, 1, 1, 0, -1, -1, 0, 0], 0)]

def rows_float(lo, hi, s):
    Lc, l0 = LIN[s]; c = (lo + hi) / 2; w = hi - lo
    Lv = np.einsum('ckv,v->ck', Lc, c) + l0; rad = np.einsum('ckv,v->ck', np.abs(Lc), w / 2)
    lo_k, hi_k = Lv - rad, Lv + rad
    A = [np.array(r, float) for r, _ in BASE]; b = [float(q) for _, q in BASE]; tags = ['s0', 's1', 's2']; empty = []
    for ci in range(len(CV)):
        row = np.zeros(8); const = 0.
        for k in range(4):
            if lo_k[ci, k] >= 0: row += Lc[ci, k]; const += l0[ci, k]
            elif hi_k[ci, k] <= 0: row -= Lc[ci, k]; const -= l0[ci, k]
            else: const += max(-lo_k[ci, k], hi_k[ci, k])
        if not row.any(): empty.append((ci, const)); continue
        A.append(-row); b.append(const - 2); tags.append(ci)
    return np.array(A), np.array(b), tags, empty

def rows_exact(lo, hi, s):
    Lc, l0 = LINF[s]; A = {}; empty = {}
    for t, (r, q) in zip(['s0', 's1', 's2'], BASE): A[t] = ([Fr(z) for z in r], Fr(q))
    for ci in range(len(CVF)):
        row = [Fr(0)] * 8; const = Fr(0)
        for k in range(4):
            co = Lc[ci][k]
            vlo = l0[ci][k] + sum(min(co[j] * lo[j], co[j] * hi[j]) for j in range(8))
            vhi = l0[ci][k] + sum(max(co[j] * lo[j], co[j] * hi[j]) for j in range(8))
            if vlo >= 0: row = [r + z for r, z in zip(row, co)]; const += l0[ci][k]
            elif vhi <= 0: row = [r - z for r, z in zip(row, co)]; const -= l0[ci][k]
            else: const += max(-vlo, vhi)
        if not any(row): empty[ci] = const; continue
        A[ci] = ([-z for z in row], const - 2)
    return A, empty

_h = highspy.Highs(); _h.setOptionValue('output_flag', False)
def lp(cost, A, b, lo, hi):
    """min cost.v s.t. A v <= b, lo<=v<=hi. returns (status, fun, y>=0 multipliers of A rows)"""
    inf = highspy.kHighsInf
    m, n = A.shape
    L = highspy.HighsLp(); L.num_col_, L.num_row_ = n, m
    L.col_cost_ = np.asarray(cost, float); L.col_lower_ = lo.astype(float); L.col_upper_ = hi.astype(float)
    L.row_lower_ = np.full(m, -inf); L.row_upper_ = b.astype(float)
    L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    mask = A != 0; L.a_matrix_.start_ = np.concatenate([[0], np.cumsum(mask.sum(1))]).astype(np.int32)
    rr, cc = np.nonzero(mask); L.a_matrix_.index_ = cc.astype(np.int32); L.a_matrix_.value_ = A[rr, cc]
    _h.clearModel(); _h.passModel(L); _h.run()
    st = _h.getModelStatus()
    if st != highspy.HighsModelStatus.kOptimal: return 'inf', None, None
    sol = _h.getSolution(); y = -np.array(sol.row_dual)
    return 'opt', _h.getInfo().objective_function_value, np.maximum(y, 0)

def phase1(A, b, lo, hi):
    """min z s.t. A v - z <= b; returns (z*, y)"""
    m, n = A.shape
    A2 = np.hstack([A, -np.ones((m, 1))])
    st, fun, y = lp(np.r_[np.zeros(n), 1.], A2, b, np.r_[lo, 0.], np.r_[hi, 1e3])
    return fun, y

def test_box(lo, hi, s):
    c = (lo + hi) / 2; w = hi - lo
    P = lo[None] + VERT * w[None]; X = X_of(P, s); D = detX(X)
    if D.min() > TH + 1e-9 or D.max() < -TH - 1e-9: return ('vdet',)
    A, b, tags, empty = rows_float(lo, hi, s)
    for ci, const in empty:
        if const < 2 - 1e-9: return ('vinf', ci)
    fc = float(detX(X_of(c, s))); sg = 1 if fc > 0 else -1
    g = np.zeros(8)
    for j in range(8):
        e = np.zeros(8); e[j] = 0.5
        g[j] = detX(X_of(c + e, s)) - detX(X_of(c - e, s))
    R = np.abs(D - fc - (P - c) @ g).max()
    st, fun, y = lp(sg * g, A, b, lo, hi)
    if st != 'opt':
        z, y1 = phase1(A, b, lo, hi)
        if z is not None and z > 1e-9: return ('lpinf', dict(zip(tags, y1[:len(tags)])))
        return None
    if sg * (fc - g @ c) + fun - R > TH + 1e-7:
        return ('lpdet', sg, g, dict(zip(tags, y)))
    return None

def build(s, tlim):
    lo0 = [Fr(0)] * 8; hi0 = [Fr(1), 2, 2, 2, 2, 2, 2, 1]; hi0 = [Fr(z) for z in hi0]
    if s == -1: lo0[0], hi0[0] = Fr(-1), Fr(0)
    scale = np.array([float(h - l) for l, h in zip(lo0, hi0)])
    stack = [(lo0, hi0)]; leaves = []; n = 0; t0 = time.time()
    while stack:
        lo, hi = stack.pop(); n += 1
        lf, hf = np.array([float(z) for z in lo]), np.array([float(z) for z in hi])
        cert = test_box(lf, hf, s)
        if cert is not None: leaves.append((lo, hi, cert)); continue
        w = (hf - lf) / scale
        if w.max() < 1e-5: print('UNRESOLVED', lf, hf); return None
        j = int(w.argmax()); mid = (lo[j] + hi[j]) / 2
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        stack.append((lo, h2)); stack.append((l3, hi))
        if n % 20000 == 0: print('build', s, n, len(stack), f'{time.time()-t0:.0f}s', flush=True)
        if time.time() - t0 > tlim: print('TIMEOUT'); return None
    print('built', s, 'nodes', n, 'leaves', len(leaves), f'{time.time()-t0:.0f}s', flush=True)
    return leaves

def ratvec(y, den=10**9):
    return {k: Fr(max(0., float(v))).limit_denominator(den) for k, v in y.items()}

def check_leaf(lo, hi, cert, s):
    kind = cert[0]
    if kind == 'vdet':
        D = [det_exact([lo[j] if e[j] == 0 else hi[j] for j in range(8)], s) for e in VERT_I]
        return min(D) > TH_F or max(D) < -TH_F
    if kind == 'vinf':
        ci = cert[1]; Lc, l0 = LINF[s]; tot = Fr(0)
        for k in range(4):
            co = Lc[ci][k]
            vlo = l0[ci][k] + sum(min(co[j] * lo[j], co[j] * hi[j]) for j in range(8))
            vhi = l0[ci][k] + sum(max(co[j] * lo[j], co[j] * hi[j]) for j in range(8))
            tot += max(abs(vlo), abs(vhi))
        return tot < 2
    A, empty = rows_exact(lo, hi, s)
    for ci, const in empty.items():
        if const < 2: return True                   # still a valid prune
    if kind == 'lpinf':
        y = ratvec(cert[1]); comb = [Fr(0)] * 8; rhs = Fr(0)
        for t, yt in y.items():
            if yt == 0 or t not in A: continue
            r, q = A[t]; comb = [cz + yt * rz for cz, rz in zip(comb, r)]; rhs += yt * q
        return sum(min(z * lo[j], z * hi[j]) for j, z in enumerate(comb)) - rhs > 0
    if kind == 'lpdet':
        sg, gf, y = cert[1], cert[2], ratvec(cert[3])
        g = [Fr(float(z)).limit_denominator(10**6) for z in gf]
        c = [(l + h) / 2 for l, h in zip(lo, hi)]
        fc = det_exact(c, s)
        R = Fr(0)
        for e in VERT_I:
            v = [lo[j] if e[j] == 0 else hi[j] for j in range(8)]
            R = max(R, abs(det_exact(v, s) - fc - sum(g[j] * (v[j] - c[j]) for j in range(8))))
        comb = [sg * gj for gj in g]; rhs = Fr(0)
        for t, yt in y.items():
            if yt == 0 or t not in A: continue
            r, q = A[t]; comb = [cz + yt * rz for cz, rz in zip(comb, r)]; rhs += yt * q
        lpmin = sum(min(z * lo[j], z * hi[j]) for j, z in enumerate(comb)) - rhs   # <= min sg*g.v over polyhedron
        return sg * (fc - sum(g[j] * c[j] for j in range(8))) + lpmin - R > TH_F
    return False

if __name__ == '__main__':
    s = int(sys.argv[1]); mode = sys.argv[2]
    if mode == 'build':
        leaves = build(s, float(sys.argv[3]))
        if leaves is not None: pickle.dump(leaves, open(f'cert15_{s}.pkl', 'wb'))
    elif mode == 'check':
        leaves = pickle.load(open(f'cert15_{s}.pkl', 'rb'))
        part, nparts = int(sys.argv[3]), int(sys.argv[4])
        t0 = time.time(); bad = []; cnt = {}
        for i, (lo, hi, cert) in enumerate(leaves):
            if i % nparts != part: continue
            cnt[cert[0]] = cnt.get(cert[0], 0) + 1
            if not check_leaf(lo, hi, cert, s): bad.append(i)
            if i % 20000 == part: print('check', i, len(leaves), len(bad), f'{time.time()-t0:.0f}s', flush=True)
        print('CHECKED s', s, 'part', part, cnt, 'failed', len(bad), bad[:20], f'{time.time()-t0:.0f}s', flush=True)
        pickle.dump(bad, open(f'bad15_{s}_{part}.pkl', 'wb'))

def cover(s):
    """exact: the leaves are exactly the leaves of the bisection tree from the root (same split rule) => they tile it"""
    leaves = pickle.load(open(f'cert15_{s}.pkl', 'rb'))
    keys = {tuple(lo) + tuple(hi) for lo, hi, _ in leaves}
    assert len(keys) == len(leaves)
    lo0 = [Fr(0)] * 8; hi0 = [Fr(z) for z in [1, 2, 2, 2, 2, 2, 2, 1]]
    if s == -1: lo0[0], hi0[0] = Fr(-1), Fr(0)
    scale = [h - l for l, h in zip(lo0, hi0)]
    stack = [(lo0, hi0)]; used = 0
    while stack:
        lo, hi = stack.pop()
        if tuple(lo) + tuple(hi) in keys: used += 1; continue
        w = [(h - l) / sc for l, h, sc in zip(lo, hi, scale)]
        if max(w) < Fr(1, 10**5): return False
        j = w.index(max(w)); mid = (lo[j] + hi[j]) / 2
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        stack.append((lo, h2)); stack.append((l3, hi))
    return used == len(leaves)
if __name__ == '__main__' and sys.argv[2] == 'cover':
    print('COVER s', sys.argv[1], cover(int(sys.argv[1])))
