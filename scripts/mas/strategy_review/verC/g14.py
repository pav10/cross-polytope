"""Stratum 14, Conjecture 14.R pilot (12 parameters on one row-facet pattern, 14 vectors).  [Num]
mode 'cell': order-2 SOS on the full sign cell of L14 (known answer 5*0.86885753 = 4.34429).
mode 'knuth K TLIM': LP-only sign tree (Knuth): nodes and feasible full sign cells for L14's row-facet pattern.
mode 'patterns': number of row-facet patterns up to ambient x frame symmetry."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time, itertools
sys.path.insert(0, _os.path.join(_REPO, 'scripts/stratum15_bb'))
import numpy as np
from fractions import Fraction as Fr
import bbcert15 as bb          # only for its HiGHS wrapper bb.lp
from sos import Mom, solve, multilinear_coeffs
X14 = np.array([[float(Fr(v)) for v in r] for r in [['-37/200','-63/200','-63/200','-237/200'],['13/100','-263/200','111/200','0'],['389/200','-11/200','0','0'],['89/200','-11/200','-137/100','13/100']]])
CV = np.array([(1,1,2,2),(2,2,-1,-1),(1,1,-3,2),(1,1,2,-3),(2,-3,-1,-1),(3,-2,1,1),
               (3,-2,-4,1),(1,-4,2,-3),(2,-3,-1,4),(4,-1,-2,3),(3,-2,1,-4),(4,-1,3,-2),(2,-3,4,-1),(1,-4,-3,2)], float) / 5
TH = 5 * 0.81; nv = 12; C = len(CV)
TAU = np.where(X14 >= 0, 1.0, -1.0)
E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4))
for r in range(4):
    for k in range(3): E[r, k, 3*r + k] = TAU[r, k]
    E[r, 3, 3*r:3*r+3] = -TAU[r, 3]; e0[r, 3] = 2 * TAU[r, 3]
A0 = np.zeros((4, nv)); b0 = np.full(4, 2.0)
for r in range(4): A0[r, 3*r:3*r+3] = 1
lo0 = np.zeros(nv); hi0 = np.full(nv, 2.0)
Lc = np.einsum('ci,ikv->ckv', CV, E); l0 = np.einsum('ci,ik->ck', CV, e0)
Xof = lambda P: np.einsum('ikv,...v->...ik', E, P) + e0
det = lambda P: np.linalg.det(Xof(P))
VST = np.abs(X14)[:, :3].ravel()
NLP = [0]
def lpmin(cost, A, b):
    NLP[0] += 1; st, fun, y = bb.lp(cost, A, b, lo0, hi0); return None if st != 'opt' else fun
def poly(sig, U):
    A = [r for r in A0]; b = list(b0)
    for ci in range(C):
        row = np.zeros(nv); const = 0.
        for k in range(4):
            sg = sig[ci, k]
            if sg != 0: row += sg * Lc[ci, k]; const += sg * l0[ci, k]; A.append(-sg * Lc[ci, k]); b.append(sg * l0[ci, k])
            else: const += U[ci, k]
        A.append(-row); b.append(const - 2)
    return np.array(A), np.array(b)
def root_U():
    rad = np.einsum('ckv,v->ck', np.abs(Lc), (hi0 - lo0) / 2); mid = np.einsum('ckv,v->ck', Lc, (hi0 + lo0) / 2) + l0
    return np.maximum(np.abs(mid - rad), np.abs(mid + rad))
def determine(sig, U, rounds=2):
    sig = sig.copy(); U = U.copy()
    for rnd in range(rounds):
        A, b = poly(sig, U)
        if lpmin(np.zeros(nv), A, b) is None: return None
        ch = False
        for ci in range(C):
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
    if lpmin(np.zeros(nv), A, b) is None: return None
    return sig, U
def choose(sig, U):
    free = (sig == 0); nf = free.sum(1); cand = [ci for ci in range(C) if nf[ci] > 0]
    ci = min(cand, key=lambda c: (nf[c], -(U[c] * free[c]).sum())); return ci, int(np.argmax(np.where(free[ci], U[ci], -1)))
def bbox(A, b):
    I = np.eye(nv); lo = np.array([lpmin(I[j], A, b) for j in range(nv)]); hi = -np.array([lpmin(-I[j], A, b) for j in range(nv)])
    return lo, np.maximum(hi, lo + 1e-6)
def sos_bound(lo, hi, A, b, sg, tol=1e-7):
    M = Mom(nv, 2); c = (lo + hi) / 2; W = (hi - lo) / 2
    f = multilinear_coeffs(M, lambda U: sg * det(c[None] + U * W[None]))
    lins = []
    for j in range(nv):
        e = np.zeros(nv); e[j] = 1; lins += [M.lin(1, -e), M.lin(1, e)]
    for i in range(len(b)):
        g0 = b[i] - A[i] @ c; g = -(A[i] * W); sc = max(abs(g0), np.abs(g).max(), 1e-12)
        if np.abs(g).max() < 1e-12: continue
        lins.append(M.lin(g0 / sc, g / sc))
    psd = [(g, 1) for g in lins] + [({0: 1.0, 2 * int(M.pw[j]): -1.0}, 1) for j in range(nv)]
    st, val, y = solve(M, f, psd=psd, tol=tol); return st, val, len(psd)
if __name__ == '__main__':
    mode = sys.argv[1]
    X = Xof(VST); assert np.allclose(X, X14)
    nr = np.abs(CV @ X14).sum(1); print('L14: |det|/5 =', abs(np.linalg.det(X14)) / 5, ' norms of the 14 vectors:', np.round(nr, 6).tolist(), ' row norms', np.abs(X14).sum(1).tolist())
    if mode == 'cell':
        Lv = np.round(np.einsum('ckv,v->ck', Lc, VST) + l0, 12); sig0 = np.sign(Lv); print('zero coordinates at L14:', int((sig0 == 0).sum()))
        sgd = 1 if np.linalg.det(X14) > 0 else -1
        for fill in (1,):
            sig = np.where(sig0 == 0, fill, sig0); A, b = poly(sig, np.zeros((C, 4)))
            assert (A @ VST <= b + 1e-9).all()
            lo, hi = bbox(A, b); t = time.time(); st, val, nb = sos_bound(lo, hi, A, b, sgd)
            print(f'L14 full sign cell (zeros->{fill:+d}): {st}  SOS-2 min|det X| >= {val:.6f}  i.e. det Lambda >= {val/5:.6f}   (L14: {abs(np.linalg.det(X14))/5:.6f}, 14.R value 0.868858; TH 0.81)   {nb} localizing blocks, {time.time()-t:.0f}s', flush=True)
    if mode == 'knuth':
        K = int(sys.argv[2]); TLIM = float(sys.argv[3]); rng = np.random.default_rng(int(__import__('os').environ.get('SEED','0'))); t0 = time.time()
        r = determine(np.zeros((C, 4)), root_U()); print('root free coords', int((r[0] == 0).sum()), 'of', 4 * C, flush=True)
        en = []; ec = []; dp = []
        for p in range(K):
            if time.time() - t0 > TLIM: break
            sig, U = r; w = [1.0]
            while (sig == 0).any():
                ci, k = choose(sig, U); kids = []
                for sgn in (1, -1):
                    s2 = sig.copy(); s2[ci, k] = sgn; d = determine(s2, U)
                    if d is not None: kids.append(d)
                if not kids: break
                sig, U = kids[rng.integers(len(kids))]; w.append(w[-1] * len(kids))
            full = not (sig == 0).any(); en.append(sum(w) * 2 - 1); ec.append(w[-1] if full else 0.0); dp.append(len(w) - 1)
            print(f'probe {p}: depth {dp[-1]} full {full} w_leaf {w[-1]:.0f} tree-est {en[-1]:.0f}  [{NLP[0]} LPs {time.time()-t0:.0f}s]', flush=True)
        f = lambda x: (np.mean(x), np.std(x) / np.sqrt(len(x)), np.median(x), np.max(x))
        print('KNUTH LP sign tree (L14 row pattern): nodes mean %.3g +- %.2g median %.3g max %.3g' % f(en), '; feasible full cells mean %.3g +- %.2g median %.3g max %.3g' % f(ec), '; depth', np.mean(dp), 'probes', len(en))
    if mode == 'patterns':
        # frame symmetries: signed permutations P of frame coordinates with Gamma P = Gamma, Gamma = Z^4 + Z(1,1,2,2)/5
        g = np.array([1, 1, 2, 2]); stab = []
        for perm in itertools.permutations(range(4)):
            for sg in itertools.product([1, -1], repeat=4):
                h = np.array([sg[i] * g[perm[i]] for i in range(4)])        # image of g
                if any(((h - k * g) % 5 == 0).all() for k in range(1, 5)): stab.append((perm, sg))
        print('frame stabiliser of Gamma_14 (signed perms):', len(stab))
        codes = np.arange(65536); bits = ((codes[:, None] >> np.arange(16)[None, :]) & 1).reshape(-1, 4, 4)   # bit=1 <-> negative sign, [row, col]
        best = np.full(65536, 1 << 20); pw = (1 << np.arange(16)).reshape(4, 4)
        for rp, rs in stab:
            rb = bits[:, list(rp), :] ^ (np.array(rs)[None, :, None] < 0)
            for cp in itertools.permutations(range(4)):
                cb = rb[:, :, list(cp)]
                # column sign flips: normalise row 0 to all + (uses up the 16 flips exactly)
                cb = cb ^ cb[:, :1, :]
                best = np.minimum(best, (cb * pw[None]).sum((1, 2)))
        base = codes[(bits[:, 0, :] == 0).all(1)]
        print('row-facet patterns: 65536 raw; orbits under ambient signed perms x frame stabiliser:', len(np.unique(best)))
