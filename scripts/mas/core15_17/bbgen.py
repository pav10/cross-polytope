"""Generic LP-strengthened box B&B for |det X| > TH over a multilinear parametrisation (float; [Num] until replayed).
A 'problem' gives: nv, affine map v -> X (E (4,4,nv), e0 (4,4)), constraint vectors CV (frame coords), extra linear
constraints (A0 v <= b0), root box."""
import itertools, time
import numpy as np
import highspy
_h = highspy.Highs(); _h.setOptionValue('output_flag', False)
def lp(cost, A, b, lo, hi):
    inf = highspy.kHighsInf; m, n = A.shape
    L = highspy.HighsLp(); L.num_col_, L.num_row_ = n, m
    L.col_cost_ = np.asarray(cost, float); L.col_lower_ = lo.astype(float); L.col_upper_ = hi.astype(float)
    L.row_lower_ = np.full(m, -inf); L.row_upper_ = b.astype(float)
    L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    mask = A != 0; L.a_matrix_.start_ = np.concatenate([[0], np.cumsum(mask.sum(1))]).astype(np.int32)
    rr, cc = np.nonzero(mask); L.a_matrix_.index_ = cc.astype(np.int32); L.a_matrix_.value_ = A[rr, cc]
    _h.clearModel(); _h.passModel(L); _h.run()
    if _h.getModelStatus() != highspy.HighsModelStatus.kOptimal: return None
    return _h.getInfo().objective_function_value
class Problem:
    def __init__(s, E, e0, CV, A0, b0, lo0, hi0, TH):
        s.E, s.e0, s.CV, s.A0, s.b0, s.lo0, s.hi0, s.TH = E, e0, np.asarray(CV, float), np.asarray(A0, float), np.asarray(b0, float), lo0, hi0, TH
        s.nv = E.shape[2]; s.VERT = np.array(list(itertools.product([0, 1], repeat=s.nv)), float)
        s.Lc = np.einsum('ci,ikv->ckv', s.CV, E); s.l0 = np.einsum('ci,ik->ck', s.CV, e0)
    def X(s, P): return np.einsum('ikv,...v->...ik', s.E, P) + s.e0
    def det(s, P): return np.linalg.det(s.X(P))
    def test(s, lo, hi, st):
        c = (lo + hi) / 2; w = hi - lo
        P = lo[None] + s.VERT * w[None]; D = s.det(P)
        if D.min() > s.TH or D.max() < -s.TH: st['vdet'] += 1; return True
        Lv = np.einsum('ckv,v->ck', s.Lc, c) + s.l0; rad = np.einsum('ckv,v->ck', np.abs(s.Lc), w / 2)
        lk, hk = Lv - rad, Lv + rad
        pos, neg = lk >= 0, hk <= 0; free = ~(pos | neg)
        sg = np.where(pos, 1., np.where(neg, -1., 0.))
        rows = np.einsum('ck,ckv->cv', sg, s.Lc); const = (sg * s.l0).sum(1) + np.where(free, np.maximum(-lk, hk), 0).sum(1)
        emp = ~rows.any(1)
        if (emp & (const < 2 - 1e-9)).any(): st['vinf'] += 1; return True
        A = np.vstack([s.A0, -rows[~emp]]); b = np.r_[s.b0, const[~emp] - 2]
        fc = s.det(c[None])[0]; sgn = 1 if fc > 0 else -1
        I = np.eye(s.nv) / 2
        g = s.det(c[None] + I) - s.det(c[None] - I)
        R = np.abs(D - fc - (P - c) @ g).max()
        fun = lp(sgn * g, A, b, lo, hi); st['lp'] += 1
        if fun is None: st['lpinf'] += 1; return True
        if sgn * (fc - g @ c) + fun - R > s.TH: st['lpdet'] += 1; return True
        return False
    def run(s, tlim, minw=1e-4, log=20000):
        stack = [(s.lo0.copy(), s.hi0.copy())]; n = 0; t0 = time.time(); st = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0)
        scale = s.hi0 - s.lo0; bad = []
        while stack:
            lo, hi = stack.pop(); n += 1
            if s.test(lo, hi, st): continue
            w = (hi - lo) / scale
            if w.max() < minw: bad.append((lo, hi)); continue
            j = w.argmax(); mid = (lo[j] + hi[j]) / 2
            h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
            stack.append((lo, h2)); stack.append((l3, hi))
            if n % log == 0: print(n, len(stack), st, f'{time.time()-t0:.0f}s', flush=True)
            if time.time() - t0 > tlim: print('TIMEOUT', n, len(stack), st, flush=True); return n, False, bad
        print('DONE nodes', n, st, 'unresolved', len(bad), f'{time.time()-t0:.0f}s', flush=True)
        return n, True, bad
    def knuth(s, K, rng):
        ests = []
        for _ in range(K):
            lo, hi = s.lo0.copy(), s.hi0.copy(); tot = 1.; wgt = 1.; d = 0; st = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0)
            scale = s.hi0 - s.lo0
            while d < 400:
                w = (hi - lo) / scale; j = w.argmax(); mid = (lo[j] + hi[j]) / 2
                h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
                alive = [bx for bx in [(lo, h2), (l3, hi)] if not s.test(bx[0], bx[1], st)]
                if not alive: break
                wgt *= len(alive); tot += wgt; d += 1
                lo, hi = alive[rng.integers(len(alive))]
            ests.append(tot)
        e = np.array(ests); return e.mean(), np.median(e), e.max(), e.std() / np.sqrt(K)
