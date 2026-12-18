"""Certified generic box B&B (phase 1 float build with per-leaf certificates; phase 2 exact check; phase 3 cover).
Problem data must be exact: E, e0 integer arrays, CV Fractions, A0/b0 rationals, root box rational.  See bbcert15.py
for the certificate semantics (identical: vdet / vinf / lpinf / lpdet)."""
import sys, time, itertools, pickle
import numpy as np
from fractions import Fraction as Fr
import highspy
from bbgen import Problem
_h = highspy.Highs(); _h.setOptionValue('output_flag', False)
def lpdual(cost, A, b, lo, hi):
    inf = highspy.kHighsInf; m, n = A.shape
    L = highspy.HighsLp(); L.num_col_, L.num_row_ = n, m
    L.col_cost_ = np.asarray(cost, float); L.col_lower_ = lo.astype(float); L.col_upper_ = hi.astype(float)
    L.row_lower_ = np.full(m, -inf); L.row_upper_ = b.astype(float)
    L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    mask = A != 0; L.a_matrix_.start_ = np.concatenate([[0], np.cumsum(mask.sum(1))]).astype(np.int32)
    rr, cc = np.nonzero(mask); L.a_matrix_.index_ = cc.astype(np.int32); L.a_matrix_.value_ = A[rr, cc]
    _h.clearModel(); _h.passModel(L); _h.run()
    if _h.getModelStatus() != highspy.HighsModelStatus.kOptimal: return None, None
    return _h.getInfo().objective_function_value, np.maximum(-np.array(_h.getSolution().row_dual), 0)
def det4(M):
    a, b, c, d = M
    def d3(r1, r2, r3, i, j, k): return r1[i]*(r2[j]*r3[k]-r2[k]*r3[j]) - r1[j]*(r2[i]*r3[k]-r2[k]*r3[i]) + r1[k]*(r2[i]*r3[j]-r2[j]*r3[i])
    return a[0]*d3(b, c, d, 1, 2, 3) - a[1]*d3(b, c, d, 0, 2, 3) + a[2]*d3(b, c, d, 0, 1, 3) - a[3]*d3(b, c, d, 0, 1, 2)
class Cert:
    def __init__(s, P, Ei, e0F, CVF, A0F, b0F, lo0F, hi0F, THF):
        s.P = P; s.Ei = Ei; s.e0F = e0F; s.CVF = CVF; s.A0F = A0F; s.b0F = b0F; s.lo0F = lo0F; s.hi0F = hi0F; s.THF = THF
        s.nv = P.nv; s.VI = list(itertools.product([0, 1], repeat=s.nv))
        s.LcF = [[[sum(c[i] * int(Ei[i, k, j]) for i in range(4)) for j in range(s.nv)] for k in range(4)] for c in CVF]
        s.l0F = [[sum(c[i] * e0F[i][k] for i in range(4)) for k in range(4)] for c in CVF]
    def Xex(s, v): return [[sum(int(s.Ei[i, k, j]) * v[j] for j in range(s.nv) if s.Ei[i, k, j]) + s.e0F[i][k] for k in range(4)] for i in range(4)]
    def dex(s, v): return det4(s.Xex(v))
    # ---- phase 1
    def leafcert(s, lo, hi):
        P = s.P; c = (lo + hi) / 2; w = hi - lo
        V = lo[None] + P.VERT * w[None]; D = P.det(V)
        if D.min() > P.TH + 1e-9 or D.max() < -P.TH - 1e-9: return ('vdet',)
        Lv = np.einsum('ckv,v->ck', P.Lc, c) + P.l0; rad = np.einsum('ckv,v->ck', np.abs(P.Lc), w / 2)
        lk, hk = Lv - rad, Lv + rad
        tot = np.maximum(np.abs(lk), np.abs(hk)).sum(1)
        if (tot < 2 - 1e-9).any(): return ('vinf', int(np.argmin(tot)))
        pos, neg = lk >= 0, hk <= 0; free = ~(pos | neg); sg = np.where(pos, 1., np.where(neg, -1., 0.))
        rows = np.einsum('ck,ckv->cv', sg, P.Lc); const = (sg * P.l0).sum(1) + np.where(free, np.maximum(-lk, hk), 0).sum(1)
        A = np.vstack([P.A0, -rows]); b = np.r_[P.b0, const - 2]
        fc = P.det(c[None])[0]; sgn = 1 if fc > 0 else -1
        I = np.eye(s.nv) / 2; g = P.det(c[None] + I) - P.det(c[None] - I)
        R = np.abs(D - fc - (V - c) @ g).max()
        fun, y = lpdual(sgn * g, A, b, lo, hi)
        if fun is None:
            m = len(A); fun1, y1 = lpdual(np.r_[np.zeros(s.nv), 1.], np.hstack([A, -np.ones((m, 1))]), b, np.r_[lo, 0.], np.r_[hi, 1e3])
            if fun1 is not None and fun1 > 1e-9: return ('lpinf', y1)
            return None
        if sgn * (fc - g @ c) + fun - R > P.TH + 1e-7: return ('lpdet', sgn, g, y)
        return None
    def build(s, tlim, minw=1e-5):
        lo0, hi0 = list(s.lo0F), list(s.hi0F); scale = np.array([float(h - l) for l, h in zip(lo0, hi0)])
        stack = [(lo0, hi0)]; leaves = []; n = 0; t0 = time.time()
        while stack:
            lo, hi = stack.pop(); n += 1
            lf, hf = np.array([float(z) for z in lo]), np.array([float(z) for z in hi])
            cert = s.leafcert(lf, hf)
            if cert is not None: leaves.append((lo, hi, cert)); continue
            w = (hf - lf) / scale
            if w.max() < minw: print('UNRESOLVED', lf, hf, flush=True); return None
            j = int(w.argmax()); mid = (lo[j] + hi[j]) / 2
            h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
            stack.append((lo, h2)); stack.append((l3, hi))
            if n % 50000 == 0: print('build', n, len(stack), f'{time.time()-t0:.0f}s', flush=True)
            if time.time() - t0 > tlim: print('TIMEOUT', flush=True); return None
        print('built nodes', n, 'leaves', len(leaves), f'{time.time()-t0:.0f}s', flush=True)
        return leaves
    # ---- phase 2
    def rows_exact(s, lo, hi):
        A = [(list(r), q) for r, q in zip(s.A0F, s.b0F)]
        for ci in range(len(s.CVF)):
            row = [Fr(0)] * s.nv; const = Fr(0)
            for k in range(4):
                co = s.LcF[ci][k]
                vlo = s.l0F[ci][k] + sum(min(co[j] * lo[j], co[j] * hi[j]) for j in range(s.nv))
                vhi = s.l0F[ci][k] + sum(max(co[j] * lo[j], co[j] * hi[j]) for j in range(s.nv))
                if vlo >= 0: row = [r + z for r, z in zip(row, co)]; const += s.l0F[ci][k]
                elif vhi <= 0: row = [r - z for r, z in zip(row, co)]; const -= s.l0F[ci][k]
                else: const += max(-vlo, vhi)
            A.append(([-z for z in row], const - 2))
        return A
    def check(s, lo, hi, cert):
        kind = cert[0]; nv = s.nv
        if kind == 'vdet':
            D = [s.dex([lo[j] if e[j] == 0 else hi[j] for j in range(nv)]) for e in s.VI]
            return min(D) > s.THF or max(D) < -s.THF
        if kind == 'vinf':
            ci = cert[1]; tot = Fr(0)
            for k in range(4):
                co = s.LcF[ci][k]
                vlo = s.l0F[ci][k] + sum(min(co[j] * lo[j], co[j] * hi[j]) for j in range(nv))
                vhi = s.l0F[ci][k] + sum(max(co[j] * lo[j], co[j] * hi[j]) for j in range(nv))
                tot += max(abs(vlo), abs(vhi))
            return tot < 2
        A = s.rows_exact(lo, hi)
        rat = lambda z: Fr(max(0., float(z))).limit_denominator(10**9)
        if kind == 'lpinf':
            y = [rat(z) for z in cert[1][:len(A)]]; comb = [Fr(0)] * nv; rhs = Fr(0)
            for (r, q), yt in zip(A, y):
                if yt: comb = [cz + yt * rz for cz, rz in zip(comb, r)]; rhs += yt * q
            return sum(min(z * lo[j], z * hi[j]) for j, z in enumerate(comb)) - rhs > 0
        sg, gf, yf = cert[1], cert[2], cert[3]
        g = [Fr(float(z)).limit_denominator(10**6) for z in gf]; y = [rat(z) for z in yf]
        c = [(l + h) / 2 for l, h in zip(lo, hi)]; fc = s.dex(c); R = Fr(0)
        for e in s.VI:
            v = [lo[j] if e[j] == 0 else hi[j] for j in range(nv)]
            R = max(R, abs(s.dex(v) - fc - sum(g[j] * (v[j] - c[j]) for j in range(nv))))
        comb = [sg * gj for gj in g]; rhs = Fr(0)
        for (r, q), yt in zip(A, y):
            if yt: comb = [cz + yt * rz for cz, rz in zip(comb, r)]; rhs += yt * q
        lpmin = sum(min(z * lo[j], z * hi[j]) for j, z in enumerate(comb)) - rhs
        return sg * (fc - sum(g[j] * c[j] for j in range(nv))) + lpmin - R > s.THF
    def cover(s, leaves):
        keys = {tuple(lo) + tuple(hi) for lo, hi, _ in leaves}
        if len(keys) != len(leaves): return False
        scale = [h - l for l, h in zip(s.lo0F, s.hi0F)]; stack = [(list(s.lo0F), list(s.hi0F))]; used = 0
        while stack:
            lo, hi = stack.pop()
            if tuple(lo) + tuple(hi) in keys: used += 1; continue
            w = [(h - l) / sc for l, h, sc in zip(lo, hi, scale)]
            if max(w) < Fr(1, 10**5): return False
            j = w.index(max(w)); mid = (lo[j] + hi[j]) / 2
            h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
            stack.append((lo, h2)); stack.append((l3, hi))
        return used == len(leaves)
