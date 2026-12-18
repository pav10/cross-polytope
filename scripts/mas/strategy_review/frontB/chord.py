"""Variant tests: chord (secant) over-estimator of |L| for sign-ambiguous coordinates, and an ambiguity-driven branching rule."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time; sys.path.insert(0, '.')
from genbb import *
from bbgen import lp
from multiprocessing import Pool
class P2:
    def __init__(s, P, chord=True, rule='widest'): s.P = P; s.chord = chord; s.rule = rule; s.lo0, s.hi0 = P.lo0, P.hi0; s.last = None
    def test(s, lo, hi, st):
        P = s.P; c = (lo + hi) / 2; w = hi - lo
        Pt = lo[None] + P.VERT * w[None]; D = P.det(Pt)
        if D.min() > P.TH or D.max() < -P.TH: st['vdet'] += 1; return True
        Lv = np.einsum('ckv,v->ck', P.Lc, c) + P.l0; rad = np.einsum('ckv,v->ck', np.abs(P.Lc), w / 2)
        lk, hk = Lv - rad, Lv + rad
        pos, neg = lk >= 0, hk <= 0; free = ~(pos | neg)
        if s.chord:
            # |L| <= a*L + b on [lk,hk], a = (hk+lk)/(hk-lk), b = -2 lk hk/(hk-lk)   (free coords)
            den = np.where(free, hk - lk, 1.)
            a = np.where(pos, 1., np.where(neg, -1., (hk + lk) / den)); bb = np.where(free, -2 * lk * hk / den, 0.)
            rows = np.einsum('ck,ckv->cv', a, P.Lc); const = (a * P.l0).sum(1) + bb.sum(1)
        else:
            sg = np.where(pos, 1., np.where(neg, -1., 0.))
            rows = np.einsum('ck,ckv->cv', sg, P.Lc); const = (sg * P.l0).sum(1) + np.where(free, np.maximum(-lk, hk), 0).sum(1)
        # ambiguity score per variable for branching
        s.last = (np.abs(P.Lc) * free[:, :, None]).sum((0, 1)) * w
        emp = ~(np.abs(rows) > 1e-13).any(1)
        if (emp & (const < 2 - 1e-9)).any(): st['vinf'] += 1; return True
        A = np.vstack([P.A0, -rows[~emp]]); b = np.r_[P.b0, const[~emp] - 2]
        fc = P.det(c[None])[0]; sgn = 1 if fc > 0 else -1
        I = np.eye(P.nv) / 2
        g = P.det(c[None] + I) - P.det(c[None] - I)
        R = np.abs(D - fc - (Pt - c) @ g).max()
        fun = lp(sgn * g, A, b, lo, hi); st['lp'] += 1
        if fun is None: st['lpinf'] += 1; return True
        if sgn * (fc - g @ c) + fun - R > P.TH: st['lpdet'] += 1; return True
        return False
    def pick(s, lo, hi, score):
        scale = s.hi0 - s.lo0; w = (hi - lo) / scale
        if s.rule == 'widest' or score is None or score.max() <= 0: return int(w.argmax())
        return int(score.argmax())
def knuth(Q, tlim, seed, maxd=600):
    rng = np.random.default_rng(seed); ests = []; t0 = time.time(); depths = []; st = dict(vdet=0, vinf=0, lp=0, lpinf=0, lpdet=0)
    while time.time() - t0 < tlim:
        lo, hi = Q.lo0.copy(), Q.hi0.copy(); tot = 1.; wgt = 1.; d = 0
        if Q.test(lo, hi, st): ests.append(1.); depths.append(0); continue
        score = Q.last
        while d < maxd:
            j = Q.pick(lo, hi, score); mid = (lo[j] + hi[j]) / 2
            h2 = hi.copy(); h2[j] = mid; l3 = lo.copy(); l3[j] = mid
            alive = []
            for bx in [(lo, h2), (l3, hi)]:
                if not Q.test(bx[0], bx[1], st): alive.append((bx, Q.last))
            tot += 2 * wgt
            if not alive: break
            wgt *= len(alive); d += 1
            (lo, hi), score = alive[rng.integers(len(alive))]
        ests.append(tot); depths.append(d)
    e = np.array(ests)
    return dict(probes=len(e), mean=float(e.mean()), median=float(np.median(e)), max=float(e.max()), sem=float(e.std()/np.sqrt(len(e))), depth_mean=float(np.mean(depths)), depth_max=int(max(depths)), st=st)
def job(a):
    sid, Sg, bound, TH, tlim, seed, chord, rule = a
    P, V = problem(sid, Sg, bound, TH)
    return (chord, rule, len(V)), knuth(P2(P, chord, rule), tlim, seed)
if __name__ == '__main__':
    sid = int(sys.argv[1]); bound = sys.argv[2]; TH = float(sys.argv[3]); tlim = float(sys.argv[4])
    if sid == 14: X = np.load(_os.path.join(_REPO, 'scripts/mas/heavy_strata/hsX_14_2_3.npy'))
    else: X = np.load(sys.argv[5])
    Sg = np.where(X >= 0, 1, -1)
    jobs = [(sid, Sg, bound, TH, tlim, 1, ch, ru) for ch, ru in [(False, 'widest'), (True, 'widest'), (False, 'amb'), (True, 'amb')]]
    with Pool(4) as pool:
        for name, out in pool.imap(job, jobs): print(sid, name, out, flush=True)
