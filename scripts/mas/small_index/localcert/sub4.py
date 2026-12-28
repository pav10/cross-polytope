"""n = 4 comparison with B2 (msolve eliminant) on synthetic leaves of dim 3-6: zeta's leaf (set 200, leaf 4) with
random non-frame contacts dropped.  Cover at T = 4(D* - eps); B2 verdict: real roots of R(D) and R(-D) in the closed
window [8/3, 4D*) (both signs), via sympy real-root isolation of the msolve eliminant ([Num]: msolve is uncertified).
Usage: sub4.py DIMS PER SECONDS SEED"""
import sys, os, json, random, time, pickle
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from load4 import ROOT
sys.path.insert(0, os.path.join(ROOT, 'src'))
import sympy as sp
from cp4.exact import solve_affine
from cp4.msolve_backend import critical_value_polynomial_msolve
from lc import Leaf, Cover
DS = Fr('0.80822000090353537300824717153'); eps = Fr(1, 10**4)
dims = [int(x) for x in sys.argv[1].split(',')]; per = int(sys.argv[2]); secs = float(sys.argv[3])
rng = random.Random(int(sys.argv[4]))
R = pickle.load(open(ROOT + '/results/stageB_11/set_00200.pkl', 'rb')); S = R['S']; p = 4
lz = R['leaves'][4]
frame = [k for k in sorted(lz['signs']) if sorted(map(abs, S[k])) == [0, 0, 0, p]]
nonf = [k for k in sorted(lz['signs']) if k not in frame]

def build(keep):
    idx = frame + keep
    C = [tuple(Fr(x, p) for x in S[k]) for k in idx]; sig = [lz['signs'][k] for k in idx]
    rows, rhs = [], []
    for c, sg in zip(C, sig):
        r = [Fr(0)] * 16
        for i in range(4):
            for j in range(4):
                r[4 * i + j] = c[i] * sg[j]
        rows.append(r); rhs.append(Fr(2))
        for j in range(4):
            if sg[j] == 0:
                r = [Fr(0)] * 16
                for i in range(4):
                    r[4 * i + j] = c[i]
                rows.append(r); rhs.append(Fr(0))
    x0, basis = solve_affine(rows, rhs)
    return Leaf(4, p, C, sig, x0, basis, name='zsub' + ','.join(map(str, keep)))

D = sp.Symbol('D')
lo_w, hi_w = sp.Rational(8, 3), 4 * sp.Rational(DS.numerator, DS.denominator)
def b2(L):
    t = time.time()
    try:
        Rr, _, _, _ = critical_value_polynomial_msolve(L.x0, L.basis, timeout=secs)
    except Exception as e:
        return 'b2-fail:' + type(e).__name__, time.time() - t, []
    hits = []
    for fac, _ in Rr[1]:
        for sg in (1, -1):
            P = sp.Poly(sp.expand(fac.subs(D, sg * D)), D)
            if P.degree() <= 0:
                continue
            for a, b in P.intervals():
                if b >= lo_w and a < hi_w:
                    hits.append(float((a + b) / 2))
    return ('window' if hits else 'clear'), time.time() - t, hits

seen = set()
for d in dims:
    got = 0; tries = 0
    while got < per and tries < 200:
        tries += 1
        m = rng.randint(1, len(nonf) - 1)
        keep = sorted(rng.sample(nonf, m))
        if tuple(keep) in seen:
            continue
        L = build(keep)
        if L.d != d:
            continue
        seen.add(tuple(keep)); got += 1
        cv = Cover(L, 4 * (DS - eps), max_boxes=10**7, time_limit=secs); ok = cv.run()
        v, tb, hits = b2(L)
        print(json.dumps({'leaf': L.name, 'd': L.d, 'cover': 'closed' if ok else 'open', 'cover_s': cv.stats['seconds'],
                          'boxes': cv.stats['boxes'], 'stats': {k: x for k, x in cv.stats.items() if x and k not in ('boxes', 'seconds')},
                          'b2': v, 'b2_s': round(tb, 1), 'b2_window_roots': hits}), flush=True)
