"""Independent check of the stratum-8 claim (verifier). No LP, no shared code with frontB.
Tests on a dyadic box (all decisions in exact integer arithmetic):
  (a) outside domain: sum of lower corners of a row's free params > 2
  (b) all 16 vertex dets have |det| > TH with the same sign (det is multi-affine in the 4 params)
  (c) some c in Gamma_8 has max over the 16 vertices of ||cX||_1 < 2 (convex function => max at a vertex)
Float (numpy) is used only to guess; a prune is accepted only after exact confirmation with Python ints."""
import sys, itertools, time
import numpy as np
from fractions import Fraction as Fr
from multiprocessing import Pool
D = 24; N = 1 << D                       # coordinates are ints over N, range [0, 2N]
THN, THD = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (81, 25)   # TH = THN/THD on |det X|
BOUND = Fr(sys.argv[3]) if len(sys.argv) > 3 else Fr(2)
def gamma8(bound):
    out = set(); R = int(bound) + 1
    for a in (0, 1):
        for b in (0, 1):
            off = (Fr(a, 2), Fr(a, 2), Fr(b, 2), Fr(b, 2))
            for z in itertools.product(range(-R - 1, R + 1), repeat=4):
                c = tuple(o + k for o, k in zip(off, z)); n = sum(abs(t) for t in c)
                if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                    out.add(max(c, tuple(-t for t in c)))
    return sorted(out)
V = gamma8(BOUND); V2 = [tuple(int(2 * t) for t in c) for c in V]     # numerators over 2
def cases():
    out = []
    for I in [(0,), (0, 1)]:
        Ic = tuple(k for k in range(4) if k not in I)
        for m in (1, 2, 3):
            for J in itertools.combinations(range(4), m):
                Jc = tuple(k for k in range(4) if k not in J)
                for sJ in itertools.product([1, -1], repeat=len(J) - 1):
                    for sJc in itertools.product([1, -1], repeat=len(Jc) - 1):
                        out.append([(I, (1,) * len(I)), (Ic, (1,) * len(Ic)), (J, (1,) + sJ), (Jc, (1,) + sJc)])
    return out
def layout(parts):
    """entry (r,k) = const*2N + sum_j coef_j v_j  (ints); groups = param index lists per row."""
    ent = [[(0, {}) for _ in range(4)] for _ in range(4)]; groups = []; k = 0
    for r, (T, s) in enumerate(parts):
        m = len(T); idx = list(range(k, k + m - 1)); groups.append(idx)
        for i in range(m - 1): ent[r][T[i]] = (0, {k + i: s[i]})
        ent[r][T[-1]] = (s[-1], {j: -s[-1] for j in idx})
        k += m - 1
    assert k == 4
    return ent, groups
def Xint(ent, v):
    return [[c0 * 2 * N + sum(cf * v[j] for j, cf in d.items()) for (c0, d) in row] for row in ent]
def det4(M):
    a = M
    def d3(r0, r1, r2, c):
        x, y, z = c
        return (a[r0][x] * (a[r1][y] * a[r2][z] - a[r1][z] * a[r2][y]) - a[r0][y] * (a[r1][x] * a[r2][z] - a[r1][z] * a[r2][x])
                + a[r0][z] * (a[r1][x] * a[r2][y] - a[r1][y] * a[r2][x]))
    return (a[0][0] * d3(1, 2, 3, (1, 2, 3)) - a[0][1] * d3(1, 2, 3, (0, 2, 3)) + a[0][2] * d3(1, 2, 3, (0, 1, 3)) - a[0][3] * d3(1, 2, 3, (0, 1, 2)))
VERT = list(itertools.product([0, 1], repeat=4))
def solve(parts, tlim=3000):
    ent, groups = layout(parts)
    E = np.zeros((4, 4, 4)); e0 = np.zeros((4, 4))
    for r in range(4):
        for k in range(4):
            c0, d = ent[r][k]; e0[r, k] = 2 * c0
            for j, cf in d.items(): E[r, k, j] = cf
    CV = np.array(V, float); VF = np.array(VERT, float)
    stack = [((0, 0, 0, 0), (2 * N,) * 4)]; n = 0; st = dict(dom=0, det=0, vec=0); t0 = time.time(); maxdepth = 0
    while stack:
        lo, hi = stack.pop(); n += 1
        if any(sum(lo[j] for j in g) > 2 * N for g in groups): st['dom'] += 1; continue
        verts = [tuple(hi[j] if b[j] else lo[j] for j in range(4)) for b in VERT]
        # float guess
        P = np.array(verts, float) / N; Xf = np.einsum('ikv,pv->pik', E, P) + e0
        Df = np.linalg.det(Xf); th = THN / THD; done = False
        if Df.min() > th or Df.max() < -th:
            Xs = [Xint(ent, v) for v in verts]; ds = [det4(X) for X in Xs]
            if all(THD * d > THN * N**4 for d in ds) or all(-THD * d > THN * N**4 for d in ds): st['det'] += 1; done = True
        if not done:
            nm = np.abs(np.einsum('ci,pik->cpk', CV, Xf)).sum(2).max(1)     # per vector: max over vertices
            for ci in np.argsort(nm)[:3]:
                if nm[ci] < 2:
                    Xs = [Xint(ent, v) for v in verts]; c = V2[ci]
                    # (cX) numerators over 2N ; ||cX|| < 2  <=>  sum |num| < 4N
                    if all(sum(abs(sum(c[i] * X[i][k] for i in range(4))) for k in range(4)) < 4 * N for X in Xs): st['vec'] += 1; done = True; break
        if done: continue
        w = [hi[j] - lo[j] for j in range(4)]; j = w.index(max(w))
        if w[j] <= 1: return dict(done=False, nodes=n, st=st, why='depth')
        mid = (lo[j] + hi[j]) // 2
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        stack.append((lo, tuple(h2))); stack.append((tuple(l3), hi))
        if n % 2000 == 0 and time.time() - t0 > tlim: return dict(done=False, nodes=n, st=st, why='time', stack=len(stack))
    return dict(done=True, nodes=n, st=st)
def job(a):
    i, parts, tlim = a
    return i, parts, solve(parts, tlim)
if __name__ == '__main__':
    C = cases(); tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 300
    sel = [int(t) for t in sys.argv[5].split(',')] if len(sys.argv) > 5 else range(len(C))
    print('cases', len(C), 'vectors', len(V), 'TH', THN, '/', THD, flush=True)
    tot = 0; nd = 0; t0 = time.time(); agg = dict(dom=0, det=0, vec=0)
    with Pool(4) as pool:
        for i, parts, o in pool.imap_unordered(job, [(i, C[i], tlim) for i in sel]):
            tot += o['nodes']; nd += o['done']
            for k in agg: agg[k] += o['st'][k]
            if not o['done'] or o['nodes'] > 20000: print(i, parts, o, flush=True)
    print('RESULT TH', THN, '/', THD, 'cases', len(list(sel)), 'complete', nd, 'total nodes', tot, 'leaves', agg, 'wall %.0fs' % (time.time() - t0), flush=True)
