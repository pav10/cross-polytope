"""[Num] probe: for 2+3 (and 1+2+2) block strata, the planar-block-weighted bound
   min over planar X_1 of |det X_1| * max_H |H| (1 - w_H(X_1))^3 D_3 / p   (floats, grid; search only)."""
import sys, json, itertools
import numpy as np
from fractions import Fraction as F
from n5common import load, shell, blocks, D_UNCOND
from r_blocks import subgroups

def circ(t):
    # point on the l1 circle of radius 2, t in [0, 8)
    t = t % 8
    q, r = divmod(t, 2)
    pts = [(2, 0), (0, 2), (-2, 0), (0, -2), (2, 0)]
    a, b = np.array(pts[int(q)]), np.array(pts[int(q) + 1])
    return a + (b - a) * r / 2

def run(sid, ngrid=80):
    S = load(); s = S[sid]; p, G = s['p'], s['G']
    comps = blocks(shell(G, p, 2))
    B1 = [I for I in comps if len(I) == 2][0]; B2 = [I for I in comps if len(I) == 3][0]
    R = [I[0] for I in comps if len(I) == 1]
    # classes: block-2 projection h -> list of (block-1 residue, axis lee weight)
    fib = {}
    for r in G:
        h = tuple(r[k] % p for k in B2); g1 = tuple(r[k] % p for k in B1)
        wa = sum(min(r[k] % p, p - r[k] % p) for k in R) / p
        fib.setdefault(h, []).append((g1, wa))
    for h in fib:
        for g1, wa in fib[h]:
            pass
    Hs = [H for H in subgroups(set(fib), p)]
    lifts = {}
    for h in fib:
        for g1, wa in fib[h]:
            if g1 not in lifts:
                opts = [[x / p, x / p - 1, x / p + 1, x / p - 2] for x in g1]
                lifts[g1] = np.array(list(itertools.product(*opts)))
    best = 1e9; arg = None
    ts = np.linspace(0, 8, ngrid, endpoint=False)
    for ta in ts:
        A = circ(ta)
        for tb in ts:
            Bv = circ(tb)
            X1 = np.array([A, Bv]); d1 = abs(np.linalg.det(X1))
            if d1 < 1e-9:
                continue
            m1 = {g1: (0.0 if not any(g1) else np.abs(L @ X1).sum(1).min()) for g1, L in lifts.items()}
            # block-1 admissibility itself (Z^2 and G_1 classes): norms >= 2 for classes with h = 0, plus axis part
            ok = True
            for g1, wa in fib[tuple([0] * 3)]:
                L = lifts[g1]; nz = np.abs(L).sum(1) > 1e-12
                if np.abs(L[nz] @ X1).sum(1).min() + 2 * wa < 2 - 1e-9:
                    ok = False
            if not ok:
                continue
            w = {h: min((m1[g1] / 2 + wa) for g1, wa in fib[h]) for h in fib}
            bb = 0
            for H in Hs:
                wh = max([w[h] for h in H if any(h)], default=0)
                if wh < 1:
                    bb = max(bb, len(H) * (1 - wh) ** 3 * 38 / 27)
            val = d1 * bb * 2 ** len(R) / p
            if val < best:
                best, arg = val, (A, Bv)
    return best, arg

if __name__ == '__main__':
    R = json.load(open('r_blocks.json'))
    for r in R:
        if r['p'] >= 5 and not r['ex_u'] and r['pattern'] in ([2, 3], [1, 2, 2]) and r['pattern'] == [2, 3]:
            b, a = run(r['id'], int(sys.argv[1]) if len(sys.argv) > 1 else 48)
            print(r['id'], r['p'], 'probe min %.4f' % b, 'R1 %.4f' % float(F(r['R1u'])), a, flush=True)
