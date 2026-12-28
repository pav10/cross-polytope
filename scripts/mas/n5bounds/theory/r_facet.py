"""Rule R3 (facet-overlap rule) for n = 5 strata with a full-support shell vector.  REPORT §3.

Statement [P].  Let s in Gamma with ||s||_1 = 1 and full support.  After flipping frame rows (s -> |s|) and ambient
coordinates, X = 2P with P >= 0 row-stochastic (all rows on one closed facet).  For rows i != j put
ov(i,j) = sum_k min(P_ik, P_jk).  For every c in Gamma with mixed signs and every matching M between its positive
and negative rows, admissibility ||cX||_1 >= 2 gives
      sum_{(i,j) in M} min(|c_i|, |c_j|) ov(i,j) <= (||c||_1 - 1)/2.                                   (B)
If every ov(i,j) < 1/5 then the row maxima sit in distinct columns pi(i), and the leak of row i into column pi(j)
is at most ov(i,j); the stochastic determinant inequality (HIGHER_DIM §1.11) gives
      |det P| >= 1 - sum_i (1 - P_{i pi(i)}) >= 1 - 2 sum_{i<j} ov(i,j).
Hence, if the LP  max sum ov  s.t. (B), 0 <= ov <= 1  has value U, and  max ov(i,j) < 1/5  under (B), then
      det Lambda = 32 |det P| / p >= 32 (1 - 2U) / p.
Both LP values are certified by exact rational dual solutions (y >= 0, A^T y >= objective, bound b.y).

Usage: python3 r_facet.py [T] [normmax]   -> r_facet.json
"""
import sys, json
from fractions import Fraction as F
from itertools import product, permutations, combinations
import numpy as np
from scipy.optimize import linprog
from n5common import load, shell, T as T0, LOCALMIN, N

PAIRS = list(combinations(range(N), 2))
PIDX = {pr: k for k, pr in enumerate(PAIRS)}


def matchings(P, Q):
    """maximal matchings between index lists P and Q (as lists of pairs)."""
    if len(P) > len(Q):
        return [[(b, a) for a, b in m] for m in matchings(Q, P)]
    out = []
    for perm in permutations(Q, len(P)):
        out.append(list(zip(P, perm)))
    return out


def constraints(G, p, sigma, normmax):
    rows = {}
    for r in G:
        r2 = [(sigma[i] * r[i]) % p for i in range(N)]
        opts = [[0] if x == 0 else [x, x - p] for x in r2]
        for c in product(*opts):
            nrm = sum(abs(x) for x in c)
            if nrm > normmax * p or nrm <= p:
                continue
            pos = [i for i in range(N) if c[i] > 0]; neg = [i for i in range(N) if c[i] < 0]
            if not pos or not neg:
                continue
            b = F(nrm - p, 2 * p)
            for M in matchings(pos, neg):
                a = [F(0)] * len(PAIRS)
                for i, j in M:
                    a[PIDX[(min(i, j), max(i, j))]] += F(min(abs(c[i]), abs(c[j])), p)
                key = tuple(a)
                if key not in rows or b < rows[key]:
                    rows[key] = b
    # add ov <= 1
    for k in range(len(PAIRS)):
        a = [F(0)] * len(PAIRS); a[k] = F(1)
        key = tuple(a)
        if key not in rows or rows[key] > 1:
            rows[key] = F(1)
    A = [list(k) for k in rows]; b = [rows[k] for k in rows]
    return A, b


def exact_dual_bound(A, b, obj):
    """max obj.x s.t. A x <= b, x >= 0.  Returns an exact upper bound via a rationalised dual, or None."""
    m = len(A)
    At = np.array([[float(A[i][k]) for i in range(m)] for k in range(len(obj))])
    res = linprog(np.array([float(x) for x in b]), A_ub=-At, b_ub=-np.array([float(x) for x in obj]),
                  bounds=[(0, None)] * m, method='highs')
    if res.status != 0:
        return None, None
    y = [F(v).limit_denominator(10 ** 6) if v > 1e-12 else F(0) for v in res.x]
    # make dual feasible exactly: need sum_i A[i][k] y_i >= obj[k]; add slack via the box rows (ov <= 1)
    lhs = [sum(A[i][k] * y[i] for i in range(m)) for k in range(len(obj))]
    bound = sum(b[i] * y[i] for i in range(m))
    for k in range(len(obj)):
        if lhs[k] < obj[k]:
            bound += obj[k] - lhs[k]          # dual of x_k <= 1 (valid since 0 <= ov <= 1)
    return bound, res.fun


def analyse(s, normmax, T):
    p, G = s['p'], s['G']
    sh = [c for c in shell(G, p, 5)]
    best = None
    for sv in sh:
        sigma = [1 if x > 0 else -1 for x in sv]
        A, b = constraints(G, p, sigma, normmax)
        U, Uf = exact_dual_bound(A, b, [F(1)] * len(PAIRS))
        etas = []
        for k in range(len(PAIRS)):
            e = [F(0)] * len(PAIRS); e[k] = F(1)
            etas.append(exact_dual_bound(A, b, e)[0])
        eta = max(etas)
        bound = F(32) * (1 - 2 * U) / p if eta < F(1, 5) else F(0)
        rec = dict(shell=list(sv), U=U, Ufloat=Uf, eta=eta, bound=bound, ncons=len(A))
        if best is None or rec['bound'] > best['bound']:
            best = rec
    return best


def main():
    T = F(sys.argv[1]) if len(sys.argv) > 1 else T0
    normmax = F(sys.argv[2]) if len(sys.argv) > 2 else F(3)
    prev = {r['id']: r for r in json.load(open('r_blocks.json'))}
    out = []
    S = load()
    for s in S:
        if s['p'] < 5 or not shell(s['G'], s['p'], 5):
            continue
        rec = analyse(s, normmax, T)
        rec.update(id=s['id'], p=s['p'], typ=prev[s['id']]['typ'], ex=rec['bound'] > T,
                   prev_ex=prev[s['id']]['ex_u'])
        if s['id'] in LOCALMIN:
            assert rec['bound'] <= F(str(LOCALMIN[s['id']]))
        assert rec['bound'] <= F(32, s['p'])
        out.append(rec)
        print(s['id'], s['p'], rec['typ'], 'U=%.4f eta=%.4f bound=%.4f' % (float(rec['U']), float(rec['eta']),
              float(rec['bound'])), 'EXCL' if rec['ex'] else '', '(R1 already)' if rec['prev_ex'] else '', flush=True)
    newex = [r for r in out if r['ex'] and not r['prev_ex']]
    print('full-support strata', len(out), '; R3 excludes', sum(r['ex'] for r in out), '; new beyond R1:', len(newex))
    json.dump([{k: (str(v) if isinstance(v, F) else v) for k, v in r.items()} for r in out], open('r_facet.json', 'w'), indent=0)


if __name__ == '__main__':
    main()
