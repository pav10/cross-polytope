"""Exact proof check of Theorem 8 (docs/STRATUM8.md): every admissible realization of stratum 8 has
|det X| > 81/25, i.e. det Lambda > 81/100 > D*.

Self-contained (no LP, no float decision); run from any directory:
    python3 verify/verify_stratum8.py            # ~35 s on 4 cores; prints STRATUM8 PASS
    python3 verify/verify_stratum8.py --control  # also the negative control at 17/5 (> 4*68/81): exactly 8 cases open

Checks, in order (STRATUM8 §§1-3):
 1. Gamma_8 from data/strata.json; its unit shell holds (1/2,+-1/2,0,0), (0,0,1/2,+-1/2); the frame maps
    c1<->c2, c3 -> -c3, c4 -> -c4 preserve Gamma_8.
 2. The 112 cases cover every sign/support pattern of a frame with supp X1 n supp X2 = 0 = supp X3 n supp X4,
    up to column signed permutations and the three frame maps (orbit closure over all 50 176 full patterns).
 3. Box branch-and-bound on each case.  Row r of X lies on a closed face of the l1 sphere of radius 2
    (support T_r, signs s_r), parametrised by the first |T_r| - 1 absolute values; the 4 parameters are
    dyadic integers over N = 2^24 in [0, 2N].  A box is closed when, in exact integer arithmetic,
      (dom) it misses the domain: the lower corners of one row's parameters sum to more than 2N;
      (det) all 16 vertex determinants exceed TH in absolute value with one sign (det is affine in each
            parameter, since every parameter lives in one row);
      (vec) some c in Gamma_8 with ||c||_1 <= 2 has ||cX||_1 < 2 at all 16 vertices (convex in the box).
    Bisection at integer midpoints; reaching width 1 is a failure.  Floats only choose which test to try.
 4. The bound is not vacuous: an exact admissible stratum-8 lattice of det 68/81 (lambda_1 = 2).
"""
import itertools, json, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))

ST = [s for s in json.loads((ROOT / 'data/strata.json').read_text()) if s['id'] == 8][0]
P = ST['p']
RES = {tuple(r) for r in ST['residues']}
D = 24
N = 1 << D


# ---------------------------------------------------------------- 1. the group and its symmetries
def in_gamma(c):
    return tuple(int(x * P) % P for x in c) in RES if all((x * P).denominator == 1 for x in c) else False


def check_group():
    assert P == 4 and RES == {(0, 0, 0, 0), (0, 0, 2, 2), (2, 2, 0, 0), (2, 2, 2, 2)}, RES
    h = F(1, 2)
    for c in [(h, h, 0, 0), (h, -h, 0, 0), (0, 0, h, h), (0, 0, h, -h)]:
        assert in_gamma(c) and sum(abs(x) for x in c) == 1
    for perm, sg in [((1, 0, 2, 3), (1, 1, 1, 1)), ((0, 1, 2, 3), (1, 1, -1, 1)), ((0, 1, 2, 3), (1, 1, 1, -1))]:
        assert {tuple((sg[i] * r[perm[i]]) % P for i in range(4)) for r in RES} == RES


def gamma_vectors(bound):
    """All c in Gamma_8 with 0 < ||c||_1 <= bound, up to sign, except +-e_i."""
    out = set(); R = int(bound) + 2
    for r in RES:
        for z in itertools.product(range(-R, R + 1), repeat=4):
            c = tuple(F(a, P) + k for a, k in zip(r, z))
            n = sum(abs(x) for x in c)
            if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                out.add(max(c, tuple(-x for x in c)))
    return sorted(out)


# ---------------------------------------------------------------- 2. the 112 cases and their coverage
def cases():
    """Rows 1, 2 >= 0 on the partition (A, B), A = {0} or {0,1}; rows 3, 4 on an ordered partition (A', B')
    with a sign per column, the sign at min A' and at min B' equal to +.  Row = (support, signs)."""
    out = []
    for A in [(0,), (0, 1)]:
        B = tuple(k for k in range(4) if k not in A)
        for m in (1, 2, 3):
            for A2 in itertools.combinations(range(4), m):
                B2 = tuple(k for k in range(4) if k not in A2)
                for sg in itertools.product([1, -1], repeat=4):
                    if sg[A2[0]] != 1 or sg[B2[0]] != 1:
                        continue
                    out.append([(A, (1,) * len(A)), (B, (1,) * len(B)),
                                (A2, tuple(sg[k] for k in A2)), (B2, tuple(sg[k] for k in B2))])
    return out


def check_cover(C):
    """Orbit closure of the cases under column signed permutations and the frame maps of check_group."""
    def pattern(rows):
        def cell(r0, r1):
            d = {}
            for which, (T, s) in ((0, r0), (1, r1)):
                for t, x in zip(T, s):
                    assert t not in d
                    d[t] = (which, x)
            assert len(d) == 4
            return tuple(d[k] for k in range(4))
        return (cell(rows[0], rows[1]), cell(rows[2], rows[3]))
    mine = {pattern(r) for r in C}
    assert len(mine) == len(C) == 112
    cells = [c for c in itertools.product([(0, 1), (0, -1), (1, 1), (1, -1)], repeat=4) if {x[0] for x in c} == {0, 1}]
    allp = {(a, b) for a in cells for b in cells}
    assert len(allp) == 50176

    def colperm(q, pi): return tuple(tuple(c[pi[k]] for k in range(4)) for c in q)
    def colsign(q, j): return tuple(tuple((c[k][0], -c[k][1]) if k == j else c[k] for k in range(4)) for c in q)
    def swap12(q): return (tuple((1 - r, s) for r, s in q[0]), q[1])
    def neg(q, m): return (q[0], tuple((r, -s) if r == m else (r, s) for r, s in q[1]))
    gens = ([lambda q, pi=pi: colperm(q, pi) for pi in [(1, 0, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2)]]
            + [lambda q, j=j: colsign(q, j) for j in range(4)] + [swap12, lambda q: neg(q, 0), lambda q: neg(q, 1)])
    seen = set(mine); todo = list(mine)
    while todo:
        q = todo.pop()
        for g in gens:
            h = g(q)
            if h not in seen:
                seen.add(h); todo.append(h)
    assert seen == allp, (len(seen), len(allp))


# ---------------------------------------------------------------- 3. the box branch-and-bound
V = gamma_vectors(2)
V2 = [tuple(int(2 * t) for t in c) for c in V]          # numerators over 2
VERT = list(itertools.product([0, 1], repeat=4))


def layout(rows):
    """entry (r, k) = c0 * 2N + sum_j coef_j v_j (integers over N); groups = parameter indices per row."""
    ent = [[(0, {}) for _ in range(4)] for _ in range(4)]; groups = []; k = 0
    for r, (T, s) in enumerate(rows):
        m = len(T); idx = list(range(k, k + m - 1)); groups.append(idx)
        for i in range(m - 1):
            ent[r][T[i]] = (0, {k + i: s[i]})
        ent[r][T[-1]] = (s[-1], {j: -s[-1] for j in idx})
        k += m - 1
    assert k == 4
    return ent, groups


def xint(ent, v):
    return [[c0 * 2 * N + sum(cf * v[j] for j, cf in d.items()) for (c0, d) in row] for row in ent]


def det4(a):
    def d3(c):
        x, y, z = c
        return (a[1][x] * (a[2][y] * a[3][z] - a[2][z] * a[3][y]) - a[1][y] * (a[2][x] * a[3][z] - a[2][z] * a[3][x])
                + a[1][z] * (a[2][x] * a[3][y] - a[2][y] * a[3][x]))
    return a[0][0] * d3((1, 2, 3)) - a[0][1] * d3((0, 2, 3)) + a[0][2] * d3((0, 1, 3)) - a[0][3] * d3((0, 1, 2))


def solve(args):
    i, rows, thn, thd = args
    ent, groups = layout(rows)
    E = np.zeros((4, 4, 4)); e0 = np.zeros((4, 4))
    for r in range(4):
        for k in range(4):
            c0, d = ent[r][k]; e0[r, k] = 2 * c0
            for j, cf in d.items():
                E[r, k, j] = cf
    CV = np.array([[float(x) for x in c] for c in V])
    stack = [((0, 0, 0, 0), (2 * N,) * 4)]; n = 0; st = dict(dom=0, det=0, vec=0)
    while stack:
        lo, hi = stack.pop(); n += 1
        if any(sum(lo[j] for j in g) > 2 * N for g in groups):
            st['dom'] += 1; continue
        verts = [tuple(hi[j] if b[j] else lo[j] for j in range(4)) for b in VERT]
        Xf = np.einsum('ikv,pv->pik', E, np.array(verts, float) / N) + e0
        Df = np.linalg.det(Xf); th = thn / thd; done = False
        if Df.min() > th or Df.max() < -th:
            ds = [det4(xint(ent, v)) for v in verts]
            if all(thd * d > thn * N ** 4 for d in ds) or all(-thd * d > thn * N ** 4 for d in ds):
                st['det'] += 1; done = True
        if not done:
            nm = np.abs(np.einsum('ci,pik->cpk', CV, Xf)).sum(2).max(1)
            for ci in np.argsort(nm)[:3]:
                if nm[ci] < 2.01:
                    c = V2[ci]; Xs = [xint(ent, v) for v in verts]
                    # cX has numerators over 2N; ||cX||_1 < 2  <=>  sum |numerator| < 4N
                    if all(sum(abs(sum(c[a] * X[a][k] for a in range(4))) for k in range(4)) < 4 * N for X in Xs):
                        st['vec'] += 1; done = True; break
        if done:
            continue
        w = [hi[j] - lo[j] for j in range(4)]; j = w.index(max(w))
        if w[j] <= 1:
            return i, False, n, st
        mid = (lo[j] + hi[j]) // 2
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        stack.append((lo, tuple(h2))); stack.append((tuple(l3), hi))
    return i, True, n, st


def run_bb(C, thn, thd):
    with Pool(4) as pool:
        res = pool.map(solve, [(i, C[i], thn, thd) for i in range(len(C))])
    return res


# ---------------------------------------------------------------- 4. the bound is not vacuous
def check_example():
    from cp4.lattice import exact_min_and_minimal
    from cp4.exact import det as edet
    X = [[F(x) for x in r] for r in (['4/3', '2/3', '0', '0'], ['0', '0', '2/3', '-4/3'],
                                     ['0', '-4/3', '0', '2/3'], ['2/3', '0', '-4/3', '0'])]
    assert all(sum(abs(x) for x in r) == 2 for r in X)
    # a basis of Gamma_8: (1/2,1/2,0,0), (0,0,1/2,1/2), e1, e3
    h = F(1, 2)
    G = [[h, h, 0, 0], [0, 0, h, h], [1, 0, 0, 0], [0, 0, 1, 0]]
    assert abs(edet(G)) == F(1, P)
    Y = [[sum(G[i][k] * X[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    lam, mins = exact_min_and_minimal(Y)
    d = abs(edet(Y))
    assert lam == 2 and d == F(68, 81), (lam, d)
    return d, len(mins)


if __name__ == '__main__':
    t0 = time.time()
    check_group()
    C = cases()
    check_cover(C)
    print(f'group, unit shell, frame maps ok; 112 cases cover all 50176 patterns; {len(V)} vectors of norm <= 2',
          flush=True)
    res = run_bb(C, 81, 25)
    bad = [r for r in res if not r[1]]
    nodes = sum(r[2] for r in res); agg = {k: sum(r[3][k] for r in res) for k in ('dom', 'det', 'vec')}
    print(f'TH 81/25: {len(res) - len(bad)}/{len(res)} cases closed, {nodes} nodes, leaves {agg}', flush=True)
    assert not bad, bad[:3]
    d, m = check_example()
    print(f'example: admissible stratum-8 lattice, lambda1 = 2, det {d} ({m} minimal pairs)', flush=True)
    if '--control' in sys.argv:
        res = run_bb(C, 17, 5)
        op = sum(1 for r in res if not r[1])
        print(f'control TH 17/5: {op} cases open (expected 8)', flush=True)
        assert op == 8
    print(f'STRATUM8 PASS ({time.time() - t0:.0f}s)')
