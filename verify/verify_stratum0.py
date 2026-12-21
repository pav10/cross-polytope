"""Exact checks for Theorem 0 (docs/STRATUM0.md): no (N, Z)-maximal minimiser has a max-det frame of index 1.

The proof is theoretical [P]; this gate checks its finite ingredients and runs the cut construction on an
explicit index-one lattice.  Exact arithmetic throughout (Fractions); run from any directory:
    python3 verify/verify_stratum0.py            # < 5 s; prints STRATUM0 PASS

Checks (STRATUM0 §§2-4):
 1. The 15 cuts {A, A^c} of {0,...,4} have cut vectors delta_A in R^10 (one entry per pair) of rank 10, so the
    10 x 15 cut matrix has a 5-dimensional kernel.  Any set of DISTINCT cut columns then has nullity <= 5, and
    the cuts of one coordinate (a chain A_1 < A_2 < ... of lower sets) are pairwise distinct as partitions.
 2. Stratum 0 is the only stratum with p = 1, and its frame lattice is Z^4.
 3. An explicit admissible lattice with exactly ten minimal pairs, the A4 configuration {+-x_i, +-(x_i - x_j)}
    (det 1977/2048; not a minimum).  On it, exactly:
      * the ten contact functionals L_c(H) = sigma_c . (cH) are independent, so dim V_exact = 6;
      * the gap parametrisation of STRATUM0 §3 maps ker C (16 gaps, all distinct values in each column)
        injectively onto V_exact;
      * ker C has dimension 6 > 5, a cut repeats in two coordinates k != l, and
        H = w (e_k -+ e_l)^T is a nonzero rank-one matrix in V_exact (Lemma 4);
      * det(X + tH) is affine in t (here with nonzero slope, so X + tH lowers det at once: the lattice is not
        a local minimum, consistent with Theorem 0).
"""
import itertools, json, sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.exact import det, rank, nullspace
from cp4.lattice import exact_short_vectors

PAIRS = list(itertools.combinations(range(5), 2))


def delta(A):
    return [1 if ((i in A) != (j in A)) else 0 for (i, j) in PAIRS]


# ---------------------------------------------------------------- 1. the cut matrix
def check_cuts():
    cuts = [frozenset(A) | {0} for r in range(0, 4) for A in itertools.combinations(range(1, 5), r)]
    assert len(cuts) == 15 and len({frozenset(c) for c in cuts}) == 15
    C = [[F(delta(A)[e]) for A in cuts] for e in range(10)]
    assert rank(C) == 10
    assert len(nullspace(C, 15)) == 5
    # a chain of lower sets in one coordinate gives pairwise distinct partitions
    for order in itertools.permutations(range(5)):
        parts = {frozenset([frozenset(order[:t]), frozenset(order[t:])]) for t in range(1, 5)}
        assert len(parts) == 4
    return '10 x 15 cut matrix: rank 10, nullity 5; chain cuts distinct'


# ---------------------------------------------------------------- 2. stratum 0
def check_stratum():
    strata = json.loads((ROOT / 'data/strata.json').read_text())
    p1 = [s for s in strata if s['p'] == 1]
    assert [s['id'] for s in p1] == [0], p1
    # residue group of p*Gamma / p*Z^4 is trivial: Gamma = Z^4
    assert all(all(x % 1 == 0 for x in r) for r in p1[0]['residues'])
    return 'stratum 0 is the unique p = 1 stratum (Gamma = Z^4)'


# ---------------------------------------------------------------- 3. the explicit example
X0 = [['-1/4', '-1/2', '-1/8', '-9/8'],
      ['-1/8', '1/8', '-1', '-3/4'],
      ['-3/8', '-3/4', '-3/4', '-1/8'],
      ['-1', '-1/8', '-3/8', '-1/2']]


def sign(x):
    return (x > 0) - (x < 0)


def check_example():
    Y = [[F(v) for v in r] for r in X0]
    pts = [[F(0)] * 4] + Y                                    # x_0 = 0, x_1..x_4 = rows of Y
    assert det(Y) == F(1977, 2048) or det(Y) == -F(1977, 2048)
    # admissibility and the contact set, by the rigorous short-vector routine
    sv = exact_short_vectors(Y, R=2)
    assert min(n for _, n in sv) == 2 and all(n == 2 for _, n in sv)
    contacts = {tuple(q) for q, _ in sv}
    a4 = set()
    for i, j in PAIRS:
        c = [0] * 4
        if i:
            c[i - 1] += 1
        c[j - 1] -= 1
        c = tuple(c)
        a4.add(max(c, tuple(-x for x in c)))
    canon = lambda c: max(c, tuple(-x for x in c))
    assert {canon(c) for c in contacts} == a4 and len(contacts) == 10
    # no ties: every column has five distinct values, so sigma_c is the exact sign vector
    for k in range(4):
        assert len({pt[k] for pt in pts}) == 5

    # contact functionals on H (16 coordinates h_{ik}, i = 1..4 rows, k = columns); contact (i, j) <-> x_j - x_i
    def L(i, j):
        s = [sign(pts[j][k] - pts[i][k]) for k in range(4)]
        row = [F(0)] * 16
        for k in range(4):
            if j:
                row[4 * (j - 1) + k] += s[k]
            if i:
                row[4 * (i - 1) + k] -= s[k]
        return row
    Lmat = [L(i, j) for i, j in PAIRS]
    assert rank(Lmat) == 10
    V = nullspace(Lmat, 16)
    assert len(V) == 6

    # gap parametrisation: column k sorted, gap t = cut {points at the t lowest values}
    gaps = []                                                 # (k, lower set)
    order = []
    for k in range(4):
        o = sorted(range(5), key=lambda i: pts[i][k])
        order.append(o)
        for t in range(1, 5):
            gaps.append((k, frozenset(o[:t])))
    C = [[F(delta(A)[e]) for (_, A) in gaps] for e in range(10)]
    K = nullspace(C, 16)
    assert len(K) == 6

    def H_of(g):
        H = [[F(0)] * 4 for _ in range(5)]
        for k in range(4):
            val = F(0)
            for t, i in enumerate(order[k]):
                if t:
                    val += g[4 * k + t - 1]
                H[i][k] = val
        return [[H[i][k] - H[0][k] for k in range(4)] for i in range(1, 5)]   # h_0 = 0
    flat = lambda H: [x for r in H for x in r]
    imgs = [flat(H_of(g)) for g in K]
    assert rank(imgs) == 6                                     # injective
    assert rank(V + imgs) == 6                                 # image = V_exact
    for h in imgs:
        assert all(sum(a * b for a, b in zip(row, h)) == 0 for row in Lmat)

    # a repeated cut in two coordinates and the rank-one direction
    seen, rep = {}, None
    for idx, (k, A) in enumerate(gaps):
        key = frozenset([A, frozenset(range(5)) - A])
        if key in seen and gaps[seen[key]][0] != k:
            rep = (seen[key], idx)
            break
        seen.setdefault(key, idx)
    assert rep is not None
    g = [F(0)] * 16
    g[rep[0]], g[rep[1]] = F(1), F(-1)
    assert all(sum(C[e][c] * g[c] for c in range(16)) == 0 for e in range(10))
    H = H_of(g)
    assert any(x for r in H for x in r)
    assert rank(H) == 1
    (k, A), (l, B) = gaps[rep[0]], gaps[rep[1]]
    w = [F(int(i not in A) - int(0 not in A)) for i in range(1, 5)]
    eps = 1 if A == B else -1                                  # same lower set or complementary
    assert H == [[w[i] if c == k else (-eps * w[i] if c == l else F(0)) for c in range(4)] for i in range(4)]
    assert rank([flat(H)] + V) == 6                            # H in V_exact

    # det is affine along H: det(Y + tH) at t = 0, 1, 2, 3 has vanishing second differences
    d = [det([[Y[i][c] + t * H[i][c] for c in range(4)] for i in range(4)]) for t in range(4)]
    assert d[2] - 2 * d[1] + d[0] == 0 and d[3] - 2 * d[2] + d[1] == 0
    slope = d[1] - d[0]
    return (f'example det 1977/2048: 10 contacts = A4, dim V_exact = 6 = dim ker C, repeated cut '
            f'{sorted(A)} in coordinates {k},{l}, rank-one H in V_exact, det slope {slope} along H')


if __name__ == '__main__':
    for f in (check_cuts, check_stratum, check_example):
        print(f.__name__, ':', f(), flush=True)
    print('STRATUM0 PASS')
