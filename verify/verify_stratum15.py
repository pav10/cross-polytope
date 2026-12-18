"""Exact checks for docs/STRATUM15.md (stratum 15: set-up, short vectors, axis case).

Run from any directory: python3 verify/verify_stratum15.py   (a few seconds; prints STRATUM15 PASS)
  * the relabelling (frame coordinates (3,1,2,4) -> (1,2,3,4)) maps the residues of stratum 15 in data/strata.json
    onto Gamma = Z^4 + Z(0,1/3,1/3,1/3) + Z(1/2,0,0,1/2);
  * Gamma is preserved by c_1 -> -c_1 and by swapping c_2, c_3;
  * the numbers of vectors of Gamma (mod +-, without +-e_i) of frame norm 1, 4/3, 5/3, 2 (STRATUM15 §2 table);
  * the per-coordinate form of the near-shell vectors A_eps (§2), on an exact rational grid;
  * the axis case (§3): the frame X_1 = (2/3, -2/3, 0, +-2/3), X_2..4 = 2e_1, 2e_2, 2e_3 is admissible with
    lambda_1 = 2, 16 minimal pairs and det 8/9 (exact short vectors), and on an exact grid the two A_eps force
    |y_2| + |y_3| <= 4/3 (the proof is by hand in §3; the grid is a sanity check)."""
import sys, json, itertools
from fractions import Fraction as F
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.lattice import exact_min_and_minimal
from cp4.exact import det

G3, G2 = (F(0), F(1, 3), F(1, 3), F(1, 3)), (F(1, 2), F(0), F(0), F(1, 2))


def frac(x):
    return x - (x.numerator // x.denominator)


def gamma_residues():
    return {tuple(frac(a * u + b * v) for u, v in zip(G3, G2)) for a in range(3) for b in range(2)}


def vectors(bound):
    out = set()
    for off in gamma_residues():
        for z in itertools.product(range(-3, 4), repeat=4):
            c = tuple(o + k for o, k in zip(off, z))
            n = sum(abs(x) for x in c)
            if 1 <= n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                out.add(max(c, tuple(-x for x in c)))
    return out


def l1(v):
    return sum(abs(x) for x in v)


def check():
    st = json.loads((ROOT / 'data/strata.json').read_text())[15]
    assert st['id'] == 15 and st['p'] == 6
    old = {tuple(F(x, 6) for x in r) for r in st['residues']}
    perm = (2, 0, 1, 3)                                   # new coordinate i = old coordinate perm[i]
    assert {tuple(r[perm[i]] for i in range(4)) for r in old} == gamma_residues()
    R = gamma_residues()
    assert {(frac(-r[0]),) + r[1:] for r in R} == R                       # c_1 -> -c_1
    assert {(r[0], r[2], r[1], r[3]) for r in R} == R                     # swap c_2, c_3
    V = vectors(F(2))
    count = {}
    for c in V:
        count[l1(c)] = count.get(l1(c), 0) + 1
    assert count == {F(1): 3, F(4, 3): 5, F(5, 3): 7, F(2): 38}, count
    # per-coordinate form of A_eps = eps/2 X1 + 1/3 X2 + 1/3 X3 - 1/6 X4 at one coordinate (x = 0 where P4 > 0):
    # 6|A_eps| = Pos + Neg - 2 min(Pos, Neg); the cost min(Pos, Neg) is min(2Q, P4) on S4, min(2Q, 3|x|) where eps*x < 0
    g = [F(k, 4) for k in range(-8, 9)]
    for eps in (1, -1):
        for x, q, p4 in itertools.product(g, [F(k, 4) for k in range(0, 9)], [F(k, 4) for k in range(0, 9)]):
            if x != 0 and p4 != 0:
                continue
            terms = [3 * eps * x, 2 * q, -p4]
            pos = sum(t for t in terms if t > 0); neg = -sum(t for t in terms if t < 0)
            cost = min(pos, neg)
            want = min(2 * q, p4) if p4 > 0 else (min(2 * q, 3 * abs(x)) if eps * x < 0 else 0)
            assert cost == want, (eps, x, q, p4)
    # axis case: extremal frame
    Bm = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [F(1, 2), F(2, 3), F(2, 3), F(1, 6)]]
    assert abs(det(Bm)) == F(1, 6)
    for sg in (1, -1):
        X = [[F(2, 3), F(-2, 3), 0, sg * F(2, 3)], [2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0]]
        Y = [[sum(F(Bm[i][k]) * X[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        lam, mins = exact_min_and_minimal(Y)
        assert lam == 2 and len(mins) == 16 and abs(det(X)) / 6 == F(8, 9), (lam, len(mins))
    # axis case, the two A_eps on a grid of X_1 = (y2, y3, 0, xi) with |y2|+|y3|+|xi| = 2
    step = F(1, 24)
    for i, j in itertools.product(range(-48, 49), repeat=2):
        y2, y3 = i * step, j * step
        if abs(y2) + abs(y3) > 2:
            continue
        xi = 2 - abs(y2) - abs(y3)
        ok = all(l1([eps * y2 / 2 + F(2, 3), eps * y3 / 2 + F(2, 3), F(-1, 3), eps * xi / 2]) >= 2 for eps in (1, -1))
        if ok:
            assert abs(y2) + abs(y3) <= F(4, 3), (y2, y3)


def check_candidate():
    """STRATUM15 §4b: an exact admissible lattice of stratum 15 with det 544/625 and 14 minimal pairs."""
    from cp4.lattice import exact_short_vectors
    B = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [F(1, 2), F(2, 3), F(2, 3), F(1, 6)]]
    X = [[F(8, 5), F(-2, 5), 0, 0], [0, F(1, 5), F(9, 5), 0], [F(3, 5), 1, F(1, 5), F(1, 5)], [0, 0, F(2, 5), F(8, 5)]]
    Y = [[sum(F(B[i][k]) * X[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    assert abs(det(Y)) == F(544, 625)
    sv = exact_short_vectors(Y, R=2, cap=20)
    assert len(sv) == 14 and all(n == 2 for _, n in sv)
    cs = [[sum(F(q[i]) * F(B[i][k]) for i in range(4)) for k in range(4)] for q, _ in sv]
    assert max(abs(det(list(Q))) for Q in itertools.combinations(cs, 4)) == 1


if __name__ == '__main__':
    check()
    check_candidate()
    print('STRATUM15 PASS')
