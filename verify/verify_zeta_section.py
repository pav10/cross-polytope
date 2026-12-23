"""Second check of the computations of paper Section 3 (the lattice Lambda_zeta), in the paper's notation.

The external checker verify/verify_audit.py checks these facts in the audit note's coordinates. This script
checks them again from the statements of the paper (Theorem family, Proposition contacts, Lemma kkt, the rank and
the kernel, the identity (detidentity)), with sympy and exact rationals. It enumerates the Wolff set T of Lemma
descent itself, from its definition, over the representatives 0 <= q_1 <= ... <= q_4 <= 24 under signed
permutations, and compares it with the list of the audit checker (1 156 pairs). zeta is handled exactly through the interval [5239/10000, 131/250], which contains it as the only root of
z^3 - 6z + 3: a polynomial is positive at zeta if it has no root in (5239/10000, 131/250] (Sturm) and is positive at
131/250. The bound 8 + 5239/5000 of Proposition contacts is attained at 5239/10000 by q = (-1, 0, 0, 1),
with norm 8 + 2 zeta, so the inequality is strict only because zeta > 5239/10000.
Prints ZETA SECTION PASS (about 6 s).
"""
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, permutations, product
import math
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'verify'))
from verify_audit import finite_tests  # noqa: E402  (read-only external checker; only its list T is used)

z, u, v = sp.symbols('z u v')
M = sp.Matrix([[2 - 2*z, 2 + z, -2 - z, -2], [2*z - 4, -2*z, 2, -2],
               [-2*z, -2*z, 2*z - 4, 4 - 2*z], [2 - 2*z, 2 + z, 2, 2 + z]])  # M(z) = 4 B(z)
CUBIC = sp.Poly(z**3 - 6*z + 3, z)
TABLE = [  # q, sigma_q, lambda_q(z)  (Table contacts)
    ('0001', '++++', 29 - 56*z + 26*z**2), ('0010', '---+', -8 + 12*z + 22*z**2),
    ('0011', '-+-+', 10 - 8*z + 2*z**2), ('0100', '--+-', 4 + 4*z + 10*z**2),
    ('0101', '-+++', 24 - 28*z + 10*z**2), ('0110', '---+', 14 + 8*z - 22*z**2),
    ('0111', '-+++', 3 + 4*z - 4*z**2), ('1000', '++--', 29 - 56*z + 26*z**2),
    ('1001', '++-+', -9 + 40*z - 22*z**2), ('1010', '-+-+', 10 - 8*z + 2*z**2),
    ('1100', '-+--', 24 - 28*z + 10*z**2), ('1101', '-++-', -11 + 40*z - 8*z**2),
    ('1110', '-+--', 3 + 4*z - 4*z**2), ('1111', '-+-+', sp.Integer(3)), ('1211', '-++-', sp.Integer(3))]
TABLE = [([int(c) for c in q], [1 if c == '+' else -1 for c in s], lam) for q, s, lam in TABLE]


def in_T(q):
    """q in T: for every i with q_i != 0, the only integer points of P_i(q) are 0 and its vertices."""
    for i in range(4):
        if not q[i]:
            continue
        for t in range(-abs(q[i]) + 1, abs(q[i])):  # w_i = t = beta q_i with 0 < |beta| < 1
            if t == 0:
                continue
            beta = Fr(t, q[i])
            r = 1 - abs(beta)
            choices = []
            for j in range(4):
                if j != i:
                    c = beta * q[j]
                    choices.append([(w, abs(w - c)) for w in range(math.floor(c - r), math.ceil(c + r) + 1)
                                    if abs(w - c) <= r])
            for combo in product(*choices):
                if sum(e for _, e in combo) <= r:
                    return False
    return True


def wolff_set():
    """All pairs +-q of T, enumerated over representatives 0 <= q_1 <= ... <= q_4 <= 24 (Lemma descent)."""
    units = {tuple(int(i == j) for j in range(4)) for i in range(4)}
    out = set()
    for rep in combinations_with_replacement(range(25), 4):
        if not any(rep) or rep in units or not in_T(rep):
            continue
        for perm in permutations(range(4)):
            for sg in product((1, -1), repeat=4):
                q = tuple(sg[k] * rep[perm[k]] for k in range(4))
                out.add(max(q, tuple(-x for x in q)))
    return out


def row(q, Z):
    return [sum(q[i] * Z[i, j] for i in range(4)) for j in range(4)]


def main():
    # Theorem family: admissibility on [1/2, 2/3] through the 1 156 pairs, and det B(z) = -d(z)
    T = wolff_set()
    assert len(T) == 1156
    assert T == {max(tuple(q), tuple(-x for x in q)) for q in finite_tests()[0]}  # the list of the audit checker
    M1121 = M.subs(z, sp.Rational(11, 21))
    for q in T:
        tau = [1 if x >= 0 else -1 for x in row(q, M1121)]
        for z0 in (sp.Rational(1, 2), sp.Rational(2, 3)):
            assert sum(t * x for t, x in zip(tau, row(q, M.subs(z, z0)))) >= 8, q
    d = (16 - 12*z + 12*z**2 - z**4) / 16
    assert sp.expand((M / 4).det() + d) == 0
    dd = sp.diff(d, z)
    assert sp.expand(dd + (z**3 - 6*z + 3) / 4) == 0 and sp.expand(sp.diff(d, z, 2) - sp.Rational(3, 4) * (2 - z**2)) == 0
    assert CUBIC.eval(sp.Rational(1, 2)) == sp.Rational(1, 8) and CUBIC.eval(sp.Rational(2, 3)) == sp.Rational(-19, 27)
    assert sp.rem(sp.Poly(16 * d - (16 - 9*z + 6*z**2), z), CUBIC).is_zero

    # Proposition contacts
    for q, s, _ in TABLE:
        r = row(q, M)
        assert sp.expand(sum(a * b for a, b in zip(s, r)) - 8) == 0
        for z0 in (sp.Rational(1, 2), sp.Rational(2, 3)):
            assert all(a * b.subs(z, z0) >= 0 for a, b in zip(s, r))
        assert all(sp.Poly(b, z).degree() <= 1 and not sp.Poly(b, z).is_zero for b in r)  # affine, nonzero at zeta
    lo, hi = sp.Rational(5239, 10000), sp.Rational(131, 250)
    assert CUBIC.eval(lo) > 0 > CUBIC.eval(hi)  # zeta lies in [lo, hi], and is its only root of the cubic there
    assert CUBIC.count_roots(lo, hi) == 1

    def positive_at_zeta(P):
        """P(zeta) > 0 for P in Q[z], exactly: zeta lies in (lo, hi], P has no root there and P(hi) > 0."""
        P = sp.Poly(P, z)
        return P.count_roots(lo, hi) == (1 if P.eval(lo) == 0 else 0) and P.eval(hi) > 0

    Minv = M.inv()
    caps = [sp.Rational(19, 10), sp.Rational(11, 4), sp.Rational(17, 10), sp.Rational(19, 10)]
    for j in range(4):
        for i in range(4):
            num, den = sp.fraction(sp.cancel(Minv[i, j]))
            assert positive_at_zeta(den**2)
            assert positive_at_zeta(sp.expand(caps[j]**2 * den**2 - 64 * num**2))  # 8 |M^-1_ij| < cap_j
    table = {tuple(q) for q, _, _ in TABLE}
    gap = 8 + sp.Rational(5239, 5000)
    for q in product((-1, 0, 1), (-2, -1, 0, 1, 2), (-1, 0, 1), (-1, 0, 1)):
        if not any(q) or q in table or tuple(-x for x in q) in table:
            continue
        r = row(q, M)
        signs = [1 if positive_at_zeta(x) else -1 if positive_at_zeta(-x) else 0 for x in r]
        assert 0 not in signs or all(sp.expand(x) == 0 for x, e in zip(r, signs) if e == 0)
        assert positive_at_zeta(sp.expand(sum(e * x for e, x in zip(signs, r)) - gap)), q

    # Lemma kkt: -cofactors = sum lambda_q q_i sigma_qj modulo the cubic; lambda_q > 0 on [1/2, 2/3]
    adj = M.adjugate()  # Df(M)[H] = -tr(adj(M) H) = -sum_ij adj(M)_ji H_ij
    for i in range(4):
        for j in range(4):
            lhs = -adj[j, i]
            rhs = sum(lam * q[i] * s[j] for q, s, lam in TABLE)
            assert sp.rem(sp.Poly(sp.expand(lhs - rhs), z), CUBIC).is_zero, (i, j)
    for _, _, lam in TABLE:
        P = sp.Poly(lam, z)
        pts = [sp.Rational(1, 2), sp.Rational(2, 3)] + [r for r in sp.solve(sp.diff(lam, z), z)
                                                          if sp.Rational(1, 2) <= r <= sp.Rational(2, 3)]
        assert min(P.eval(p) for p in pts) > 0

    # rank 13, kernel <M1, U, V>, identity (detidentity)
    R = sp.Matrix([[q[i] * s[j] for i in range(4) for j in range(4)] for q, s, _ in TABLE])
    assert R.rank() == 13
    M1 = sp.Matrix(4, 4, lambda i, j: sp.diff(M[i, j], z))
    U = sp.Matrix([[0, -1, -1, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 1, 0, -1]])
    V = sp.Matrix([[1, 0, 0, 1], [0, 0, -1, -1], [0, 0, 0, 0], [-1, 0, 1, 0]])
    K = sp.Matrix([list(X.reshape(1, 16)) for X in (M1, U, V)])
    assert K.rank() == 3 and (R * K.T).is_zero_matrix
    lhs = -(M + u * U + v * V).det()
    rhs = 256 * d + 16 * (z**2 - 2*z + 2) * u**2 + 16 * z**2 * u * v + 8 * (z**2 - 2*z + 4) * v**2
    assert sp.expand(lhs - rhs) == 0
    print('ZETA SECTION PASS')


if __name__ == '__main__':
    main()
