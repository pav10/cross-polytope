"""Classify index-one local minima by coordinate orders. See STRATUM0 §6."""
import sys
from pathlib import Path
from fractions import Fraction
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from math import prod

import sympy as sp
from sympy.polys.rings import ring

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from cp4.lattice import exact_short_vectors

VERTICES = tuple(range(5))
EDGES = list(combinations(VERTICES, 2))
R, *T = ring("t0:6", sp.QQ)
Z = sp.Symbol("z")


def canonical(orders):
    # Relabel an oriented column to 01234, then forget signs and column order.
    images = []
    for order in orders:
        for first in (order, order[::-1]):
            labels = dict(zip(first, VERTICES))
            renamed = [tuple(labels[i] for i in col) for col in orders]
            images.append(tuple(sorted(min(c, c[::-1]) for c in renamed)))
    return min(images)


def representatives():
    columns = [c for c in permutations(VERTICES) if c < c[::-1]]
    for tail in combinations_with_replacement(columns, 3):
        orders = (VERTICES,) + tail
        if canonical(orders) == orders:
            yield orders


def gaps_by_cut(orders):
    groups = defaultdict(list)
    for j, order in enumerate(orders):
        for k in range(1, 5):
            side = order[:k] if k <= 2 else order[k:]
            groups[frozenset(side)].append((j, k))
    return groups


def vertices(orders, gaps):
    # Translate vertex 0 to the origin and use the other four as rows.
    rows = [[R.zero] * 4 for _ in VERTICES]
    for j, order in enumerate(orders):
        for k in range(1, 5):
            rows[order[k]][j] = rows[order[k-1]][j] + gaps[j, k]
    return rows


def determinant(orders, gaps):
    rows = vertices(orders, gaps)
    value = R.zero
    for p in permutations(range(4)):
        inversions = sum(p[i] > p[j] for i, j in combinations(range(4), 2))
        value += (-1)**inversions * prod(rows[i+1][j] - rows[0][j] for i, j in enumerate(p))
    return value


def check(orders):
    groups = gaps_by_cut(orders)
    private = {slots[0][0] for slots in groups.values() if len(slots) == 1}
    if len(private) < 4:
        return "column can vanish"

    # One variable per distinct cut. Each separated edge receives its total.
    m = len(groups)
    matrix = sp.Matrix([[int((u in cut) != (v in cut)) for cut in groups] + [2]
                        for u, v in EDGES])
    reduced, pivots = matrix.rref()
    if m in pivots or len(pivots) < 10:
        return "inconsistent or rank deficient"
    free = sorted(set(range(m)) - set(pivots))
    d = len(free)
    assert 0 <= d <= 3
    totals = dict(zip(free, T))
    for row, i in enumerate(pivots):
        totals[i] = R(reduced[row, m]) - sum(R(reduced[row, j])*totals[j] for j in free)
    if any(v.is_ground and v.LC < 0 for v in totals.values()):
        return "negative fixed total"

    gaps = {}
    transfers = iter(T[d:])
    for i, slots in enumerate(groups.values()):
        for slot in slots[:-1]:
            gaps[slot] = next(transfers)
        gaps[slots[-1]] = totals[i] - sum(gaps[s] for s in slots[:-1])
    assert next(transfers, None) is None
    f = determinant(orders, gaps)
    coeff = defaultdict(lambda: R.zero)
    for powers, scalar in f.items():
        tail = powers[d:]
        assert max(tail) <= 1
        coeff[tail] += R.term_new(powers[:d] + (0,)*(6-d), scalar)
    base = coeff.pop((0,)*(6-d), R.zero)
    if not base:
        return "zero base"
    equations = list(coeff.values())
    for poly in [base, *coeff.values()]:
        equations.extend(poly.diff(x) for x in T[:d])
    if any(e and e.is_ground for e in equations):
        return "constant contradiction"

    # z is the reciprocal of the signed determinant. Lex eliminates totals first.
    system = [e.as_expr() for e in equations if e] + [Z * base.as_expr() - 1]
    variables = sp.symbols("t0:6")[:d]
    basis = sp.groebner(system, *variables, Z, order="lex", domain=sp.QQ)
    last = basis.polys[-1].as_expr()
    assert last.free_symbols <= {Z}
    polynomial = sp.Poly(last, Z, domain=sp.QQ)
    if polynomial.degree() == 0:
        assert polynomial.as_expr() != 0
        return "unit ideal"
    roots = sp.polys.polytools.ground_roots(polynomial)
    assert sum(roots.values()) == polynomial.degree()
    for root in roots:
        assert root
        fibre = sp.groebner(basis.exprs + [Z-root], *variables, Z, order="lex", domain=sp.QQ)
        if abs(1/root) == sp.Rational(3, 2) and d == 3:
            # At this exceptional root t2 is ±1. Test both branches.
            assert fibre.contains(variables[2]**2 - 1)
            for sign in (-1, 1):
                branch = sp.groebner(fibre.exprs + [variables[2]-sign], *variables, Z,
                                     order="lex", domain=sp.QQ)
                assert any(branch.reduce(v.as_expr())[1].is_negative for v in totals.values())
            continue
        if any(len(slots) > 1 and fibre.reduce(totals[i].as_expr())[1].is_nonpositive
               for i, slots in enumerate(groups.values())):
            continue
        if impossible_gap(fibre, gaps):
            continue
        if abs(1/root) == sp.Rational(49, 54):
            # The balanced sum is independent of every transfer variable.
            rows = vertices(orders, gaps)
            vector = [a + b - c - e for a, b, c, e in zip(*rows[1:])]
            assert all(x.as_expr().free_symbols <= set(variables) for x in vector)
            norm = sum(abs(fibre.reduce(x.as_expr())[1]) for x in vector)
            assert norm == 2
            continue
        if abs(1/root) == sp.Rational(15, 16):
            assert f == base
            hessian = sp.hessian(sp.sign(root)*base.as_expr(), variables)
            block = hessian[:2, :2].applyfunc(lambda x: fibre.reduce(x)[1])
            assert block.det() < 0
            continue
        assert orders == WITNESS_ORDERS and f == -1, (orders, root, fibre)
        return "constant determinant one"
    return "all roots excluded"


def impossible_gap(fibre, gaps):
    # Lemma 2 forces a vanishing gap to be identically zero on the full
    # supporting family. Transfers are free, so only reduce total variables.
    for gap in gaps.values():
        expression = gap.as_expr()
        if expression.free_symbols <= set(fibre.gens):
            remainder = fibre.reduce(expression)[1]
            if remainder.is_negative or (gap and remainder == 0):
                return True
    return False


WITNESS_ORDERS = ((0, 1, 2, 3, 4), (0, 1, 4, 3, 2), (0, 2, 4, 3, 1), (0, 3, 4, 2, 1))


def witness():
    X = sp.Matrix([[1, 1, 15, 15], [3, 15, 1, 13], [7, 11, 13, 1], [15, 3, 5, 9]]) / 16
    assert X.det() == -1
    short = exact_short_vectors([[Fraction(x) for x in row] for row in X.tolist()])
    assert len(short) == 10 and all(length == 2 for _, length in short)
    points = sp.zeros(1, 4).col_join(X)
    assert all([points[i, j] for i in order] == sorted(set(points[:, j]))
               for j, order in enumerate(WITNESS_ORDERS))
    normals = []
    for i, j in EDGES:
        edge = points[j, :] - points[i, :]
        assert sum(map(abs, edge)) == 2
        q = sp.eye(5)[j, 1:] - sp.eye(5)[i, 1:]
        normals.append(list(q.T * edge.applyfunc(sp.sign)))
    # Cross-check the surviving family directly in the 16 matrix entries.
    contact_map = sp.Matrix(normals)
    solution, parameters = contact_map.gauss_jordan_solve(2 * sp.ones(10, 1))
    assert len(parameters) == 6
    family = sp.Matrix(4, 4, solution)
    assert family.det(method="berkowitz").expand() == -1
    multipliers = contact_map.T.gauss_jordan_solve(sp.Matrix(list(X.inv().T)))[0]
    assert 128 * multipliers == sp.Matrix([8, 14, 21, 21, 16, 24, 24, 32, 32, 64])


if __name__ == "__main__":
    witness()
    counts = Counter()
    for number, orders in enumerate(representatives(), 1):
        counts[check(orders)] += 1
        if number % 1000 == 0:
            print(number, "classes checked", flush=True)
    print(counts)
    assert sum(counts.values()) == 5097
    assert counts["constant determinant one"] == 1
    print("INDEX ONE PASS")
