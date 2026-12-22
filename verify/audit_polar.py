"""Check POLAR records by rank-based enumeration and scalar interpolation.

Only cell() supplies the ordering of vertex and tangent labels in the files.
Its output is checked here before using any certificate weights.
"""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path
import sys

import numpy as np
from sympy import Matrix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.polar import cell
from cp4.faces import _frame_order


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reduce_vector(v):
    g = gcd(*v)
    return tuple(x // g for x in v)


def rank(rows):
    """Fraction-free forward elimination on short integer rows."""
    basis = {}
    for row in rows:
        for i in range(len(row)):
            x = row[i]
            if x:
                if i not in basis:
                    basis[i] = row
                    break
                other = basis[i]
                row = [other[i]*a - x*b for a, b in zip(row, other)]
    return len(basis)


def extreme(A):
    # Each ray is stored by its evaluations on ALL inequalities.
    B = Matrix(A)
    indices = B.T.rref()[1]
    require(len(indices) == B.cols, 'lineality')
    start = B[list(indices), :]
    scores = B * start.inv() * abs(start.det())
    rays = {reduce_vector(list(map(int, row))) for row in scores.T.tolist()}
    active = list(indices)
    for k in range(len(A)):
        if k in indices:
            continue
        negative = [r for r in rays if r[k] < 0]
        if negative:
            positive = [r for r in rays if r[k] > 0]
            rays.difference_update(negative)
            for x, y in product(positive, negative):
                common = [A[j] for j in active if x[j] == y[j] == 0]
                if len(common) >= B.cols-2 and rank(common) == B.cols-2:
                    rays.add(reduce_vector([x[k]*b-y[k]*a for a, b in zip(x, y)]))
        active.append(k)
    return rays


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def certified_cell(C, masks, extra=None):
    vertices, tangent = cell(np.array(C), masks, extra)
    require(all(type(x) is int for v in [*vertices, *tangent] for x in v), 'noninteger labels')
    vertices = [tuple(v) for v in vertices]
    tangent = [tuple(v) for v in tangent]
    equations, inequalities = [], []
    for c, mask in zip(C, masks, strict=True):
        s = [(-1)**((mask >> j) & 1) for j in range(4)]
        equations.append([x*y for x in c for y in s])
        for j in range(4):
            inequalities.append([0]+[x*s[j] if i == j else 0 for x in c for i in range(4)])
    if extra:
        w, sign = extra
        inequalities.append([-1]+[x*y for x in w for y in sign])
    require(rank(tangent) == len(tangent) == 16-rank(equations), 'tangent dimension')
    require(all(dot(a, v) == 0 for a in equations for v in tangent), 'tangency')
    for h, *x in vertices:
        require(h > 0 and all(dot(a, x) == h for a in equations), 'support')
    basis = [vertices[0]] + [(0, *v) for v in tangent]
    # Reverse the input order and start with independent inequalities.
    A = [[dot(a, v) for v in basis] for a in reversed(inequalities)]
    expected = extreme(A)
    actual = {reduce_vector([dot(a, v) for a in reversed(inequalities)]) for v in vertices}
    require(actual == expected and len(actual) == len(vertices), 'incomplete vertices')
    return vertices, tangent


def determinant(X):
    a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p = X
    return (a*(f*(k*p-l*o)-g*(j*p-l*n)+h*(j*o-k*n))
            - b*(e*(k*p-l*o)-g*(i*p-l*m)+h*(i*o-k*m))
            + c*(e*(j*p-l*n)-f*(i*p-l*m)+h*(i*n-j*m))
            - d*(e*(j*o-k*n)-f*(i*o-k*m)+g*(i*n-j*m)))


def derivatives(X, v):
    # Exact on quartics. Return twelve times f'(0) and f''(0).
    a, b, c, d, e = [determinant([x+t*y for x, y in zip(X, v)]) for t in range(-2, 3)]
    return a-8*b+8*d-e, -a+16*b-30*c+16*d-e


def check_polynomial(vertices, tangent, p, s, record):
    if len(record) == 4:
        i, j, left, right = record
        require(0 <= i < j < len(vertices), 'split indices')
        a, b = vertices[i], vertices[j]
        mid = reduce_vector([b[0]*x+a[0]*y for x, y in zip(a, b)])
        for k, child in [(i, left), (j, right)]:
            part = vertices.copy()
            part[k] = mid
            check_polynomial(part, tangent, p, s, child)
        return
    weights, cuts = record
    require(all(type(w) is int for w in weights) and min(weights[-2:]) >= 0, 'weights')

    def direction(v):
        return [dot(v, col) for col in zip(*tangent)]

    upper, lower = weights[-2:]
    # Fold window derivatives into a single constant direction.
    factor = (1000000*upper-3*lower)*16*p**3*s
    U = [x+factor*y for x, y in zip(direction(weights[:-2]), vertices[0][1:])]
    curvature, squares = [], []
    for w, kind, v in cuts:
        require(type(w) is int and w >= 0 and all(type(x) is int for x in v), 'cut')
        if kind == 'H':
            curvature.append((w, direction(v)))
        else:
            require(kind == 'S' and len(v) == len(vertices), 'square')
            squares.append((w, v))

    @lru_cache(None)
    def value(indices):
        # Twice the homogeneous cubic at a sum of unit vectors.
        h, *X = map(sum, zip(*(vertices[i] for i in indices)))
        result = derivatives(X, U)[0]+48*vertices[0][0]*h**3*(2*lower-808221*upper)
        for w, v in curvature:
            result -= s*h*w*derivatives(X, v)[1]
        for w, v in squares:
            result -= 6*h*w*sum(vertices[i][0]*v[i] for i in indices)**2
        return result

    for i, j, k in combinations_with_replacement(range(len(vertices)), 3):
        delta = (value((i,j,k))-value((i,j))-value((i,k))-value((j,k))
                 +value((i,))+value((j,))+value((k,)))
        require(delta > 0, 'nonpositive third difference')
    value.cache_clear()


def audit(C, masks, p, record):
    vertices, tangent = certified_cell(C, masks)
    cert, *extra = record
    for s, proof in zip((-1, 1), cert, strict=True):
        if proof is not None:
            check_polynomial(vertices, tangent, p, s, proof)
        else:
            require(extra, 'missing orientation')
    if extra:
        w, branches = extra
        signed = set(C) | {tuple(-x for x in c) for c in C}
        require(any(w) and tuple(w) not in signed and
                any(tuple(a-b for a, b in zip(w, c)) in signed for c in signed), 'missing pair')
        pending = dict(branches)
        require(len(pending) == len(branches), 'duplicate pair branch')
        for j, sign in enumerate(product((-1, 1), repeat=4)):
            a = [x*y for x in w for y in sign]
            if any(dot(a, v[1:]) > v[0] for v in vertices):
                Z, L = certified_cell(C, masks, (w, sign))
                for s, proof, child in zip((-1, 1), cert, pending.pop(j), strict=True):
                    if proof is None:
                        check_polynomial(Z, L, p, s, child)
        require(not pending, 'extraneous pair branch')


def main():
    # A square cone with a redundant inequality exercises elimination
    # of dependent rows and the nonadjacent-ray test.
    square = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (2, 0, 0)]
    require(rank([square[0], square[1], square[-1]]) == 2, 'rank control')
    corners = {reduce_vector([dot(a, (1, x, y)) for a in square])
               for x, y in product((-1, 1), repeat=2)}
    require(extreme(square) == corners, 'square control')
    identity = tuple(int(i == j) for i in range(4) for j in range(4))
    require(derivatives(identity, identity) == (48, 144), 'quartic control')
    base = ROOT/'results'
    budget = json.loads((base/'exact_budget.json').read_text())['strata']
    expected = {(int(s), int(k), i) for s, data in budget.items()
                for k, rows in data['remaining'].items() for i, *_ in rows}
    cover = {}
    with (base/'exact_b1.jsonl').open() as f:
        for row in map(json.loads, f):
            cover[row['sid'], row['index']] = row
    counts = Counter()
    for suffix in ('2', '2_5', '3_11'):
        with (base/f'polar_{suffix}.jsonl').open() as f:
            for line in f:
                row = json.loads(line)
                if suffix == '2':
                    row.insert(0, 2)
                sid, k, i, *record = row
                expected.remove((sid, k, i))
                data = cover[sid, k]
                p = {2: 2, 3: 2, 5: 3, 11: 4}[sid]
                S = list(map(tuple, data['S']))
                C = [S[j] for j in _frame_order(S, p)]
                audit(C, data['kept'][i], p, record)
                counts[sid] += 1
                if sum(counts.values()) % 100 == 0:
                    print(counts, flush=True)
    require(counts == {2: 1146, 3: 30, 5: 678, 11: 131}, 'certificate count')
    require(expected == {(11, 200, 2)}, 'residual coverage')
    data = cover[11, 200]
    S = list(map(tuple, data['S']))
    certified_cell([S[j] for j in _frame_order(S, 4)], data['kept'][2])
    print(counts, 'and equality polytope')
    print('POLAR AUDIT PASS')


if __name__ == '__main__':
    main()
