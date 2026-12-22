"""Small exact critical ideals for B1 masks. See docs/EXACT_B1.md §5."""
from functools import lru_cache
from itertools import combinations, product

import numpy as np
from sympy import QQ, ZZ, Poly, Rational, Symbol
from sympy.polys.groebnertools import groebner
from sympy.polys.matrices import DomainMatrix
from sympy.polys.rings import ring

from .contact_reduction import cross3
from .exact_b1 import sign_rows


def normals(rows):
    a = np.array(list(combinations(rows, 3)), dtype=np.int64)
    U = cross3(*a.transpose(1, 0, 2))
    U = U[U.any(1)]
    U //= np.gcd.reduce(abs(U), axis=1)[:, None]
    U *= np.sign(U[np.arange(len(U)), (U != 0).argmax(1)])[:, None]
    return np.unique(U, axis=0)


V = normals([(1, *s) for s in product((-1, 1), repeat=3)])


def basis(C, S, U, B):
    # A rank-one matrix u v^T is tangent exactly when (c.u)(s.v)=0.
    i, j = np.where(B @ (S @ V.T != 0) == 0)
    R = (U[i, :, None] * V[j, None, :]).reshape(-1, 16).tolist()
    A = (C[:, :, None] * S[:, None, :]).reshape(-1, 16).tolist()
    # int(): with python-flint installed sympy's ZZ elements are flint.fmpz, which Fraction() rejects
    H = [[int(v) for v in h] for h in DomainMatrix.from_list([a + [-1] for a in A], ZZ).nullspace().to_list()]
    t = H.pop()
    if not t[-1] or any(h[-1] for h in H):
        raise ValueError('inconsistent affine system')
    if not H:
        return t[:-1], t[-1], [], 0
    T = R + [h[:-1] for h in H]
    piv = DomainMatrix.from_list(T, ZZ).transpose().rref_den()[2]
    L = [T[k] for k in piv]
    if len(L) != len(H) or any(sum(v*w for v, w in zip(x, y)) for x in A for y in L):
        raise ValueError('invalid tangent basis')
    return t[:-1], t[-1], L, sum(k < len(R) for k in piv)


@lru_cache(None)
def ctx(d):
    return ring(','.join('x%d' % i for i in range(max(d, 1))), QQ, order='grevlex')


def determinant(x, L):
    R, *y = ctx(len(L))
    Z = [R(a) + sum(b*v for b, v in zip(row, y) if b)
         for a, row in zip(x, zip(*L))]

    def minors(i):
        return [Z[i+a]*Z[i+4+b] - Z[i+b]*Z[i+4+a] for a, b in combinations(range(4), 2)]

    a, b, c, d, e, f = minors(0)
    g, h, i, j, k, l = minors(8)
    return a*l - b*k + c*j + d*i - e*h + f*g


def outside(f, G, t, p):
    """Prove exclusion of both determinant windows by a relation modulo G."""
    R = f.ring
    a, b = (2*p)**4, t**4*p
    if f.is_ground:
        value = abs(f.get((0,)*R.ngens, 0))*a
        return 3*value < 2*b or 1000000*value > 808221*b
    # Eliminate by incremental exact row reduction of powers of f.
    univar, D = ring('D', QQ)
    pivots = {}
    power = R.one
    for j in range(13):
        v, q = power, D**j
        while v and v.LM in pivots:
            w, h = pivots[v.LM]
            c = v.LC
            v, q = v - c*w, q - c*h
        if not v:
            if not q:
                raise ArithmeticError('trivial relation')
            P = Poly(q.as_expr(), Symbol('D'), domain=QQ)
            lo, hi = Rational(2*b, 3*a), Rational(808221*b, 1000000*a)
            return P.count_roots(lo, hi) == 0 and P.count_roots(-hi, -lo) == 0
        pivots[v.LM] = v.monic(), q.quo_ground(v.LC)
        power = (power*f).rem(G) if G else power*f
    return False


def classify(C, p, U, B, masks):
    x, t, L, r = basis(C, sign_rows(masks), U, B)
    d = len(L)
    k = d-r
    if k > 4 or (not r and k > 3):
        return d, r, 'later'
    R, *y = ctx(k)
    F = {}
    if d:
        for powers, val in determinant(x, L).items():
            F.setdefault(powers[:r], {})[powers[r:] or (0,)] = val
        F = {key: R.from_dict(poly) for key, poly in F.items()}
        f0 = F.pop((0,)*r, R.zero)
    else:
        from .exact import det
        f0 = R(int(det([x[j:j+4] for j in range(0, 16, 4)])))
    # Flat criticality requires all nonconstant shear coefficients
    # and all their transverse derivatives, including those of f0.
    eqs = list(F.values()) + [g.diff(v) for g in [f0, *F.values()] for v in y[:k]]
    eqs = list(dict.fromkeys(g.monic() for g in eqs if g))
    if R.one in eqs:
        return d, r, 'empty'
    G = groebner(eqs, R) if eqs else []
    if R.one in G:
        return d, r, 'empty'
    f0 = f0.rem(G) if G else f0
    return d, r, 'clear' if outside(f0, G, t, p) else 'open'


def forced_slice(C, masks, p, relations):
    """Keep the original stationarity equations on a smaller forced face."""
    S = sign_rows(masks)
    A = (C[:, :, None] * S[:, None, :]).reshape(-1, 16).tolist()
    extra = set()
    for centre, terms in relations:
        for i, e in terms:
            for j in range(4):
                if S[i, j] != e*S[centre, j]:
                    extra.add(tuple(int(C[i, k]) if h == j else 0
                                    for k in range(4) for h in range(4)))
    if not extra:
        return 'later'
    H = DomainMatrix.from_list([a+[-1] for a in A] + [list(a)+[0] for a in sorted(extra)],
                               ZZ).nullspace().to_list()
    if not H or not H[-1][-1]:
        return 'inconsistent'
    x = H.pop()
    t = x.pop()
    L = [a[:-1] for a in H]
    if len(L) > 3:
        return 'later'
    R, *_ = ctx(len(L))
    eqs = []
    for v in DomainMatrix.from_list(A, ZZ).nullspace().to_list():
        f = determinant(x, L+[v])
        g = R.from_dict({a[:-1] or (0,): b for a, b in f.items() if a[-1] == 1})
        if g:
            eqs.append(g.monic())
    if not eqs:
        return 'later'
    G = groebner(eqs, R)
    if R.one in G:
        return 'empty'
    f0 = R.from_dict({a[:-1] or (0,): b for a, b in f.items() if not a[-1]})
    return 'clear' if outside(f0.rem(G), G, t, p) else 'open'


def mean_indices(C):
    from .contact_reduction import forced_faces
    rows = [tuple(map(int, x)) for x in C]
    index = {tuple(e*v for v in row): (i, e) for i, row in enumerate(rows) for e in (-1, 1)}
    return [(index[m][0], [index[x] for x in rel])
            for _, (m, rels) in forced_faces(rows) for rel in rels]
