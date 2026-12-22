#!/usr/bin/env python3
"""Exact check of the finite claim behind index one (paper Lemma A-config; THEORY Thm 7.1).

Claim: let S0 be a set of pairwise non-parallel vectors of {-1,0,1}^4 that contains e1..e4 and in which
every 4x4 determinant is 0 or +-1. Then |S0| <= 10, and if |S0| = 10 there are y1..y4 in Z^4 with
S0 u -S0 = {+-(y_j - y_i) : 0 <= i < j <= 4}, y0 = 0.

Method: backtracking over the 36 remaining pairs in a fixed order, testing all new quadruples with exact
integer determinants (fraction-free); every set of size 10 is matched to the A4 form by trying all
quadruples of its elements with all signs. Control: the A4 set {e_j - e_i} must occur among the size-10 sets.
Replaces the missing maxdet_theory.py (THEORY.md §7). About 10 s.
"""
import itertools, sys


def det4(m):
    # exact integer determinant by cofactor expansion
    def det(a):
        if len(a) == 1:
            return a[0][0]
        return sum((-1) ** j * a[0][j] * det([r[:j] + r[j + 1:] for r in a[1:]]) for j in range(len(a)))
    return det([list(r) for r in m])


def neg(v):
    return tuple(-x for x in v)


def main():
    vecs = []
    for v in itertools.product((-1, 0, 1), repeat=4):
        if any(v) and neg(v) not in vecs:
            vecs.append(v)
    assert len(vecs) == 40
    E = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    cand = [v for v in vecs if v not in E and neg(v) not in E]
    assert len(cand) == 36
    cache = {}

    def D(q):
        k = tuple(sorted(q))
        if k not in cache:
            cache[k] = det4(k)
        return cache[k]

    def ok(fam, v):
        return all(abs(D(t + (v,))) <= 1 for t in itertools.combinations(fam, 3))

    leaves = []

    def bt(fam, start):
        for i in range(start, len(cand)):
            if ok(fam, cand[i]):
                bt(fam + [cand[i]], i + 1)
        if not any(ok(fam, v) for v in cand if v not in fam):
            leaves.append(list(fam))

    bt(list(E), 0)
    sizes = {}
    for f in leaves:
        sizes[len(f)] = sizes.get(len(f), 0) + 1
    print('inclusion-maximal sets by size:', sorted(sizes.items()))
    assert max(sizes) == 10, 'a set larger than 10 exists'

    def pairs(S):
        return {frozenset([tuple(v), neg(v)]) for v in S}

    ten = [f for f in leaves if len(f) == 10]
    for f in ten:
        P = pairs(f)
        found = False
        for ys in itertools.combinations(f, 4):
            for sg in itertools.product((1, -1), repeat=4):
                y = [tuple(s * x for x in v) for s, v in zip(sg, ys)]
                pts = [(0, 0, 0, 0)] + y
                S = {tuple(a - b for a, b in zip(pts[j], pts[i])) for i in range(5) for j in range(i + 1, 5)}
                if pairs(S) == P:
                    found = True
                    break
            if found:
                break
        assert found, f'size-10 set not of A4 form: {f}'
    # control: the A4 set built from e1..e4 is among them
    pts = [(0, 0, 0, 0)] + E
    a4 = pairs({tuple(a - b for a, b in zip(pts[j], pts[i])) for i in range(5) for j in range(i + 1, 5)})
    assert any(pairs(f) == a4 for f in ten), 'control: A4 set missing'
    print(f'{len(ten)} sets of size 10, all of A4 form; control A4 set present')
    print('INDEX ONE CONFIG PASS')


if __name__ == '__main__':
    sys.exit(main())
