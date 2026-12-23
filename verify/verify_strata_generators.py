"""Second classification of the 39 strata (paper Theorem strata), by generators; independent of cp4.strata.

A lattice Gamma with Z^4 c Gamma, [Gamma : Z^4] = p, corresponds to a subgroup G of (Z/pZ)^4 of order p
(Gamma = Z^4 + G/p), and Gamma has no nonzero point in the interior of C_4 iff every nonzero r in G has Lee
weight w(r) = sum_i min(r_i, p - r_i) >= p. Every subgroup of such a G has the property, so G is built from
cyclic groups <r> with the property by adding generators one at a time, discarding a group as soon as it has an
element of small weight or an order that does not divide p. The script counts the groups of order exactly p
for p <= 24 and their classes under the 384 signed permutations of the coordinates.
Expected (paper Table strata): 39 classes, 1040 lattices, indices 1-10, 12, 16, 18, with the per-index counts
of data/strata.json. Prints STRATA GENERATORS PASS.
Standard library only, about 1 min.
"""
from itertools import permutations, product
import sys

SIGNED = [(perm, sg) for perm in permutations(range(4)) for sg in product((1, -1), repeat=4)]


def classify(p):
    def w(r):
        return sum(min(x, p - x) for x in r)

    def add(a, b):
        return tuple((x + y) % p for x, y in zip(a, b))

    zero = (0,) * 4
    good = {}
    for r in product(range(p), repeat=4):  # cyclic groups with the property
        if r == zero:
            continue
        H, x = {zero}, r
        while x != zero:
            if w(x) < p:
                break
            H.add(x)
            x = add(x, r)
        else:
            if p % len(H) == 0:
                good[r] = frozenset(H)
    groups, frontier = {frozenset({zero})}, [frozenset({zero})]
    while frontier:
        new = []
        for H in frontier:
            for r, C in good.items():
                if r in H:
                    continue
                K = frozenset(add(a, b) for a in H for b in C)  # H + <r>
                if p % len(K) or K in groups:
                    continue
                if all(k == zero or w(k) >= p for k in K):
                    groups.add(K)
                    new.append(K)
        frontier = new
    full = [G for G in groups if len(G) == p]
    seen, classes = set(), 0
    for G in full:
        if G in seen:
            continue
        classes += 1
        for perm, sg in SIGNED:
            seen.add(frozenset(tuple((sg[i] * r[perm[i]]) % p for i in range(4)) for r in G))
    return classes, len(full)


# index p: (classes, lattices), as in data/strata.json (scripts/make_strata.py, by Hermite normal forms)
EXPECTED = {1: (1, 1), 2: (3, 11), 3: (2, 24), 4: (7, 73), 5: (2, 56), 6: (4, 160), 7: (1, 96), 8: (9, 229),
            9: (2, 72), 10: (1, 96), 12: (2, 128), 16: (4, 86), 18: (1, 8)}


def main():
    found = {}
    for p in range(1, 25):
        c, l = classify(p)
        if c:
            found[p] = (c, l)
        print(f'p = {p:2d}: {c} classes, {l} lattices', flush=True)
    total_c, total_l = sum(c for c, _ in found.values()), sum(l for _, l in found.values())
    ok = found == EXPECTED and (total_c, total_l) == (39, 1040)
    print(total_c, total_l, sorted(found))
    if not ok:
        sys.exit('STRATA GENERATORS FAIL')
    print('STRATA GENERATORS PASS')


if __name__ == '__main__':
    main()
