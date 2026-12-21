"""Necessary supporting signs below D = 81/100. See STRATUM14_SIGNS.md."""
from functools import lru_cache
from itertools import combinations, product

# Each bit describes a possible pair of supporting signs of u and w.
PAIRS = [(s, tuple(x if j in H else -x for j, x in enumerate(s)), H)
         for s in product((-1, 1), repeat=4) for H in combinations(range(4), 2)]
FULL = (1 << len(PAIRS)) - 1
SUPPORT = [{s: sum(1 << i for i, pair in enumerate(PAIRS) if pair[r] == s)
            for s in product((-1, 1), repeat=4)} for r in range(2)]


@lru_cache(maxsize=13122)
def block(first, second, agreement):
    """Frame signs are exact, so zero never counts as strictly positive."""
    result = 0
    for i, (s, _, H) in enumerate(PAIRS):
        good = sum(row[j] == s[j] for j in range(4) if (j in H) == agreement
                   for row in (first, second))
        if good >= 3:
            result |= 1 << i
    return result


def short_indices(order, S):
    rows = [tuple(S[i]) for i in order]
    if rows[:4] != [tuple(5*int(i == j) for j in range(4)) for i in range(4)]:
        raise ValueError('expected positive ordered frame rows')
    if any((b-a) % 5 or (c-2*a) % 5 or (d-2*a) % 5 for a, b, c, d in rows):
        raise ValueError('contact outside the canonical stratum 14 lattice')
    return {rows.index(v): r for r, v in enumerate(((1, 1, 2, 2), (2, 2, -1, -1))) if v in rows}


def compatible(signs, indices):
    options = FULL
    if 0 in signs and 1 in signs:
        options &= block(signs[0], signs[1], True)
    if 2 in signs and 3 in signs:
        options &= block(signs[2], signs[3], False)
    for i, r in indices.items():
        if i in signs:
            options &= SUPPORT[r].get(signs[i], 0)
    return bool(options)
