"""Replay contact reductions on the saved Stage-A inputs, using integer arithmetic."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.contact_reduction import PAPER_SKIP, parity_classes, reduce_sets
from cp4.contacts import enumerate_contact_sets
from cp4.exact import det, rank

STRATA = json.loads((ROOT / 'data/strata.json').read_text())
EXPECTED = {1: 4, 2: 10, 3: 2, 4: 9, 5: 116, 9: 0, 10: 0, 11: 150, 14: 0}
# Paper v1m: the reduction without two_pairs, triple, squares, norm, high_index and pair_frame (Lemma E2-replay).
PAPER = {1: 16, 2: 10, 3: 2, 4: 15, 5: 180, 11: 277}
PAPER_LOCAL = {1: 28, 2: 23, 3: 4, 4: 61, 5: 264, 11: 533}
PAPER_REASONS = {'layer', 'rank', 'mean_layer', 'shear', 'mean_shear', 'frame'}


def check_geometry():
    # The only nonexcluded index-six type has no order-two pair.
    for st in STRATA:
        p = st['p']
        pair = any(sorted(r) == [0, 0, p//2, p//2] for r in st['residues']) if p % 2 == 0 else False
        if p == 6 and pair:
            assert st['id'] in (15, 16, 18)
        if p == 4 and pair:
            assert st['id'] in (6, 7, 8, 9, 10)
    # Possible primitive coefficients in the rank-three relation, up to swaps.
    possible = set()
    for a, b, c, d in product(range(3), repeat=4):
        if a + b == c + d and a >= b and c >= d and a >= c and (a+b) % 2 == 0:
            if 1 in (a, b, c, d):
                possible.add((a, b, c, d))
    assert possible == {(1, 1, 1, 1), (2, 0, 1, 1)}
    # Columns are twice the three orthonormal section vectors and the normal.
    H = [(1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    dual = {tuple(sum(x*y for x, y in zip(v, row))//2 for row in H)
            for v in product((-1, 1), repeat=4)}
    assert len(dual) == 16
    assert {v for v in dual if 0 not in v} == {v for v in product((-1, 1), repeat=4)
                                               if v.count(-1) % 2 == 1}
    assert all(sum(map(abs, v)) == 2 and max(map(abs, v)) == 2 for v in dual if 0 in v)


def check_quotient():
    """Finite planar cases in PAIR_BOUNDS §4, in the basis u,v."""
    def area(d, e):
        return abs(d[0]*e[1] - d[1]*e[0])

    small = [d for d in product(range(-2, 3), repeat=2) if any(i % 2 for i in d)]
    assert {tuple(sorted(map(abs, d), reverse=True)) for d in small} == {(1, 0), (1, 1), (2, 1)}
    large = list(product(range(-3, 4), repeat=2))
    assert {e for e in large if area((1, 1), e) >= 5} == {
        (-3, 2), (-2, 3), (-3, 3), (3, -2), (2, -3), (3, -3)}
    assert {e for e in small if area((2, 1), e) >= 5} == {(-1, 2), (1, -2)}
    for d, expected in [((1, 0), set()), ((1, 1), {(-2, 3), (3, -2)}),
                        ((2, 1), {(-1, 2), (1, -2), (1, 3), (3, -1), (0, 3), (2, -2)})]:
        assert {e for e in large if 5 <= area(d, e) <= 6
                and tuple(x-y for x, y in zip(e, d)) in large} == expected
    for last, target in [((1, 0, -3, 0), F(5, 4)), ((1, 0, 0, -3), F(1))]:
        assert abs(det([(1, 1, 1, 1), (1, 1, -1, -1), (3, 0, 1, 0), last])) == 16*target


def check_distinct_search():
    """Compare online pruning to post-filtering on two small candidate pools."""
    for sid in (14, 17):
        st = STRATA[sid].copy()
        classes = parity_classes(st)
        forced = set(map(tuple, st['forced']))
        used = {classes[c] for c in forced}
        extras = [c for c in classes if c not in forced]
        st['candidates'] = (sorted(forced) + [c for c in extras if classes[c] in used][:3]
                            + [c for c in extras if classes[c] not in used][:6])
        identity = [(range(4), (1,)*4)]
        full, _ = enumerate_contact_sets(st, identity, min_size=7)
        kept, stats = enumerate_contact_sets(st, identity, min_size=7, distinct_parity=True)
        assert kept and stats['dead_parity'] and len(kept) < len(full)
        assert kept == {S for S in full if len({classes[c] for c in S}) == len(S)}


def check_main_coordinates():
    """Check the seven tests and the 15/16 example in COMMON_FACET §7."""
    st = STRATA[17]
    tests = [(3, 2, -1, -1), (3, -2, 1, 1), (3, 0, 3, -3), (3, 0, -3, 3),
             (0, 4, -2, -2), (0, -2, 4, -2), (0, -2, -2, 4)]
    X = [[F(t, 4) for t in row] for row in
         [[8, 0, 0, 0], [2, 6, 0, 0], [1, 0, 6, 1], [3, 0, 0, 5]]]
    assert abs(det(X))/6 == F(15, 16)
    for c in tests:
        assert [x % 6 for x in c] in st['residues']
        assert sum(map(abs, c)) <= 12
        assert sum(abs(sum(a*b for a, b in zip(c, col))) for col in zip(*X)) >= 12
    x, P, R, S = X
    assert x[0] >= 1 and P[1] >= F(3, 2) and min(R[2], S[3]) >= F(3, 4)
    assert 3*abs(x[1]) <= 1 and max(R[1], S[1]) <= F(1, 2)
    assert R[3] + S[2] + max(R[0], S[0]) <= 1
    assert R[1]+S[1]+2*(P[2]+P[3])+max(R[0]+S[0], 2*P[0]) <= 1
    for U, V, j, k in [(R, S, 2, 3), (S, R, 3, 2)]:
        assert U[j] >= V[j] and 2*U[k] <= min(1, V[k])
        assert 2*P[j] <= U[j]+V[j]
        assert 2*U[1]+2*U[k]+V[j]+P[j] <= 1
    # Row-simplex volume ratio after the original and new symmetry choices.
    assert 36 * F(1, 2)**3 * F(1, 4)**3 * F(5, 8)**6 == F(140625, 33554432)


def check_map(st, source, target, matrix):
    p = st['p']
    assert abs(det(matrix)) == p**12
    residues = set(map(tuple, st['residues']))

    def image(v):
        w = [sum(x*y for x, y in zip(v, col)) for col in zip(*matrix)]
        assert all(t % p**3 == 0 for t in w)
        return tuple(t//p**3 for t in w)

    for g in list(residues) + [tuple(p*int(i == j) for j in range(4)) for i in range(4)]:
        assert tuple(t % p for t in image(g)) in residues
    assert {max(v, tuple(-t for t in v)) for v in map(image, source)} == set(target)


def check_norm(S, entry, st):
    """Check every triple directly by integer Laplace expansion."""
    left, right = entry['left'], entry['right']
    assert rank(S) == 4 and right
    assert all(x in S and type(w) is int for x, w in left)
    p = st['p']
    for x, w in right:
        assert type(w) is int and w > 0 and any(x)
        assert [a % p for a in x] in st['residues']
        assert x not in S and tuple(-a for a in x) not in S
    assert sum(w for x, w in left) <= sum(w for x, w in right)

    def minors(x, y):
        return [a*d-b*c for (a, c), (b, d) in combinations(zip(x, y), 2)]

    for x, y, z in combinations(S, 3):
        a, b, c, d, e, f = minors(x, y)

        def volume(t):
            g, h, i, j, k, l = minors(z, t)
            return abs(a*l-b*k+c*j+d*i-e*h+f*g)

        assert sum(w*volume(t) for t, w in left) >= sum(w*volume(t) for t, w in right)


def check_sets(sid, paper=False):
    st = STRATA[sid]
    p = st['p']
    data = json.loads((ROOT / f'results/stageA_{sid}.json').read_text())
    sets = [list(map(tuple, S)) for S in data['contact_sets']]
    skip = PAPER_SKIP if paper else frozenset()
    kept, removed = reduce_sets(st, sets, global_search=True, skip=skip)
    assert len(kept) == (PAPER if paper else EXPECTED)[sid] and len(kept) + len(removed) == len(sets)
    if sid == 11:
        assert 200 in kept
    if paper:
        assert {e['reason'] for e in removed.values()} <= PAPER_REASONS
        assert set(reduce_sets(st, sets, global_search=True)[0]) <= set(kept)
        local, rejected = reduce_sets(st, sets, skip=skip)
        assert set(kept) <= set(local) and len(local) == PAPER_LOCAL[sid]
        assert {e['reason'] for e in rejected.values()} <= PAPER_REASONS - {'shear', 'mean_shear'}
    if sid == 5 and not paper:
        # §9 gives a common hand certificate for these four lists.
        V = [(-1,-1,-1,-1), (1,-2,1,1), (1,1,-2,1), (1,1,1,-2), (-2,1,1,1)]
        assert tuple(map(sum, zip(*V))) == (0, 0, 0, 0)
        assert all(any(v) and [x % p for x in v] in st['residues'] for v in V)
        for i, count in [(495, 4), (503, 3), (521, 2), (538, 1)]:
            signed = {tuple(sign*x for x in v) for v in sets[i] for sign in (-1, 1)}
            assert all(tuple(map(sum, zip(a, b))) in signed for a, b in combinations(V, 2))
            assert sum(v in signed for v in V) == count
            assert removed[i]['reason'] == 'norm'
    if sid in (5, 11) and not paper:
        local, rejected = reduce_sets(st, sets)
        assert set(kept) <= set(local)
        assert len(local) == {5: 199, 11: 286}[sid]
        assert all(e['reason'] not in ('shear', 'mean_shear') for e in rejected.values())
        for k, entry in rejected.items():
            if entry['reason'] == 'norm':
                check_norm(sets[k], entry, st)
    residues = {tuple(2*t for t in r) for r in st['residues']}
    equal = {(a, b) for a, b in combinations(sorted(map(tuple, st['candidates'])), 2)
             if tuple((x-y) % (2*p) for x, y in zip(a, b)) in residues}
    if sid == 14:
        assert not kept and set(removed) == set(range(len(sets)))
        assert all(e['reason'] == 'stratum14' for e in removed.values())
        assert p == 5 and set(map(tuple, st['residues'])) == {
            (i, i, 2*i % 5, 2*i % 5) for i in range(5)}
    for k, entry in removed.items():
        S = sets[k]
        reason = entry['reason']
        if reason == 'stratum14':
            assert sid == 14
            continue
        if reason == 'norm':
            check_norm(S, entry, st)
            continue
        if reason == 'frame':
            assert entry['source'] in kept or (not paper and removed[entry['source']]['reason'] == 'norm')
            check_map(st, sets[entry['source']], S, entry['matrix'])
            continue
        pairs = equal.intersection(combinations(sorted(S), 2))
        if reason == 'shear':
            assert p <= 4 and (len(S) == 10 or (len(S) == 11 and entry['pair'] in pairs))
            continue
        if reason == 'squares':
            pair = entry['pair']
            assert pair in pairs
            m, n = entry['centres']
            assert abs(det([*pair, m, n])) == 8*p**3
            signed = {tuple(sign*t for t in v) for v in S for sign in (-1, 1)}
            for centre, row, sign in product((m, n), pair, (-1, 1)):
                contact = tuple(F(x + sign*y, 2) for x, y in zip(centre, row))
                assert contact in signed
            continue
        if reason == 'high_index':
            assert p in (5, 6) and entry['pair'] in pairs
            assert all(tuple(p*int(i == j) for j in range(4)) in S for i in range(4))
            continue
        if reason == 'pair_frame':
            rows = entry['basis']
            assert rows[:2] in pairs and set(rows) <= set(S)
            assert abs(det(rows)) == 4*p**3
            continue
        if reason in ('triple', 'two_pairs'):
            assert len(pairs) >= 2
            continue
        used = set()
        loss = 0
        for centre, relations in entry['witnesses']:
            block = {centre}
            for relation in relations:
                assert len(relation) in (2, 3)
                assert tuple(map(sum, zip(*relation))) == tuple(len(relation)*v for v in centre)
                for v in relation:
                    block.add(max(v, tuple(-t for t in v)))
            assert block <= set(S) and used.isdisjoint(block)
            used.update(block)
            loss += len(block) - rank(list(block))
        if reason in ('mean_layer', 'mean_shear'):
            triple = entry['triple']
            assert p <= 4
            if reason == 'mean_shear':
                assert len(S) - loss == 11
                assert all(det([*triple, z]) == 0 for z in used)
            else:
                assert len(S) - loss == 10
            assert len(triple) == rank(triple) == 3
            assert any(triple in relations for _, relations in entry['witnesses'])
            # For any transverse contact the triple has index exactly three.
            indices = {abs(det([*triple, z])) for z in S}
            assert indices == {0, 3*p**3}
        elif reason == 'layer':
            assert len(entry['witnesses']) == 1
            assert set(entry['basis']) <= used and abs(det(entry['basis'])) == p**3
        else:
            assert reason == 'rank' and len(S) - loss < 10
    print('paper' if paper else 'full', sid, len(sets), len(kept), Counter(e['reason'] for e in removed.values()), flush=True)


if __name__ == '__main__':
    check_geometry()
    check_quotient()
    check_distinct_search()
    check_main_coordinates()
    shell = STRATA[17]['forced']
    assert [0, 2, 2, 2] in shell and len(shell) == 5
    assert reduce_sets(STRATA[17], [shell])[1][0]['reason'] == 'rank'

    for sid in EXPECTED:
        check_sets(sid)
    for sid in PAPER:
        check_sets(sid, paper=True)
    print('CONTACT REDUCTION PASS')
