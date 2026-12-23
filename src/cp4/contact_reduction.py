"""Exact reductions before B1. See docs/CONTACT_REDUCTION.md."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations

import numpy as np

from .exact import det, rank
from .strata import SIGNED_PERMS, act


def parity_classes(st):
    p = st['p']
    return {tuple(c): min(tuple((x - 2*y) % (2*p) for x, y in zip(c, r))
                          for r in st['residues']) for c in st['candidates']}


def parity_pairs(S, classes):
    buckets = defaultdict(list)
    for c in S:
        buckets[classes[c]].append(c)
    return [b for b in buckets.values() if len(b) > 1]


def forced_faces(S):
    """For each centre, combine all midpoint and three-term witnesses."""
    signed = sorted(list(S) + [tuple(-a for a in v) for v in S])
    sums = defaultdict(list)
    for x, y in combinations(signed, 2):
        sums[tuple(a+b for a, b in zip(x, y))].append((x, y))
    for m in S:
        witnesses = list(sums.get(tuple(2*a for a in m), ()))
        for x in signed:
            if x == m:
                continue
            rest = tuple(3*a-b for a, b in zip(m, x))
            for y, z in sums.get(rest, ()):
                if x < y < z and m not in (y, z):
                    witnesses.append((x, y, z))
        if witnesses:
            block = {m}
            for relation in witnesses:
                block.update(max(v, tuple(-a for a in v)) for v in relation)
            yield block, (m, witnesses)


def rank_witness(blocks, needed, used=frozenset()):
    """Find disjoint blocks whose combined rank loss reaches needed."""
    if needed <= 0:
        return []
    if sum(loss for _, loss, _ in blocks) < needed:
        return None
    for i, (block, loss, witness) in enumerate(blocks):
        if not used.intersection(block):
            rest = rank_witness(blocks[i+1:], needed-loss, used.union(block))
            if rest is not None:
                return [witness] + rest
    return None


def square_obstruction(S, pair, p):
    """Two independent cosets with all four contacts of a square (§5)."""
    a, b = pair
    twice = {tuple(sign*2*t for t in x) for x in S for sign in (-1, 1)}
    centres = []
    for row in twice:
        m = tuple(x-y for x, y in zip(row, a))
        if m < tuple(-v for v in m):
            continue
        if all(tuple(x+sign*y for x, y in zip(m, v)) in twice
               for v in pair for sign in (-1, 1)):
            for n in centres:
                if abs(det([a, b, m, n])) == 8*p**3:
                    return dict(reason='squares', pair=tuple(pair), centres=(n, m))
            centres.append(m)
    return None


def obstruction(S, pairs, p, *, global_search=False, skip=frozenset()):
    """Local obstructions and optional global selection at D < 81/100.

    skip: reasons not to use (PAPER_SKIP: the reductions the paper v1m no longer proves)."""
    if any(len(b) > 2 for b in pairs) and 'triple' not in skip:
        return dict(reason='triple')
    if len(pairs) > 1 and 'two_pairs' not in skip:
        return dict(reason='two_pairs')
    blocks = []
    for block, witness in forced_faces(S):
        dimension = rank(sorted(block))
        if dimension == 4:
            for rows in combinations(sorted(block), 4):
                if abs(det(rows)) == p**3:
                    return dict(reason='layer', witnesses=[witness], basis=rows)
        blocks.append((block, len(block)-dimension, witness))
    proof = rank_witness(blocks, len(S)-9)
    if proof is not None:
        return dict(reason='rank', witnesses=proof)
    if pairs and p >= 5 and 'high_index' not in skip:
        return dict(reason='high_index', pair=tuple(pairs[0]))
    if pairs and p == 4 and 'pair_frame' not in skip:
        # PAIR_BOUNDS: every extension of the repeated pair has index 0 or 2.
        a, b = pairs[0]
        rows = np.array(S, dtype=np.int64)
        normals = cross3(np.asarray(a), np.asarray(b), rows)
        indices = abs(normals @ rows.T)
        extensions = np.argwhere(indices == 4*p**3)
        if len(extensions):
            i, j = extensions[0]
            return dict(reason='pair_frame', basis=(a, b, S[i], S[j]))
    if pairs and 'squares' not in skip:
        square = square_obstruction(S, pairs[0], p)
        if square:
            return square
    if p <= 4:
        # A rank-ten choice with a common facet through an independent
        # three-term mean forces a layer (CONTACT_REDUCTION §6).
        tight = rank_witness(blocks, len(S)-10)
        if tight:
            for _, relations in tight:
                for triple in relations:
                    if len(triple) == 3 and rank(triple) == 3:
                        return dict(reason='mean_layer', witnesses=tight, triple=triple)
        # §7 moves a global minimizer to a larger complete contact set.
        # This step cannot be used to list all local minima.
        if global_search and (len(S) == 10 or (len(S) == 11 and pairs)):
            return dict(reason='shear', pair=tuple(pairs[0]) if pairs else None)
        if global_search:
            # §8 fixes the whole mean plane. Count only relations inside
            # that plane so every moving contact is essential to rank 11.
            for block, loss, witness in blocks:
                if len(S) - loss != 11:
                    continue
                for triple in witness[1]:
                    if (len(triple) == 3 and rank(triple) == 3
                            and all(det([*triple, z]) == 0 for z in block)):
                        return dict(reason='mean_shear', witnesses=[witness], triple=triple)
    return None


@lru_cache(None)
def quadruples(n):
    return np.array(list(combinations(range(n), 4)), dtype=np.int64)


def cross3(a, b, c):
    """Signed 3 by 3 minors, vectorised over triples."""
    out = []
    for i in range(4):
        j, k, l = (h for h in range(4) if h != i)
        v = (a[..., j] * (b[..., k]*c[..., l] - b[..., l]*c[..., k])
             - a[..., k] * (b[..., j]*c[..., l] - b[..., l]*c[..., j])
             + a[..., l] * (b[..., j]*c[..., k] - b[..., k]*c[..., j]))
        out.append((-1)**i * v)
    return np.stack(out, axis=-1)


def frame_maps(S, p):
    """Yield matrices M such that n -> n M / p^3 changes numerator coordinates."""
    a, b, c, d = (S[idx] for idx in quadruples(len(S)).T)
    determinants = (a * cross3(b, c, d)).sum(axis=1)
    for i in np.flatnonzero(abs(determinants) == p**4):
        rows = [a[i], b[i], c[i], d[i]]
        if all(np.count_nonzero(row) == 1 for row in rows):
            continue
        adj = np.stack([(-1)**j * cross3(*(rows[:j]+rows[j+1:])) for j in range(4)], axis=1)
        yield adj * np.sign(determinants[i])


def signed_matrix(g):
    perm, signs = g
    return np.eye(4, dtype=np.int64)[:, perm] * signs


def row_key(rows):
    return tuple(sorted(max(tuple(r), tuple(-r)) for r in rows))


def norm_certificate(S, candidates):
    """Search for a scalar absolute-value inequality, then prove it exactly (§9)."""
    from fractions import Fraction
    from math import lcm
    from scipy.optimize import linprog

    others = sorted(set(candidates).difference(S))
    if not others or rank(S) < 4:
        return None
    # Both ray signs give the same absolute evaluations.
    triples = np.array(list(combinations(S, 3)), dtype=np.int64)
    rays = cross3(*triples.transpose(1, 0, 2))
    rays = rays[rays.any(axis=1)]
    rays //= np.gcd.reduce(abs(rays), axis=1)[:, None]
    rays *= np.sign(rays[np.arange(len(rays)), (rays != 0).argmax(axis=1)])[:, None]
    rays = np.unique(rays, axis=0)
    A = abs(np.array(S) @ rays.T)
    B = abs(np.array(others) @ rays.T)
    # Split signed weights and minimize their l1 norm for small certificates.
    n, m = len(A), len(B)
    lp = linprog([1]*(2*n) + [0]*m,
                 np.vstack((np.column_stack((-A.T, A.T, B.T)),
                            [1]*n + [-1]*n + [0]*m)),
                 [0]*len(rays) + [1], [[0]*(2*n) + [1]*m], [1])
    if not lp.success:
        return None
    values = np.r_[lp.x[:n] - lp.x[n:2*n], lp.x[2*n:]]
    weights = [Fraction(float(x)).limit_denominator(100000) for x in values]
    scale = lcm(*(w.denominator for w in weights))
    left = [int(w*scale) for w in weights[:len(S)]]
    right = [int(w*scale) for w in weights[len(S):]]
    if min(right) < 0 or not sum(right) or sum(left) > sum(right):
        return None
    # Python integer products. Only ray construction/evaluation uses int64.
    if any(sum(w*x for w, x in zip(left, a)) < sum(w*x for w, x in zip(right, b))
           for a, b in zip(A.T.tolist(), B.T.tolist())):
        return None
    return dict(reason='norm', left=[(x, w) for x, w in zip(S, left) if w],
                right=[(x, w) for x, w in zip(others, right) if w])


# Paper v1m: R1 (two pairs, triple), R4 (squares) and R8 (norm) are not used; pair_frame and high_index are
# not in the paper. With this skip set the reduction uses only R2, R3, R5, R6, R7, R9.
PAPER_SKIP = frozenset({'triple', 'two_pairs', 'high_index', 'pair_frame', 'squares', 'norm'})


def reduce_sets(st, sets, *, global_search=False, skip=frozenset()):
    """Reduce complete sets, preserving original IDs and integer witnesses.

    Only use global_search for joint coverage across strata (§§7–8).
    A frame source can itself be excluded by a norm certificate (§9).
    """
    p = st['p']
    if not 1 <= p <= 6:
        raise ValueError('unsupported frame index')
    classes = parity_classes(st)
    sets = [tuple(sorted(map(tuple, S))) for S in sets]
    index = {S: k for k, S in enumerate(sets)}
    if len(index) != len(sets) or any(not 4 <= len(S) <= 20 or len(set(S)) != len(S)
                                      or any(c not in classes for c in S) for S in sets):
        raise ValueError('expected distinct Stage-A sets of canonical candidates')
    # STRATUM14_SIGNS applies to every realization of this residue group.
    if p == 5 and set(map(tuple, st['residues'])) == {
            (i, i, 2*i % 5, 2*i % 5) for i in range(5)}:
        return [], {k: dict(reason='stratum14') for k in range(len(sets))}
    residues = np.array(st['residues'], dtype=np.int64)
    # Index all images of Gamma. The inverse permutation returns to this stratum.
    back = defaultdict(list)
    for g in SIGNED_PERMS:
        key = frozenset(act(g, r, p) for r in st['residues'])
        back[key].append(signed_matrix(g).T)
    kept, removed = [], {}
    generators = np.vstack((p*np.eye(4, dtype=np.int64), residues))
    for k, S in enumerate(sets):
        if k in removed:
            continue
        proof = obstruction(S, parity_pairs(S, classes), p, global_search=global_search, skip=skip)
        if proof:
            removed[k] = proof
            continue
        kept.append(k)
        rows = np.array(S, dtype=np.int64)
        for M in frame_maps(rows, p):
            # Include integral generators as well as residues, since the new
            # frame need not generate the old integral lattice.
            gens = generators @ M
            if (gens % p**3).any():
                continue
            images = gens // p**3 % p
            group = {(0, 0, 0, 0)}
            for gen in images:
                group = {tuple((x + j*gen) % p) for x in group for j in range(p)}
                if len(group) == p:
                    break
            for T in back.get(frozenset(group), ()):
                key = row_key((rows @ M // p**3) @ T)
                other = index.get(key)
                if other is not None and other > k and other not in removed:
                    removed[other] = dict(reason='frame', source=k, matrix=(M @ T).tolist())
                    break
    # Test one representative per group. A frame copy may now point to
    # a representative with its own independently checked norm certificate.
    if p <= 4 and 'norm' not in skip:
        for k in kept:
            proof = norm_certificate(sets[k], classes)
            if proof:
                removed[k] = proof
        kept = [k for k in kept if k not in removed]
    return kept, removed
