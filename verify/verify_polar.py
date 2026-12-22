"""Generate or replay integer exclusions for reduced strata 2 and 5."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.exact import det
from cp4.polar import triples, cut
from cp4.faces import _frame_order
from cp4.polar import bisect, cell, forms, needed, search, verify

RESULTS = ROOT / 'results'
SIGNS = (-1, 1)


def earlier(C, p, masks, covered):
    from cp4.fast_flat import normals, classify, forced_slice, mean_indices
    U = normals(C)
    B = (U @ C.T != 0).astype(int)
    relations = mean_indices(C)
    for j, mask in enumerate(masks):
        if j in covered:
            continue
        status = classify(C, p, U, B, mask)[2]
        if status not in ('clear', 'empty'):
            status = forced_slice(C, mask, p, relations)
        if status not in ('clear', 'empty'):
            raise ValueError(f'unresolved earlier family {j}')


def cases(full=False, extended=False):
    budget = json.loads((RESULTS/'exact_budget.json').read_text())['strata']
    totals = Counter()
    for sid, p in ((2, 2), (5, 3)):
        if sid == 5 and not extended:
            continue
        targets = budget[str(sid)]['remaining']
        saved = json.loads((RESULTS/f'stageA_{sid}.json').read_text())['contact_sets']
        seen = set()
        with (RESULTS/'exact_b1.jsonl').open() as f:
            for record in map(json.loads, f):
                k = record['index']
                original = sid == 2 and k in (0, 1, 21)
                if record['sid'] != sid or original == extended:
                    continue
                if record['S'] != saved[k] or k in seen:
                    raise ValueError('contact mismatch')
                seen.add(k)
                S = list(map(tuple, saved[k]))
                C = np.array([S[i] for i in _frame_order(S, p)])
                masks = record['kept']
                totals[sid] += len(masks)
                ids = [r[0] for r in targets.get(str(k), [])]
                if ids != sorted(set(ids)) or any(i < 0 or i >= len(masks) for i in ids):
                    raise ValueError('invalid residual list')
                if full:
                    earlier(C, p, masks, set(ids))
                for i in ids:
                    yield sid, k, i, C, masks[i], p
        expected = (7 if extended else 3) if sid == 2 else 116
        if len(seen) != expected:
            raise ValueError('unexpected set count')
    if totals != ({2: 4433, 5: 3603} if extended else {2: 1968}):
        raise ValueError('unexpected B1 count')


def missing(C):
    R = np.vstack((C, -C))
    return sorted({tuple(a+b) for a in R for b in R if any(a+b)}-set(map(tuple, R)))


def guess(C, Y, L):
    from scipy.optimize import root
    X = (Y[:, 1:]/Y[:, 0, None]).astype(float).mean(0).reshape(4, 4)
    L = L.astype(float)

    def mat(u):
        return X+(u @ L).reshape(4, 4)

    sol = root(lambda u: L @ np.linalg.inv(mat(u)).T.flatten(), np.zeros(len(L)))
    W = np.array(missing(C))
    return W[abs(W @ mat(sol.x)).sum(1).argmin()].tolist()


def generate(C, m, p=2):
    Y, L = cell(C, m)
    data = forms(Y, L, p)
    cert = [search(data, s, len(Y)) for s in SIGNS]
    if all(cert):
        return [cert]
    w = guess(C, Y, L)
    extra = []
    for j, sign in needed(w, Y).items():
        Z, _ = cell(C, m, (w, sign))
        data = forms(Z, L, p)
        cs = [None if c else search(data, s, len(Z), steps=12)
              for s, c in zip(SIGNS, cert)]
        if any(not (a or b) for a, b in zip(cs, cert)):
            break
        extra.append([j, cs])
    else:
        return [cert, w, extra]
    X = Y.astype(float)/Y[:, 0, None].astype(float)
    i, j = map(int, np.unravel_index(((X[:, None]-X)**2).sum(2).argmax(), (len(Y),)*2))
    for h, s in enumerate(SIGNS):
        if not cert[h]:
            cert[h] = [i, j, *(search(forms(Z, L, p), s, len(Z))
                                for Z in bisect(Y, i, j))]
    return [cert]


def check(C, m, record, p=2):
    Y, L = cell(C, m)
    data = forms(Y, L, p)
    cert, *rest = record
    for s, c in zip(SIGNS, cert, strict=True):
        if c is None:
            if not rest:
                raise ValueError('uncovered orientation')
        elif len(c) == 4:
            i, j, *parts = c
            for Z, part in zip(bisect(Y, i, j), parts, strict=True):
                if not verify(forms(Z, L, p), s, part):
                    raise ValueError('invalid half')
        elif not verify(data, s, c):
            raise ValueError('invalid certificate')
    if rest:
        w, extra = rest
        if not all(type(a) is int for a in w) or tuple(w) not in missing(C):
            raise ValueError('invalid pair')
        signs = needed(w, Y)
        for j, cs in extra:
            Z, _ = cell(C, m, (w, signs.pop(j)))
            data = forms(Z, L, p)
            for s, c, part in zip(SIGNS, cert, cs, strict=True):
                if c is None and not verify(data, s, part):
                    raise ValueError('invalid pair branch')
        if signs:
            raise ValueError('uncovered signs')
        return 'pair'
    return 'bisect' if any(len(c) == 4 for c in cert) else 'direct'


def controls():
    """Compare polarized derivatives with exact quartic finite differences."""
    rng = np.random.default_rng(42)
    for n, d in ((3, 4), (7, 3), (12, 5)):
        def sample(shape):
            return rng.integers(1, 10, shape).astype(object)

        Y, L, b, u = sample((n, 17)), sample((d, 16)), sample(n), sample(d)
        data = forms(Y, L, 2)
        A, D, Q, H, den = data
        mass, *entries = b @ Y
        a, j, k = triples(n)
        mult = np.where(a == k, 1, np.where((a == j) | (j == k), 3, 6))
        z = mult.astype(object)*b[a]*b[j]*b[k]

        def diff(v):
            f = [det((entries+t*v).reshape(4, 4).tolist()) for t in range(-2, 3)]
            return ((f[0]-8*f[1]+8*f[3]-f[4])/12,
                    (-f[0]+16*f[1]-30*f[2]+16*f[3]-f[4])/12)

        first, second = diff(u @ L)
        assert z @ A @ u == 6*first
        assert z @ D == 128*6*diff(Y[0, 1:])[0]
        # the covolume factor for every index in use (strata 2, 3: p = 2; 5: p = 3; 11: p = 4):
        # X = 2pY, so det(ZX^{-1}...) gives |det X|/p = (2p)^4 |det Y| / p = 16 p^3 |det Y|
        for p in (2, 3, 4):
            assert z @ forms(Y, L, p)[1] == 16*p**3*6*diff(Y[0, 1:])[0]
            M = (Y[0, 1:]).reshape(4, 4).tolist()
            assert abs(det([[2*p*x for x in r] for r in M]))/p == 16*p**3*abs(det(M))
        assert z @ Q == 24*Y[0, 0]*mass**3
        assert z @ cut(data, 1, 'H', u) == -6*mass*second
        v = sample(n)
        assert z @ cut(data, 1, 'S', v) == -3*mass*(b @ (v*Y[:, 0]))**2
        assert not verify(data, 1, [[0]*(d+2), []])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='also replay previous B2 exclusions')
    parser.add_argument('--generate', type=Path)
    parser.add_argument('--extended', action='store_true', help='remaining sets of 2 and all of 5')
    parser.add_argument('--input', type=Path)
    args = parser.parse_args()
    start = time.process_time()
    controls()
    path = args.input or RESULTS/('polar_2_5.jsonl' if args.extended else 'polar_2.jsonl')
    if args.generate:
        with args.generate.open('x') as f:
            for sid, k, i, C, m, p in cases(extended=args.extended):
                record = generate(C, m, p)
                check(C, m, record, p)
                key = [sid, k, i] if args.extended else [k, i]
                print(json.dumps(key + record, separators=(',', ':')), file=f)
        path = args.generate
    counts = Counter()
    totals = Counter()
    with path.open() as f:
        families = cases(args.full, args.extended)
        for (sid, k, i, C, m, p), row in zip(families, map(json.loads, f), strict=True):
            key = [sid, k, i] if args.extended else [k, i]
            if row[:len(key)] != key:
                raise ValueError('coverage mismatch')
            totals[sid] += 1
            counts[sid, check(C, m, row[len(key):], p)] += 1
    if totals != ({2: 379, 5: 678} if args.extended else {2: 767}):
        raise ValueError('unexpected coverage')
    print(counts, round(time.process_time()-start, 3), 'CPU seconds')
    print('POLAR PASS')


if __name__ == '__main__':
    main()
