"""Generate or replay integer exclusions for three stratum 2 contact sets."""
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


def cases(full=False):
    targets = json.loads((RESULTS/'exact_budget.json').read_text())['strata']['2']['remaining']
    saved = json.loads((RESULTS/'stageA_2.json').read_text())['contact_sets']
    with (RESULTS/'exact_b1.jsonl').open() as f:
        for record in map(json.loads, f):
            k = record['index']
            if record['sid'] != 2 or k not in (0, 1, 21):
                continue
            if record['S'] != saved[k]:
                raise ValueError('contact mismatch')
            S = list(map(tuple, saved[k]))
            C = np.array([S[i] for i in _frame_order(S, 2)])
            if full:
                from cp4.fast_flat import normals, classify
                U = normals(C)
                B = (U @ C.T != 0).astype(int)
                covered = {r[0] for r in targets[str(k)]}
                for j, mask in enumerate(record['kept']):
                    if j not in covered and classify(C, 2, U, B, mask)[2] not in ('clear', 'empty'):
                        raise ValueError(f'unresolved earlier family {k} {j}')
                print(k, 'earlier families checked', len(record['kept'])-len(covered), flush=True)
            for i, *_ in targets[str(k)]:
                yield k, i, C, record['kept'][i]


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


def generate(C, m):
    Y, L = cell(C, m)
    data = forms(Y, L, 2)
    cert = [search(data, s, len(Y)) for s in SIGNS]
    if all(cert):
        return [cert]
    w = guess(C, Y, L)
    extra = []
    for j, sign in needed(w, Y).items():
        Z, _ = cell(C, m, (w, sign))
        data = forms(Z, L, 2)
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
            cert[h] = [i, j, *(search(forms(Z, L, 2), s, len(Z))
                                for Z in bisect(Y, i, j))]
    return [cert]


def check(C, m, record):
    Y, L = cell(C, m)
    data = forms(Y, L, 2)
    cert, *rest = record
    for s, c in zip(SIGNS, cert, strict=True):
        if c is None:
            if not rest:
                raise ValueError('uncovered orientation')
        elif len(c) == 4:
            i, j, *parts = c
            for Z, part in zip(bisect(Y, i, j), parts, strict=True):
                if not verify(forms(Z, L, 2), s, part):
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
            data = forms(Z, L, 2)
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
        assert z @ Q == 24*Y[0, 0]*mass**3
        assert z @ cut(data, 1, 'H', u) == -6*mass*second
        v = sample(n)
        assert z @ cut(data, 1, 'S', v) == -3*mass*(b @ (v*Y[:, 0]))**2
        assert not verify(data, 1, [[0]*(d+2), []])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='also replay previous B2 exclusions')
    parser.add_argument('--generate', type=Path)
    parser.add_argument('--input', type=Path, default=RESULTS/'polar_2.jsonl')
    args = parser.parse_args()
    start = time.process_time()
    controls()
    if args.generate:
        with args.generate.open('w') as f:
            for k, i, C, m in cases():
                row = [k, i, *generate(C, m)]
                print(json.dumps(row, separators=(',', ':')), file=f)
        args.input = args.generate
    counts = Counter()
    seen = set()
    with args.input.open() as f:
        for (k, i, C, m), row in zip(cases(args.full), map(json.loads, f), strict=True):
            if row[:2] != [k, i] or (k, i) in seen:
                raise ValueError('coverage mismatch')
            seen.add((k, i))
            counts[k, check(C, m, row[2:])] += 1
    if Counter(k for k, i in seen) != {0: 182, 1: 284, 21: 301}:
        raise ValueError('unexpected coverage')
    print(counts, round(time.process_time()-start, 3), 'CPU seconds')
    print('POLAR PASS')


if __name__ == '__main__':
    main()
