"""Replay the last two strata, including the unique equality cell."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

import numpy as np
from sympy import Matrix, Rational, symbols

from verify_polar import RESULTS, ROOT, cell, check, earlier, generate
from cp4.faces import _frame_order
from cp4.lattice import M_of_z

sys.path.insert(0, str(ROOT / 'scripts'))
from exact_b1 import OPEN, inputs

EQUALITY = (11, 200, 2)


def equality(C, mask):
    """Transport every vertex to M(z)+uU+vV in the audit coordinates."""
    R = Matrix([[-1, -2, -1, -1], [1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 1, 0]])
    P = Matrix.eye(4)[:, [3, 2, 0, 1]] * Matrix.diag(1, -1, 1, -1)
    group = json.loads((ROOT/'data/strata.json').read_text())[11]
    residues = Matrix(group['residues'])
    if group['p'] != 4 or len(set(map(tuple, residues.tolist()))) != 4 or abs(R.det()) != 4:
        raise ValueError('incorrect index')
    if any(x % 4 for x in residues * R):
        raise ValueError('nonintegral lattice transport')
    data = json.loads((ROOT/'data/zeta.json').read_text())
    U, V = Matrix(data['U']), Matrix(data['V'])
    vertices, tangent = cell(C, mask)
    if len(vertices) != 4 or len(tangent) != 3:
        raise ValueError('unexpected equality cell')
    for h, *entries in vertices:
        N = 32 * R.inv() * Matrix(4, 4, entries) * P.T / h
        z = -N[2, 0]/2
        u, v = -2-N[0, 2]-z, N[0, 3]+2
        if not Rational(1, 2) <= z <= Rational(2, 3) or N != Matrix(M_of_z(z))+u*U+v*V:
            raise ValueError('vertex outside the audit cell')
    z, u, v = symbols('z u v')
    N = Matrix(M_of_z(z))+u*U+v*V
    base = 16*(16-12*z+12*z**2-z**4)
    correction = 16*(z**2-2*z+2)*u**2 + 16*z**2*u*v + 8*(z**2-2*z+4)*v**2
    if (N.det()+base+correction).expand() != 0:
        raise ValueError('determinant identity failed')


def families(full):
    budget = json.loads((RESULTS/'exact_budget.json').read_text())['strata']
    counts = Counter()
    with (RESULTS/'exact_b1.jsonl').open() as f:
        rows = (row for row in map(json.loads, f) if row['sid'] in (3, 11))
        for (sid, k, S), row in zip(inputs((3, 11)), rows, strict=True):
            if (row['sid'], row['index']) != (sid, k) or list(map(tuple, row['S'])) != S:
                raise ValueError('B1 contact mismatch')
            p = 2 if sid == 3 else 4
            C = np.array([S[i] for i in _frame_order(S, p)])
            masks = row['kept']
            counts[sid] += len(masks)
            ids = [r[0] for r in budget[str(sid)]['remaining'].get(str(k), [])]
            if ids != sorted(set(ids)) or any(i < 0 or i >= len(masks) for i in ids):
                raise ValueError('bad family indices')
            if full:
                earlier(C, p, masks, set(ids))
            for i in ids:
                yield (sid, k, i), C, masks[i], p
    if counts != {3: 354, 11: 633}:
        raise ValueError('wrong number of B1 masks')


def compare_cover(path):
    """Bind all downstream family indices to a fresh exact B1 enumeration."""
    count = 0
    with path.open() as fresh, (RESULTS/'exact_b1.jsonl').open() as archive:
        for (sid, k, S), row, saved in zip(inputs(OPEN), map(json.loads, fresh),
                                          map(json.loads, archive), strict=True):
            for data in (row, saved):
                if (data['sid'], data['index']) != (sid, k) or list(map(tuple, data['S'])) != S:
                    raise ValueError(f'wrong contact set {sid}/{k}')
            if row['kept'] != saved['kept']:
                raise ValueError(f'B1 masks changed at {sid}/{k}')
            count += len(row['kept'])
    if count != 11080:
        raise ValueError('B1 count')
    print('B1 cover matched', count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--generate', type=Path)
    parser.add_argument('--cover', type=Path, help='compare a fresh six-stratum B1 run')
    args = parser.parse_args()
    if args.cover:
        compare_cover(args.cover)
    path = args.generate or RESULTS/'polar_3_11.jsonl'
    if args.generate:
        with path.open('x') as f:
            for key, C, mask, p in families(False):
                if key != EQUALITY:
                    record = generate(C, mask, p)
                    check(C, mask, record, p)
                    print(json.dumps([*key, *record], separators=(',', ':')), file=f)
    counts = Counter()
    with path.open() as f:
        records = map(json.loads, f)
        for key, C, mask, p in families(args.full):
            if key == EQUALITY:
                equality(C, mask)
                counts[11, 'equality'] += 1
                continue
            row = next(records)
            if tuple(row[:3]) != key:
                raise ValueError('certificate order')
            counts[key[0], check(C, mask, row[3:], p)] += 1
        if list(records):
            raise ValueError('extra records')
    if counts[11, 'equality'] != 1 or sum(counts.values()) != 162:
        raise ValueError('coverage')
    print(counts)
    print('FINAL CELLS PASS')


if __name__ == '__main__':
    main()
