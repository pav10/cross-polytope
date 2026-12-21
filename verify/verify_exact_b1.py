"""Small end-to-end gates for the exact B1 engine."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
import tempfile

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from exact_b1 import ROOT, STRATA, build, execute, filter_masks, leaf
from cp4.exact_b1 import matrices, sign_rows
from cp4.faces import datum_hits, frame_stabilizer, _frame_order
from cp4.lattice import B_of_z
import json


def d4(binary):
    X = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]])
    E = np.eye(4, dtype=int)
    S = list(map(tuple, 2*E))
    for v in [*(2*E), *[x+e*y for x, y in combinations(E, 2) for e in (-1, 1)]]:
        r = v @ X.T
        c = max(tuple(r), tuple(-r))
        if c not in S:
            S.append(c)
    assert len(S) == 16
    masks, stats = execute(binary, S, 2, 60)
    # First row nonnegative, ties positive, column bit strings sorted.
    V = S @ X
    assert (V[4:] == 0).sum() == 28
    Y = V[:, sorted(range(4), key=lambda j: tuple(V[:4, j] < 0))]
    want = tuple((Y < 0) @ np.array([1, 2, 4, 8]))
    assert want in masks and stats['masks'] == 6
    print('D4 with zeros passed', flush=True)


def zeta(binary):
    st = STRATA[11]
    S = list(map(tuple, json.loads((ROOT / 'results/stageA_11.json').read_text())['contact_sets'][200]))
    masks, stats = execute(binary, S, 4, 300)
    kept, checks = filter_masks(S, st, masks)
    leaves = [leaf(S, 4, m) for m in kept]
    assert stats['raw'] == stats['masks'] == 192 and checks['orbits'] == 16
    assert sorted(L['dim'] for L in leaves) == [2, 2, 3]
    z = json.loads((ROOT / 'data/zeta.json').read_text())
    d = z['signed_perm_to_canonical']
    signs = []
    for t in (Fraction(5239, 10000), Fraction(131, 250)):
        X = np.array(z['maxdet_frame_basis_coords']) @ np.array(B_of_z(t))
        X = X[d['perm']] * np.array(d['signs'])[:, None]
        signs.append({i: tuple(np.sign(v @ X)) for i, v in enumerate(S)})
    assert signs[0] == signs[1] and all(all(s) for s in signs[0].values())
    hits = datum_hits(S, leaves, signs[0], frame_stabilizer(S, st['residues'], 4))
    assert hits == [2] and leaves[hits[0]]['dim'] == 3
    # Compare both vectorized matrix products and the cone constraints
    # with direct, independently indexed contact calculations.
    C = np.array([S[i] for i in _frame_order(S, 4)])
    rng = np.random.default_rng(42)
    for row in masks:
        s = sign_rows(row)
        A, b, F, G = matrices(C, s)
        Z = rng.integers(-20, 21, size=(len(C), 4, 4))
        M = np.array([np.outer(u, v) for u, v in zip(s, C)])
        assert np.array_equal((A @ Z.ravel()).reshape(2, 4, 4),
                              [(M @ Z).sum(axis=0), (Z @ M).sum(axis=0)])
        assert np.array_equal(b.reshape(2, 4, 4), [np.eye(4)]*2)
        vals = -(C @ Z) * s
        assert np.array_equal(Z.reshape(len(C), 16) @ G.T, vals.reshape(len(C), -1))
        totals = -vals.sum(axis=2)
        assert np.array_equal(Z.reshape(len(C), 16) @ F.T, totals[:, 1:] - totals[:, :1])
    print('zeta passed', stats, checks, flush=True)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'audit'
        build(binary, audit=True)
        d4(binary)
        zeta(binary)
    print('EXACT B1 PASS')
