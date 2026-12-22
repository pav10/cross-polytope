"""Cross-check the sparse determinant and the critical-value window."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys

import numpy as np
from sympy import QQ
from sympy.polys.rings import ring

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.exact import det, rank
from cp4.exact_b1 import sign_rows
from cp4.fast_flat import normals, basis, classify, determinant, outside
from cp4.faces import _frame_order


def check_window():
    # ζ > z0 by monotonicity on [1/2, 2/3]. D decreases on that interval.
    z0 = F(523976, 1000000)
    assert z0**3 - 6*z0 + 3 > 0
    assert (16-9*z0+6*z0**2)/16 < F(808221, 1000000)
    R, z = ring('z', QQ)
    for sign in (-1, 1):
        for a, b, clear in [(0, 1, True), (2, 3, False), (4, 5, False),
                            (808221, 10**6, False), (81, 100, True)]:
            v = QQ(sign*a, 16*b)
            assert outside(R(v), [], 1, 1) == clear
            assert outside(z, [z**2-v**2], 1, 1) == clear


def check_rows(sid, k, rows, expected):
    st = json.loads((ROOT / 'data/strata.json').read_text())[sid]
    S = json.loads((ROOT / f'results/stageA_{sid}.json').read_text())['contact_sets'][k]
    p = st['p']
    C = np.array([S[i] for i in _frame_order(S, p)])
    U = normals(C)
    B = (U @ C.T != 0).astype(int)
    rng = np.random.default_rng(99)
    for m, want in zip(rows, expected, strict=True):
        x, t, L, r = basis(C, sign_rows(m), U, B)
        assert all(rank(np.array(v, dtype=object).reshape(4, 4).tolist()) == 1 for v in L[:r])
        f = determinant(x, L)
        for _ in range(8):
            y = list(map(int, rng.integers(-3, 4, size=len(L))))
            Z = np.array(x, dtype=object) + y @ np.array(L, dtype=object)
            assert f(*y) == int(det(Z.reshape(4, 4).tolist()))
            assert (((C @ Z.reshape(4, 4))*sign_rows(m)).sum(axis=1) == t).all()
        assert classify(C, p, U, B, m)[2] == want


if __name__ == '__main__':
    check_window()
    check_rows(11, 200, [[0,8,8,8,3,1,10,4,6,4,14,0,2,8,2],
                         [0,8,8,12,5,4,9,2,3,2,11,0,1,8,1],
                         [0,8,12,12,11,9,10,0,3,1,2,1,2,8,11]], ['clear','clear','open'])
    check_rows(2, 22, [[0,0,0,0,7,1,2,11,8,11,3], [0,0,0,8,3,9,0,5,4,5,1],
                       [0,0,8,0,1,0,9,2,10,3,0]], ['empty','empty','clear'])
    print('FAST FLAT PASS')
