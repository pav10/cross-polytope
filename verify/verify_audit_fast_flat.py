"""Gate for the second implementation of the fast partial B2 (docs/EXACT_B1.md §5a).  [Num]

* Stratum 1, all 87 families: 76 unit ideals, 9 window clears and the 2 forced slices of set 169 agree.
* The first 40 audited families of each of strata 2, 3, 5 and 11 agree.
* Known answer at stratum 11 set 200 (zeta's contact set): the two dimension-2 families clear, and zeta's own
  family is NOT cleared. Its elimination polynomial has a root in the window, and that root is D*.
"""
from itertools import islice
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_fast_flat import STRATA, D, decide, flat_family, jobs, audit, msolve
import sympy as sp


def main():
    t0 = time.time()
    rows = [audit(j) for j in jobs([1])]
    assert len(rows) == 87 and all(r['agree'] for r in rows), [r for r in rows if not r['agree']]
    assert sum(r['kind'] == 'slice' for r in rows) == 2
    print('stratum 1: 87 families agree (76 empty, 9 clear, 2 forced slices)')
    for sid in (2, 3, 5, 11):
        rows = [audit(j) for j in islice(jobs([sid]), 40)]
        assert rows and all(r['agree'] for r in rows), (sid, [r for r in rows if not r['agree']])
    print('strata 2, 3, 5, 11: first 40 families each agree')

    # Zeta's set: rebuild all three families of stratum 11 set 200, claim 'clear' for each.
    import json
    import numpy as np
    from cp4.fast_flat import basis, normals
    from cp4.exact_b1 import sign_rows
    from cp4.faces import _frame_order
    root = Path(__file__).resolve().parents[1]
    row = next(json.loads(l) for l in (root / 'results/exact_b1.jsonl').read_text().splitlines()
               if json.loads(l)['sid'] == 11 and json.loads(l)['index'] == 200)
    S = list(map(tuple, row['S']))
    p = STRATA[11]['p']
    C = [list(S[i]) for i in _frame_order(S, p)]
    Cn = np.array(C)
    U = normals(Cn)
    B = (U @ Cn.T != 0).astype(np.int64)
    verdicts = []
    for masks in row['kept']:
        L, r = (lambda b: (b[2], b[3]))(basis(Cn, sign_rows(masks), U, B))
        eqs, f0, y = flat_family(C, p, masks, [list(map(int, h)) for h in L[:r]])
        verdicts.append(decide(eqs, f0, y, p, 'clear'))
        if verdicts[-1] == 'window':
            G = msolve(eqs + [D - f0], list(y) + [D], elim=len(y))
            q = sp.Poly(G[0], D)
            z = sp.Symbol('z')
            # D* = (16 - 9 zeta + 6 zeta^2)/16 and covolume = 16 p^3 |D|: q(+-D*/(16 p^3)) = 0 mod z^3-6z+3.
            dstar = (16 - 9 * z + 6 * z**2) / 16
            hit = [sp.rem(sp.numer(sp.together(q.as_expr().subs(D, e * dstar / (16 * p**3)))), z**3 - 6 * z + 3, z) == 0
                   for e in (1, -1)]
            assert any(hit), 'zeta window root is not D*'
    assert sorted(verdicts) == ['clear', 'clear', 'window'], verdicts
    print('stratum 11 set 200: two families clear, zeta family keeps its window root D*')
    print(f'FAST FLAT AUDIT GATE PASS ({time.time() - t0:.0f}s)')


if __name__ == '__main__':
    main()
