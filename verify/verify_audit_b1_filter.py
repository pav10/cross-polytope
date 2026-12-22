"""Gate for the independent check of the EXACT_B1 §4 filter (docs/EXACT_B1.md §4a).

* Strata 1 and 4 (13 sets) and zeta's set 11/200 reproduce the archived symmetry classes, eutaxy and rank counts,
  and kept families.
* Negative controls:
  - a signed permutation outside the stabiliser is not a verified action;
  - an eutaxy certificate with a multiplier changed is rejected (positive z, or y b no longer large enough);
  - a kept family of set 11/200 has affine dimension <= 6, so a claimed rank rejection of it would be caught.
"""
import json
from pathlib import Path
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_b1_filter import (ROOT, STRATA, affine_dim, audit_set, build, eutaxy_ok, inputs, verified_actions,
                             _frame_order)


def main():
    t0 = time.time()
    archive = {}
    for line in (ROOT / 'results/exact_b1.jsonl').read_text().splitlines():
        r = json.loads(line)
        archive[r['sid'], r['index']] = r
    tasks = list(inputs([1, 4])) + [t for t in inputs([11]) if t[1] == 200]
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_b1'
        build(binary)
        rows = [audit_set((binary, sid, k, S, archive, 600)) for sid, k, S in tasks]
    assert len(rows) == 14 and all(r['archive_match'] for r in rows), [r for r in rows if not r['archive_match']]
    print('14 sets: classes, eutaxy, rank and kept families match the archive')

    # Controls on set 11/200 and the first stratum-4 set with an eutaxy exclusion.
    import numpy as np
    from cp4.exact_b1 import eutaxy_certificate, sign_rows
    sid, k, S = tasks[-1]
    st = STRATA[sid]
    C = [tuple(S[i]) for i in _frame_order(S, st['p'])]
    acts = verified_actions(C, st['residues'], st['p'])
    fake = tuple((i, 1) for i in range(len(C)))  # identity is verified; a transposition of two frame rows is not
    swap = tuple([(1, 1), (0, 1)] + [(i, 1) for i in range(2, len(C))])
    assert fake in acts and swap not in acts
    for m in archive[sid, k]['kept']:
        assert affine_dim(C, m) <= 6
    sid4, k4, S4 = next(t for t in tasks if archive[t[0], t[1]]['eutaxy'])
    C4 = [tuple(S4[i]) for i in _frame_order(S4, STRATA[sid4]['p'])]
    from audit_b1_filter import execute
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_b1'
        build(binary)
        masks, _ = execute(binary, S4, STRATA[sid4]['p'], 600)
    cert = None
    for m in masks:
        cert = eutaxy_certificate(np.array(C4), sign_rows(m))
        if cert is not None:
            break
    y, z = (list(map(int, v)) for v in cert)
    assert eutaxy_ok(C4, m, y, z)
    j = next(i for i, v in enumerate(z) if v)
    assert not eutaxy_ok(C4, m, y, z[:j] + [1] + z[j + 1:])           # z must be <= 0
    yb = sum(y[5 * a] + y[16 + 5 * a] for a in range(4))
    y2 = y[:]
    y2[0] -= yb                                                         # destroy the margin
    assert not eutaxy_ok(C4, m, y2, z)
    print('controls: unverified symmetry, perturbed certificates and kept-family rank all detected')
    print(f'B1 FILTER AUDIT GATE PASS ({time.time() - t0:.0f}s)')


if __name__ == '__main__':
    main()
