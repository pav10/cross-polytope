"""Global selection in strata 1 and 4 after the exact Stage A and reduction gates."""
from collections import Counter
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from exact_b1 import STRATA, inputs, build, run_one
from cp4.fast_flat import normals, classify, mean_indices, forced_slice
from cp4.faces import _frame_order
import numpy as np


def solve(binary, sid):
    p = STRATA[sid]['p']
    cases = 0
    status = Counter()
    for _, k, S in inputs([sid]):
        data = run_one((binary, 180, sid, k, S))
        cases += 1
        C = np.array([S[i] for i in _frame_order(S, p)])
        U = normals(C)
        B = (U @ C.T != 0).astype(np.int64)
        rel = mean_indices(C)
        for mask in data['kept']:
            d, r, result = classify(C, p, U, B, mask)
            if result not in ('clear', 'empty'):
                result = forced_slice(C, mask, p, rel)
                assert result in ('clear', 'empty'), (sid, k, mask, result)
                result = 'slice-' + result
            status[result] += 1
        print(sid, k, data['masks'], len(data['kept']), flush=True)
    assert cases == {1: 4, 4: 9}[sid]
    print('stratum', sid, 'sets', cases, 'families', status, flush=True)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_b1'
        build(binary)
        solve(binary, 1)
        solve(binary, 4)
    print('SMALL B1 PASS')
