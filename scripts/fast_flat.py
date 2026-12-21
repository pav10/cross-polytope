"""Partial exact B2 pass on JSON lines emitted by scripts/exact_b1.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import signal
import sys
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.fast_flat import classify, normals
from cp4.faces import _frame_order


class SkipFamily(Exception):
    pass


def expired(*args):
    raise SkipFamily


def process(row, p, seconds):
    S = row['S']
    C = np.array([S[i] for i in _frame_order(S, p)], dtype=np.int64)
    if C.shape[0] > 16 or abs(C).max() > 4:
        raise ValueError('input outside exact B1 bounds')
    U = normals(C)
    B = (U @ C.T != 0).astype(np.int64)
    results = []
    start = time.process_time()
    for masks in row['kept']:
        signal.setitimer(signal.ITIMER_PROF, seconds)
        try:
            result = classify(C, p, U, B, masks)
        except SkipFamily:
            result = (None, None, 'timeout')
        finally:
            signal.setitimer(signal.ITIMER_PROF, 0)
        results.append(result)
    return dict(sid=row['sid'], index=row['index'], results=results,
                cpu=time.process_time() - start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--seconds', type=float, default=.3, help='CPU limit per family, 0 disables')
    args = parser.parse_args()
    signal.signal(signal.SIGPROF, expired)
    strata = json.loads((ROOT / 'data/strata.json').read_text())
    totals = Counter()
    with args.input.open() as src, args.out.open('x') as dst:
        for line in src:
            row = json.loads(line)
            out = process(row, strata[row['sid']]['p'], args.seconds)
            print(json.dumps(out, separators=(',', ':')), file=dst, flush=True)
            totals.update(r[2] for r in out['results'])
            print(row['sid'], row['index'], dict(totals), flush=True)


if __name__ == '__main__':
    main()
