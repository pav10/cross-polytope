"""Summarize measured exact A/B runs and list remaining family IDs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import signal
import time

from exact_b1 import ROOT, OPEN, STRATA, inputs
from fast_flat import expired, SkipFamily
from cp4.fast_flat import forced_slice, mean_indices
from cp4.faces import _frame_order
import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cover', type=Path, default=ROOT / 'results/exact_b1.jsonl')
    parser.add_argument('--flat', type=Path, default=ROOT / 'results/fast_flat.jsonl')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    signal.signal(signal.SIGPROF, expired)
    report = {}
    totals = Counter()
    with args.cover.open() as first, args.flat.open() as second:
        for (sid, index, S), cover, flat in zip(inputs(OPEN), first, second, strict=True):
            c, f = json.loads(cover), json.loads(flat)
            if (any((row['sid'], row['index']) != (sid, index) for row in (c, f))
                    or list(map(tuple, c['S'])) != S):
                raise ValueError('input or order mismatch')
            p = STRATA[sid]['p']
            C = np.array([S[i] for i in _frame_order(S, p)])
            rel = mean_indices(C)
            data = report.setdefault(sid, dict(counts=Counter(), remaining={}, slices={}))
            counts = data['counts']
            counts.update(sets=1, masks=c['masks'], raw=c['raw'], orbits=c['orbits'],
                          limited=c['limited'], families=len(c['kept']), search_cpu=c['search_cpu'],
                          filter_cpu=c['filter_cpu'], flat_cpu=f['cpu'])
            pending, slices = [], []
            start = time.process_time()
            for j, (m, (d, r, status)) in enumerate(zip(c['kept'], f['results'], strict=True)):
                if status in ('clear', 'empty'):
                    counts[status] += 1
                    continue
                if rel:
                    signal.setitimer(signal.ITIMER_PROF, 2)
                    try:
                        attempt = forced_slice(C, m, p, rel)
                    except SkipFamily:
                        attempt = 'later'
                    finally:
                        signal.setitimer(signal.ITIMER_PROF, 0)
                    if attempt in ('clear', 'empty'):
                        counts['slice_' + attempt] += 1
                        slices.append([j, attempt])
                        continue
                counts['remaining'] += 1
                counts[status] += 1
                pending.append([j, d, r, status])
            if pending:
                data['remaining'][index] = pending
            if slices:
                data['slices'][index] = slices
            counts['slice_cpu'] += time.process_time() - start
    for sid, data in report.items():
        counts = data['counts']
        assert counts['families'] == sum(counts[k] for k in
            ('empty', 'clear', 'slice_clear', 'slice_empty', 'remaining'))
        totals.update(counts)
        print(sid, dict(counts), flush=True)
    print('total', dict(totals))
    args.out.write_text(json.dumps(dict(strata=report, total=totals), separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
