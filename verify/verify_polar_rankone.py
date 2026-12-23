"""Cubic certificates (cp4.polar) for the 9 094 kept families once closed by rank-one directions.

Paper v1l, Section 8: every kept family other than the equality cell (11, 200, 2) and the 1 985 families of
results/exact_budget.json ('remaining') has a whole-cell certificate for both signs of det, with no split and
no missing pair. This script rebuilds the family list from results/exact_b1.jsonl, checks every stored record of
results/polar_rankone.jsonl.gz with verify_polar.check (exact), and with --audit also with the independent
audit_polar.audit.

usage: verify_polar_rankone.py [--quick] [--audit] [--jobs N] [--generate OUT]
--quick checks every 25th family and the negative controls (gate G9); the default checks all 9 094.
"""
import argparse
from collections import Counter
import gzip
import json
from multiprocessing import Pool
from pathlib import Path
import sys
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
sys.path.insert(0, str(ROOT / 'verify'))
from cp4.faces import _frame_order
import verify_polar as vp

RESULTS = ROOT / 'results'
DATA = RESULTS / 'polar_rankone.jsonl.gz'
P = {1: 2, 2: 2, 3: 2, 4: 3, 5: 3, 11: 4}
COUNTS = {1: 87, 2: 5255, 3: 324, 4: 2, 5: 2925, 11: 501}
EQUALITY = (11, 200, 2)


def families():
    budget = json.loads((RESULTS / 'exact_budget.json').read_text())['strata']
    saved = {}
    out = []
    with (RESULTS / 'exact_b1.jsonl').open() as f:
        for r in map(json.loads, f):
            sid, k = r['sid'], r['index']
            if sid not in saved:
                saved[sid] = json.loads((RESULTS / f'stageA_{sid}.json').read_text())['contact_sets']
            if r['S'] != saved[sid][k]:
                raise ValueError(f'contact mismatch {sid} {k}')
            cubic = {x[0] for x in budget[str(sid)]['remaining'].get(str(k), [])}
            S = list(map(tuple, r['S']))
            C = np.array([S[q] for q in _frame_order(S, P[sid])])
            for i, m in enumerate(r['kept']):
                if (sid, k, i) != EQUALITY and i not in cubic:
                    out.append((sid, k, i, C, m))
    out.sort(key=lambda x: x[:3])
    got = Counter(x[0] for x in out)
    if dict(got) != COUNTS:
        raise ValueError(f'unexpected family counts {dict(got)}')
    return out


def work(item):
    (sid, k, i, C, m), row, audit = item
    if row[:3] != [sid, k, i]:
        raise ValueError(f'coverage mismatch at {sid} {k} {i}')
    record = row[3:]
    if len(record) != 1 or any(proof is None for proof in record[0]):
        raise ValueError(f'not a whole-cell certificate for both signs: {sid} {k} {i}')
    kind = vp.check(C, m, record, P[sid])
    if kind != 'direct':
        raise ValueError(f'unexpected kind {kind} at {sid} {k} {i}')
    if audit:
        import audit_polar
        audit_polar.audit([tuple(c) for c in C.tolist()], m, P[sid], record)
    return sid


def generate(item):
    sid, k, i, C, m = item
    record = vp.generate(C, m, P[sid])
    vp.check(C, m, record, P[sid])
    return [sid, k, i, *record]


def controls(fams, rows):
    """Certificates with the two signs exchanged, with negated weights, or with one sign missing must fail."""
    fam, row = fams[0], rows[0]

    def neg(x):
        return [neg(y) for y in x] if isinstance(x, list) else -x if type(x) is int else x

    swapped = row[:3] + [[row[3][0][1], row[3][0][0]]]
    negated = row[:3] + [[[neg(row[3][0][0][0])] + row[3][0][0][1:], row[3][0][1]]]
    half = row[:3] + [[None, row[3][0][1]]]
    for record in (swapped, negated, half):
        try:
            work((fam, record, False))
        except Exception:
            continue
        raise AssertionError('a corrupted certificate was accepted')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--audit', action='store_true')
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--generate', type=Path)
    a = ap.parse_args()
    t0 = time.time()
    fams = families()
    if a.generate:
        with Pool(a.jobs) as pool, gzip.open(a.generate, 'wt') as f:
            for row in pool.imap(generate, fams, chunksize=8):
                print(json.dumps(row, separators=(',', ':')), file=f)
        print('generated', len(fams))
        return
    with gzip.open(DATA, 'rt') as f:
        rows = [json.loads(l) for l in f]
    if len(rows) != len(fams):
        raise ValueError(f'{len(rows)} records for {len(fams)} families')
    controls(fams, rows)
    items = [(fam, row, a.audit) for j, (fam, row) in enumerate(zip(fams, rows)) if not a.quick or j % 25 == 0]
    with Pool(a.jobs) as pool:
        done = Counter(pool.imap_unordered(work, items, chunksize=16))
    print(dict(sorted(done.items())), 'checked of', len(fams), 'families;', round(time.time() - t0, 1), 's wall')
    print('POLAR RANKONE PASS' + (' (quick)' if a.quick else f' {len(fams)}'))


if __name__ == '__main__':
    main()
