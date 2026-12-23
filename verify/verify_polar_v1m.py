"""Cubic certificates (cp4.polar) for the kept families of the 209 sets added in paper v1m.

Paper v1m drops the reductions two_pairs, squares and norm (cp4.contact_reduction.PAPER_SKIP), which keeps 500
sets instead of 291. The 209 new sets have their own certified B1 cover in results/exact_b1_v1m.jsonl
(scripts/exact_b1.py --paper-skip --new-only, trace-checked). Their 9 kept families (stratum 1 set 1, stratum 5
set 39) each have a whole-cell certificate for both signs of det. This script rebuilds the family list, checks that
the archive covers exactly the 209 new sets, and checks every stored record of results/polar_v1m.jsonl.gz with
verify_polar.check and audit_polar.audit (exact).

usage: verify_polar_v1m.py [--generate]
"""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
sys.path.insert(0, str(ROOT / 'verify'))
sys.path.insert(0, str(ROOT / 'scripts'))
from cp4.faces import _frame_order
from cp4.contact_reduction import PAPER_SKIP
import verify_polar as vp
import audit_polar

RESULTS = ROOT / 'results'
ARCHIVE = RESULTS / 'exact_b1_v1m.jsonl'
DATA = RESULTS / 'polar_v1m.jsonl.gz'
P = {1: 2, 2: 2, 3: 2, 4: 3, 5: 3, 11: 4}
NEW_SETS = {1: 12, 4: 6, 5: 64, 11: 127}
COUNTS = {1: 1, 5: 8}


def families():
    from exact_b1 import OPEN, inputs
    old = {(r['sid'], r['index']) for r in map(json.loads, (RESULTS / 'exact_b1.jsonl').open())}
    new = {(sid, k): S for sid, k, S in inputs(OPEN, PAPER_SKIP) if (sid, k) not in old}
    rows = [json.loads(l) for l in ARCHIVE.open()]
    if {(r['sid'], r['index']) for r in rows} != set(new) or len(rows) != len(new):
        raise ValueError('the archive does not cover exactly the new sets')
    if dict(Counter(sid for sid, _ in new)) != NEW_SETS:
        raise ValueError(f'unexpected new sets {Counter(sid for sid, _ in new)}')
    out = []
    for r in rows:
        sid, k = r['sid'], r['index']
        S = list(map(tuple, r['S']))
        if S != list(new[sid, k]):
            raise ValueError(f'contact mismatch {sid} {k}')
        C = np.array([S[q] for q in _frame_order(S, P[sid])])
        out.extend((sid, k, i, C, m) for i, m in enumerate(r['kept']))
    out.sort(key=lambda x: x[:3])
    if dict(Counter(x[0] for x in out)) != COUNTS:
        raise ValueError(f'unexpected family counts {Counter(x[0] for x in out)}')
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--generate', action='store_true')
    a = ap.parse_args()
    fams = families()
    if a.generate:
        with gzip.open(DATA, 'wt') as f:
            for sid, k, i, C, m in fams:
                print(json.dumps([sid, k, i, *vp.generate(C, m, P[sid])], separators=(',', ':')), file=f)
    rows = [json.loads(l) for l in gzip.open(DATA, 'rt')]
    if len(rows) != len(fams):
        raise ValueError(f'{len(rows)} records for {len(fams)} families')
    for (sid, k, i, C, m), row in zip(fams, rows):
        if row[:3] != [sid, k, i]:
            raise ValueError(f'coverage mismatch at {sid} {k} {i}')
        record = row[3:]
        if len(record) != 1 or any(proof is None for proof in record[0]):
            raise ValueError(f'not a whole-cell certificate for both signs: {sid} {k} {i}')
        if vp.check(C, m, record, P[sid]) != 'direct':
            raise ValueError(f'unexpected kind at {sid} {k} {i}')
        audit_polar.audit([tuple(c) for c in C.tolist()], m, P[sid], record)
    swapped = rows[0][:3] + [[rows[0][3][1], rows[0][3][0]]]
    try:
        vp.check(fams[0][3], fams[0][4], swapped[3:], P[fams[0][0]])
        audit_polar.audit([tuple(c) for c in fams[0][3].tolist()], fams[0][4], P[fams[0][0]], swapped[3:])
    except Exception:
        pass
    else:
        raise AssertionError('a certificate with exchanged signs was accepted')
    print(dict(Counter(x[0] for x in fams)), 'families checked')
    print(f'POLAR V1M PASS {len(fams)}')


if __name__ == '__main__':
    main()
