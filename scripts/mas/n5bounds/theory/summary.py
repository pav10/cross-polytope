"""Per-stratum status table for the 891 n = 5 strata with p >= 5 at T = 781/2000 (REPORT §6).
Reads r_blocks.json, r_facet.json, results/bb_*.jsonl.  Writes results/status_p5.json and prints counts."""
import json, glob
from fractions import Fraction as F
from collections import Counter
from n5common import LOCALMIN, T

R = {r['id']: r for r in json.load(open('r_blocks.json'))}
R5 = {r['id']: r for r in json.load(open('r_induct.json'))}
import re
# sids whose certificate passed the independent replay (check_blockbb / check_blocklp logs)
PASS = set()
for f in glob.glob('logs/cert_*.log') + glob.glob('logs/lp23c_*.log') + glob.glob('logs/lp23d_*.log'):
    for l in open(f):
        m = re.match(r'CHECK PASS n=5 sid=(\d+) ', l)
        if m:
            PASS.add(int(m.group(1)))
bb = {}
for f in sorted(glob.glob('results/bb_1*.jsonl')) + ['results/bb_23lp.jsonl']:
    for l in open(f):
        r = json.loads(l)
        if r['sid'] not in bb or r['closed']:
            bb[r['sid']] = r
rows = []
for sid, r in sorted(R.items()):
    if r['p'] < 5:
        continue
    if F(r['R1u']) > T:
        st = 'R1'
    elif sid in R5 and R5[sid]['ex_u']:
        st = 'R5'
    elif sid in bb and bb[sid]['closed']:
        st = ("R4'" if r['pattern'] == [2, 3] else 'R4') if sid in PASS else 'R4-unchecked'
    elif F(r['R1c']) > T:
        st = 'R1-cond'
    else:
        st = 'open'
    rows.append(dict(id=sid, p=r['p'], type=r['typ'], pattern=r['pattern'], status=st,
                     R1u=r['R1u'], R1c=r['R1c'], R2u=r['R2u'], localmin=LOCALMIN.get(sid),
                     bb=({k: bb[sid][k] for k in ('closed', 'boxes', 'secs', 'closed_fraction')} if sid in bb else None)))
json.dump(rows, open('results/status_p5.json', 'w'), indent=0)
print('strata with p >= 5:', len(rows))
print('status:', Counter(r['status'] for r in rows))
print('status by type:', sorted(Counter((r['type'], r['status']) for r in rows).items()))
print('R4 by pattern:', Counter(tuple(r['pattern']) for r in rows if r['status'] == 'R4'))
print('open blocks by pattern:', Counter(tuple(r['pattern']) for r in rows if r['status'] in ('open', 'R1-cond') and r['type'] == 'blocks'))
byp = Counter((r['p'], r['status']) for r in rows)
ps = sorted({r['p'] for r in rows})
print("| p | strata | R1 | R4 | R4' | R5 | open |")
for p in ps:
    tot = sum(byp[(p, k)] for k in ('R1', 'R4', "R4'", 'R5', 'R1-cond', 'open', 'R4-unchecked'))
    print('|', p, '|', tot, '|', byp[(p, 'R1')], '|', byp[(p, 'R4')], '|', byp[(p, "R4'")], '|', byp[(p, 'R5')], '|',
          byp[(p, 'open')] + byp[(p, 'R1-cond')] + byp[(p, 'R4-unchecked')], '|')
print('open 2+3:', [r['id'] for r in rows if r['status'] == 'open' and r['pattern'] == [2, 3]])
print('open 1+4:', [r['id'] for r in rows if r['status'] == 'open' and r['pattern'] == [1, 4]])
for sid in LOCALMIN:
    r = [x for x in rows if x['id'] == sid][0]
    print('local-min stratum', sid, 'status', r['status'])
    assert r['status'] == 'open'
