"""Combined status of the 891 n = 5 strata with p >= 5 at T = 781/2000 (docs/N5_BOUNDS.md).
Reads theory/results/status_p5.json (run theory/summary.py first), the engine check logs
(engine/logs/d5/s<sid>.check, CHECK PASS) and engine/summary_d5.json, and minmap/results/minmap.json.
Writes exclusions_T.json and prints the counts."""
import json, re, glob
from collections import Counter
th = {r['id']: r for r in json.load(open('theory/results/status_p5.json'))}
eng = set()
for f in glob.glob('engine/logs/d5/*.check'):
    if 'CHECK PASS' in open(f).read():
        eng.add(int(re.search(r's(\d+)\.check', f).group(1)))
s5 = json.load(open('engine/summary_d5.json'))
closed_num = {int(k) for k, v in s5.items() if v['closed'] == v['cases']} - eng
mm = {r['sid']: r for r in json.load(open('minmap/results/minmap.json'))['rows']}
out = []
for sid, r in sorted(th.items()):
    rules = [r['status']] if r['status'] in ('R1', 'R4', "R4'", 'R5') else []
    if sid in eng:
        rules.append('BB')
    m = mm.get(sid)
    ub = m['exact_det'] if m and m.get('exact_ok') else None
    st = 'excluded' if rules else ('closed-unchecked' if sid in closed_num else 'open')
    out.append(dict(id=sid, p=r['p'], type=r['type'], pattern=r['pattern'], status=st, rules=rules,
                    exact_upper=ub, localmin=r['localmin'] is not None))
json.dump(out, open('exclusions_T.json', 'w'), indent=0)
c = Counter(x['status'] for x in out)
print('strata', len(out), dict(c))
print('excluded by rule:', Counter('+'.join(x['rules']) for x in out if x['rules']))
op = [x for x in out if x['status'] != 'excluded']
print('not excluded with exact upper bound:', sum(x['exact_upper'] is not None for x in op), 'of', len(op))
print('not excluded by type:', Counter(x['type'] for x in op))
print('not excluded by p<=10:', sum(x['p'] <= 10 for x in op))
assert not any(x['localmin'] and x['status'] == 'excluded' for x in out)
