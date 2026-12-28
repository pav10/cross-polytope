"""Summarise out/TAG/*.pkl (build results) and logs/TAG/*.check (checker results) into a per-stratum table.
Usage: python3 summ.py TAG [TAG2 ...]  -> prints a markdown table and writes summary_TAGs.json"""
import sys, os, glob, pickle, json, re

HERE = os.path.dirname(os.path.abspath(__file__))
tri = {r['id']: r for r in json.load(open(os.path.join(HERE, 'triage_bb.json')))['rows']}
rows = {}
for tag in sys.argv[1:]:
    for f in glob.glob(os.path.join(HERE, 'out', tag, 's*.pkl')):
        sid = int(re.findall(r's(\d+)\.pkl', f)[0])
        D = pickle.load(open(f, 'rb'))
        res = D['res']; meta = D['meta']
        ck = os.path.join(HERE, 'logs', tag, f's{sid}.check')
        chk = None
        if os.path.exists(ck):
            txt = open(ck).read()
            chk = 'PASS' if 'CHECK PASS' in txt and 'LOCAL' not in txt else ('FAIL' if 'CHECK FAIL' in txt else 'running')
        rows[sid] = dict(sid=sid, p=meta['p'], dim=tri[sid]['dim'], cases=meta['ncases'],
                         closed=sum(r['status'] == 'closed' for r in res), nodes=sum(r['nodes'] for r in res),
                         secs=round(sum(r['time'] for r in res), 1), TH=str(meta['TH']), check=chk, tag=tag,
                         open=[(r['case'], r['status']) for r in res if r['status'] != 'closed'])
print('| stratum | p | dim | cases | closed | nodes | CPU s | TH = pT | exact check |')
print('|---|---|---|---|---|---|---|---|---|')
for sid in sorted(rows, key=lambda s: (rows[s]['dim'], s)):
    r = rows[sid]
    print(f"| {sid} | {r['p']} | {r['dim']} | {r['cases']} | {r['closed']} | {r['nodes']} | {r['secs']} | {r['TH']} | "
          f"{r['check']} |")
full = [r for r in rows.values() if r['closed'] == r['cases']]
print(f"strata built: {len(rows)}; fully closed: {len(full)}; checked PASS: {sum(r['check'] == 'PASS' for r in full)}; "
      f"total nodes {sum(r['nodes'] for r in rows.values())}, CPU {sum(r['secs'] for r in rows.values()):.0f} s")
json.dump(rows, open(os.path.join(HERE, 'summary_' + '_'.join(sys.argv[1:]) + '.json'), 'w'), indent=1)
