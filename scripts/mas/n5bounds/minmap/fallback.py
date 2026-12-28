"""Fallback exactification for strata whose best record did not exactify into the same stratum: try the next
records (by float det) until an EXACT lattice with p >= 5 and a max-det frame in that stratum is found.
Updates results/minmap.json rows in place (adds exact_* from the fallback record, 'exact_from' = rank).
Usage: python3 fallback.py [maxtries]"""
import sys, os, json, glob
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from exactify import exact_point
T = F(781, 2000)
M = json.load(open(os.path.join(HERE, 'results/minmap.json')))
recs = []
for fn in sorted(glob.glob(os.path.join(HERE, 'results/r5_*.jsonl'))):
    for line in open(fn):
        d = json.loads(line)
        if 'p' in d and d.get('frame_strata') and d.get('contacts'):
            d['src'] = os.path.basename(fn); recs.append(d)
for e in json.load(open(os.path.join(HERE, '../../small_index/numerics/results/examples_p_ge5.json'))):
    e = dict(e); e['src'] = 'numerics/examples_p_ge5'; recs.append(e)
mt = int(sys.argv[1]) if len(sys.argv) > 1 else 12
for r in M['rows']:
    if r.get('exact_ok'):
        continue
    s = str(r['sid'])
    cand = sorted([d for d in recs if s in map(str, d['frame_strata'])], key=lambda d: d['det'])
    for k, d in enumerate(cand[:mt]):
        for den in (10 ** 9, 10 ** 12, 10 ** 6):
            ex = exact_point(d['contacts'], d['Y'], den)
            ok = ex['status'] == 'EXACT' and s in ex['frame_strata'] and ex['p'] >= 5
            if ok:
                break
        print(s, k, den, ex['status'], ex.get('p'), ex.get('frame_strata'), ok, flush=True)
        if ok:
            r.update(exact='EXACT', exact_det=ex['det'], exact_det_float=ex['det_float'], exact_strata=ex['frame_strata'],
                     exact_p=ex['p'], exact_ok=True, exact_margin=float(F(ex['det']) / T - 1), Y_exact=ex['Y_exact'],
                     exact_from=k, exact_den=den)
            break
json.dump(M, open(os.path.join(HERE, 'results/minmap.json'), 'w'))
print('exact_ok rows:', sum(1 for r in M['rows'] if r.get('exact_ok')), 'of', len(M['rows']))
