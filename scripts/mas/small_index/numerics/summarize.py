"""Group sidescent results into distinct local minima, certify one representative of each (certify.py),
and print the distribution of the max-det index p.
Usage: python3 summarize.py OUT.json file1.jsonl [file2.jsonl ...]   (env NOCERT=1: skip certification)
Distinct minima are keyed by (n, det rounded to 1e-8, #pairs, rank, p).  [Num] for the grouping; the
certificate per representative is [P+C] when status == CERTIFIED."""
import sys, os, json, time
from collections import defaultdict, Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify import certify_line

outf = sys.argv[1]
groups = defaultdict(list); runs = Counter(); bad = Counter()
startinfo = defaultdict(Counter)
for fn in sys.argv[2:]:
    for line in open(fn):
        d = json.loads(line)
        runs[(d['n'], d['mode'] if not d['mode'].startswith('strat') else 'strata')] += 1
        if 'p' not in d or 'det' not in d:
            bad[d.get('status')] += 1; continue
        key = (d['n'], round(d['det'], 8), d['pairs'], d['rank'], d['p'])
        groups[key].append(d)
        if 'start_p' in d:
            startinfo[d['n']][(d['start_p'], d['p'])] += 1
cache = {}
if os.path.exists(outf):
    for r in json.load(open(outf))['minima']:
        cache[tuple(r['key'])] = r
res = []
for key in sorted(groups):
    L = groups[key]
    st = Counter(x['status'] for x in L)
    rep = min(L, key=lambda x: (x['status'] != 'strict_num', -(x.get('kkt_minslack') or 0)))
    r = {'key': list(key), 'n': key[0], 'det': key[1], 'pairs': key[2], 'rank': key[3], 'p': key[4], 'count': len(L),
         'statuses': dict(st), 'nframes': rep['nframes'], 'facedim': rep['facedim'], 'zeros': rep['zeros'],
         'modes': dict(Counter('strata' if x['mode'].startswith('strat') else x['mode'] for x in L)),
         'start_ps': dict(Counter(str(x.get('start_p')) for x in L)), 'Y': rep['Y'], 'contacts': rep['contacts']}
    if tuple(key) in cache and 'cert' in cache[tuple(key)]:
        r['cert'] = cache[tuple(key)]['cert']
    elif not os.environ.get('NOCERT'):
        t0 = time.time()
        try:
            c = certify_line(rep)
        except Exception as e:
            c = {'status': 'error', 'err': repr(e)}
        c['secs'] = round(time.time() - t0, 1)
        r['cert'] = c
        print('certified', key, c.get('status'), c.get('secs'), flush=True)
    res.append(r)
json.dump({'runs': {str(k): v for k, v in runs.items()}, 'unanalysed': dict(bad), 'minima': res,
           'start_to_p': {n: {str(k): v for k, v in c.items()} for n, c in startinfo.items()}}, open(outf, 'w'))
for n in sorted(set(k[0] for k in groups)):
    R = [r for r in res if r['n'] == n]
    print(f'\n=== n={n}: runs {sum(v for k, v in runs.items() if k[0] == n)}, distinct minima {len(R)}')
    print(' det          pairs rank fdim zeros p  frames count  numstatus           cert')
    for r in sorted(R, key=lambda r: r['det']):
        print(f" {r['det']:.8f}  {r['pairs']:4d} {r['rank']:4d} {r['facedim']:4d} {r['zeros']:4d} {r['p']:2d} {r['nframes']:6d} "
              f"{r['count']:5d}  {str(r['statuses']):20s} {r.get('cert', {}).get('status')}")
    pc = Counter(); best = {}
    for r in R:
        pc[r['p']] += r['count']
        best[r['p']] = min(best.get(r['p'], 9), r['det'])
    print(' runs ending at index p:', dict(sorted(pc.items())))
    print(' distinct minima per p:', dict(sorted(Counter(r['p'] for r in R).items())))
    print(' best det per p:', {p: best[p] for p in sorted(best)})
    print(' certified minima per p:', dict(sorted(Counter(r['p'] for r in R if r.get('cert', {}).get('status') == 'CERTIFIED').items())))
print('\nunanalysed runs:', dict(bad))
