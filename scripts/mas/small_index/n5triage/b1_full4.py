"""Complete generic B1 on the single canonical stratum-4 contact set (n = 5).  Usage: python3 b1_full4.py [seconds]"""
import sys, json
from collections import Counter
from common5 import HERE
from b1_n import B1, run_full
S = json.load(open(HERE + '/results/run5_4_canon.json'))[0]
b = B1(5, S, 2)
e = b.estimate(100, seed=1, max_seconds=300)
print('estimate', e, flush=True)
b = B1(5, S, 2)
L, st = run_full(b, time_limit=float(sys.argv[1]) if len(sys.argv) > 1 else 1800, log_every=500)
print('full B1:', st, 'leaves by dim', dict(Counter(L)), flush=True)
json.dump(dict(stats=st, leaves=L), open(HERE + '/results/b1_full4.json', 'w'))
