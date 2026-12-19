"""Knuth tree-size estimate for every sub-box of the stratum-17 plan (all 3 patterns x 2^K boxes) -> JSON.
usage: knuth_sweep.py K PROBES OUT.json [JOBS]   (heavy-tailed: a lower bound in practice, see STRATUM17_BB)"""
import sys, json, time
from multiprocessing import Pool
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
import s17
K, PR, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; JOBS = int(sys.argv[4]) if len(sys.argv) > 4 else 3
def one(a):
    pat, I = a; lo, hi = s17.subbox(K, I); P, _ = s17.problem(pat, lo, hi); t = time.time()
    m, med, mx, se = P.knuth(PR, np.random.default_rng(1000 * pat + I))
    return dict(pat=pat, K=K, I=I, mean=float(m), median=float(med), max=float(mx), se=float(se), s=round(time.time() - t, 1))
if __name__ == '__main__':
    todo = [(p, I) for p in (0, 1, 2) for I in range(2 ** K)]; res = []; t0 = time.time()
    with Pool(JOBS) as pool:
        for r in pool.imap_unordered(one, todo):
            res.append(r)
            if len(res) % 16 == 0: print(len(res), 'boxes', f'{time.time() - t0:.0f}s', flush=True)
    json.dump(sorted(res, key=lambda r: (r['pat'], r['I'])), open(OUT, 'w'), indent=0)
    for p in (0, 1, 2):
        rs = [r for r in res if r['pat'] == p]
        print('pattern', p, 'sum of means %.3g' % sum(r['mean'] for r in rs), 'top', sorted(((round(r['mean']), r['I']) for r in rs), reverse=True)[:5], flush=True)
