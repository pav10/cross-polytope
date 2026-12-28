"""[Num] For strata whose r = 3 fixed-list relaxation is degenerate: the smallest r in {7/2, 4, 9/2, 5} at which the
multi-start SLP no longer reaches det ~ 0, and the value there.  (Degeneracy found = exact-checkable witness;
'not degenerate' is only 'no degenerate point found by K starts'.)
Usage: python3 radius.py OUT.json ids K"""
import sys, os, json, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from fractions import Fraction as F
from common import load_strata, HERE
from relax import make_list, slp, starts

out_f, ids, K = sys.argv[1], [int(x) for x in sys.argv[2].split(',')], int(sys.argv[3])
S = load_strata(5)
res = json.load(open(out_f)) if os.path.exists(out_f) else {}
for sid in ids:
    if str(sid) in res: continue
    s = S[sid]; p = s['p']; rng = np.random.default_rng(sid); t0 = time.time(); rec = {}
    for r in (F(7, 2), F(4), F(9, 2), F(5)):
        C = make_list(s['residues'], p, 5, r).astype(float) / p
        vals = []
        for X0 in starts(rng, 5, K):
            X, d, v = slp(X0, C, rng, deadline=time.time() + 8)
            if v > 1e-9:
                X, d, v = slp(X, C, rng, M=600.0, deadline=time.time() + 4)
            if v <= 1e-9: vals.append(d / p)
        rec[str(r)] = {'best': min(vals) if vals else None, 'nfeas': len(vals), 'size': len(C),
                       'vals': sorted(round(x, 6) for x in vals)}
        print(sid, p, str(r), rec[str(r)]['best'], len(C), round(time.time() - t0, 1), flush=True)
        if vals and min(vals) > 1e-6:
            break
    res[str(sid)] = rec
    json.dump(res, open(out_f, 'w'))
