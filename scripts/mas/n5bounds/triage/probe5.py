import sys, json, time
from fractions import Fraction as F
from common import load_strata
from relax import run_stratum
S = load_strata(5)
ids = [int(x) for x in sys.argv[1].split(',')]; K = int(sys.argv[2])
for sid in ids:
    r = run_stratum(S[sid]['residues'], S[sid]['p'], 5, [F(2), F(5, 2), F(3)], K, sid, 900)
    print(sid, 'p', S[sid]['p'], {k: (round(v['best'], 7) if v['best'] is not None else None, v['nfeas'], v['nstarts'], v['size'], [float(x) for x in v['vals'][:5]]) for k, v in r.items() if k != 'secs'}, r['secs'], 's', flush=True)
