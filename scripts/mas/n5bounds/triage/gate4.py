"""Gate on n = 4 (known answers): relaxation values for strata 8, 9, 10, 15, 17 (excluded by box B&B / mass
bounds at T = 81/100: the L_2 relaxation should stay above 0.81 if it is the relaxation the B&B proves),
negative control stratum 11 (zeta: value must be <= D* = 0.8082200009) and stratum 14."""
import sys, json, time
from fractions import Fraction as F
from common import load_strata, HERE
from relax import run_stratum
S = load_strata(4)
ids = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [11, 8, 15, 17, 9, 10, 14]
K = int(sys.argv[2]) if len(sys.argv) > 2 else 12
out = {}
for sid in ids:
    t = time.time()
    r = run_stratum(S[sid]['residues'], S[sid]['p'], 4, [F(2), F(5, 2), F(3)], K, sid, 600)
    out[sid] = r
    print(sid, 'p', S[sid]['p'], {k: (v['best'], v['nfeas'], v['nstarts'], v['vals'][:4]) for k, v in r.items() if k != 'secs'},
          r['secs'], 's', flush=True)
json.dump(out, open(f'{HERE}/results/gate4.json', 'w'))
