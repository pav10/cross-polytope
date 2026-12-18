import json, sys, numpy as np
from collections import Counter
sys.path.insert(0,'.')
from strata_n import lift_candidates
n=int(sys.argv[1]); D=json.load(open(sys.argv[2]))['strata']; A=json.load(open(f'analysis{n}.json'))
out=[]
for s,a in zip(D,A):
    cand,forced=lift_candidates(np.array(s['residues']),s['p'],n)
    out.append((s['p'],len(cand),len(forced),a['bP']))
json.dump(out,open(f'pools{n}.json','w'))
import statistics
rem=[o for o in out if eval(o[3].replace('/','*1.0/') if '/' in o[3] else o[3])<=float(eval(sys.argv[3]))]
print('pool sizes all: min/median/max', min(o[1] for o in out), statistics.median(o[1] for o in out), max(o[1] for o in out))
print('remaining:', len(rem), 'pool min/median/max', min(o[1] for o in rem), statistics.median(o[1] for o in rem), max(o[1] for o in rem))
print('forced (incl frame) median', statistics.median(o[2] for o in rem))
byp={}
for o in rem: byp.setdefault(o[0],[]).append(o[1])
print({p:(min(v),max(v)) for p,v in sorted(byp.items())})
