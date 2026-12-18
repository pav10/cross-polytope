import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import json, itertools, sys
from collections import Counter
import numpy as np
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
A=json.load(open(_os.path.join(_ROOT, 'results/stageA_11.json')))['contact_sets']
b2=json.load(open(_os.path.join(_ROOT, 'results/stageB2_11.json')))['sets']
pend={s['set']:s['status'].get('pending',0)+s['status'].get('deferred',0) for s in b2}
res=Counter(); pres=Counter()
for k,S in enumerate(A):
    C=np.array(S,float); best=0
    for tri in itertools.combinations(range(len(S)),3):
        M=C[list(tri)]
        if np.linalg.matrix_rank(M)<3: continue
        # normal
        u=np.linalg.svd(M)[2][-1]
        cnt=int(np.sum(np.abs(C@u)<1e-9)); best=max(best,cnt)
    out=len(S)-best
    res[(len(S),out)]+=1; pres[(len(S),out)]+=pend[k]
print('(|S|, min #outside a hyperplane): #sets'); print(sorted(res.items()))
print('pending+deferred leaves by class'); print(sorted(pres.items()))
