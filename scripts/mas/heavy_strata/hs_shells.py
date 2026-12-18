import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import json, itertools
from fractions import Fraction as Fr
from collections import defaultdict
S=json.load(open(_os.path.join(_ROOT, 'data/strata.json')))
for sid in [14,4,5,9,1,8,10,2,3,0]:
    st=[s for s in S if s['id']==sid][0]; p=st['p']
    out=defaultdict(set)
    for r in st['residues']:
        if not any(r): continue
        for z in itertools.product(range(-2,2),repeat=4):
            c=tuple(Fr(a,p)+k for a,k in zip(r,z)); n=sum(abs(x) for x in c)
            if n<2: out[n].add(max(c,tuple(-x for x in c)))
    print(f'stratum {sid} p={p} residues {st["residues"]}')
    for n in sorted(out): print(f'   norm {n} (budget {2*n-2}): ',[tuple(int(p*x) for x in c) for c in sorted(out[n])])
