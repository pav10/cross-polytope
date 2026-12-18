import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, numpy as np, itertools, json
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import fast_short_vectors
X=np.load(sys.argv[1]); sid=int(sys.argv[2])
st=[s for s in json.load(open(_os.path.join(_ROOT, 'data/strata.json'))) if s['id']==sid][0]; p=st['p']
np.set_printoptions(precision=7,suppress=True,linewidth=150)
print(X, 'det/p', abs(np.linalg.det(X))/p)
res=[np.array(r)/p for r in st['residues'] if any(r)]
cand=res+list(np.eye(4)); Bas=None
for comb in itertools.combinations(range(len(cand)),4):
    Bm=np.array([cand[i] for i in comb])
    if abs(abs(np.linalg.det(Bm))-1/p)<1e-9: Bas=Bm;break
Y=Bas@X
Qa,N=fast_short_vectors(Y,2.0+1e-6,cap=30)
Q=[];
for q in Qa:
    if not any((np.allclose(q,-r)) for r in Q): Q.append(q)
Q=np.array(Q); print(len(Q),'min pairs')
fr=Q@Bas  # frame coords
for f in fr: print(np.round(f*p).astype(int), np.round(np.abs(f@X).sum(),9))
dets=[round(abs(np.linalg.det(Q[list(t)]))*1e6)/1e6 for t in itertools.combinations(range(len(Q)),4)]
from collections import Counter; print(Counter(dets))
