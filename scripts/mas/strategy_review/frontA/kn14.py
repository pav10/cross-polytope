import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time, itertools
import numpy as np
from fractions import Fraction as Fr
from genbb import gamma_vectors, build
K=int(sys.argv[1]); seed=int(sys.argv[2])
p,CVF=gamma_vectors(14,Fr(2)); TH=Fr(81*p,100)
X=np.load(_os.path.join(_REPO, 'scripts/mas/heavy_strata/hsX_14_2_3.npy'))
print('L14 frame det/5',abs(np.linalg.det(X))/5); X=X*np.where(X[0]<0,-1,1)[None,:]
S=np.sign(X); S[S==0]=1; print(S.astype(int).tolist(), np.round(X,3).tolist())
rng=np.random.default_rng(seed)
pats=[[tuple(int(z) for z in r) for r in S]]
for _ in range(3): pats.append([(1,1,1,1)]+[tuple(int(z) for z in rng.choice([1,-1],size=4)) for _ in range(3)])
print('vectors',len(CVF),'TH',float(TH),flush=True)
for pt in pats:
    P,C=build([((0,1,2,3),s) for s in pt],CVF,TH); t0=time.time()
    m,med,mx,se=P.knuth(K,rng)
    print('pattern',pt,f'knuth mean {m:.3g} median {med:.3g} max {mx:.3g} se {se:.2g} ({time.time()-t0:.0f}s)',flush=True)
