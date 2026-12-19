import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, time, itertools
sys.path.insert(0,_os.path.join(_REPO, 'scripts/mas/strategy_review/frontA'))
import numpy as np
from fractions import Fraction as Fr
from genbb import gamma_vectors, build
sid=int(sys.argv[1]); bound=Fr(sys.argv[2]); K=int(sys.argv[3]); seed=int(sys.argv[4]); cis=[int(x) for x in sys.argv[5].split(',')]
p,CVF=gamma_vectors(sid,bound); TH=Fr(81*p,100)
cases=[]
for A in [(0,),(0,1)]:
    B=tuple(k for k in range(4) if k not in A)
    for s1 in itertools.product([1,-1],repeat=3):
        for s2 in itertools.product([1,-1],repeat=3):
            cases.append([((0,1,2,3),(1,)+s1),((0,1,2,3),(1,)+s2),(A,(1,)*len(A)),(B,(1,)*len(B))])
rng=np.random.default_rng(seed)
for ci in cis:
    P,C=build(cases[ci],CVF,TH); t0=time.time()
    m,med,mx,se=P.knuth(K,rng)
    print('stratum',sid,'case',ci,'K',K,f'knuth mean {m:.3g} median {med:.3g} max {mx:.3g} se {se:.2g} ({time.time()-t0:.0f}s)',flush=True)
