"""Knuth estimates of the box B&B for the pair strata (rows 3,4 support-disjoint; 8 parameters).
usage: knuth_pair.py SID BOUND K NCASES SEED [fraconly]"""
import sys, itertools, time
import numpy as np
from fractions import Fraction as Fr
from genbb import gamma_vectors, build
sid=int(sys.argv[1]); bound=Fr(sys.argv[2]); K=int(sys.argv[3]); NC=int(sys.argv[4]); seed=int(sys.argv[5])
p,CVF=gamma_vectors(sid,bound,keep_int=(len(sys.argv)<7))
TH=Fr(81*p,100)
cases=[]
for A in [(0,),(0,1)]:
    B=tuple(k for k in range(4) if k not in A)
    for s1 in itertools.product([1,-1],repeat=3):
        for s2 in itertools.product([1,-1],repeat=3):
            cases.append([((0,1,2,3),(1,)+s1),((0,1,2,3),(1,)+s2),(A,(1,)*len(A)),(B,(1,)*len(B))])
rng=np.random.default_rng(seed); pick=rng.choice(len(cases),size=NC,replace=False)
print('stratum',sid,'p',p,'vectors',len(CVF),'cases',len(cases),'TH',float(TH),flush=True)
tot=[]
for ci in pick:
    P,C=build(cases[ci],CVF,TH); t0=time.time()
    m,med,mx,se=P.knuth(K,rng); tot.append(m)
    print('case',ci,cases[ci][0][1],cases[ci][1][1],cases[ci][2][0],f'knuth mean {m:.3g} median {med:.3g} max {mx:.3g} se {se:.2g} ({time.time()-t0:.0f}s)',flush=True)
print('mean over cases %.3g  => stratum total ~ %.3g nodes (x%d cases)'%(np.mean(tot),np.mean(tot)*len(cases),len(cases)))
