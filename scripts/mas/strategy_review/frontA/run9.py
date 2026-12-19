import sys, time, itertools
import numpy as np
from fractions import Fraction as Fr
from genbb import gamma_vectors, build
sid=int(sys.argv[1]); ci=int(sys.argv[2]); tl=float(sys.argv[3]); bound=Fr(sys.argv[4])
p,CVF=gamma_vectors(sid,bound); TH=Fr(81*p,100)
cases=[]
for A in [(0,),(0,1)]:
    B=tuple(k for k in range(4) if k not in A)
    for s1 in itertools.product([1,-1],repeat=3):
        for s2 in itertools.product([1,-1],repeat=3):
            cases.append([((0,1,2,3),(1,)+s1),((0,1,2,3),(1,)+s2),(A,(1,)*len(A)),(B,(1,)*len(B))])
P,C=build(cases[ci],CVF,TH); t0=time.time()
print('stratum',sid,'case',ci,cases[ci],flush=True)
print(P.run(tl,minw=1e-4,log=100000)[:2],f'{time.time()-t0:.0f}s')
