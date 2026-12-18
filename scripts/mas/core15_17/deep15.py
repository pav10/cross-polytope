import sys, numpy as np
import bb15m as M
s=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); M.TH=4.86
found=0
for probe in range(3000):
    lo,hi=[a.copy() for a in M.ROOT[s]]; d=0; both=0
    while True:
        j=((hi-lo)/(M.ROOT[s][1]-M.ROOT[s][0])).argmax(); mid=(lo[j]+hi[j])/2
        l2,h2=lo.copy(),hi.copy(); h2[j]=mid; l3=lo.copy(); l3[j]=mid
        st=M.process(np.array([l2,l3]),np.array([h2,hi]),s)
        alive=[c for c,x in zip([(l2,h2),(l3,hi)],st) if x==0]
        if not alive: break
        d+=1
        if d>=30:
            c=(lo+hi)/2; X=M.frames(c[None],s)[0]
            print('deep point', np.round(c,5), 'det', M.detX(X), 'norms', np.round(np.abs(M.CV@X).sum(1),4)); print(np.round(X,4)); found+=1; break
        lo,hi=alive[rng.integers(len(alive))]
    if found>=3: break
