import sys, numpy as np, time
import bb15m as M
def knuth(s,K,rng):
    lo0,hi0=M.ROOT[s]; ests=[]; depths=[]
    for _ in range(K):
        lo,hi=lo0.copy(),hi0.copy(); tot=1.; w=1.; d=0
        while True:
            j=((hi-lo)/(M.ROOT[s][1]-M.ROOT[s][0])).argmax(); mid=(lo[j]+hi[j])/2
            l2,h2=lo.copy(),hi.copy(); h2[j]=mid; l3=lo.copy(); l3[j]=mid
            st=M.process(np.array([l2,l3]),np.array([h2,hi]),s)
            alive=[c for c,x in zip([(l2,h2),(l3,hi)],st) if x==0]
            if not alive or d>200: break
            w*=len(alive); tot+=w; d+=1
            lo,hi=alive[rng.integers(len(alive))]
        ests.append(tot); depths.append(d)
    e=np.array(ests); return e.mean(), np.median(e), e.max(), e.std()/np.sqrt(K), max(depths)
import json
if len(sys.argv)>5:
    lo,hi=json.loads(sys.argv[5]); s0=int(sys.argv[1]); M.ROOT[s0]=(np.array(lo,float),np.array(hi,float))
s=int(sys.argv[1]); K=int(sys.argv[2]); M.TH=float(sys.argv[3])
t0=time.time(); print(s,knuth(s,K,np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 0)),time.time()-t0)
