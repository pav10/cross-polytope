import sys, numpy as np, time
import bb15
from bb15 import process
def split(lo,hi,mode):
    w=hi-lo; j=w.argmax()
    mid=(lo[j]+hi[j])/2
    l2,h2=lo.copy(),hi.copy(); h2[j]=mid; l3=lo.copy(); l3[j]=mid
    return [(l2,h2),(l3,hi.copy())]
def knuth(s,K,rng,lo0,hi0):
    ests=[]
    for _ in range(K):
        lo,hi=lo0.copy(),hi0.copy(); est=1.; tot=1.; w=1.
        while True:
            ch=split(lo,hi,0)
            L=np.array([c[0] for c in ch]); H=np.array([c[1] for c in ch])
            st,_=process(L,H,s)
            alive=[c for c,x in zip(ch,st) if x==0]
            if not alive or (hi-lo).max()<1e-4: break
            w*=len(alive); tot+=w
            lo,hi=alive[rng.integers(len(alive))]
        ests.append(tot)
    return np.mean(ests), np.median(ests), np.max(ests)
if __name__=='__main__':
    s=int(sys.argv[1]); K=int(sys.argv[2]); bb15.TH=float(sys.argv[3])
    lo0=np.array([0,0,0,0,0,0,0,0.]); hi0=np.array([1,2,2,2,2,2,2,1.])
    if s==-1: lo0[0],hi0[0]=-1,0
    rng=np.random.default_rng(0); t0=time.time()
    print(s, knuth(s,K,rng,lo0,hi0), time.time()-t0)
