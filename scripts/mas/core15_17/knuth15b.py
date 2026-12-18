import sys, numpy as np, time, itertools
import bb15
from bb15 import frames, detX, CV, VERT
def scores(lo,hi,s):
    P=lo[None,:]+VERT*(hi-lo)[None,:]
    X=frames(P,s); D=detX(X); N=np.abs(np.einsum('ci,vik->vck',CV,X)).sum(-1)
    sc=np.zeros(8)
    for j in range(8):
        m0=VERT[:,j]==0; m1=~m0
        sc[j]=np.abs(D[m1]-D[m0]).max()/bb15.TH + np.abs(N[m1]-N[m0]).max()/2
    return sc
def split(lo,hi,s,mode):
    if mode==0: j=(hi-lo).argmax()
    else: j=scores(lo,hi,s).argmax()
    mid=(lo[j]+hi[j])/2
    l2,h2=lo.copy(),hi.copy(); h2[j]=mid; l3=lo.copy(); l3[j]=mid
    return [(l2,h2),(l3,hi.copy())]
def knuth(s,K,rng,lo0,hi0,mode):
    ests=[]
    for _ in range(K):
        lo,hi=lo0.copy(),hi0.copy(); tot=1.; w=1.
        while True:
            ch=split(lo,hi,s,mode)
            L=np.array([c[0] for c in ch]); H=np.array([c[1] for c in ch])
            st,_=bb15.process(L,H,s)
            alive=[c for c,x in zip(ch,st) if x==0]
            if not alive or (hi-lo).max()<1e-5: break
            w*=len(alive); tot+=w
            lo,hi=alive[rng.integers(len(alive))]
        ests.append(tot)
    e=np.array(ests); return e.mean(), np.median(e), e.max(), e.std()/np.sqrt(K)
if __name__=='__main__':
    s=int(sys.argv[1]); K=int(sys.argv[2]); bb15.TH=float(sys.argv[3]); mode=int(sys.argv[4])
    lo0=np.array([0,0,0,0,0,0,0,0.]); hi0=np.array([1,2,2,2,2,2,2,1.])
    if s==-1: lo0[0],hi0[0]=-1,0
    rng=np.random.default_rng(1); t0=time.time()
    print(s,mode, knuth(s,K,rng,lo0,hi0,mode), time.time()-t0,flush=True)
