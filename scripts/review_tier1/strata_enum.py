import itertools, time, numpy as np, pickle, sys
from collections import Counter
PERMS=list(itertools.permutations(range(4))); SIGNS=list(itertools.product((1,-1),repeat=4))
def canon(G,p):
    best=None
    for pm in PERMS:
        for sg in SIGNS:
            t=tuple(sorted(tuple((sg[k]*r[pm[k]])%p for k in range(4)) for r in G))
            if best is None or t<best: best=t
    return best
def cand(G,p):
    out=set()
    for r in G:
        opts=[[x for x in (r[k],r[k]-p,r[k]+p) if abs(x)<=p] for k in range(4)]
        for num in itertools.product(*opts):
            if any(num) and sum(map(abs,num))>=p:
                out.add(max(num,tuple(-x for x in num)))
    return len(out)
res={}
t0=time.time()
for p in [int(a) for a in sys.argv[1:]]:
    A=np.array(list(itertools.product(range(p),repeat=4)),dtype=np.int64)
    L=np.minimum(A,p-A).sum(1)
    ok=(L>=p); ok[0]=True
    adm=A[(L>=p)]
    w=np.array([p**3,p**2,p,1])
    level={frozenset([(0,)*4])}; full=set()
    while level:
        nxt=set()
        for G in level:
            if len(G)==p: full.add(G); continue
            Ga=np.array(sorted(G))
            good=np.ones(len(adm),bool)
            for k in range(1,p):
                X=(k*adm[:,None,:]+Ga[None,:,:])%p
                good&=ok[(X@w)].all(1)
            for r in adm[good]:
                r=tuple(int(x) for x in r)
                if r in G: continue
                cyc=[(0,)*4]; x=r
                while any(x): cyc.append(x); x=tuple((a+b)%p for a,b in zip(x,r))
                H=frozenset(tuple((a+b)%p for a,b in zip(g,c)) for g in G for c in cyc)
                if p%len(H)==0: nxt.add(H)
        level=nxt
    orb={}
    for G in full: orb.setdefault(canon(G,p),[]).append(G)
    res[p]=[(len(v),cand(v[0],p)) for v in orb.values()]
    print(p,len(full),len(orb),sorted(res[p]),round(time.time()-t0),flush=True)
pickle.dump(res,open('enumC_%s.pkl'%'_'.join(sys.argv[1:]),'wb'))
