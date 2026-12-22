import itertools, numpy as np
def groups(p):
    A=np.array(list(itertools.product(range(p),repeat=4)),dtype=np.int64)
    L=np.minimum(A,p-A).sum(1); ok=(L>=p); ok[0]=True; adm=A[L>=p]; w=np.array([p**3,p**2,p,1])
    level={frozenset([(0,)*4])}; full=set()
    while level:
        nxt=set()
        for G in level:
            if len(G)==p: full.add(G); continue
            Ga=np.array(sorted(G)); good=np.ones(len(adm),bool)
            for k in range(1,p): good&=ok[(((k*adm[:,None,:]+Ga[None,:,:])%p)@w)].all(1)
            for r in adm[good]:
                r=tuple(int(x) for x in r)
                if r in G: continue
                cyc=[(0,)*4]; x=r
                while any(x): cyc.append(x); x=tuple((a+b)%p for a,b in zip(x,r))
                H=frozenset(tuple((a+b)%p for a,b in zip(g,c)) for g in G for c in cyc)
                if p%len(H)==0: nxt.add(H)
        level=nxt
    return full
def lee(r,p): return sum(min(x,p-x) for x in r)
for (a,b) in [(8,3),(4,5)]:
    p=a*b; Ga=groups(a); Gb=groups(b); n=0
    for g in Ga:
        for h in Gb:
            S=[tuple((b*x+a*y)%p for x,y in zip(s,t)) for s in g for t in h]
            if all(lee(r,p)>=p for r in S if any(r)): n+=1
    print(p,len(Ga),len(Gb),n)
