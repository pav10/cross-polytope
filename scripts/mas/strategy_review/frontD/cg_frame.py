import itertools, numpy as np
from collections import Counter
def circ(c):
    n=len(c); return [[c[(j-i)%n] for j in range(n)] for i in range(n)]
for c in [(3,-2,1),(-1,-4,4,5,6)]:
    n=len(c); Y=np.array(circ(c))
    Q=np.array([q for q in itertools.product(range(-2,3),repeat=n) if any(q)])
    N=np.abs(Q@Y).sum(1); m=N.min(); S=[];seen=set()
    for q in Q[N==m]:
        t=tuple(q)
        if tuple(-x for x in t) not in seen: seen.add(t); S.append(t)
    cnt=Counter()
    for T in itertools.combinations(S,n):
        cnt[abs(round(np.linalg.det(np.array(T,float))))]+=1
    cls=Counter(tuple(x%2 for x in q) for q in S)
    print(c,'pairs',len(S),'index distribution of n-subsets of minimal vectors',dict(sorted(cnt.items())),'max-det index',max(cnt),'classes mod 2 hit',len(cls),'of',2**n-1,'max per class',max(cls.values()))
