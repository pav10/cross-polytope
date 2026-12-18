# First-order test at the Cools-Govaert 5-dim lattice: is there a descent direction for det among admissible lattices?  [Num] LP
import sys, itertools, numpy as np
from scipy.optimize import linprog
def circ(c):
    n=len(c); return [[c[(j-i)%n] for j in range(n)] for i in range(n)]
for c in [(3,-2,1),(-1,-4,4,5,6),(-3,-4,5,4,9,3)]:
    n=len(c); Y=np.array(circ(c),float)
    lam=None
    # minimal vectors
    rng=range(-2,3) if n<6 else range(-2,3)
    Q=np.array([q for q in itertools.product(rng,repeat=n) if any(q)],float)
    V=Q@Y; N=np.abs(V).sum(1); m=N.min(); idx=np.where(N<m+1e-9)[0]
    # one per pair
    S=[]; seen=set()
    for i in idx:
        t=tuple(Q[i].astype(int)); 
        if tuple(-x for x in t) in seen: continue
        seen.add(t); S.append(i)
    Y2=Y*2/m; Yi=np.linalg.inv(Y2)
    # variables: E (n*n), then aux a_{q,j}>=|(qE)_j| for zero coords
    zero=[(i,j) for i in S for j in range(n) if abs(V[i,j])<1e-9]
    nv=n*n+len(zero)
    cobj=np.zeros(nv)
    # d det/det = tr(Yi E): E index (r,c) -> sum_{r,c} Yi[c,r] E[r,c]
    for r in range(n):
        for cc in range(n): cobj[r*n+cc]=Yi[cc,r]
    A=[];b=[]
    for k,i in enumerate(S):
        row=np.zeros(nv)
        for j in range(n):
            if abs(V[i,j])>1e-9:
                for r in range(n): row[r*n+j]-=np.sign(V[i,j])*Q[i,r]
        for z,(ii,j) in enumerate(zero):
            if ii==i: row[n*n+z]-=1
        A.append(row); b.append(0.0)
    for z,(i,j) in enumerate(zero):
        for sg in (1,-1):
            row=np.zeros(nv)
            for r in range(n): row[r*n+j]=sg*Q[i,r]
            row[n*n+z]=-1
            A.append(row); b.append(0.0)
    bounds=[(-1,1)]*(n*n)+[(0,None)]*len(zero)
    res=linprog(cobj,A_ub=np.array(A),b_ub=np.array(b),bounds=bounds,method='highs')
    print(c,'pairs',len(S),'zero coords among contacts',len(zero),'LP min of first-order relative det change:',res.fun)
