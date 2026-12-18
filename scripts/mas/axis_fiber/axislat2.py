"""[Num] min det of admissible 4-dim lattices containing 2e_1 AND a vector (1,u) (||u||=1).  Basis: 2e1, (1,u), (t2,w2), (t3,w3).
mode 'full': full admissibility. mode 'relax': 3D lattice L=<u,w2,w3> with ||w||>=1 and ||w||+||w+u||>=3 (det = 2 det L)."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
mode=sys.argv[1]; seed=int(sys.argv[2]); nrest=int(sys.argv[3])
rng=np.random.default_rng(seed)
def short(Y,R):
    Yi=np.linalg.inv(Y); m=len(Y)
    b=[int(np.floor(R*np.max(np.abs(Yi[:,j]))+1e-12)) for j in range(m)]
    if max(b)>40 or np.prod([2*x+1 for x in b])>4e6: return None
    Q=np.array([q for q in itertools.product(*[range(-k,k+1) for k in b]) if any(q)],float)
    N=np.abs(Q@Y).sum(axis=1); keep=N<=R+1e-12
    return Q[keep],N[keep]
if mode=='full':
    # v = u(3), t2,w2(4), t3,w3(4) ; constraint sum|u| = 1 handled by sign-fixed equality
    def Y_of(v):
        Y=np.zeros((4,4)); Y[0,0]=2; Y[1,0]=1; Y[1,1:]=v[:3]; Y[2]=v[3:7]; Y[3]=v[7:11]; return Y
    nv=11
    def cons(v):
        Y=Y_of(v); r=short(Y,2.4)
        if r is None: return None
        Q,N=r; V=Q@Y; S=np.sign(V)
        A=np.zeros((len(Q),nv)); A[:,0:3]=Q[:,[1]]*S[:,1:]
        A[:,3:7]=Q[:,[2]]*S; A[:,7:11]=Q[:,[3]]*S
        b0=(2*Q[:,0]+Q[:,1])*S[:,0]
        return A,b0
    def detf(v): return np.linalg.det(Y_of(v))
    def grad(v):
        Y=Y_of(v); C=np.linalg.inv(Y).T*np.linalg.det(Y)
        return np.concatenate([C[1,1:],C[2],C[3]])
    def eq(v):
        s=np.sign(v[:3]); A=np.zeros((1,nv)); A[0,:3]=s; return A,np.array([1.0])
    def feas(v):
        r=short(Y_of(v),2.0); return r is not None and (len(r[1])==0 or r[1].min()>=2-1e-9)
else:
    def Y_of(v):
        return np.array([v[0:3],v[3:6],v[6:9]])
    nv=9
    def cons(v):
        Y=Y_of(v); r=short(Y,3.0)
        if r is None: return None
        Q,N=r; rows=[];bs=[]
        for q in Q:
            w=q@Y; S=np.sign(w); a=np.zeros(nv)
            for i in range(3): a[3*i:3*i+3]+=q[i]*S
            rows.append(a); bs.append(1.0)   # ||w||>=1  -> a.v >= 1
            q2=q.copy(); q2[0]+=1
            if any(q2):
                w2=q2@Y; S2=np.sign(w2); a2=a.copy()
                for i in range(3): a2[3*i:3*i+3]+=q2[i]*S2
                rows.append(a2); bs.append(3.0)
        A=np.array(rows); return A,np.array(bs)
    def detf(v): return 2*np.linalg.det(Y_of(v))
    def grad(v):
        Y=Y_of(v); return 2*(np.linalg.inv(Y).T*np.linalg.det(Y)).ravel()
    def eq(v):
        s=np.sign(v[:3]); A=np.zeros((1,nv)); A[0,:3]=s; return A,np.array([1.0])
    def feas(v):
        Y=Y_of(v); r=short(Y,3.0)
        if r is None: return False
        for q in r[0]:
            w=q@Y
            if np.abs(w).sum()<1-1e-9: return False
            q2=q.copy(); q2[0]+=1
            if any(q2) and np.abs(w).sum()+np.abs(q2@Y).sum()<3-1e-9: return False
        return True
def solve(v):
    tr=0.2
    for it in range(1000):
        d=detf(v); sg=np.sign(d); g=sg*grad(v)
        c=cons(v)
        if c is None: return v,None
        A,b0=c
        if mode=='full': bub=b0-2
        else: bub=-b0
        Ae,be=eq(v)
        bounds=[(x-tr,x+tr) for x in v]
        for i in range(3):
            if v[i]>0: bounds[i]=(max(0,v[i]-tr),v[i]+tr)
            else: bounds[i]=(v[i]-tr,min(0,v[i]+tr))
        lp=linprog(g,A_ub=-A,b_ub=bub if mode=='full' else -b0,A_eq=Ae,b_eq=be,bounds=bounds,method='highs')
        if lp.status==0:
            vn=lp.x
            if feas(vn) and sg*detf(vn)<sg*d-1e-13: v=vn; tr=min(tr*1.5,.3); continue
        tr*=0.5
        if tr<1e-10: break
    return v,abs(detf(v))
best=9
for t in range(nrest):
    for _ in range(200):
        v=rng.normal(size=nv); 
        if mode=='full': v[:3]/=np.abs(v[:3]).sum()
        else: v[:3]/=np.abs(v[:3]).sum()
        k=0
        while not feas(v) and k<80:
            v[3:]*=1.1; k+=1
        if feas(v): break
    v,d=solve(v); print(t,d,flush=True)
    if d and d<best: best=d; bv=v
np.set_printoptions(precision=6,suppress=True); print('best',best); print(Y_of(bv))
