"""Adversarial search on Conjectures 14.R / 9.R.  For fixed sign data the relaxed feasible set is a polytope P;
if det takes both signs on P then det=0 is feasible (counterexample).  Also: sequential-LP descent of |det| in P."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
which=sys.argv[1]
if which=='14':
    p=5; C=np.array([(1,1,2,2),(2,2,-1,-1),(1,1,-3,2),(1,1,2,-3),(2,-3,-1,-1),(3,-2,1,1),
      (3,-2,-4,1),(1,-4,2,-3),(2,-3,-1,4),(4,-1,-2,3),(3,-2,1,-4),(4,-1,3,-2),(2,-3,4,-1),(1,-4,-3,2)])/5
    target=0.8688575
    import os
    if os.environ.get("DROP"): C=np.delete(C,int(os.environ["DROP"]),0)
else:
    p=4; h=0.5
    C=[(0,0,h,h),(0,0,h,-h)]+[(h,s1*h,s2*h,0) for s1 in(1,-1) for s2 in(1,-1)]+[(h,s1*h,0,s2*h) for s1 in(1,-1) for s2 in(1,-1)]\
      +[(0,1,s1*h,s2*h) for s1 in(1,-1) for s2 in(1,-1)]+[(1,0,s1*h,s2*h) for s1 in(1,-1) for s2 in(1,-1)]
    C=np.array(C); target=0.8387524
S16=np.array(list(itertools.product([1,-1],repeat=4)))
def build(sig,tau):
    A=[];b=[]
    for i in range(4):
        for s in S16:
            r=np.zeros(16); r[4*i:4*i+4]=s; A.append(r); b.append(2)
        r=np.zeros(16); r[4*i:4*i+4]=-tau[i]; A.append(r); b.append(-2)
    for k,c in enumerate(C):
        # sigma_k . (c X) = sum_i c_i sigma_k . X_i
        r=np.zeros(16)
        for i in range(4): r[4*i:4*i+4]=-c[i]*sig[k]
        A.append(r); b.append(-2)
    return np.array(A),np.array(b)
def sgn(v): s=np.sign(v); s[s==0]=rng.choice([1,-1],size=(s==0).sum()); return s
def relaxed_ok(X): return all(abs(np.abs(c@X).sum())>=2-1e-7 for c in C) and np.allclose(np.abs(X).sum(1),2,atol=1e-7)
best=9; bothsign=0; N=int(sys.argv[3]) if len(sys.argv)>3 else 2000
for it in range(N):
    X=rng.laplace(size=(4,4)); X=2*X/np.abs(X).sum(1)[:,None]
    if rng.random()<0.5:  # near signed permutation
        P=np.eye(4)[rng.permutation(4)]*rng.choice([1,-1],4)[:,None]*2; X=0.6*P+0.4*X; X=2*X/np.abs(X).sum(1)[:,None]
    sig=[sgn(c@X) for c in C]; tau=[sgn(X[i]) for i in range(4)]
    A,b=build(sig,tau)
    dets=[]
    for _ in range(4):
        r=linprog(rng.normal(size=16),A_ub=A,b_ub=b,bounds=[(None,None)]*16,method='highs')
        if r.status!=0: break
        dets.append(np.linalg.det(r.x.reshape(4,4)))
    if not dets: continue
    if min(dets)<-1e-9 and max(dets)>1e-9: bothsign+=1; print('BOTH SIGNS -> det 0 feasible', dets); continue
    # sequential LP descent on |det| (re-linearise; keep sign data fixed, then update signs)
    Xc=r.x.reshape(4,4)
    for step in range(60):
        d=np.linalg.det(Xc); G=np.sign(d)*d*np.linalg.inv(Xc).T  # gradient of |det|
        sig=[sgn(c@Xc) for c in C]; tau=[sgn(Xc[i]) for i in range(4)]; A,b=build(sig,tau)
        # trust region box
        tr=0.15
        bnds=[(Xc.ravel()[j]-tr,Xc.ravel()[j]+tr) for j in range(16)]
        r=linprog(G.ravel(),A_ub=A,b_ub=b,bounds=bnds,method='highs')
        if r.status!=0: break
        Xn=r.x.reshape(4,4)
        if abs(np.linalg.det(Xn))<abs(d)-1e-10 and np.sign(np.linalg.det(Xn))==np.sign(d): Xc=Xn
        elif abs(np.linalg.det(Xn))<1e-6: Xc=Xn; break
        else:
            # line search
            ok=False
            for a in [0.5,0.25,0.1,0.03]:
                Xt=Xc+a*(Xn-Xc)
                if abs(np.linalg.det(Xt))<abs(d)-1e-12: Xc=Xt; ok=True; break
            if not ok: break
    v=abs(np.linalg.det(Xc))/p
    if relaxed_ok(Xc) and v<best: best=v; np.save(f'att_{which}_best.npy',Xc); print(it,'best',v,flush=True)
print('done',which,'best',best,'target',target,'bothsign',bothsign)
