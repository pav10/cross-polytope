"""[Num] sequential polyhedral descent on a stratum: min |det X|/p s.t. ||X_i||_1=2, ||cX||_1>=2 for c in Gamma, ||c||<=bound.
usage: hs_descent.py SID BOUND RESTARTS SEED [maxdet-frame:0/1]"""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import os as _os, sys as _sys
_ROOT = _REPO
_HERE = _os.path.join(_REPO, 'scripts/mas/heavy_strata')
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, os, itertools, json, time
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, _os.path.join(_ROOT, 'src'))
from cp4.lattice import fast_lambda1
from scipy.optimize import minimize
sid=int(sys.argv[1]); bound=Fr(sys.argv[2]); R=int(sys.argv[3]); seed=int(sys.argv[4])
st=[s for s in json.load(open(_os.path.join(_ROOT, 'data/strata.json'))) if s['id']==sid][0]
p=st['p']; res=[tuple(r) for r in st['residues']]
def vecs(bound):
    out=set(); K=int(bound)+2
    for r in res:
        for z in itertools.product(range(-K,K+1),repeat=4):
            c=tuple(Fr(a,p)+k for a,k in zip(r,z)); n=sum(abs(x) for x in c)
            if 0<n<=bound and not (n==1 and sorted(map(abs,c))==[0,0,0,1]):
                out.add(max(c,tuple(-x for x in c)))
    return sorted(out,key=lambda c:sum(abs(x) for x in c))
C=vecs(bound)
import os
F=os.environ.get('HSFILT')
if F=='int': C=[c for c in C if sum(abs(x) for x in c)<2 or all(x.denominator==1 for x in c)]
if F=='frac': C=[c for c in C if sum(abs(x) for x in c)<2 or not all(x.denominator==1 for x in c)]
if F=='pm': C=[c for c in C if sum(abs(x) for x in c)<2 or all(x.denominator==1 for x in c) and sorted(map(abs,c))==[0,0,1,1]]
K=os.environ.get('HSKEEP')
if K is not None: C=[C[int(i)] for i in K.split(',') if i!='']
if os.environ.get('HSLIST'): print([tuple(int(p*x) for x in c) for c in C])
Cf=np.array([[float(x) for x in c] for c in C])
cand=[np.array(r,dtype=float)/p for r in res if any(r)]+list(np.eye(4))
Bas=None
for comb in itertools.combinations(range(len(cand)),4):
    Bm=np.array([cand[i] for i in comb])
    if abs(abs(np.linalg.det(Bm))-1/p)<1e-9: Bas=Bm;break
assert Bas is not None
print(f'stratum {sid} p={p}: {len(C)} vectors with norm<={bound}',flush=True)
rng=np.random.default_rng(seed)
def solve(X):
    for it in range(30):
        S=np.sign(X); S[S==0]=1
        V=Cf@X; SV=np.sign(V); SV[SV==0]=1
        sd=np.sign(np.linalg.det(X)) or 1
        cons=[]
        A_eq=[];b_eq=[]
        for i in range(4):
            a=np.zeros(16); a[4*i:4*i+4]=S[i]; A_eq.append(a); b_eq.append(2)
        A_eq=np.array(A_eq)
        # sign consistency S*X>=0
        Aineq=[np.diag(S.ravel())]
        bin_=[np.zeros(16)]
        # sigma_c.(cX)>=2 : sum_k s_ck sum_i c_i X_ik
        Ac=np.einsum('ck,ci->cik',SV,Cf).reshape(len(C),16)
        Aineq.append(Ac); bin_.append(2*np.ones(len(C)))
        Ai=np.vstack(Aineq); bi=np.concatenate(bin_)
        f=lambda x: sd*np.linalg.det(x.reshape(4,4))
        def g(x):
            Y=x.reshape(4,4); return sd*(np.linalg.det(Y)*np.linalg.inv(Y).T).ravel()
        r=minimize(f,X.ravel(),jac=g,method='SLSQP',constraints=[{'type':'eq','fun':lambda x:A_eq@x-2,'jac':lambda x:A_eq},{'type':'ineq','fun':lambda x:Ai@x-bi,'jac':lambda x:Ai}],options={'maxiter':300,'ftol':1e-12})
        Xn=r.x.reshape(4,4)
        if np.allclose(Xn,X,atol=1e-10): break
        X=Xn
    return X
best=9;besta=9;Xa=None;t0=time.time()
for k in range(R):
    if k%2==0: X=2*np.eye(4)[rng.permutation(4)]*rng.choice([-1,1],size=(4,1))+rng.normal(scale=0.6,size=(4,4))
    else: X=rng.laplace(size=(4,4))
    X=2*X/np.abs(X).sum(1,keepdims=True)
    # push to feasibility crudely: scale not possible; just run
    try: X=solve(X)
    except Exception as e: continue
    V=np.abs(Cf@X).sum(1); feas=V.min()>=2-1e-7 and np.allclose(np.abs(X).sum(1),2,atol=1e-7)
    if not feas: continue
    d=abs(np.linalg.det(X))/p
    try: l=fast_lambda1(Bas@X,cap=30)
    except Exception: l=None
    if l is not None and l>2-1e-7 and d<besta-1e-7:
        besta=d; Xa=X.copy(); np.save(f'hsX_{sid}_{sys.argv[2].replace("/","o")}_{seed}.npy',Xa); print(f'  admissible {d:.7f}',flush=True)
    if d<best-1e-6:
        best=d; np.save('Xrel.npy',X); print(f'run {k}: relaxed det {d:.6f} true lambda1 {l}',flush=True)
print(f'best {best:.6f} best admissible {besta:.6f} ({time.time()-t0:.0f}s)'); np.save(f'Xbest_{sid}.npy',Xa if Xa is not None else np.zeros((4,4))); print(repr(Xa))
