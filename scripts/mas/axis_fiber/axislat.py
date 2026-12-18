"""[Num] min det of admissible 4-dim lattices (l1, lambda1>=2) containing 2e_1.  Basis rows: (2,0,0,0), (t_i, W_i).
SLP with dynamic constraint generation (all lattice vectors of norm <= 2.5 at the current point)."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools, numpy as np
from scipy.optimize import linprog
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import fast_short_vectors
n = int(sys.argv[1]) if len(sys.argv)>1 else 4
seed = int(sys.argv[2]) if len(sys.argv)>2 else 0
nrest = int(sys.argv[3]) if len(sys.argv)>3 else 10
rng=np.random.default_rng(seed)
def Y_of(v):
    Y=np.zeros((n,n)); Y[0,0]=2; Y[1:,:]=v.reshape(n-1,n); return Y
def shortvecs(Y,R=2.6):
    Yi=np.linalg.inv(Y); m=len(Y)
    b=[int(np.floor(R*np.max(np.abs(Yi[:,j]))+1e-12)) for j in range(m)]
    if max(b)>30 or np.prod([2*x+1 for x in b])>4e6: return None
    Q=np.array([q for q in itertools.product(*[range(-k,k+1) for k in b]) if any(q)],float)
    N=np.abs(Q@Y).sum(axis=1); keep=N<=R+1e-12
    return Q[keep],N[keep]
def solve(v):
    tr=0.2
    for it in range(800):
        Y=Y_of(v); d=np.linalg.det(Y); sg=np.sign(d)
        r=shortvecs(Y)
        if r is None: return v, None
        Q,N=r
        G=(np.linalg.inv(Y).T*d*sg)[1:,:].ravel()
        V=Q@Y; S=np.sign(V)
        # constraint sum_k S_k (Q Y)_k >= 2 ; Y depends on v: (QY)_k = 2Q_0 delta_k0 + sum_i Q_i v_{i,k}
        A=np.zeros((len(Q),(n-1)*n))
        for i in range(1,n):
            A[:, (i-1)*n:(i)*n]=Q[:,[i]]*S
        b0=2*Q[:,0]*S[:,0]
        lp=linprog(G,A_ub=-A,b_ub=b0-2,bounds=[(x-tr,x+tr) for x in v],method='highs')
        if lp.status!=0: tr*=0.5; 
        else:
            vn=lp.x; Yn=Y_of(vn)
            rn=shortvecs(Yn,2.0)
            ok = rn is not None and (len(rn[1])==0 or rn[1].min()>=2-1e-9)
            if ok and sg*np.linalg.det(Yn) < sg*d-1e-13: v=vn; tr=min(tr*1.5,.3)
            else: tr*=0.5
        if tr<1e-10: break
    return v, abs(np.linalg.det(Y_of(v)))
best=9
for t in range(nrest):
    # random admissible start: scale up a random lattice
    while True:
        v=rng.normal(size=(n-1)*n)
        Y=Y_of(v); r=shortvecs(Y,2.0)
        if r is None: continue
        Q,N=r
        lam=N.min() if len(N) else 2
        # scale rows of W part only can't fix axis; instead just grow v until admissible
        k=0
        while lam<2 and k<60:
            v*=1.1; Y=Y_of(v); r=shortvecs(Y,2.0)
            if r is None: break
            lam=r[1].min() if len(r[1]) else 2; k+=1
        if r is not None and lam>=2: break
    v,d=solve(v)
    print(t, d, flush=True)
    if d and d<best: best=d; bv=v
np.set_printoptions(precision=6,suppress=True)
print('best',best); print(Y_of(bv))
