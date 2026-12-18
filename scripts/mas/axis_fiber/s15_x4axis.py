import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, numpy as np
sys.path.insert(0, _HERE)
from slp import *
from fractions import Fraction as Fr
G = [(0, Fr(1,3), Fr(1,3), Fr(1,3)), (Fr(1,2), 0, 0, Fr(1,2))]
bound = Fr(sys.argv[1]); seed = int(sys.argv[2]); nrest = int(sys.argv[3])
C,_ = gamma_vectors(G, bound); Cf=[[float(x) for x in c] for c in C]
B = np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[.5,2/3,2/3,1/6]])
rng=np.random.default_rng(seed); best=(9,None)
for t in range(nrest):
    sx = rng.choice([-1,1],size=3)
    X0=np.zeros((4,4)); X0[3,3]=2
    cells=[(0,0),(0,1),(0,2)]+[(i,k) for i in (1,2) for k in range(4)]
    masks=[]
    for (i,k) in cells:
        m=np.zeros((4,4)); m[i,k]=1; masks.append(m)
    Aeq=np.zeros((3,len(cells))); 
    for j,(i,k) in enumerate(cells):
        Aeq[i,j]= sx[k] if i==0 else 1
    lb=[0 if (i>0 or sx[k]>0) else None for (i,k) in cells]; ub=[None if (i>0 or sx[k]>0) else 0 for (i,k) in cells]
    fam=Family(X0,masks,Aeq,np.array([2.,2,2]),lb=lb,ub=ub)
    X=np.abs(rng.normal(scale=0.5,size=(4,4))); perm=rng.permutation(3)
    X[1,perm[0]]+=2; X[2,perm[1]]+=2; X[0]=np.abs(rng.normal(size=4)); X[0,3]=0
    X[0]=2*X[0]/X[0].sum()*np.append(sx,1); X[1:3]=2*X[1:3]/X[1:3].sum(axis=1,keepdims=True)
    v,d,viol=slp(fam,Cf,[X[i,k] for i,k in cells])
    Xs=fam.X(v); l=fast_lambda1(B@Xs,cap=20)
    print(t, sx, f'{abs(d)/6:.6f}', f'{viol:.1e}', l, flush=True)
    if viol<1e-7 and abs(d)/6<best[0]: best=(abs(d)/6,Xs)
np.set_printoptions(precision=5,suppress=True); print('best',best[0]); print(best[1])
