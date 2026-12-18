"""[Num] min det Lambda in the one-axis-row case X4 = 2e4 of a stratum given by residues (p, list) ;
X3(4) = 0 forced (rows 3,4 support-disjoint); other entries free, row l1 = 2 with random sign patterns."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, json, numpy as np
sys.path.insert(0,_HERE); sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from slp import *
from fractions import Fraction as Fr
from cp4.lattice import fast_lambda1
sid=int(sys.argv[1]); seed=int(sys.argv[2]); nrest=int(sys.argv[3]); axisrow=int(sys.argv[4]) if len(sys.argv)>4 else 3
st=[s for s in json.load(open(_os.path.join(_ROOT, 'data/strata.json'))) if s['id']==sid][0]
p=st['p']; gens=[tuple(Fr(x,p) for x in r) for r in st['residues'] if any(r)]
C,res=gamma_vectors(gens,Fr(2)); Cf=[[float(x) for x in c] for c in C]
# basis of Gamma: use sympy hnf on residues + identity
import sympy as sp
rows=[[int(x) for x in r] for r in st['residues']]+[[p if i==j else 0 for j in range(4)] for i in range(4)]
from sympy.matrices.normalforms import hermite_normal_form
H=hermite_normal_form(sp.Matrix(rows).T)  # column HNF of transpose
Bm=np.array(H.T.tolist(),float)/p
Bm=Bm[np.abs(Bm).sum(axis=1)>0][:4]
assert abs(abs(np.linalg.det(Bm))-1/p)<1e-9, np.linalg.det(Bm)
other=3 if axisrow==2 else 2   # the disjoint partner of the axis row (rows indexed 0..3; pair is rows 2,3)
rng=np.random.default_rng(seed); best=(9,None)
for t in range(nrest):
    X0=np.zeros((4,4)); X0[axisrow,3]=2
    cells=[(i,k) for i in range(4) for k in range(4) if i!=axisrow and not (i==other and k==3)]
    sg={}
    for i in range(4):
        sg[i]=rng.choice([-1,1],size=4)
    masks=[]
    for (i,k) in cells:
        m=np.zeros((4,4)); m[i,k]=1; masks.append(m)
    rws=[i for i in range(4) if i!=axisrow]
    Aeq=np.zeros((3,len(cells)))
    for j,(i,k) in enumerate(cells): Aeq[rws.index(i),j]=sg[i][k]
    lb=[0 if sg[i][k]>0 else None for (i,k) in cells]; ub=[None if sg[i][k]>0 else 0 for (i,k) in cells]
    fam=Family(X0,masks,Aeq,np.array([2.,2,2]),lb=lb,ub=ub)
    X=np.abs(rng.normal(scale=0.4,size=(4,4))); perm=rng.permutation(3)
    for n_,i in enumerate(rws): X[i,perm[n_]]+=2
    X[other,3]=0
    for i in rws: X[i]=2*X[i]/X[i].sum()*sg[i]
    v,d,viol=slp(fam,Cf,[X[i,k] for i,k in cells])
    Xs=fam.X(v); l=fast_lambda1(Bm@Xs,cap=25)
    val=abs(d)/p
    if viol<1e-7 and l is not None and l>2-1e-7 and val<best[0]: best=(val,Xs)
    print(t,f'{val:.6f}',f'{viol:.1e}',l,flush=True)
np.set_printoptions(precision=5,suppress=True); print('stratum',sid,'axis row',axisrow,'best',best[0]); print(best[1])
