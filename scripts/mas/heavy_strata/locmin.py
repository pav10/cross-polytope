"""Is L14 (resp. L9) a first-order local min of det among ALL admissible lattices (not only its face family)?
Descent LP over sign choices sigma for zero coordinates of contacts (|y| >= sigma*y)."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools, numpy as np
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import exact_min_and_minimal
from cp4.exact import vecmat, inv
from scipy.optimize import linprog
def run(X,B,name):
    Y=[vecmat(b,X) for b in B]; m,S=exact_min_and_minimal(Y,cap=30)
    Bi=inv(B)  # c = q B  (frame coords)
    cs=[vecmat(q,B) for q in S]
    vs=[vecmat(c,X) for c in cs]
    zeros=[(k,j) for k,v in enumerate(vs) for j in range(4) if v[j]==0]
    Xf=np.array([[float(x) for x in r] for r in X]); Xi=np.linalg.inv(Xf); sg=np.sign(np.linalg.det(Xf))
    obj=(sg*Xi.T).ravel()   # d det / dE ∝ tr(X^{-1}E)
    print(name,len(S),'contacts, zero coords',len(zeros))
    best=0; cnt=0
    for sig in itertools.product([1,-1],repeat=len(zeros)):
        sd=dict(zip(zeros,sig)); A=[]
        for k,(c,v) in enumerate(zip(cs,vs)):
            r=np.zeros(16)
            for j in range(4):
                s=float(np.sign(float(v[j]))) if v[j]!=0 else sd[(k,j)]
                for i in range(4): r[4*i+j]+=s*float(c[i])
            A.append(-r)
        res=linprog(obj,A_ub=np.array(A),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*16,method='highs')
        if res.status==0 and res.fun<best: best=res.fun; E=res.x
        cnt+=1
    print(' min first-order d|det| (box 1):',best)
    return best
X14=[[F(v) for v in r] for r in [['-37/200','-63/200','-63/200','-237/200'],['13/100','-263/200','111/200','0'],['389/200','-11/200','0','0'],['89/200','-11/200','-137/100','13/100']]]
B14=[[F(1,5),F(1,5),F(2,5),F(2,5)],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
run(X14,B14,'L14 @13/100')
t=F(313,1000); X9=[[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
B9=[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]]
run(X9,B9,'L9 @313/1000')
from cp4.lattice import M_of_z
z=F(131,250); Xz=[[x/4 for x in r] for r in M_of_z(z)]
run(Xz,[[F(1) if i==j else F(0) for j in range(4)] for i in range(4)],'zeta-cell @131/250 (control)')
