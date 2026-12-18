import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, sympy as sp
sys.path.insert(0,_HERE)
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from slp import gamma_vectors
R=sp.Rational
G=[(0,F(1,3),F(1,3),F(1,3)),(F(1,2),0,0,F(1,2))]
X=sp.Matrix([[R(-3,5),R(6,5),R(1,5),0],[R(11,10),R(3,5),R(1,5),R(1,10)],[R(2,5),0,R(8,5),0],[0,0,0,2]])
fixed=[(0,3),(3,0),(3,1),(3,2),(3,3)]; nonneg=[(2,1,1),(2,3,1)]
nn={(i,k):s for i,k,s in nonneg}
C,_=gamma_vectors(G,F(2))
tight=[]
for c in C:
    v=[sum(R(c[i])*X[i,k] for i in range(4)) for k in range(4)]
    if sum(abs(x) for x in v)==2: tight.append((c,v))
print('tight',len(tight),'kinks',[c for c,v in tight if 0 in v])
cof=X.adjugate().T; sg=sp.sign(X.det()); g=sp.Matrix([sg*cof[i,k] for i in range(4) for k in range(4)])
eqs=[]
for (i,k) in fixed:
    r=[0]*16; r[4*i+k]=1; eqs.append(r)
for i in range(3):
    r=[0]*16
    for k in range(4):
        if (i,k) in fixed: continue
        r[4*i+k]= nn[(i,k)] if X[i,k]==0 else sp.sign(X[i,k])   # CORRECTED: zero entries with x>=0 count +1
    eqs.append(r)
ins=[];lab=[]
for (i,k,s) in nonneg:
    r=[0]*16; r[4*i+k]=s; ins.append(r); lab.append(('sign',i,k))
for c,v in tight:
    r=[R(c[i])*sp.sign(v[k]) for i in range(4) for k in range(4)]; ins.append(r); lab.append(tuple(str(x) for x in c))
A=np.array(ins,dtype=float).T; E=np.array(eqs,dtype=float).T; m1,m2=A.shape[1],E.shape[1]
res=linprog(np.r_[np.zeros(m1+m2),-1],A_ub=np.hstack([-np.eye(m1),np.zeros((m1,m2)),np.ones((m1,1))]),b_ub=np.zeros(m1),
            A_eq=np.hstack([A,E,np.zeros((16,1))]),b_eq=np.array(g,dtype=float).ravel(),bounds=[(None,None)]*(m1+m2)+[(None,1)])
print('LP status',res.status,'max min lambda',res.x[-1] if res.status==0 else None)
# exact: is g in cone(ins)+span(eqs) with all lam>0?  check old certificate lambda with corrected eqs
lam_old=[R(31,25),R(34,25),R(9,25),R(9,25),R(9,25),R(6,5),R(42,25),R(48,25),R(12,25),R(9,25),R(24,25)]
print('rank ins+eqs',sp.Matrix(ins+eqs).rank())
# exact LP-free: solve for lam with sign multipliers free, check
Ms=sp.Matrix(ins).T.row_join(sp.Matrix(eqs).T)
sol,params=Ms.gauss_jordan_solve(g)
print('free params',params.shape); print([sp.nsimplify(x) for x in sol[:m1]])
