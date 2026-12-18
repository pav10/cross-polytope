import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, numpy as np, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src')); sys.path.insert(0,'.')

from cp4.exact import vecmat
from cp4.lattice import M_of_z, zeta_float
# run() uses exact contacts from rational point but float X for objective: patch to use critical X for objective
def run_at(Xrat,Xcrit,B,name):
    import itertools
    from cp4.lattice import exact_min_and_minimal
    from scipy.optimize import linprog
    Y=[vecmat(b,Xrat) for b in B]; m,S=exact_min_and_minimal(Y,cap=30)
    cs=[vecmat(q,B) for q in S]; vs=[vecmat(c,Xrat) for c in cs]
    zeros=[(k,j) for k,v in enumerate(vs) for j in range(4) if v[j]==0]
    Xi=np.linalg.inv(Xcrit); sg=np.sign(np.linalg.det(Xcrit)); obj=(Xi.T).ravel(); best=0
    for sig in itertools.product([1,-1],repeat=len(zeros)):
        sd=dict(zip(zeros,sig)); A=[]
        for k,(c,v) in enumerate(zip(cs,vs)):
            r=np.zeros(16)
            for j in range(4):
                s=float(np.sign(float(v[j]))) if v[j]!=0 else sd[(k,j)]
                for i in range(4): r[4*i+j]+=s*float(c[i])
            A.append(-r)
        res=linprog(obj,A_ub=np.array(A),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*16,method='highs')
        if res.status==0 and res.fun<best: best=res.fun
    print(name,'contacts',len(S),'min first-order slope of |det| at critical point:',best)
zf=float(sp.nsolve(sp.Symbol("z")**3-6*sp.Symbol("z")+3,0.52)); Xz=np.array(M_of_z(zf),float)/4; z=F(131,250)
run_at([[x/4 for x in r] for r in M_of_z(z)],Xz,[[F(int(i==j)) for j in range(4)] for i in range(4)],'zeta (control)')
t0=float(sp.nsolve(2*sp.Symbol('t')**3+3*sp.Symbol('t')-1,0.31)); t=F(313,1000)
X9=lambda t:[[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
run_at(X9(t),np.array(X9(t0),float),[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]],'L9')
# L14 at its algebraic critical point
x=sp.Symbol('x'); xs=float(sp.nsolve(60*x**2-92*x+11,0.13))

