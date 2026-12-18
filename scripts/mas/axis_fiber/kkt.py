"""Exact KKT / strict-local-min certificate (as STRATUM15 4c) for a frame X* in a stratum family.
fixed: list of (i,k) entries fixed (zero or axis); nonneg: (i,k) with X*=0 and sign constraint >=0 (or <=0 via sign);
row norms with fixed signs; tight vectors of norm <= bound."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools, sympy as sp
from fractions import Fraction as F
from scipy.optimize import linprog
import numpy as np
sys.path.insert(0,_HERE)
from slp import gamma_vectors
def certify(Xs, gens, fixed, nonneg, bound=F(2), name=''):
    X = sp.Matrix(Xs); n=4
    C,_ = gamma_vectors(gens, bound)
    tight=[]
    for c in C:
        v=[sum(sp.Rational(c[i])*X[i,k] for i in range(4)) for k in range(4)]
        if sum(abs(x) for x in v)==2: tight.append((c,v))
    kinks=[c for c,v in tight if any(x==0 for x in v)]
    cof = X.adjugate().T; sg=sp.sign(X.det())
    g = [sg*cof[i,k] for i in range(4) for k in range(4)]
    idx=lambda i,k: 4*i+k
    eqs=[]
    for (i,k) in fixed:
        r=[0]*16; r[idx(i,k)]=1; eqs.append(r)
    for i in range(4):
        if all((i,k) in fixed for k in range(4)): continue
        r=[0]*16
        for k in range(4):
            if (i,k) not in fixed: r[idx(i,k)]=sp.sign(X[i,k])
        eqs.append(r)
    ins=[]; labels=[]
    for (i,k,s) in nonneg:
        r=[0]*16; r[idx(i,k)]=s; ins.append(r); labels.append(('sign',i,k))
    for c,v in tight:
        if any(x==0 for x in v): continue
        r=[0]*16
        for i in range(4):
            for k in range(4): r[idx(i,k)]=sp.Rational(c[i])*sp.sign(v[k])
        ins.append(r); labels.append(('vec',tuple(str(x) for x in c)))
    # LP: g = sum lam_j ins_j + sum mu eqs ; maximise min lam (t)
    A=np.array([[float(x) for x in r] for r in ins]).T; Eq=np.array([[float(x) for x in r] for r in eqs]).T
    m1=A.shape[1]; m2=Eq.shape[1]
    # vars lam(m1), mu(m2), t ; maximise t s.t. lam_j >= t
    Aeq=np.hstack([A,Eq,np.zeros((16,1))]); beq=np.array([float(x) for x in g])
    Aub=np.hstack([-np.eye(m1),np.zeros((m1,m2)),np.ones((m1,1))]); bub=np.zeros(m1)
    cobj=np.zeros(m1+m2+1); cobj[-1]=-1
    r=linprog(cobj,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(None,None)]*(m1+m2)+[(None,1)],method='highs')
    rank=sp.Matrix(ins+eqs).rank()
    print(name,'tight',len(tight),'kinks',kinks,'LP status',r.status,'min lam',None if r.status else r.x[-1],'active rank',rank)
    if r.status==0:
        for l,x in zip(labels,r.x[:m1]): print('   ',l,round(x,5))
    return r, labels
if __name__=='__main__':
    G=[(0,F(1,3),F(1,3),F(1,3)),(F(1,2),0,0,F(1,2))]
    R=sp.Rational
    X=[[R(-3,5),R(6,5),R(1,5),0],[R(11,10),R(3,5),R(1,5),R(1,10)],[R(2,5),0,R(8,5),0],[0,0,0,2]]
    certify(X,G,fixed=[(0,3),(3,0),(3,1),(3,2),(3,3)],nonneg=[(2,1,1),(2,3,1)],name='22/25 X4-axis')
