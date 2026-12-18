import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, sympy as sp
sys.path.insert(0,_HERE)
from kkt import *
def exact_cert(X, G, fixed, nonneg, name):
    r, labels = certify(X, G, fixed, nonneg, name=name)
    Xm=sp.Matrix(X); cof=Xm.adjugate().T; sg=sp.sign(Xm.det())
    g=sp.Matrix([sg*cof[i,k] for i in range(4) for k in range(4)])
    lam=[sp.nsimplify(round(x,6),rational=True) for x in r.x[:len(labels)]]
    rows=[]
    C,_=gamma_vectors(G,F(2))
    for l in labels:
        rr=[0]*16
        if l[0]=='sign': rr[4*l[1]+l[2]]=1   # all nonneg here with s=+1
        else:
            c=[sp.Rational(x) for x in l[1]]; v=[sum(c[i]*Xm[i,k] for i in range(4)) for k in range(4)]
            for i in range(4):
                for k in range(4): rr[4*i+k]=c[i]*sp.sign(v[k])
        rows.append(rr)
    eqs=[]
    for (i,k) in fixed:
        rr=[0]*16; rr[4*i+k]=1; eqs.append(rr)
    for i in range(4):
        if all((i,k) in fixed for k in range(4)): continue
        rr=[0]*16
        for k in range(4):
            if (i,k) not in fixed: rr[4*i+k]=sp.sign(Xm[i,k])
        eqs.append(rr)
    resid=g-sp.Matrix(rows).T*sp.Matrix(lam)
    E=sp.Matrix(eqs).T
    ok = E.rank()==E.row_join(resid).rank() and all(x>0 for x in lam) and sp.Matrix(rows+eqs).rank()==16
    print(name,'EXACT certificate',ok,'lambda',lam)
G=[(0,F(1,3),F(1,3),F(1,3)),(F(1,2),0,0,F(1,2))]
R=sp.Rational
X=[[R(-3,5),R(6,5),R(1,5),0],[R(11,10),R(3,5),R(1,5),R(1,10)],[R(2,5),0,R(8,5),0],[0,0,0,2]]
exact_cert(X,G,[(0,3),(3,0),(3,1),(3,2),(3,3)],[(2,1,1),(2,3,1)],'22/25')
