import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, sympy as sp, numpy as np
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.exact import vecmat
from cp4.lattice import exact_min_and_minimal
X14=[[F(v) for v in r] for r in [['-37/200','-63/200','-63/200','-237/200'],['13/100','-263/200','111/200','0'],['389/200','-11/200','0','0'],['89/200','-11/200','-137/100','13/100']]]
B=[[F(1,5),F(1,5),F(2,5),F(2,5)],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
Y=[vecmat(b,X14) for b in B]; m,S=exact_min_and_minimal(Y,cap=30)
x=sp.symbols('x0:16'); X=sp.Matrix(4,4,x); eqs=[]; Bs=sp.Matrix([[sp.Rational(str(v)) for v in r] for r in B])
for q in S:
    v=sp.Matrix([q])*Bs*X; v0=vecmat(q,Y)
    for j in range(4):
        if v0[j]==0: eqs.append(v[j])
    eqs.append(sum((1 if v0[j]>0 else -1)*v[j] for j in range(4) if v0[j]!=0)-2)
sol=list(sp.linsolve(eqs,x))[0]; f=x[15]
xs=float(sp.nsolve(60*f**2-92*f+11,0.13))
Xc=np.array(sp.Matrix(4,4,sol).subs(f,xs).evalf(),float)
import locmin2
locmin2.run_at(X14,Xc,B,'L14')
