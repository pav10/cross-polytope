import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import exact_min_and_minimal
from cp4.exact import vecmat
t=F(313,1000); X9=[[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
B=[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]]
Y=[vecmat(b,X9) for b in B]; m,S=exact_min_and_minimal(Y,cap=30)
x=sp.symbols('x0:16'); X=sp.Matrix(4,4,x); Bs=sp.Matrix([[sp.Rational(v.numerator,v.denominator) for v in map(F,r)] for r in B]); eqs=[]
for q in S:
    v=sp.Matrix([q])*Bs*X; v0=vecmat(q,Y)
    for j in range(4):
        if v0[j]==0: eqs.append(v[j])
    eqs.append(sum((1 if v0[j]>0 else -1)*v[j] for j in range(4) if v0[j]!=0)-2)
sol=list(sp.linsolve(eqs,x))[0]; fr=set().union(*[e.free_symbols for e in sol]); print(len(S),'contacts, free',fr)
print(sp.Matrix(4,4,sol))
