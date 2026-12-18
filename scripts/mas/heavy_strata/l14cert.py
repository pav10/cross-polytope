import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, json, itertools, numpy as np, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src')); sys.path.insert(0,'.')
from interval_adm import certify
from cp4.lattice import exact_min_and_minimal
from cp4.exact import vecmat, det
# face-family solve from exact contacts at the rational point (independent of npy): contacts of L14 at 13/100
X14=[[F(v) for v in r] for r in [['-37/200','-63/200','-63/200','-237/200'],['13/100','-263/200','111/200','0'],['389/200','-11/200','0','0'],['89/200','-11/200','-137/100','13/100']]]
B=[[F(1,5),F(1,5),F(2,5),F(2,5)],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
Y=[vecmat(b,X14) for b in B]; m,S=exact_min_and_minimal(Y,cap=30); print('lam',m,len(S))
x=sp.symbols('x0:16'); X=sp.Matrix(4,4,x); eqs=[]
Bs=sp.Matrix([[sp.Rational(v.numerator,v.denominator) for v in r] for r in B])
for q in S:
    c=sp.Matrix([q])*Bs; v=c*X; v0=vecmat(q,Y)
    for j in range(4):
        if v0[j]==0: eqs.append(v[j])
    eqs.append(sum((1 if v0[j]>0 else -1)*v[j] for j in range(4) if v0[j]!=0)-2)
sol=list(sp.linsolve(eqs,x))[0]; free=sorted(set().union(*[e.free_symbols for e in sol]),key=str); print('free',free)
Xf=sp.Matrix(4,4,sol); f=free[0]
d=sp.expand((Bs*Xf).det()); print('det(x)=',sp.factor(d))
crit=sp.factor(sp.diff(d,f)); print('crit',crit)
def Yf(t):
    Xr=[[F(str(sp.Rational(Xf[i,j].subs(f,sp.Rational(t.numerator,t.denominator))))) for j in range(4)] for i in range(4)]
    return [vecmat(b,Xr) for b in B]
g=sp.lambdify(f,sp.diff(d,f))
lo,hi=F(1307,10000),F(1308,10000); print('bracket', sp.diff(d,f).subs(f,sp.Rational(1307,10000)), sp.diff(d,f).subs(f,sp.Rational(1308,10000)))
print(certify(Yf,lo,hi,F(13,100)))
