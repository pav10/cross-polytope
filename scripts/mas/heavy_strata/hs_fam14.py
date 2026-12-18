import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
r,s=sp.symbols('r s')
def Xs(r,s): return [[r-s,0,-(sp.Rational(3,2)-r),-(sp.Rational(1,2)+s)],[-r,-(1+r),-(sp.Rational(1,2)-r),sp.Rational(1,2)-r],[2-s,0,-s,0],[sp.Rational(1,2)-s,r-s,-s,sp.Rational(3,2)-(r-s)]]
d=sp.expand(sp.Matrix(Xs(r,s)).det()/5); print('det/5 =',sp.factor(d))
print('at found point',d.subs({r:0.1846464,s:0.0539392}))
sol=sp.nsolve([sp.diff(d,r),sp.diff(d,s)],[r,s],[0.1846,0.0539],prec=30); print(sol.T, d.subs({r:sol[0],s:sol[1]}))
G=sp.groebner([sp.diff(d,r),sp.diff(d,s)],r,s,order='lex'); print(sp.factor(G.exprs[-1]))
from cp4.lattice import exact_min_and_minimal
from cp4.exact import det, vecmat
Bas=[[F(1,5),F(1,5),F(2,5),F(2,5)],[0,F(1),0,0],[0,0,F(1),0],[0,0,0,F(1)]]
for (rr,ss) in [(F(1846,10000),F(539,10000)),(F(18,100),F(5,100)),(F(1,5),F(1,20))]:
    X=[[F(int(sp.Rational(x).p),int(sp.Rational(x).q)) for x in row] for row in Xs(sp.Rational(rr.numerator,rr.denominator),sp.Rational(ss.numerator,ss.denominator))]
    Y=[vecmat(b,X) for b in Bas]
    m,S=exact_min_and_minimal(Y,cap=25); print(rr,ss,'lambda1',m,'#min',len(S),'det',abs(det(Y)),float(abs(det(Y))))
