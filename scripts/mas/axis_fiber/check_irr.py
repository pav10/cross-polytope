import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, sympy as sp
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "src"))
sys.path.insert(0,_HERE)
from exact_quad import check
R=sp.Rational
# 1) stratum 15, X1-axis candidate
p=(13-sp.sqrt(79))/6
X=sp.Matrix([[2,0,0,0],[p,5*p/3,1-4*p/3,1-4*p/3],[0,2*p-1,3-2*p,0],[0,10*p/3-2,2-8*p/3,2-2*p/3]])
B=sp.Matrix([[1,0,0,0],[0,1,0,0],[0,0,1,0],[R(1,2),R(2,3),R(2,3),R(1,6)]])
Y=(B*X).applyfunc(sp.expand)
print('X1-axis candidate: det Lambda =', sp.simplify(abs(X.det())/6), float(abs(X.det())/6))
adm,mins,_=check(Y); print('pairs',len(mins)//2)
# 2) axis constant candidate
b=(-1+sp.sqrt(379))/42; a=1-2*b
Y2=sp.Matrix([[2,0,0,0],[1-b,b-a,b,1-b+a],[2*a,1,-(b-a),b],[b,-b,a,-1]]).applyfunc(sp.expand)
print('axis candidate det', sp.nsimplify(sp.simplify(abs(Y2.det()))), float(abs(Y2.det())))
adm,mins,_=check(Y2); print('pairs',len(mins)//2)
import itertools
from fractions import Fraction as F
adm,mins,_=check(Y,verbose=False)
cs=[[sum(F(q[i])*F(str(B[i,k])) for i in range(4)) for k in range(4)] for q in mins]
from cp4.exact import det as edet
print('X1-axis cand: max |quad det| frame coords', max(abs(edet([list(r) for r in Q])) for Q in itertools.combinations(cs,4)))
adm,mins2,_=check(Y2,verbose=False)
Yn=sp.Matrix(Y2)
vs=[sp.Matrix([q])*Yn for q in mins2]
best=0
for Q in itertools.combinations(range(len(mins2)),4):
    d=abs(sp.Matrix([list(mins2[i]) for i in Q]).det())
    best=max(best,d)
print('axis cand: max |det| of 4 minimal coefficient vectors (= max-det frame index p):',best)
