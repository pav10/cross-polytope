import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys; sys.path.insert(0,_HERE)
import sympy as sp
from fractions import Fraction as Fr
import bbcert15 as B
t,a1,a2,a3,b1,b2,b3,p3=sp.symbols('t a1 a2 a3 b1 b2 b3 p3')
v=[t,a1,a2,a3,b1,b2,b3,p3]
for s in (1,-1):
    E,e0=B.AFF[s]
    X=sp.Matrix(4,4,lambda i,k: sum(int(E[i,k,j])*v[j] for j in range(8))+int(e0[i,k]))
    print(s, X)
    print('wedge==det?', sp.expand(X.det()-B.det_exact(v,s)), sp.expand(X.det()+B.det_exact(v,s))==0)
# membership in Gamma
G3=(Fr(0),Fr(1,3),Fr(1,3),Fr(1,3)); G2=(Fr(1,2),0,0,Fr(1,2))
def inG(c):
    for a in range(3):
        for b in range(2):
            d=[ci-a*g3-b*g2 for ci,g3,g2 in zip(c,G3,G2)]
            if all(x.denominator==1 for x in map(Fr,d)): return True
    return False
from milpsub import NAMED
for k,c in NAMED.items(): print(k,c,inG(c),sum(abs(x) for x in c))
