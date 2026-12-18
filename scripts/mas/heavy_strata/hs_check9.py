"""[P+C] stratum-9 family X(t): exact admissibility at rational t (cp4.lattice.exact_short_vectors)."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import exact_short_vectors, exact_min_and_minimal
from cp4.exact import det, vecmat
def X(t): return [[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
Bas=[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]]   # Gamma_9 = Z^4+<(0,0,1,1)/2,(1,1,0,1)/2>
assert abs(det(Bas))==F(1,4)
for t in [F(313,1000),F(1,3),F(3,10)]:
    Y=[vecmat(r,X(t)) for r in Bas]
    m,S=exact_min_and_minimal(Y,cap=20)
    print(t, 'lambda1',m,'#min',len(S),'det',abs(det(Y)), float(abs(det(Y))), '(t^4+3t^2-2t+2)/2=',(t**4+3*t*t-2*t+2)/2)
