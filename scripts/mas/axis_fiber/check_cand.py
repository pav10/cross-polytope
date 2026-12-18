import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from fractions import Fraction as F
from cp4.lattice import exact_short_vectors
from cp4.exact import det
B=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[F(1,2),F(2,3),F(2,3),F(1,6)]]
def check(X,name):
    X=[[F(x) for x in r] for r in X]
    Y=[[sum(F(B[i][k])*X[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    sv=exact_short_vectors(Y,R=2,cap=30)
    mn=min(n for _,n in sv)
    mins=[q for q,n in sv if n==2]
    cs=[[sum(F(q[i])*F(B[i][k]) for i in range(4)) for k in range(4)] for q in mins]
    mx=max(abs(det(list(Q))) for Q in itertools.combinations(cs,4))
    print(name,'lambda1',mn,'pairs',len(mins),'det',abs(det(Y)),float(abs(det(Y))),'max quad det (frame coords)',mx)
    for c in cs: print('   ',[str(x) for x in c])
check([[F(-3,5),F(6,5),F(1,5),0],[F(11,10),F(3,5),F(1,5),F(1,10)],[F(2,5),0,F(8,5),0],[0,0,0,2]],'X4axis 22/25')
