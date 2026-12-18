import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
# Exact check of the Cools-Govaert circulant lattices quoted in Miller arXiv:2405.04143 Table 1.
import sys, itertools
sys.path.insert(0, _os.path.join(_REPO, 'src'))
from fractions import Fraction as F
from cp4.exact import det, inv, vecmat
from math import floor, factorial
def circ(c):
    n=len(c); return [[c[(j-i)%n] for j in range(n)] for i in range(n)]
def l1(v): return sum(abs(x) for x in v)
def shortest(Y):
    n=len(Y)
    R=min(l1(r) for r in Y)
    Yi=inv([[F(x) for x in r] for r in Y])
    b=[floor(R*max(abs(Yi[i][j]) for i in range(n))) for j in range(n)]
    best=R; cnt=0
    for q in itertools.product(*[range(-k,k+1) for k in b]):
        if not any(q): continue
        v=vecmat(q,Y); m=l1(v)
        if m<best: best=m; cnt=1
        elif m==best: cnt+=1
    return best,cnt,b
for c in [(3,-2,1),(-1,-4,4,5,6),(-3,-4,5,4,9,3)]:
    Y=circ(c); n=len(c)
    d=abs(det([[F(x) for x in r] for r in Y]))
    m,k,b=shortest(Y)
    D=d*F(2,1)**n/F(m)**n     # determinant after scaling lambda_1 to 2
    dens=F(2**n,factorial(n))/D
    print(c,'det',d,'lambda1',m,'kissing',k,'box',b,'D_n(lambda1=2)=',D,float(D),'density',dens,float(dens))
