"""[adversarial check] Certify admissibility of an affine family Y(t)=Y0+t*Y1 on a rational interval [lo,hi]
(contains the algebraic critical point t0), exactly.  Lipschitz bound for long vectors + exact piecewise-linear
minimum for the enumerated short ones."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import exact_short_vectors
from cp4.exact import inv, vecmat, det
import sympy as sp
def l1(v): return sum(abs(x) for x in v)
def certify(Yf, lo, hi, s, R=F(5,2)):
    Y0=[[F(Yf(F(0))[i][j]) for j in range(4)] for i in range(4)]
    Y1=[[F(Yf(F(1))[i][j])-Y0[i][j] for j in range(4)] for i in range(4)]
    Ys=Yf(s); Yi=inv(Ys)
    kappa=max(l1(r) for r in Yi); rho=max(l1(r) for r in Y1); delta=max(hi-s,s-lo)
    fac=1-delta*kappa*rho; assert R*fac>=2, (R*fac)
    sv=exact_short_vectors(Ys,R,cap=30)
    contacts=[];touch=[]
    for q,_ in sv:
        a=vecmat(q,Y0); b=vecmat(q,Y1)
        pts={lo,hi}|{-a[j]/b[j] for j in range(4) if b[j]!=0 and lo< -a[j]/b[j] <hi}
        vals=[l1([a[j]+t*b[j] for j in range(4)]) for t in pts]
        m=min(vals)
        if m<2: return ('FAIL',q,m)
        if m==2:
            if all(v==2 for v in vals): contacts.append(q)
            else: touch.append(q)
    return ('OK', len(sv), len(contacts), touch, float(fac*R))
if __name__=='__main__':
    t=sp.symbols('t')
    # L9
    Bas=[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]]
    def X9(t): return [[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
    Xs=sp.Matrix([[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]])
    d=sp.expand(Xs.det()/4); print('L9 det/4 =',d, ' check:',sp.expand(d-(t**4+3*t**2-2*t+2)/2))
    D=sp.symbols('D'); print('L9 res:',sp.factor(sp.resultant(2*t**3+3*t-1, D-(t**4+3*t**2-2*t+2)/2, t)))
    g=lambda x:2*x**3+3*x-1
    lo,hi=F(3129,10000),F(3130,10000); print('sign bracket',g(lo)<0<g(hi))
    print('L9 on [lo,hi]:',certify(lambda x:[vecmat(b,X9(x)) for b in Bas],lo,hi,F(313,1000)))
    print('L9 on [3/10,1/3]? (s=313/1000):')
    try: print(certify(lambda x:[vecmat(b,X9(x)) for b in Bas],F(3,10),F(1,3),F(313,1000),R=F(4)))
    except AssertionError as e: print('lipschitz too weak',e)
