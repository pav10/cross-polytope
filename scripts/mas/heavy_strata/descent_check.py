"""Take the descent LP direction at the critical point and step: does |det| drop while staying admissible?"""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools, numpy as np, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src')); sys.path.insert(0,'.')
from cp4.exact import vecmat, det, inv
from cp4.lattice import exact_min_and_minimal, is_admissible_exact
from scipy.optimize import linprog
sys.argv=[sys.argv[0]]
def direction(Xrat,Xc,B):
    Y=[vecmat(b,Xrat) for b in B]; m,S=exact_min_and_minimal(Y,cap=30)
    cs=[vecmat(q,B) for q in S]; vs=[vecmat(c,Xrat) for c in cs]
    zeros=[(k,j) for k,v in enumerate(vs) for j in range(4) if v[j]==0]
    obj=np.linalg.inv(Xc).T.ravel(); best=(0,None)
    for sig in itertools.product([1,-1],repeat=len(zeros)):
        sd=dict(zip(zeros,sig)); A=[]
        for k,(c,v) in enumerate(zip(cs,vs)):
            r=np.zeros(16)
            for j in range(4):
                s=float(np.sign(float(v[j]))) if v[j]!=0 else sd[(k,j)]
                for i in range(4): r[4*i+j]+=s*float(c[i])
            A.append(-r+0)  # r.E >= 0
        # strict: require r.E >= 0.01 for all contacts (move all off) to get a robust direction
        res=linprog(obj,A_ub=np.array(A),b_ub=-0.01*np.ones(len(A)),bounds=[(-1,1)]*16,method='highs')
        if res.status==0 and res.fun<best[0]: best=(res.fun,res.x)
    return best
def test(Xrat,Xc,B,name):
    f,E=direction(Xrat,Xc,B); print(name,'robust slope',f)
    if E is None: return
    # rational approximations: Xc -> rational close, E rational
    Xq=[[F(Xc[i,j]).limit_denominator(10**8) for j in range(4)] for i in range(4)]
    Eq=[[F(E[4*i+j]).limit_denominator(1000) for j in range(4)] for i in range(4)]
    for eps in [F(1,100),F(1,1000),F(1,10000)]:
        Xn=[[Xq[i][j]+eps*Eq[i][j] for j in range(4)] for i in range(4)]
        Y=[vecmat(b,Xn) for b in B]
        try: adm=is_admissible_exact(Y,cap=30); m,S=exact_min_and_minimal(Y,cap=30)
        except Exception as e: adm=str(e); m,S=None,[]
        print('  eps',eps,'det',float(abs(det(Y))),'admissible',adm,'lambda1',m,'#min',len(S))
        if adm is True and m>2:
            sc=2/m; print('    rescaled to lambda1=2: det',float(abs(det(Y))*sc**4))
import l14fam_data as D
test(D.X14,D.Xc,D.B,'L14')
t0=float(sp.nsolve(2*sp.Symbol('t')**3+3*sp.Symbol('t')-1,0.31))
X9=lambda t:[[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
test(X9(F(313,1000)),np.array(X9(t0),float),[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]],'L9')
