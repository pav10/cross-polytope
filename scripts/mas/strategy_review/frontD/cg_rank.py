import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
# Exact contact rank and eutaxy multipliers for the circulant lattices (n=3,5,6) and for B(z) in n=4.
import sys, itertools
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
import sympy as sp
def circ(c):
    n=len(c); return [[c[(j-i)%n] for j in range(n)] for i in range(n)]
def sgn(x): x=int(x); return (x>0)-(x<0)
for c in [(3,-2,1),(-1,-4,4,5,6),(-3,-4,5,4,9,3)]:
    n=len(c); Y=sp.Matrix(circ(c))
    S=[];seen=set(); m=None
    vecs=[]
    for q in itertools.product(range(-2,3),repeat=n):
        if not any(q): continue
        v=sp.Matrix([q])*Y; N=sum(abs(x) for x in v)
        vecs.append((N,q,v))
    m=min(N for N,_,_ in vecs)
    for N,q,v in vecs:
        if N==m and tuple(-x for x in q) not in seen:
            seen.add(q); S.append((q,v))
    rows=[]
    for q,v in S:
        s=[sgn(x) for x in v]; assert all(s)
        rows.append([q[r]*s[j] for r in range(n) for j in range(n)])
    Nmat=sp.Matrix(rows)
    rk=Nmat.rank()
    # eutaxy: sum_q lam_q q^T s_q = t * (Y^{-1})^T  (gradient of log det), scaled
    G=(Y.inv()).T
    g=sp.Matrix([G[r,j] for r in range(n) for j in range(n)])
    lam=sp.symbols('l0:%d'%len(S))
    sol=sp.linsolve((Nmat.T,g),lam)
    print('circ',c,'n',n,'pairs',len(S),'contact rank',rk,'of',n*n,'=> cell dim',n*n-rk)
    sol=list(sol)
    if sol:
        s0=sol[0]; free=set().union(*[e.free_symbols for e in s0])
        print('  KKT solvable; free params',len(free))
        if not free:
            print('  multipliers min',min(s0),'max',max(s0),'all positive:',all(x>0 for x in s0))
        else:
            # LP: is there a strictly positive solution?
            import numpy as np
            from scipy.optimize import linprog
            A=np.array(Nmat.T.tolist(),float); b=np.array(g.tolist(),float).ravel()
            k=len(S)
            res=linprog(np.r_[np.zeros(k),-1],A_eq=np.c_[A,np.zeros(len(b))],b_eq=b,A_ub=np.c_[-np.eye(k),np.ones(k)],b_ub=np.zeros(k),bounds=[(None,None)]*k+[(None,1)],method='highs')
            print('  max-min multiplier (float LP):',-res.fun)
    else:
        print('  KKT NOT solvable')
