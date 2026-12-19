import itertools, sympy as sp, numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from collections import Counter
def circ(c):
    n=len(c); return sp.Matrix(n,n,lambda i,j:c[(j-i)%n])
def pairs_of(c,b):
    n=len(c); Y=circ(c); Yl=[[int(x) for x in Y.row(i)] for i in range(n)]
    best=None; mins=[]
    for q in itertools.product(range(-b,b+1),repeat=n):
        if not any(q): continue
        v=[sum(q[i]*Yl[i][j] for i in range(n)) for j in range(n)]
        m=sum(abs(x) for x in v)
        if best is None or m<best: best=m; mins=[(q,v)]
        elif m==best: mins.append((q,v))
    return Y,[(q,v) for q,v in mins if next(x for x in q if x)>0]
# n=6 second-order
c=(-3,-4,5,4,9,3); n=6
Y,P=pairs_of(c,2)
N=sp.Matrix([[q[r]*(1 if v[j]>0 else -1) for r in range(n) for j in range(n)] for q,v in P])
Yi=Y.inv(); g=sp.Matrix([Yi[j,r] for r in range(n) for j in range(n)])
k=len(P)
A=np.array(N.T.tolist(),float); b=np.array(g.tolist(),float).ravel()
res=linprog(np.r_[np.zeros(k),-1],A_eq=np.c_[A,np.zeros(len(b))],b_eq=b,A_ub=np.c_[-np.eye(k),np.ones(k)],b_ub=np.zeros(k),bounds=[(None,None)]*k+[(None,1)],method='highs')
lam0=res.x[:k]; print('float max-min multiplier',-res.fun)
# exact: lam = lam_r + L a where L spans left kernel of N (dim 3); choose a so that lam close to lam0, rational
L=(N.T).nullspace()   # vectors y with N^T y = 0
print('left kernel dim',len(L))
lam_p,params=(N.T).gauss_jordan_solve(g)
lam_p=lam_p.subs({p:0 for p in params})
# least squares a (float), then rationalise
Lf=np.array([[float(x) for x in l] for l in L]).T
a=np.linalg.lstsq(Lf,lam0-np.array([float(x) for x in lam_p]),rcond=None)[0]
ar=[sp.Rational(F(float(x)).limit_denominator(1000)) for x in a]
lam=lam_p+sum((ar[i]*L[i] for i in range(len(L))),sp.zeros(k,1))
assert N.T*lam==g
print('exact multipliers: min',min(lam),float(min(lam)),'all>0',all(x>0 for x in lam))
# Hessian on ker N by the formula  -|det| tr(Yi K1 Yi K2)
ker=N.nullspace(); print('ker dim',len(ker))
Ks=[sp.Matrix(n,n,list(kk)) for kk in ker]
for K in Ks: assert (Yi*K).trace()==0
ad=abs(Y.det())
H=sp.Matrix(3,3,lambda i,j:-ad*(Yi*Ks[i]*Yi*Ks[j]).trace())
print('H',H.tolist()); print('leading minors',[H[:i,:i].det() for i in (1,2,3)])
# n=5 exact index distribution
def bareiss(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
Y5,P5=pairs_of((-1,-4,4,5,6),1)
cnt=Counter(abs(bareiss([list(q) for q in T])) for T in itertools.combinations([q for q,v in P5],5))
print('n=5 index distribution',dict(sorted(cnt.items())))
