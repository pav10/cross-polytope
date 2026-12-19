# n=6 Cools-Govaert circulant: exact second-order sufficient conditions for a strict local minimum of det.
import itertools, sympy as sp, numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
def circ(c):
    n=len(c); return [[c[(j-i)%n] for j in range(n)] for i in range(n)]
def sgn(x): x=int(x); return (x>0)-(x<0)
c=(-3,-4,5,4,9,3); n=6; Y=sp.Matrix(circ(c))
vecs=[]
for q in itertools.product(range(-2,3),repeat=n):
    if any(q):
        v=sp.Matrix([q])*Y; vecs.append((sum(abs(x) for x in v),q,v))
m=min(N for N,_,_ in vecs); S=[];seen=set()
for N,q,v in vecs:
    if N==m and tuple(-x for x in q) not in seen: seen.add(q); S.append((q,v))
assert len(S)==36 and all(all(x!=0 for x in v) for q,v in S)
Nm=sp.Matrix([[q[r]*sgn(v[j]) for r in range(n) for j in range(n)] for q,v in S])
G=(Y.inv()).T; g=sp.Matrix([G[r,j] for r in range(n) for j in range(n)])
# float LP for a strictly positive solution, then rationalise on the solution's affine space
A=np.array(Nm.T.tolist(),float); b=np.array(g.tolist(),float).ravel(); k=36
res=linprog(np.r_[np.zeros(k),-1],A_eq=np.c_[A,np.zeros(len(b))],b_eq=b,A_ub=np.c_[-np.eye(k),np.ones(k)],b_ub=np.zeros(k),bounds=[(None,None)]*k+[(None,1)],method='highs')
lam0=res.x[:k]
# exact: particular solution + left-kernel correction closest to lam0 (rational)
lam=sp.symbols('l0:36'); sol=list(sp.linsolve((Nm.T,g),lam))[0]
free=sorted(set().union(*[e.free_symbols for e in sol]),key=str)
# free symbols are some of the lam themselves: set them to rationalised LP values
subs={s:sp.Rational(F(float(lam0[lam.index(s)])).limit_denominator(10**6)) for s in free}
ex=[sp.nsimplify(e.subs(subs)) for e in sol]
assert (Nm.T*sp.Matrix(ex)-g)==sp.zeros(36,1)
print('exact rational multipliers: min',min(ex),'=',float(min(ex)),' all positive:',all(x>0 for x in ex),' free params',len(free))
ker=Nm.nullspace(); t=sp.symbols('t0:3'); Yt=Y.copy()
for ti,kk in zip(t,ker): Yt=Yt+ti*sp.Matrix(n,n,list(kk))
f=sp.expand(Yt.det()); s=sp.sign(Y.det())
H=s*sp.Matrix([[sp.diff(f,a,b_).subs({x:0 for x in t}) for b_ in t] for a in t])
minors=[H[:i,:i].det() for i in (1,2,3)]
print('leading principal minors of the Hessian of |det| on ker N:',minors,' PD:',all(x>0 for x in minors))
