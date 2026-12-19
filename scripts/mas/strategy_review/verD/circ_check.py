# Independent exact check of the circulant lattices (n=3,5,6): det, lambda1 (rigorous box), pairs, facet interiors,
# contact rank, KKT multipliers, max-det index, classes mod 2.
import itertools, sys
from fractions import Fraction as F
import sympy as sp
from math import floor, factorial
def circ(c):
    n=len(c); return sp.Matrix(n,n,lambda i,j:c[(j-i)%n])
for c in [(3,-2,1),(-1,-4,4,5,6),(-3,-4,5,4,9,3)]:
    n=len(c); Y=circ(c); d=abs(Y.det()); Yi=Y.inv()
    R=min(sum(abs(x) for x in Y.row(i)) for i in range(n))
    # q = v*Yi, |q_j| <= ||v||_1 * max_i |Yi[i,j]|
    box=[floor(R*max(abs(Yi[i,j]) for i in range(n))) for j in range(n)]
    Yl=[[int(x) for x in Y.row(i)] for i in range(n)]
    best=R; mins=[]
    for q in itertools.product(*[range(-b,b+1) for b in box]):
        if not any(q): continue
        v=[sum(q[i]*Yl[i][j] for i in range(n)) for j in range(n)]
        m=sum(abs(x) for x in v)
        if m<best: best=m; mins=[(q,v)]
        elif m==best: mins.append((q,v))
    pairs=[(q,v) for q,v in mins if next(x for x in q if x)>0]
    D=sp.Rational(d)*2**n/sp.Integer(best)**n
    dens=sp.Rational(2**n,factorial(n))/D
    zero=sum(1 for q,v in pairs for x in v if x==0)
    N=sp.Matrix([[q[r]*(1 if v[j]>0 else -1) for r in range(n) for j in range(n)] for q,v in pairs])
    rk=N.rank()
    G=Yi.T; g=sp.Matrix([G[r,j] for r in range(n) for j in range(n)])
    print(c,'det',d,'R',R,'box',box,'lambda1',best,'pairs',len(pairs),'D',D,float(D),'dens',dens,float(dens),'zero coords',zero,'rank',rk,'of',n*n)
    # is g in row space of N?  rank test
    aug=N.T.row_join(g)
    print('   KKT consistent:',aug.rank()==rk)
    if rk==len(pairs):
        lam=(N.T).solve(g) if n*n==len(pairs) else (N*N.T).solve(N*g)
        assert N.T*lam==g
        print('   unique multipliers min',min(lam),'max',max(lam),'all>0',all(x>0 for x in lam))
    # classes mod 2, max-det index among n-subsets (exact integer det via sympy is slow for n=5: use fraction-free python)
    cls={}
    for q,v in pairs: cls.setdefault(tuple(x%2 for x in q),[]).append(q)
    print('   classes mod 2:',len(cls),'of',2**n-1,'max per class',max(len(v) for v in cls.values()))
