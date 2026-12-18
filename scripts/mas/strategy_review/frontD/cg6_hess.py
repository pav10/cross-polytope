import itertools, sympy as sp
def circ(c):
    n=len(c); return [[c[(j-i)%n] for j in range(n)] for i in range(n)]
def sgn(x): x=int(x); return (x>0)-(x<0)
for c in [(3,-2,1),(-3,-4,5,4,9,3)]:
    n=len(c); Y=sp.Matrix(circ(c))
    vecs=[]
    for q in itertools.product(range(-2,3),repeat=n):
        if not any(q): continue
        v=sp.Matrix([q])*Y; vecs.append((sum(abs(x) for x in v),q,v))
    m=min(N for N,_,_ in vecs); S=[];seen=set()
    for N,q,v in vecs:
        if N==m and tuple(-x for x in q) not in seen: seen.add(q); S.append((q,v))
    Nmat=sp.Matrix([[q[r]*sgn(v[j]) for r in range(n) for j in range(n)] for q,v in S])
    ker=Nmat.nullspace()
    t=sp.symbols('t0:%d'%len(ker))
    Yt=Y.copy()
    for ti,k in zip(t,ker):
        Yt=Yt+ti*sp.Matrix(n,n,list(k))
    f=sp.expand(Yt.det())
    g=[sp.diff(f,ti).subs({x:0 for x in t}) for ti in t]
    H=sp.Matrix([[sp.diff(f,a,b).subs({x:0 for x in t}) for b in t] for a in t])
    s=sp.sign(Y.det())
    print(c,'det',Y.det(),'kernel dim',len(ker),'grad',g)
    print('  Hessian of sign*det on the cell, eigenvalues:',[sp.N(e,8) for e in (s*H).eigenvals().keys()])
    print('  total degree of det on cell',sp.Poly(f,*t).total_degree())
