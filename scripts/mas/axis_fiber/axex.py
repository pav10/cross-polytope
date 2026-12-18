import numpy as np, itertools, sympy as sp
Y=np.load('axbest.npy'); Yi=np.linalg.inv(Y)
b=sp.symbols('b'); a=1-2*b
vecs={'e':[2,0,0,0],'v1':[1-b,b-a,b,1-b+a],'v2':[b,-b,a,-1],'v3':[2*a,1,-(b-a),b],'v4':[1,a,-(1-b),b-a],
 'v5':[b-a, -(1-a), -(1-b), 1-a+ (0)], }
bn=0.439712
num=lambda v: np.array([float(sp.sympify(x).subs(b,bn)) for x in v])
for k,v in vecs.items(): print(k, np.round(num(v)@Yi,3), sum(abs(num(v))))
Mx=sp.Matrix([vecs['e'],vecs['v1'],vecs['v3'],vecs['v2']])
D=sp.expand(Mx.det()); print('det',D, sp.factor(D))
cr=sp.solve(sp.diff(D,b),b); print(cr,[sp.N(r) for r in cr],[sp.N(D.subs(b,r)) for r in cr])
for r in cr: print(sp.nsimplify(sp.simplify(D.subs(b,r))))
