import sympy as sp, numpy as np
R=sp.Rational
p,a2,a3,a4,q,b2,b3,b4,d2,d3,d4=sp.symbols('p a2 a3 a4 q b2 b3 b4 d2 d3 d4')
X=sp.Matrix([[2,0,0,0],[p,a2,a3,a4],[q,b2,b3,b4],[0,d2,d3,d4]])
num={p:0.6853010078,a2:1.142168298,a3:0.0862652746,a4:0.0862654196,q:0,b2:0.3706020881,b3:1.6293979844,b4:0,d2:0.2843365961,d3:0.1725306941,d4:1.5431327098}
cs=[(0,R(1,3),R(-2,3),R(1,3)),(0,R(1,3),R(1,3),R(-2,3)),(0,R(2,3),R(-1,3),R(-1,3)),(R(1,2),R(-1,3),R(-1,3),R(1,6)),(R(1,2),R(-2,3),R(1,3),R(-1,6)),(R(1,2),-1,0,R(1,2))]
eqs=[p+a2+a3+a4-2,q+b2+b3+b4-2,d2+d3+d4-2,q,b4]
for c in cs:
    v=sp.Matrix([c])*X
    vn=[float(e.subs(num)) for e in v]
    eqs.append(sum(sp.sign(x)*e for x,e in zip(vn,v) if abs(x)>1e-9)-2)
    print(c,[round(x,5) for x in vn])
sol=sp.solve(eqs,dict=True); print(sol)
J=sp.Matrix(eqs).jacobian([p,a2,a3,a4,q,b2,b3,b4,d2,d3,d4]); print(J.rank())
s=sol[0]
D=sp.factor(X.subs(s).det()); print('det', D, sp.expand(D))
dp=sp.diff(D,p); print(sp.solve(dp,p), [sp.N(r) for r in sp.solve(dp,p)])
for r in sp.solve(dp,p):
    print(sp.nsimplify(r), sp.N(sp.Abs(D.subs(p,r))/6,15), sp.simplify(D.subs(p,r)/6))
