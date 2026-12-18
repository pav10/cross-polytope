import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, itertools
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
import sympy as sp
from cp4.lattice import exact_short_vectors
d=json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]; SG=[tuple(s) for s in d['facet_signs_at_z_131_250']]
z,u,v=sp.symbols('z u v')
M=sp.Matrix([[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]])
Y=(M+u*sp.Matrix(d['U'])+v*sp.Matrix(d['V']))/4
# contact equations identically, sign inequalities
ineqs=set()
for q,s in zip(S,SG):
    w=sp.Matrix([q])*Y
    assert sp.expand(sum(s[j]*w[j] for j in range(4))-2)==0
    for j in range(4):
        e=sp.expand(s[j]*w[j])
        if e.free_symbols:
            P=sp.Poly(e,z,u,v); cs=[P.coeff_monomial(m) for m in (1,z,u,v)]
            k=abs(next(c for c in cs if c!=0)); ineqs.add(tuple(c/k for c in cs))
        else: assert e>0
print('distinct inequalities',len(ineqs))
V=[(sp.Rational(1,2),sp.Rational(1,2),0),(sp.Rational(1,2),-sp.Rational(1,2),0),(sp.Rational(2,3),0,sp.Rational(2,3)),(sp.Rational(2,3),0,-sp.Rational(2,3))]
ev=lambda a,p:a[0]+a[1]*p[0]+a[2]*p[1]+a[3]*p[2]
assert all(ev(a,p)>=0 for a in ineqs for p in V)
# each face of the tetrahedron (3 vertices) must be cut by an inequality tight at those 3 vertices and positive at the 4th
for T in itertools.combinations(range(4),3):
    o=[i for i in range(4) if i not in T][0]
    ok=[a for a in ineqs if all(ev(a,V[i])==0 for i in T) and ev(a,V[o])>0]
    print('face',T,'supported by',len(ok),'inequalities')
    assert ok
dt=sp.factor(Y.det()); print('det Y =',sp.expand(Y.det()*256),'/256')
for p in V+[(sp.Rational(1,2),0,0),(sp.Rational(2,3),0,0)]:
    Yp=[[F(int(x.p),int(x.q)) for x in Y.subs({z:p[0],u:p[1],v:p[2]}).row(i)] for i in range(4)]
    sv=exact_short_vectors(Yp,2,cap=60); mn=min(n for _,n in sv)
    print(p,'|det|',abs(Y.det().subs({z:p[0],u:p[1],v:p[2]})),'lambda1',mn,'pairs at min',sum(1 for _,n in sv if n==mn), 'same S:',sorted(tuple(q) if next(x for x in q if x)>0 else tuple(-x for x in q) for q,n in sv if n==mn)==sorted(S))
# exact admissibility of the whole tetrahedron: for q, find sigma with sigma.(qY) >= 2 at all 4 vertices (affine => on the hull)
Yv=[Y.subs({z:p[0],u:p[1],v:p[2]}) for p in V]
Yv=[[[F(int(x.p),int(x.q)) for x in Yp.row(i)] for i in range(4)] for Yp in Yv]
Sset=set(S)|{tuple(-x for x in q) for q in S}
B=int(sys.argv[1]); fail=[]; worst=None
for q in itertools.product(range(-B,B+1),repeat=4):
    if not any(q) or q in Sset or q<tuple(-x for x in q): continue
    ws=[[sum(q[i]*Yp[i][j] for i in range(4)) for j in range(4)] for Yp in Yv]
    best=max(min(sum(s[j]*w[j] for j in range(4)) for w in ws) for s in itertools.product((1,-1),repeat=4))
    if worst is None or best<worst[0]: worst=(best,q)
    if best<=2: fail.append((q,best))
print('box',B,'worst max-min',worst,'fails',len(fail),fail[:10])
