import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
# rigorous coefficient box on the whole tetrahedron + exact certificate for q=(1,0,0,-1)
import sys, json, itertools
from fractions import Fraction as F
import sympy as sp, numpy as np
from scipy.optimize import linprog
d=json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]
z,u,v=sp.symbols('z u v')
M=sp.Matrix([[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]])
Y=(M+u*sp.Matrix(d['U'])+v*sp.Matrix(d['V']))/4
adj=Y.adjugate()
# bound |adj_ij| on the box z in [1/2,2/3], |u|<=1/2, |v|<=2/3 (contains the tetrahedron): expand about centre (7/12,0,0)
a,b,c=sp.symbols('a b c')  # z=7/12+a, |a|<=1/12
bd={a:sp.Rational(1,12),b:sp.Rational(1,2),c:sp.Rational(2,3)}
colmax=[0]*4
for i in range(4):
    for j in range(4):
        P=sp.Poly(sp.expand(adj[i,j].subs({z:sp.Rational(7,12)+a,u:b,v:c})),a,b,c)
        B=sum(abs(co)*bd[a]**m[0]*bd[b]**m[1]*bd[c]**m[2] for m,co in P.terms())
        colmax[j]=max(colmax[j],B)
Dstar_lb=sp.Rational(80822,100000)
box=[sp.floor(2*cm/Dstar_lb) for cm in colmax]   # q_j = sum_i v_i adj_ij/det, ||v||_1<=2
print('max |adj| per column',[float(x) for x in colmax],'coefficient box for norm<=2:',box)
V=[(sp.Rational(1,2),sp.Rational(1,2),0),(sp.Rational(1,2),-sp.Rational(1,2),0),(sp.Rational(2,3),0,sp.Rational(2,3)),(sp.Rational(2,3),0,-sp.Rational(2,3))]
Yv=[[[F(int(x.p),int(x.q)) for x in Y.subs({z:p[0],u:p[1],v:p[2]}).row(i)] for i in range(4)] for p in V]
Sset=set(S)|{tuple(-x for x in q) for q in S}
fails=[];cnt=0
for q in itertools.product(*[range(-int(k),int(k)+1) for k in box]):
    if not any(q) or q in Sset or q<tuple(-x for x in q): continue
    cnt+=1
    ws=[[sum(q[i]*Yp[i][j] for i in range(4)) for j in range(4)] for Yp in Yv]
    best=max(min(sum(s[j]*w[j] for j in range(4)) for w in ws) for s in itertools.product((1,-1),repeat=4))
    if best<=2:
        # fractional covector c in [-1,1]^4: maximise t, c.w_k >= t
        W=np.array([[float(x) for x in w] for w in ws])
        res=linprog([0,0,0,0,-1],A_ub=np.c_[-W,np.ones(4)],b_ub=np.zeros(4),bounds=[(-1,1)]*4+[(None,None)],method='highs')
        cr=[F(float(x)).limit_denominator(64) for x in res.x[:4]]
        assert all(abs(x)<=1 for x in cr)
        t=min(sum(cr[j]*w[j] for j in range(4)) for w in ws)
        fails.append((q,best,cr,t))
print('non-contact q checked',cnt,'; q needing a fractional covector:',[(q,str(b),[str(x) for x in cr],str(t)) for q,b,cr,t in fails])
print('all > 2 exactly:',all(t>2 for *_,t in fails))
