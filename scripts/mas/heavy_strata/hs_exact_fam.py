"""Exact affine family through a numerical local min (contacts' face data), critical point of det on it."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, json, itertools, numpy as np, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import fast_short_vectors
X0=np.load(sys.argv[1]); sid=int(sys.argv[2]); tol=1e-6
st=[s for s in json.load(open(_os.path.join(_ROOT, 'data/strata.json'))) if s['id']==sid][0]; p=st['p']
res=[np.array(r)/p for r in st['residues'] if any(r)]
cand=res+list(np.eye(4))
for comb in itertools.combinations(range(len(cand)),4):
    Bm=np.array([cand[i] for i in comb])
    if abs(abs(np.linalg.det(Bm))-1/p)<1e-9: break
Qa,N=fast_short_vectors(Bm@X0,2+1e-6,cap=30)
fr=[]
for q in Qa:
    c=tuple(int(round(x)) for x in (q@Bm)*p)
    if tuple(-x for x in c) not in fr: fr.append(c)
x=sp.symbols('x0:16'); X=sp.Matrix(4,4,x)
eqs=[]
for c in fr:
    v=(sp.Matrix([c])*X/ p)
    v0=np.array(c)@X0/p
    for j in range(4):
        if abs(v0[j])<tol: eqs.append(v[j])
    eqs.append(sum(int(np.sign(v0[j]))*v[j] for j in range(4) if abs(v0[j])>=tol)-2)
sol=sp.linsolve(eqs,x); sol=list(sol)[0]
free=sorted(set().union(*[e.free_symbols for e in sol]),key=str)
print(len(fr),'contacts; family dim',len(free),free)
Xf=sp.Matrix(4,4,sol); d=sp.expand(Xf.det()/p)
grad=[sp.diff(d,f) for f in free]
guess=[X0.ravel()[x.index(f)] for f in free]
s=sp.nsolve(grad,free,guess,prec=40)
val=d.subs(dict(zip(free,s)))
print('critical point',[sp.N(v,20) for v in s],'det',sp.N(val,25))
G=sp.groebner(grad,*free,order='lex'); print('eliminant',sp.factor(G.exprs[-1]))
H=sp.hessian(d,free).subs(dict(zip(free,s))); print('Hessian eigs',[sp.N(e,8) for e in sp.Matrix(H).evalf().eigenvals()])
dd=sp.Poly(sp.resultant(G.exprs[-1], sp.Symbol('D')-d.subs({}),free[-1]) if len(free)==1 else 0,sp.Symbol('D')) if len(free)==1 else None
print('det minpoly', sp.factor(dd.as_expr()) if dd is not None else 'n/a')
from cp4.lattice import exact_min_and_minimal
from cp4.exact import det as edet, vecmat
for val in sys.argv[3:]:
    q=sp.Rational(val)
    Xr=[[F(int(sp.Rational(e).p),int(sp.Rational(e).q)) for e in Xf.subs(free[0],q).row(i)] for i in range(4)]
    Bf=[[F(int(round(x*p)),p) for x in row] for row in Bm]
    Y=[vecmat(b,Xr) for b in Bf]
    m,S=exact_min_and_minimal(Y,cap=30); print('x15 =',q,': lambda1',m,'#min',len(S),'det',abs(edet(Y)),float(abs(edet(Y))))
    print('   X =',[[str(v) for v in row] for row in Xr])
