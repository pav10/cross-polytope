import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, json, itertools, numpy as np, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,'.'); sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import fast_short_vectors
from cp4.exact import vecmat, det as edet
from frames_strata import occupancy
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
x=sp.symbols('x0:16'); X=sp.Matrix(4,4,x); eqs=[]
for c in fr:
    v=(sp.Matrix([c])*X/ p); v0=np.array(c)@X0/p
    for j in range(4):
        if abs(v0[j])<tol: eqs.append(v[j])
    eqs.append(sum(int(np.sign(v0[j]))*v[j] for j in range(4) if abs(v0[j])>=tol)-2)
sol=list(sp.linsolve(eqs,x))[0]
Xr=[[F(int(sp.Rational(sol[4*i+j]).p),int(sp.Rational(sol[4*i+j]).q)) for j in range(4)] for i in range(4)]
Bf=[[F(int(round(v*p)),p) for v in row] for row in Bm]
Y=[vecmat(b,Xr) for b in Bf]
print('X =',[[str(v) for v in r] for r in Xr]); print('det',abs(edet(Y)),float(abs(edet(Y))))
print(occupancy(Y))
