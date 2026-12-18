import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, numpy as np, sympy as sp
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.lattice import M_of_z, exact_min_and_minimal, fast_lambda1
from cp4.exact import vecmat
from scipy.optimize import linprog
zf=float(sp.nsolve(sp.Symbol("z")**3-6*sp.Symbol("z")+3,0.52))
Y=np.array(M_of_z(zf),float)/4
m,S=exact_min_and_minimal([[x/4 for x in r] for r in M_of_z(F(131,250))])
S=np.array(S,float); V=S@Y
print(np.abs(V).sum(1))
A=[]
for q,v in zip(S,V):
    r=np.outer(q,np.sign(v)).ravel(); A.append(-r)
obj=(np.sign(np.linalg.det(Y))*np.linalg.inv(Y).T).ravel()
res=linprog(obj,A_ub=np.array(A),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*16,method='highs'); print(res.fun)
E=res.x.reshape(4,4)
for eps in [1e-2,1e-3,1e-4]:
    Z=Y+eps*E; print(eps, abs(np.linalg.det(Z)), abs(np.linalg.det(Y)), fast_lambda1(Z))
