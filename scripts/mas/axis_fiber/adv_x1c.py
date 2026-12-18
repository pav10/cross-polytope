import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools, numpy as np
sys.path.insert(0,_HERE)
import x1axis_proof as X
from scipy.optimize import minimize, linprog
rng=np.random.default_rng(0)
for case,T1,T2,T3 in [('I','a','a','a')]+[('II',)+t for t in itertools.product('ab',repeat=3)]:
    C=X.system(T1,T2,T3,case)
    A=np.array([[float(x) for x in f[1]] for f in C]); b=np.array([float(f[0]) for f in C])  # A z + b >= 0
    if linprog(np.zeros(8),A_ub=-A,b_ub=b,bounds=[(None,None)]*8).status!=0: print(case,T1,T2,T3,'LP infeasible'); continue
    d=lambda z:(2-z[0]-z[2]-z[3])*(2-z[1]-z[4]-z[5])*(2-z[6]-z[7])
    corr=lambda z:.5*((z[2]+z[4])**2+(z[3]+z[6])**2+(z[5]+z[7])**2)
    cons=[{'type':'ineq','fun':lambda z:A@z+b}]
    bp=1e9;bc=-1
    for _ in range(60):
        c=rng.normal(size=8); r=linprog(c,A_ub=-A,b_ub=b,bounds=[(None,None)]*8); z0=r.x
        r1=minimize(d,z0,constraints=cons,method='SLSQP'); 
        if (A@r1.x+b).min()>-1e-7: bp=min(bp,r1.fun)
        r2=minimize(lambda z:-corr(z),z0,constraints=cons,method='SLSQP')
        if (A@r2.x+b).min()>-1e-7: bc=max(bc,-r2.fun)
    print(case,T1,T2,T3,'min prod d ~',bp,'max corr ~',bc)
