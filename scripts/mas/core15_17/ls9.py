# independent [Num] local search: min |det| in the core domain under the 9 vectors (penalty + Nelder-Mead polish)
import sys; sys.path.insert(0,'..'); import numpy as np
from scipy.optimize import minimize
from milpsub import NAMED
CV=np.array([[float(x) for x in c] for c in NAMED.values()])
rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2])
def X(v):
    t,a1,a2,a3,b1,b2,b3,p3=v
    return np.array([[2-abs(t),t,0,0],[a1,a2,a3,2-a1-a2-a3],[b1,b2,b3,2-b1-b2-b3],[0,0,p3,2-p3]])
def pen(v):
    t,a1,a2,a3,b1,b2,b3,p3=v; P=0
    for q in (a1,a2,a3,2-a1-a2-a3,b1,b2,b3,2-b1-b2-b3,p3,2-p3,1-abs(t)): P+=max(0,-q)
    M=X(v); n=np.abs(CV@M).sum(1); P+=np.maximum(0,2-n).sum(); return P
f=lambda v: abs(np.linalg.det(X(v)))+200*pen(v)
best=9
for it in range(N):
    a=rng.dirichlet(np.ones(4))*2; b=rng.dirichlet(np.ones(4))*2
    v=np.r_[rng.uniform(-1,1),a[:3],b[:3],rng.uniform(0,2)]
    r=minimize(f,v,method='Nelder-Mead',options=dict(maxiter=6000,xatol=1e-10,fatol=1e-12))
    r=minimize(f,r.x,method='Nelder-Mead',options=dict(maxiter=6000,xatol=1e-12,fatol=1e-14))
    if pen(r.x)<1e-7 and r.fun<best: best=r.fun; print(it,best/6,np.round(r.x,4),flush=True)
print('BEST det Lambda',best/6)
