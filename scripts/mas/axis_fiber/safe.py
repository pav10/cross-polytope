import numpy as np
from scipy.optimize import minimize
# vars z = p,q,e23,e24,e32,e34,e42,e43 ; A main at 2, B at 3, C at 4. e_ij = row i entry at main coord of row j
def parts(z):
    p,q,e23,e24,e32,e34,e42,e43=z
    return p,q,e23,e24,e32,e34,e42,e43,2-p-e23-e24,2-q-e32-e34,2-e42-e43
def detM(z):
    p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4=parts(z)
    return np.linalg.det(np.array([[d2,e23,e24],[e32,d3,e34],[e42,e43,d4]]))
def prod(z):
    p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4=parts(z); return d2*d3*d4
def crude(z):
    p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4=parts(z); return d2*d3*d4-2*(e23*e32+e24*e42+e34*e43)
def mk(z): return parts(z)
cons=[
 # D4 (C): at k_C: e24+e34 ; at k_A: safe C-leak e42 (coef 1); at k_B: e43
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: 1-(e24+e34+e42+e43))(*parts(z)),
 # D2 (A): at k_A: e32+e42 ; at k_B: e23 ; at k_C: e24 ; plus min(q,2p)
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: 1-min(q,2*p)-(e32+e42+e23+e24))(*parts(z)),
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: 1-min(p,2*q)-(e23+e43+e32+e34))(*parts(z)),
 # A-: at k_A: e42 ; k_B: e43 ; k_C: e24+e34 (safe coef 1)
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: 2-2*(p+q)-(e42+e43+e24+e34))(*parts(z)),
 # alpha-: 4p + [k_A: 2e32] + [k_B: 2e23+e43] + [k_C: e34]
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: 4-4*p-(2*e32+2*e23+e43+e34))(*parts(z)),
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: 4-4*q-(2*e23+2*e32+e42+e24))(*parts(z)),
 # dominance
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: d2-e32-e42)(*parts(z)),
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: d3-e23-e43)(*parts(z)),
 lambda z:(lambda p,q,e23,e24,e32,e34,e42,e43,d2,d3,d4: d4-e24-e34)(*parts(z)),
]
rng=np.random.default_rng(0)
for obj,name in [(detM,'detM'),(prod,'prod'),(crude,'crude')]:
    best=9
    for t in range(400):
        z0=rng.uniform(0,0.5,8)
        r=minimize(obj,z0,method='SLSQP',bounds=[(0,2)]*8,constraints=[{'type':'ineq','fun':c} for c in cons],options={'maxiter':500})
        if r.success and all(c(r.x)>-1e-9 for c in cons) and r.fun<best: best=r.fun; bz=r.x
    print(name,best,best/3,np.round(bz,4))
