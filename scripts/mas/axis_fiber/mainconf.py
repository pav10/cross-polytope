import numpy as np
from scipy.optimize import minimize
# vars: p,q,e23,e24,e32,e34,e42,e43
def unpack(z): return z
def f(z):
    p,q,e23,e24,e32,e34,e42,e43=z
    d2=2-p-e23-e24; d3=2-q-e32-e34; d4=2-e42-e43
    return d2*d3*d4-d2*e34*e43-d3*e24*e42-d4*e23*e32
def detM(z):
    p,q,e23,e24,e32,e34,e42,e43=z
    d2=2-p-e23-e24; d3=2-q-e32-e34; d4=2-e42-e43
    return np.linalg.det(np.array([[d2,e23,e24],[e32,d3,e34],[e42,e43,d4]]))
cons=[
 lambda z: 1-(z[3]+z[5]+2*(z[6]+z[7])),                       # D4
 lambda z: 1-(z[4]+z[6]+2*z[2]+2*z[3]+min(z[1],2*z[0])),       # D2
 lambda z: 1-(z[2]+z[7]+2*z[4]+2*z[5]+min(z[0],2*z[1])),       # D3
 lambda z: 2-(2*(z[0]+z[1])+z[6]+z[7]+2*z[3]+2*z[5]),          # A-
 lambda z: 4-(4*z[0]+2*z[4]+4*z[2]+z[7]+2*z[5]),               # alpha-
 lambda z: 4-(4*z[1]+2*z[2]+4*z[4]+z[6]+2*z[3]),               # beta-
]
rng=np.random.default_rng(0); best=9
for obj,name in [(f,'bound'),(detM,'detM')]:
    best=9
    for t in range(300):
        z0=rng.uniform(0,0.4,8)
        r=minimize(obj,z0,method='SLSQP',bounds=[(0,2)]*8,constraints=[{'type':'ineq','fun':c} for c in cons],options={'maxiter':500})
        if r.success and all(c(r.x)>-1e-9 for c in cons) and r.fun<best: best=r.fun; bz=r.x
    print(name,best,best/3,np.round(bz,4))
