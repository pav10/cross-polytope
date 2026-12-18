import numpy as np
from scipy.optimize import minimize
exec(open('mainconf.py').read().split('rng=')[0])
def prod(z):
    p,q,e23,e24,e32,e34,e42,e43=z
    return (2-p-e23-e24)*(2-q-e32-e34)*(2-e42-e43)
def sec(z):
    p,q,e23,e24,e32,e34,e42,e43=z
    return 2*(e34*e43+e24*e42+e23*e32)
rng=np.random.default_rng(1)
for obj,name,sg in [(prod,'prod',1),(sec,'sec2',-1),(lambda z: prod(z)-sec(z),'crude',1)]:
    best=9
    for t in range(300):
        z0=rng.uniform(0,0.4,8)
        r=minimize(lambda z: sg*obj(z),z0,method='SLSQP',bounds=[(0,2)]*8,constraints=[{'type':'ineq','fun':c} for c in cons],options={'maxiter':500})
        if r.success and all(c(r.x)>-1e-9 for c in cons) and r.fun<best: best=r.fun; bz=r.x
    print(name,sg*best,np.round(bz,4))
