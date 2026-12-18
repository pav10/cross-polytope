import numpy as np, itertools
from scipy.optimize import minimize
# z = p,q,eAB,eAC,eBA,eBC,eCA,eCB ; coords (kA,kB,kC)
def M(z):
    p,q,eAB,eAC,eBA,eBC,eCA,eCB=z
    A=np.array([2-p-eAB-eAC,eAB,eAC]); B=np.array([eBA,2-q-eBA-eBC,eBC]); C=np.array([eCA,eCB,2-eCA-eCB])
    return A,B,C
def detM(z): return abs(np.linalg.det(np.array(M(z))))
def true_cons(z):
    p,q=z[0],z[1]; A,B,C=M(z)
    return [1-np.minimum(A+B,2*C).sum(), 1-min(q,2*p)-np.minimum(B+C,2*A).sum(), 1-min(p,2*q)-np.minimum(A+C,2*B).sum(),
            2-2*(p+q)-np.minimum(2*(A+B),C).sum(), 4-4*p-np.minimum(4*A+C,2*B).sum(), 4-4*q-np.minimum(4*B+C,2*A).sum(),
            A[0]-B[0]-C[0], B[1]-A[1]-C[1], C[2]-A[2]-B[2]] + list(A)+list(B)+list(C)
fails = {
 'D4@kA': lambda z: (lambda A,B,C: 2*C[0]-(A[0]+B[0]))(*M(z)),
 'D3@kA': lambda z: (lambda A,B,C: 2*B[0]-(A[0]+C[0]))(*M(z)),
 'beta@kA': lambda z: (lambda A,B,C: (4*B[0]+C[0])-2*A[0])(*M(z)),
 'D4@kB': lambda z: (lambda A,B,C: 2*C[1]-(A[1]+B[1]))(*M(z)),
 'D2@kB': lambda z: (lambda A,B,C: 2*A[1]-(B[1]+C[1]))(*M(z)),
 'alpha@kB': lambda z: (lambda A,B,C: (4*A[1]+C[1])-2*B[1])(*M(z)),
 'none': None}
rng=np.random.default_rng(0)
for name,fc in fails.items():
    best=9; bz=None
    cons=[{'type':'ineq','fun':lambda z: np.array(true_cons(z))}]
    if fc: cons.append({'type':'ineq','fun':fc})
    for t in range(300):
        z0=rng.uniform(0,0.6,8)
        r=minimize(detM,z0,method='SLSQP',bounds=[(0,2)]*8,constraints=cons,options={'maxiter':300})
        if r.success and min(true_cons(r.x))>-1e-8 and (fc is None or fc(r.x)>-1e-8) and r.fun<best: best=r.fun; bz=r.x
    print(name, best, best/3 if best<9 else None, None if bz is None else np.round(bz,3), flush=True)
