import numpy as np, pickle, sys
from fractions import Fraction as Fr
from genbb import gamma_vectors, build
from s8 import CASES, CVF, TH
rng=np.random.default_rng(5)
Cf=np.array([[float(t) for t in c] for c in CVF])
# (a) random falsification: any point of any case domain satisfying all 52 constraints with |det|<=3.24 ?
worst=9; nfe=0
for ci,rows in enumerate(CASES):
    P,C=build(rows,CVF,TH)
    V=rng.uniform(0,2,size=(40000,P.nv))
    # respect simplex constraints
    ok=(V@P.A0.T<=P.b0+1e-12).all(1); V=V[ok]
    X=P.X(V); n=np.abs(np.einsum('ci,nik->nck',Cf,X)).sum(2).min(1); feas=n>=2-1e-12
    if feas.any():
        d=np.abs(np.linalg.det(X[feas])); worst=min(worst,d.min()); nfe+=feas.sum()
print('random feasible points',nfe,'min |det| among them',worst,'(TH 3.24, known min 4*68/81=%.6f)'%(4*68/81))
# (b) the 68/81 frame found by descent: normalise and locate
X=np.load('d8_2/hsX_8_2_21.npy'); print(np.round(X,6), abs(np.linalg.det(X))/4)
