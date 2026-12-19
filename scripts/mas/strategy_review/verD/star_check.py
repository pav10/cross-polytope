import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, itertools, numpy as np
from fractions import Fraction as F
import sympy as sp
from scipy.optimize import linprog
from collections import Counter
d=json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]; SG=[tuple(s) for s in d['facet_signs_at_z_131_250']]
N=sp.Matrix([[q[r]*s[j] for r in range(4) for j in range(4)] for q,s in zip(S,SG)])
print('rank',N.rank())
Nf=np.array(N.tolist(),float)
# exact rank of submatrices via bitmask cache using left-kernel basis
L=(N.T).nullspace(); G=[(L[0][i],L[1][i]) for i in range(15)]
def rkT(J):
    gs=[G[q] for q in J]
    r=sp.Matrix(gs).rank() if gs else 0
    return (15-len(J))-(2-r)
fv=Counter(); mism=0
import highspy
for mask in range(1<<15):
    J=[q for q in range(15) if mask>>q&1]; T=[q for q in range(15) if not mask>>q&1]
    if not J:
        feas=True
    else:
        c=np.r_[np.zeros(16),-1]
        res=linprog(c,A_ub=np.c_[-Nf[J],np.ones(len(J))],b_ub=np.zeros(len(J)),A_eq=np.c_[Nf[T],np.zeros(len(T))] if T else None,b_eq=np.zeros(len(T)) if T else None,bounds=[(-1,1)]*16+[(None,1)],method='highs')
        feas=-res.fun>1e-7
    if feas: fv[16-rkT(J)]+=1
print(dict(sorted(fv.items())),'total',sum(fv.values()),'dim<=6:',sum(v for k,v in fv.items() if k<=6))
