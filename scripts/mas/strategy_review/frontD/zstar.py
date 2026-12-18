import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, itertools, numpy as np
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
from cp4.exact import det, inv, vecmat, rank, nullspace
from scipy.optimize import linprog
d=json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]
SG=[tuple(s) for s in d['facet_signs_at_z_131_250']]
U=d['U']; V=d['V']
def M(z): return [[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]]
M0=M(F(0)); M1=[[M(F(1))[i][j]-M0[i][j] for j in range(4)] for i in range(4)]
# (b) star of zeta: N = 15x16 matrix of rows q^T sigma_q ; faces of cone {N E >= 0}
N=[[F(q[r]*s[j]) for r in range(4) for j in range(4)] for q,s in zip(S,SG)]
print('rank N =',rank(N))
# left kernel L (dependencies), dim 2
NT=[[N[i][k] for i in range(15)] for k in range(16)]
L=nullspace(NT)
print('dependency space dim',len(L))
G=[(L[0][i],L[1][i]) for i in range(15)]   # Gale vectors
print('Gale vectors:',[(str(a),str(b)) for a,b in G])
def positive_set(J):
    # J feasible (exists E: N_T E=0, N_J E>0) iff no a!=0 with g_q.a>=0 for all q in J and not all zero
    gs=[G[q] for q in J if G[q]!=(0,0)]
    if not gs: return True
    # candidate a: perpendiculars to each g (both signs) and each g itself / generic directions between
    cands=[]
    for (x,y) in gs:
        cands += [(-y,x),(y,-x),(x,y),(-x,-y)]
    # also bisector-type directions: sums of pairs of perpendiculars
    perps=[(-y,x) for x,y in gs]+[(y,-x) for x,y in gs]
    for a in perps:
        for b in perps: cands.append((a[0]+b[0],a[1]+b[1]))
    for a in cands:
        if a==(0,0): continue
        vals=[g[0]*a[0]+g[1]*a[1] for g in gs]
        if all(v>=0 for v in vals) and any(v>0 for v in vals): return False
    return True
from collections import Counter
fv=Counter(); zero_g=[q for q in range(15) if G[q]==(0,0)]
print('contacts with zero Gale vector (in no dependency):',len(zero_g))
def rk2(vs):
    vs=[v for v in vs if v!=(0,0)]
    if not vs: return 0
    a=vs[0]
    return 2 if any(a[0]*b[1]-a[1]*b[0]!=0 for b in vs) else 1
for mask in range(1<<15):
    J=[q for q in range(15) if mask>>q&1]
    if positive_set(J):
        T=15-len(J)
        rkT=T-2+rk2([G[q] for q in J])
        fv[16-rkT]+=1
print('cells in the star of zeta by dimension (16 - rank of tight set):',dict(sorted(fv.items())),'total',sum(fv.values()))
print('  of which dim<=6:',sum(v for k,v in fv.items() if k<=6))
# cross-check a few by LP
import random
random.seed(1); Nf=np.array(N,float); bad=0
for _ in range(300):
    mask=random.randrange(1<<15); J=[q for q in range(15) if mask>>q&1]; T=[q for q in range(15) if not mask>>q&1]
    if not J: continue
    # maximise t s.t. N_J E >= t, N_T E = 0, |E|<=1, t<=1
    c=np.r_[np.zeros(16),-1]
    res=linprog(c,A_ub=np.c_[-Nf[J],np.ones(len(J))],b_ub=np.zeros(len(J)),A_eq=np.c_[Nf[T],np.zeros(len(T))] if T else None,b_eq=np.zeros(len(T)) if T else None,bounds=[(-1,1)]*16+[(None,1)],method='highs')
    if (-res.fun>1e-9)!=positive_set(J): bad+=1
print('LP cross-check mismatches (300 random subsets):',bad)
# (c) admissibility throughout the tetrahedron [Num]: min over P of ||q Y||_1 for non-contacts in a box
z=json.load(open('zcell.json')); ineq=[[F(x) for x in a] for a in z['ineq']]
Sset=set(S)|set(tuple(-x for x in q) for q in S)
A_ub=np.array([[-float(a[1]),-float(a[2]),-float(a[3])] for a in ineq]); b_ub=np.array([float(a[0]) for a in ineq])
mats=[np.array(m,float) for m in (M0,M1,U,V)]
worst=(9,None); cnt=0
for q in itertools.product(range(-3,4),repeat=4):
    if not any(q) or q in Sset: continue
    if q<tuple(-x for x in q): continue
    qa=np.array(q,float)
    v=[qa@m/4 for m in mats]   # v0 + z v1 + u v2 + v v3
    # min sum t_j s.t. t_j >= +-(v0_j + ...), p in P
    c=np.r_[0,0,0,1,1,1,1]
    Au=[];bu=[]
    for j in range(4):
        for sg in (1,-1):
            row=np.zeros(7); row[0]=sg*v[1][j]; row[1]=sg*v[2][j]; row[2]=sg*v[3][j]; row[3+j]=-1
            Au.append(row); bu.append(-sg*v[0][j])
    Au=np.vstack([np.array(Au),np.c_[A_ub,np.zeros((len(A_ub),4))]]); bu=np.r_[bu,b_ub]
    res=linprog(c,A_ub=Au,b_ub=bu,bounds=[(None,None)]*3+[(0,None)]*4,method='highs'); cnt+=1
    if res.fun<worst[0]: worst=(res.fun,q,res.x[:3])
print('non-contact q in [-3,3]^4 checked:',cnt,'; smallest min-norm over the tetrahedron:',worst)
