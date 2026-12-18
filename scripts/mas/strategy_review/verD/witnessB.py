import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
# Pilot of "exact cells as witnesses" at the B1 level: rational lattices W in cofaces of zeta's cell (contact set T, a Stage-A set of
# stratum 11) are walked through the real B1 branching code (supporting + ball + pre-filter), as gate G6s does for zeta itself.
import sys, os, json, itertools, random, time, importlib.util
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
import numpy as np, sympy as sp
from scipy.optimize import linprog
from cp4 import faces as FC
from cp4.exact import solve_affine
from cp4.lattice import exact_short_vectors
from cp4.strata import stabilizer
from cp4.contacts import canon_set
root=_REPO
d=json.load(open(root+'data/zeta.json')); strata=json.load(open(root+'data/strata.json'))
st=strata[11]; p=4; stab=stabilizer([tuple(r) for r in st['residues']],p)
A=json.load(open(root+'results/stageA_11.json')); ids={tuple(tuple(c) for c in S):i for i,S in enumerate(A['contact_sets'])}
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]; SG=[tuple(s) for s in d['facet_signs_at_z_131_250']]
Fm=[[F(x) for x in r] for r in d['maxdet_frame_basis_coords']]
Fi=sp.Matrix(d['maxdet_frame_basis_coords']).inv()
num=[tuple(int(x) for x in (sp.Matrix([q])*Fi*p)) for q in S]
pm=(3,0,1,2); sg=(1,1,1,1)
can=[tuple(sg[k]*n[pm[k]] for k in range(4)) for n in num]
frame_idx=[S.index(tuple(r)) for r in d['maxdet_frame_basis_coords']]
z0=F(131,250)
def Mz(z): return [[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]]
B0=[[F(x)/4 for x in r] for r in Mz(z0)]
Nq=[[q[r]*s[j] for r in range(4) for j in range(4)] for q,s in zip(S,SG)]
Nf=np.array(Nq,float)
def witness(T):
    J=[q for q in range(15) if q not in T]
    c=np.r_[np.zeros(16),-1]
    res=linprog(c,A_ub=np.c_[-Nf[J],np.ones(len(J))],b_ub=np.zeros(len(J)),A_eq=np.c_[Nf[T],np.zeros(len(T))],b_eq=np.zeros(len(T)),bounds=[(-1,1)]*16+[(None,1)],method='highs')
    if -res.fun<1e-7: return None
    # exact: project the float E onto ker N_T with rational arithmetic
    K=sp.Matrix([Nq[t] for t in T]).nullspace()
    Kf=np.array([[float(x) for x in k] for k in K]).T
    a=np.linalg.lstsq(Kf,res.x[:16],rcond=None)[0]
    ar=[sp.Rational(F(float(x)).limit_denominator(200)) for x in a]
    E=sum((ar[i]*K[i] for i in range(len(K))),sp.zeros(16,1))
    E=[F(int(x.p),int(x.q)) for x in E]
    assert all(sum(Nq[t][k]*E[k] for k in range(16))==0 for t in T)
    assert all(sum(Nq[j][k]*E[k] for k in range(16))>0 for j in J)
    for eps in (F(1,40),F(1,100),F(1,400),F(1,2000)):
        W=[[B0[i][j]+eps*E[4*i+j] for j in range(4)] for i in range(4)]
        sv=exact_short_vectors(W,2,cap=40)
        mins=sorted(q if next(x for x in q if x)>0 else tuple(-x for x in q) for q,n in sv)
        if all(n==2 for _,n in sv) and mins==sorted(S[t] for t in T): return W,eps
    return None
def sign(t): return (t>0)-(t<0)
ID=[((0,1,2,3),(1,1,1,1))]
def walk(Scan,X,ball=True,prefilter=True):
    order=FC._frame_order(Scan,p)
    C=[tuple(F(x,p) for x in Scan[i]) for i in order]
    stats={'lp_dead':0,'prefilter_dead':0}
    extra=FC.ball_rows(C) if ball else None
    colf=FC._column_filter(C,stats) if prefilter else None
    vec=lambda c:[sum(c[i]*X[i][j] for i in range(4)) for j in range(4)]
    bad=[(c,sum(abs(t) for t in vec(c))) for c in C if sum(abs(t) for t in vec(c))!=2]
    if bad: return "NORMFAIL",[(tuple(str(x) for x in c),str(n)) for c,n in bad]
    eqs,stt,no,signs,rhos=[],[],[],{},{}
    for ci,c in enumerate(C):
        v=vec(c)
        if ci<4:
            res=FC._children(C,ID,eqs,stt,signs,False,FC.SIGNVECS,stats,colf,extra=extra)
            if res is None or res[0]!=ci: return 'FAIL frame order/dead',ci
            want=tuple(sign(t) for t in v)
            kid=next((k for k in res[1] if k[0]==want),None)
            if kid is None: return 'FAIL frame row',ci
            eqs,stt=kid[2],kid[3]
        else:
            rho,kids=FC._children_supporting(C,ci,eqs,stt,no,signs,rhos,stats,colf,extra)
            if rho is None: return 'FAIL dead node',ci
            want=tuple(sign(t) or rho[j] for j,t in enumerate(v))
            kid=next((k for k in kids if k[0]==want),None)
            if kid is None: return 'FAIL contact',ci
            eqs,stt,no=kid[2],kid[3],kid[4]; rhos[ci]=rho
        signs[ci]=want
    sol=solve_affine([r for r,_ in eqs],[b for _,b in eqs])
    if sol is None: return 'FAIL leaf system',None
    return 'ok',len(sol[1])
# enumerate cofaces containing the frame; one witness per distinct Stage-A set
L=(sp.Matrix(Nq).T).nullspace(); G=[(L[0][i],L[1][i]) for i in range(15)]
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
masks=[m for m in range(1<<15) if all(not (m>>i&1) for i in frame_idx) and 15-bin(m).count('1')>=10]
random.shuffle(masks)
seen=set(); t0=time.time(); n_ok=0; n_fail=0; lim=float(sys.argv[2]) if len(sys.argv)>2 else 400
for m in masks:
    if time.time()-t0>lim: break
    T=[q for q in range(15) if not m>>q&1]
    key=canon_set([can[i] for i in T],stab,p)
    if key in seen: continue
    w=witness(T)
    if w is None: continue
    seen.add(key)
    assert key in ids, 'witness contact set missing from Stage A!'
    W,eps=w
    X0=[[sum(Fm[i][k]*W[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    X=[[sg[k]*x for x in X0[pm[k]]] for k in range(4)]
    r=walk([can[i] for i in T],X)
    n_ok+=r[0]=='ok'; n_fail+=r[0]!='ok'
    print('set',ids[key],'|T|',len(T),'eps',eps,'->',r,'t=%.0fs'%(time.time()-t0),flush=True)
print('witness walks: ok',n_ok,'fail',n_fail,'distinct sets',len(seen))
