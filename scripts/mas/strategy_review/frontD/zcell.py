import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
# Pilot of a "Voronoi-type neighbour computation" at Lambda_zeta: (a) the closed 3-cell of zeta in the admissible complex,
# (b) the number of cells in the star of zeta (local cone with 15 facet inequalities, rank 13).
import sys, json, itertools, time
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
from cp4.exact import det, inv, vecmat, rank, nullspace
from cp4.lattice import exact_short_vectors, l1
d=json.load(open(_os.path.join(_REPO, 'data/zeta.json')))
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]
SG=[tuple(s) for s in d['facet_signs_at_z_131_250']]
U=d['U']; V=d['V']
def M(z): return [[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]]
M0=M(F(0)); M1=[[M(F(1))[i][j]-M0[i][j] for j in range(4)] for i in range(4)]
def Y4(p):   # 4*Y
    z,u,v=p
    return [[M0[i][j]+z*M1[i][j]+u*U[i][j]+v*V[i][j] for j in range(4)] for i in range(4)]
# (0) check: sigma_q.(q Y4) = 8 identically
for q,s in zip(S,SG):
    for Mat,rhs in ((M0,8),(M1,0),(U,0),(V,0)):
        assert sum(s[j]*vecmat(q,Mat)[j] for j in range(4))==rhs
print('contact equations hold identically on the 3-parameter family')
# (a) sign polytope: s_j * (q Y4(p))_j >= 0
ineq=[]  # (a0,a1,a2,a3): a0 + a1 z + a2 u + a3 v >= 0
for q,s in zip(S,SG):
    for j in range(4):
        a=tuple(F(s[j]*vecmat(q,Mat)[j]) for Mat in (M0,M1,U,V))
        if any(a[1:]): ineq.append(a)
        else: assert a[0]>0
# normalise & dedupe
def norm(a):
    k=next(x for x in a if x!=0); k=abs(k); return tuple(x/k for x in a)
ineq=sorted(set(norm(a) for a in ineq))
print('distinct sign inequalities:',len(ineq))
def solve3(A,b):
    Mx=[list(r) for r in A]
    dd=det(Mx)
    if dd==0: return None
    Ai=inv(Mx); return tuple(sum(Ai[i][j]*b[j] for j in range(3)) for i in range(3))
verts={}
for T in itertools.combinations(range(len(ineq)),3):
    p=solve3([ineq[i][1:] for i in T],[-ineq[i][0] for i in T])
    if p is None: continue
    if all(a[0]+a[1]*p[0]+a[2]*p[1]+a[3]*p[2]>=0 for a in ineq):
        verts.setdefault(p,set()).update(T)
print('sign polytope P: vertices',len(verts))
tightsets=[]
for p,T in sorted(verts.items()):
    tight=[i for i,a in enumerate(ineq) if a[0]+a[1]*p[0]+a[2]*p[1]+a[3]*p[2]==0]
    Y=[[x/4 for x in r] for r in Y4(p)]
    dt=det(Y)
    info=''
    if dt!=0:
        try:
            sv=exact_short_vectors(Y,2,cap=40)
            mn=min(n for _,n in sv)
            info='lambda1=%s pairs_at_min=%d adm=%s'%(mn,sum(1 for _,n in sv if n==mn),mn>=2)
        except ValueError as e: info='box too big'
    print('  p=(z,u,v)=',tuple(str(x) for x in p),'|det|=',abs(dt),float(abs(dt)),'tight',len(tight),info)
facets=[i for i in range(len(ineq)) if sum(1 for p in verts if ineq[i][0]+ineq[i][1]*p[0]+ineq[i][2]*p[1]+ineq[i][3]*p[2]==0)>=3]
print('facets of P:',len(facets))
json.dump({'ineq':[[str(x) for x in a] for a in ineq],'verts':[[str(x) for x in p] for p in verts]},open('zcell.json','w'))
