"""Verifier's own exact checker for the stratum-8 leaf certificates.  No import from the repo or from the front
(only the pickled leaves are read).  Own case list (ordered as the front's enumeration so the files match),
own Gamma_8 membership (c in (1/2)Z^4, 2c1=2c2 mod 2, 2c3=2c4 mod 2), own X, own det (Gauss, Fractions)."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, pickle, itertools, json
from fractions import Fraction as Fr
import numpy as np
TH=Fr(81,25)
# vectors of Gamma_8 with 0<norm<=2 except +-e_i, one per +-pair
V=set()
for z in itertools.product(range(-4,5),repeat=4):
    if (z[0]-z[1])%2 or (z[2]-z[3])%2: continue
    c=tuple(Fr(t,2) for t in z); n=sum(abs(t) for t in c)
    if 0<n<=2 and sorted(map(abs,c))!=[0,0,0,1]: V.add(max(c,tuple(-t for t in c)))
V=sorted(V,key=lambda c:(sum(abs(t) for t in c),c)); assert len(V)==52
def cases():
    out=[]
    for A in [(0,),(0,1)]:
        B=tuple(k for k in range(4) if k not in A)
        for m in (1,2,3):
            for A2 in itertools.combinations(range(4),m):
                B2=tuple(k for k in range(4) if k not in A2)
                fre=[k for k in range(4) if k not in (A2[0],B2[0])]
                for sg in itertools.product([1,-1],repeat=2):
                    s={A2[0]:1,B2[0]:1,fre[0]:sg[0],fre[1]:sg[1]}
                    out.append([(A,(1,)*len(A)),(B,(1,)*len(B)),(A2,tuple(s[k] for k in A2)),(B2,tuple(s[k] for k in B2))])
    return out
CASES=cases(); assert len(CASES)==112
def setup(rows):
    # X = X0 + sum_j v_j XJ[j]; entries small integers
    X0=[[0]*4 for _ in range(4)]; XJ=[]; simplex=[]
    for r,(T,s) in enumerate(rows):
        assert len(T)==len(s)>=1 and all(abs(x)==1 for x in s)
        X0[r][T[-1]]=2*s[-1]; blk=[]
        for i in range(len(T)-1):
            M=[[0]*4 for _ in range(4)]; M[r][T[i]]=s[i]; M[r][T[-1]]=-s[-1]; blk.append(len(XJ)); XJ.append(M)
        if blk: simplex.append(blk)
    return X0,XJ,simplex
def Xat(X0,XJ,v):
    return [[X0[i][k]+sum(v[j]*XJ[j][i][k] for j in range(len(XJ)) if XJ[j][i][k]) for k in range(4)] for i in range(4)]
def det(M):
    M=[list(r) for r in M]; d=Fr(1)
    for i in range(4):
        pv=next((r for r in range(i,4) if M[r][i]!=0),None)
        if pv is None: return Fr(0)
        if pv!=i: M[i],M[pv]=M[pv],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,4):
            if M[r][i]!=0:
                f=M[r][i]/M[i][i]; M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
def lin(X0,XJ,c):
    nv=len(XJ)
    cst=[sum(c[i]*X0[i][k] for i in range(4)) for k in range(4)]
    co=[[sum(c[i]*XJ[j][i][k] for i in range(4)) for j in range(nv)] for k in range(4)]
    return cst,co
def rng(cst,co,lo,hi):
    a=b=cst
    for x,l,h in zip(co,lo,hi):
        if x>0: a+=x*l; b+=x*h
        elif x<0: a+=x*h; b+=x*l
    return a,b
def boxmin(comb,lo,hi): return sum((a*l if a>0 else a*h) for a,l,h in zip(comb,lo,hi))
rat=lambda z: Fr(max(0.,float(z))).limit_denominator(10**9)
def check(ctx,lo,hi,cert):
    X0,XJ,simplex,LIN=ctx; nv=len(XJ)
    assert all(0<=l<h<=2 for l,h in zip(lo,hi))
    verts=[[lo[j] if e[j]==0 else hi[j] for j in range(nv)] for e in itertools.product([0,1],repeat=nv)]
    if cert[0]=='vdet':
        D=[det(Xat(X0,XJ,v)) for v in verts]; return min(D)>TH or max(D)<-TH
    if cert[0]=='vinf':
        for idx in [cert[1]]+list(range(52)):
            cst,co=LIN[idx]; tot=Fr(0)
            for k in range(4):
                a,b=rng(cst[k],co[k],lo,hi); tot+=max(abs(a),abs(b))
            if tot<2: return True
        return False
    A=[]
    for blk in simplex: A.append(([Fr(1) if j in blk else Fr(0) for j in range(nv)],Fr(2)))   # sum v <= 2
    for idx in range(52):
        cst,co=LIN[idx]; row=[Fr(0)]*nv; const=Fr(0)
        for k in range(4):
            a,b=rng(cst[k],co[k],lo,hi)
            if a>=0: row=[x+y for x,y in zip(row,co[k])]; const+=cst[k]
            elif b<=0: row=[x-y for x,y in zip(row,co[k])]; const-=cst[k]
            else: const+=max(-a,b)
        A.append(([-x for x in row],const-2))      # -row.v <= const-2
    def combine(start,yf):
        y=[rat(z) for z in yf[:len(A)]]; comb=list(start); rhs=Fr(0)
        assert all(t>=0 for t in y)
        for (r,q),yt in zip(A,y):
            if yt: comb=[a+yt*b for a,b in zip(comb,r)]; rhs+=yt*q
        return boxmin(comb,lo,hi)-rhs
    if cert[0]=='lpinf': return combine([Fr(0)]*nv,cert[1])>0
    assert cert[0]=='lpdet'
    sg=int(cert[1]); assert sg in (1,-1)
    g=[Fr(float(z)).limit_denominator(10**6) for z in cert[2]]
    c0=[(l+h)/2 for l,h in zip(lo,hi)]; f0=det(Xat(X0,XJ,c0))
    R=max(abs(det(Xat(X0,XJ,v))-f0-sum(gj*(vj-cj) for gj,vj,cj in zip(g,v,c0))) for v in verts)
    return sg*(f0-sum(gj*cj for gj,cj in zip(g,c0)))+combine([sg*gj for gj in g],cert[3])-R>TH
def cover_ok(L,nv):
    lo=np.array([[float(x) for x in l] for l,_,_ in L]); hi=np.array([[float(x) for x in h] for _,h,_ in L])
    # dyadic with small denominators => floats exact
    for l,h,_ in L:
        for x in list(l)+list(h):
            d=Fr(x).denominator; assert d&(d-1)==0 and d<=2**40
    if not ((lo>=0).all() and (hi<=2).all() and (lo<hi).all()): return False
    vol=sum(np.prod([Fr(h)-Fr(l) for l,h in zip(a,b)]) if False else __import__('math').prod([Fr(h)-Fr(l) for l,h in zip(a,b)]) for a,b,_ in L)
    if vol!=Fr(2)**nv: return False
    n=len(L)
    for i in range(0,n,256):   # pairwise interior-disjointness
        ov=(np.maximum(lo[i:i+256,None,:],lo[None,:,:])<np.minimum(hi[i:i+256,None,:],hi[None,:,:])).all(2)
        ov[np.arange(ov.shape[0]),np.arange(i,i+ov.shape[0])]=False
        if ov.any(): return False
    return True
if __name__=='__main__':
    lo_c,hi_c=int(sys.argv[1]),int(sys.argv[2]); D=_os.path.join(_REPO, 'scripts/mas/strategy_review/frontA/s8cert/')
    tot=fail=cov=0; kinds={}
    for ci in range(lo_c,hi_c):
        rows=CASES[ci]; X0,XJ,simplex=setup(rows); assert len(XJ)==4
        LIN=[lin(X0,XJ,c) for c in V]; ctx=(X0,XJ,simplex,LIN)
        L=pickle.load(open(D+f'case_{ci}.pkl','rb'))
        c=cover_ok(L,4); cov+=c
        bad=0
        for lo,hi,ce in L:
            kinds[ce[0]]=kinds.get(ce[0],0)+1
            if not check(ctx,[Fr(x) for x in lo],[Fr(x) for x in hi],ce): bad+=1
        tot+=len(L); fail+=bad
        print('case',ci,'leaves',len(L),'fail',bad,'cover',c,flush=True)
    print('TOTAL cases',hi_c-lo_c,'leaves',tot,'failures',fail,'cover ok',cov,kinds,flush=True)
