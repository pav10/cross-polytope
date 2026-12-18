"""Independent exact re-check of stratum-15 certificates (adversarial track). Own X(v), own det, own relaxation,
own Gamma membership (from data/strata.json id 15 relabelled (3,1,2,4)->(1,2,3,4)), own cover replay + volume."""
import sys, pickle, random, itertools, json, time
from fractions import Fraction as Fr
import os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
MAS=''  # certificates are read from the current directory
F=Fr
# --- Gamma from strata.json, relabelled
d=json.load(open(os.path.join(HERE, '..', '..', 'data', 'strata.json'))); g=[e for e in d if e['id']==15][0]
res=[tuple(F(r[i],6) for i in (2,0,1,3)) for r in g['residues']]   # new coord k = old coord perm[k]
def inG(c): return any(all((F(ci)-ri).denominator==1 for ci,ri in zip(c,r)) for r in res)
def _det(M):
    M=[list(r) for r in M]; n=len(M); s=F(1); D=F(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; s=-s
        D*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return s*D
# --- cases: X(v) explicit; base inequalities (row, rhs) meaning row.v <= rhs; constraint vectors; root box
def core(s):
    def X(v):
        t,a1,a2,a3,b1,b2,b3,p3=v
        return [[2-s*t,t,0,0],[a1,a2,a3,2-a1-a2-a3],[b1,b2,b3,2-b1-b2-b3],[0,0,p3,2-p3]]
    base={'s0':([0,1,1,1,0,0,0,0],2),'s1':([0,0,0,0,1,1,1,0],2),'s2':([0,1,1,0,-1,-1,0,0],0)}
    from named15 import NAMED
    CV=[tuple(F(x) for x in c) for c in NAMED.values()]
    lo=[F(0)]*8; hi=[F(z) for z in (1,2,2,2,2,2,2,1)]
    if s==-1: lo[0],hi[0]=F(-1),F(0)
    return X,base,CV,lo,hi
def axis(case,pat):
    from core15_lib import vectors
    CV=[c for c in vectors(F(2)) if not (c[0]==0 and abs(sum(c[1:]))>=1)]
    base=[]
    if case=='x1':
        def X(v):
            a1,a2,a3,b1,b2,b3,p2,p3=v
            return [[2,0,0,0],[a1,a2,a3,2-a1-a2-a3],[b1,b2,b3,2-b1-b2-b3],[0,p2,p3,2-p2-p3]]
        base=[([1,1,1,0,0,0,0,0],2),([0,0,0,1,1,1,0,0],2),([0,0,0,0,0,0,1,1],2),([0,0,0,0,0,0,-1,1],0),
              ([0,0,0,0,0,0,-1,-2],-2),([1,0,0,-1,0,0,0,0],0)]
    else:
        sg=(1,1,1) if pat==0 else (1,1,-1)
        def X(v):
            u1,u2,a1,a2,a3,b1,b2,b3=v
            return [[sg[0]*u1,sg[1]*u2,sg[2]*(2-u1-u2),0],[a1,a2,a3,2-a1-a2-a3],[b1,b2,b3,2-b1-b2-b3],[0,0,0,2]]
        base=[([1,1,0,0,0,0,0,0],2),([-1,1,0,0,0,0,0,0],0)]
        if pat==0: base.append(([-1,-2,0,0,0,0,0,0],-2))
        base+= [([0,0,1,1,1,0,0,0],2),([0,0,0,0,0,1,1,1],2),([0,0,1,0,0,-1,0,0],0)]
    lo=[F(0)]*8; hi=[F(2)]*8
    return X,base,CV,lo,hi
def affine_coeffs(X):
    """X(v) entries affine: return (const[i][k], coef[i][k][j]) by evaluation (exact)."""
    z=[F(0)]*8; X0=X(z); C=[[[None]*8 for k in range(4)] for i in range(4)]
    for j in range(8):
        e=[F(0)]*8; e[j]=F(1); Xj=X(e)
        for i in range(4):
            for k in range(4): C[i][k][j]=F(Xj[i][k])-F(X0[i][k])
    # affinity check at a random point
    r=[F(random.randint(-9,9),random.randint(1,9)) for _ in range(8)]; Xr=X(r)
    assert all(F(Xr[i][k])==F(X0[i][k])+sum(C[i][k][j]*r[j] for j in range(8)) for i in range(4) for k in range(4))
    return [[F(x) for x in row] for row in X0],C
det=_det
def setup(X,CV):
    X0,C=affine_coeffs(X)
    L=[]   # per c: list over k of (const, coef[8])
    for c in CV:
        L.append([(sum(c[i]*X0[i][k] for i in range(4)), [sum(c[i]*C[i][k][j] for i in range(4)) for j in range(8)]) for k in range(4)])
    return L
def rng(l0,co,lo,hi):
    return (l0+sum(min(a*l,a*h) for a,l,h in zip(co,lo,hi)), l0+sum(max(a*l,a*h) for a,l,h in zip(co,lo,hi)))
def rows(L,lo,hi):
    out=[]  # (row, rhs) meaning row.v <= rhs, valid for admissible v in box
    for Lc in L:
        row=[F(0)]*8; const=F(0)
        for l0,co in Lc:
            a,b=rng(l0,co,lo,hi)
            if a>=0: row=[r+x for r,x in zip(row,co)]; const+=l0
            elif b<=0: row=[r-x for r,x in zip(row,co)]; const-=l0
            else: const+=max(-a,b)
        # sum ... >= 2  <=>  -row.v <= const-2
        out.append(([-r for r in row], const-2))
    return out
def boxmin(comb,lo,hi): return sum(min(z*l,z*h) for z,l,h in zip(comb,lo,hi))
FS=[1]
def check(X,L,base_rows,lo,hi,cert,TH,ymap):
    k=cert[0]
    det=lambda M: FS[0]*_det(M)
    verts=[[lo[j] if e[j]==0 else hi[j] for j in range(8)] for e in itertools.product((0,1),repeat=8)]
    if k=='vdet':
        D=[det([[F(x) for x in r] for r in X(v)]) for v in verts]; return min(D)>TH or max(D)<-TH
    if k=='vinf':
        tot=sum(max(abs(a),abs(b)) for a,b in (rng(l0,co,lo,hi) for l0,co in L[cert[1]])); return tot<2
    allrows=base_rows+rows(L,lo,hi)
    y=ymap(cert)
    rat=lambda z: F(max(0.,float(z))).limit_denominator(10**9)
    comb=[F(0)]*8; rhs=F(0)
    if k=='lpdet':
        sg=cert[1]; gv=[F(float(z)).limit_denominator(10**6) for z in cert[2]]; comb=[sg*x for x in gv]
    for idx,yt in y:
        yt=rat(yt)
        if yt==0: continue
        r,q=allrows[idx]; comb=[a+yt*b for a,b in zip(comb,r)]; rhs+=yt*q
    m=boxmin(comb,lo,hi)-rhs
    if k=='lpinf': return m>0
    c=[(l+h)/2 for l,h in zip(lo,hi)]; fc=det([[F(x) for x in r] for r in X(c)])
    R=max(abs(det([[F(x) for x in r] for r in X(v)])-fc-sum(gj*(vj-cj) for gj,vj,cj in zip(gv,v,c))) for v in verts)
    return sg*(fc-sum(gj*cj for gj,cj in zip(gv,c)))+m-R>TH
def cover(leaves,lo0,hi0):
    keys={}
    for lo,hi,_ in leaves: keys[tuple(lo)+tuple(hi)]=1
    if len(keys)!=len(leaves): return 'dup'
    vol=lambda lo,hi: eval('*'.join(['1']+[f'({h-l})' for l,h in zip(lo,hi)])) if False else __import__('math').prod([h-l for l,h in zip(lo,hi)])
    V=sum(vol(lo,hi) for lo,hi,_ in leaves)
    inside=all(all(l0<=l<h<=h0 for l,h,l0,h0 in zip(lo,hi,lo0,hi0)) for lo,hi,_ in leaves)
    # independent replay: split widest normalised side, first index on tie
    sc=[h-l for l,h in zip(lo0,hi0)]; st=[(lo0,hi0)]; used=0; n=0
    while st:
        lo,hi=st.pop(); n+=1
        if tuple(lo)+tuple(hi) in keys: used+=1; continue
        w=[(h-l)/s for l,h,s in zip(lo,hi,sc)]; j=w.index(max(w))
        if w[j]<F(1,10**5): return 'deep'
        m=(lo[j]+hi[j])/2; st.append((lo,hi[:j]+[m]+hi[j+1:])); st.append((lo[:j]+[m]+lo[j+1:],hi))
    return dict(vol_ok=(V==vol(lo0,hi0)),inside=inside,used=used,n=len(leaves))
if __name__=='__main__':
    which=sys.argv[1]; nsamp=int(sys.argv[2]); seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
    random.seed(seed); TH=F(486,100)
    if which in ('core1','core-1'):
        FS[0]=-1  # their core certificates are for f=-det (wedge order); |f|=|det|
        s=1 if which=='core1' else -1; X,base,CV,lo0,hi0=core(s); fn=MAS+f'cert15_{s}.pkl'
        tagidx={'s0':0,'s1':1,'s2':2}
        def ymap(cert):
            y=cert[1] if cert[0]=='lpinf' else cert[3]
            return [((tagidx[t] if isinstance(t,str) else 3+int(t)),v) for t,v in y.items()]
        base_rows=[(list(map(F,r)),F(q)) for r,q in base.values()]
    else:
        case,pat={'x1':('x1',0),'x40':('x4',0),'x41':('x4',1)}[which]; X,base,CV,lo0,hi0=axis(case,pat)
        fn=MAS+f'cert15{case}_{pat}.pkl'
        base_rows=[(list(map(F,r)),F(q)) for r,q in base]
        def ymap(cert):
            y=cert[1] if cert[0]=='lpinf' else cert[3]; return list(enumerate(list(y)[:len(base_rows)+len(CV)]))
    assert all(inG(c) and any(c) for c in CV), 'vector not in Gamma'
    print(which,'vectors',len(CV),'all in Gamma; norms<=',max(sum(abs(x) for x in c) for c in CV),flush=True)
    L=setup(X,CV)
    leaves=pickle.load(open(fn,'rb')); print('leaves',len(leaves),flush=True)
    t0=time.time()
    if nsamp==0:
        print('COVER',cover(leaves,lo0,hi0),f'{time.time()-t0:.0f}s',flush=True); sys.exit()
    idx=random.sample(range(len(leaves)),min(nsamp,len(leaves))) if nsamp>0 else range(seed,len(leaves),-nsamp)
    bad=[];cnt={}
    for n,i in enumerate(idx):
        lo,hi,ce=leaves[i]; cnt[ce[0]]=cnt.get(ce[0],0)+1
        if not check(X,L,base_rows,lo,hi,ce,TH,ymap): bad.append(i)
        if nsamp>0 and time.time()-t0>540: print("time cap at",n); break
    print('SAMPLE',which,cnt,'failed',len(bad),bad[:10],f'{time.time()-t0:.0f}s',flush=True)
