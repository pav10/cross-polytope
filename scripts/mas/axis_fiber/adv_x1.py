import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
# adversarial soundness test of x1axis_proof case split: sample frames satisfying the six TRUE constraints,
# relabel by dominance, check membership in some encoded polytope (I, II*, or mirror III*).
import sys, random, itertools
sys.path.insert(0,_HERE)
from fractions import Fraction as F
import x1axis_proof as X
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
vecs = {'D4': (0, F(1, 3), F(1, 3), F(-2, 3)), 'D2': (0, F(-2, 3), F(1, 3), F(1, 3)), 'D3': (0, F(1, 3), F(-2, 3), F(1, 3)),
        'A-': (F(-1, 2), F(1, 3), F(1, 3), F(-1, 6)), 'al-': (F(-1, 2), F(2, 3), F(-1, 3), F(1, 6)),
        'be-': (F(-1, 2), F(-1, 3), F(2, 3), F(1, 6))}
systems=[('I','a','a','a')]+[('II',)+t for t in itertools.product('ab',repeat=3)]
SYS=[X.system(t1,t2,t3,c) for c,t1,t2,t3 in systems]
def feas(Xm):
    return all(sum(abs(sum(c[i]*Xm[i][j] for i in range(4))) for j in range(4))>=2 for c in vecs.values())
def inside(z):
    return any(all(X.ev(f,z)>=0 for f in C) for C in SYS)
def zvec(p,q,A,B,C):
    # find dominance coords
    def dom(R,S1,S2): return [k for k in range(3) if R[k]>S1[k]+S2[k]]
    dA,dB,dC=dom(A,B,C),dom(B,A,C),dom(C,A,B)
    if not dA or not dB or not dC: return None
    kA,kB,kC=dA[0],dB[0],dC[0]
    return (p,q,A[kB],A[kC],B[kA],B[kC],C[kA],C[kB])
N=int(sys.argv[2]) if len(sys.argv)>2 else 20000
cnt=fe=bad=deg=0; mindet=None
den=int(sys.argv[3]) if len(sys.argv)>3 else 24
while cnt<N:
    cnt+=1
    # biased: diagonal dominant with random small leaks, random p,q
    p=F(rnd.randint(0,den),den); q=F(rnd.randint(0,den),den)
    if p+q>1: continue
    perm=list(range(3)); rnd.shuffle(perm)
    rows=[]
    for r,s in enumerate([2-p,2-q,F(2)]):
        w=[F(rnd.randint(0,den)) for _ in range(3)]
        w[perm[r]]+= F(rnd.randint(0,8*den))
        if sum(w)==0: w[0]=F(1)
        t=sum(w); rows.append([s*x/t for x in w])
    A,B,C=rows
    Xm=[[F(2),0,0,0],[p]+A,[q]+B,[F(0)]+C]
    if not feas(Xm): continue
    fe+=1
    from cp4.exact import det as edet
    dM=abs(edet([A,B,C]))
    mindet=dM if mindet is None else min(mindet,dM)
    z=zvec(p,q,A,B,C)
    if z is None: deg+=1; continue
    zm=zvec(q,p,B,A,C)  # mirror: swap A<->B, p<->q
    if not (inside(z) or inside(zm)):
        bad+=1; print('NOT COVERED',p,q,A,B,C,float(dM)); 
print('samples',cnt,'feasible',fe,'degenerate-dom',deg,'uncovered',bad,'min|detM|',mindet and float(mindet))
