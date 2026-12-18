import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, random
sys.path.insert(0,_HERE); sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from fractions import Fraction as F
from adv_x1 import feas, zvec, inside
from cp4.exact import det as edet
rnd=random.Random(int(sys.argv[1])); den=60
def norm(w,s):
    t=sum(w); return [s*x/t for x in w]
tot=bad=0; best=None
for rest in range(int(sys.argv[2])):
    while True:
        p=F(rnd.randint(0,den),den); q=F(rnd.randint(0,den-int(p*den)),den)
        perm=[0,1,2]; rnd.shuffle(perm)
        W=[]
        for r in range(3):
            w=[F(rnd.randint(0,10)) for _ in range(3)]; w[perm[r]]+=rnd.randint(20,80); W.append(w)
        A,B,C=norm(W[0],2-p),norm(W[1],2-q),norm(W[2],F(2))
        if feas([[2,0,0,0],[p]+A,[q]+B,[0]+C]): break
    cur=abs(edet([A,B,C]))
    for it in range(1500):
        p2=min(max(p+F(rnd.randint(-2,2),den),F(0)),F(1)); q2=min(max(q+F(rnd.randint(-2,2),den),F(0)),F(1))
        W2=[[max(F(0),x+F(rnd.randint(-2,2),3)) for x in w] for w in W]
        if any(sum(w)==0 for w in W2): continue
        A2,B2,C2=norm(W2[0],2-p2),norm(W2[1],2-q2),norm(W2[2],F(2))
        Xm=[[2,0,0,0],[p2]+A2,[q2]+B2,[0]+C2]
        if not feas(Xm): continue
        d=abs(edet([A2,B2,C2])); tot+=1
        z=zvec(p2,q2,A2,B2,C2)
        if z is None:
            if not (p2==1 and q2==0) and not (q2==1 and p2==0): bad+=1; print('DOMEMPTY',p2,q2,A2,B2,C2)
        elif not(inside(z) or inside(zvec(q2,p2,B2,A2,C2))): bad+=1; print('UNCOVERED',p2,q2,[float(x) for x in A2+B2+C2])
        if d<=cur or rnd.random()<0.05: p,q,W,cur=p2,q2,W2,d
        best=d if best is None else min(best,d)
    print('restart',rest,'cur',float(cur),'p,q',float(p),float(q),flush=True)
print('checked',tot,'bad',bad,'best |detM|',float(best))
