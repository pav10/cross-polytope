# negative control: same independent checker with TH raised to 5.3 (> 3264/625) on leaves near the candidate; must fail somewhere
import sys; sys.path.insert(0,'.'); import indep, pickle
from fractions import Fraction as F
X,base,CV,lo0,hi0=indep.core(-1); L=indep.setup(X,CV)
leaves=pickle.load(open(indep.MAS+'cert15_-1.pkl','rb'))
cand=[F(-2,5),F(0),F(1,5),F(9,5),F(3,5),F(1),F(1,5),F(2,5)]
print('cand det',indep.det(X(cand)))
tagidx={'s0':0,'s1':1,'s2':2}
def ymap(cert):
    y=cert[1] if cert[0]=='lpinf' else cert[3]
    return [((tagidx[t] if isinstance(t,str) else 3+int(t)),v) for t,v in y.items()]
br=[(list(map(F,r)),F(q)) for r,q in base.values()]
indep.FS[0]=-1
hit=[i for i,(lo,hi,c) in enumerate(leaves) if all(l<=x<=h for l,x,h in zip(lo,cand,hi))]
print('leaves containing candidate',hit)
for i in hit:
    lo,hi,c=leaves[i]; print(i,c[0],[str(x) for x in lo],[str(x) for x in hi],'TH4.86',indep.check(X,L,br,lo,hi,c,F(486,100),ymap),'TH5.3',indep.check(X,L,br,lo,hi,c,F(53,10),ymap))
