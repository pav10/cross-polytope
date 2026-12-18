import sys; sys.path.insert(0,'..')
from fractions import Fraction as F
from milpsub import NAMED
x=[0,-2,0,0]; a=[0,0,0,2]; b=[F(3,4)]*2+[F(1,4)]*2; p=[0,0,2,0]
X=[x,a,b,p]
for k,c in NAMED.items():
    v=[sum(F(c[i])*X[i][j] for i in range(4)) for j in range(4)]; print(k, sum(abs(t) for t in v))
print('A+B',a[2]+a[3]+b[2]+b[3])
