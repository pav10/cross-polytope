import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys
from fractions import Fraction as F
sys.path.insert(0,'.'); sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from frames_strata import occupancy
from cp4.exact import vecmat
X14=[['-37/200','-63/200','-63/200','-237/200'],['13/100','-263/200','111/200','0'],['389/200','-11/200','0','0'],['89/200','-11/200','-137/100','13/100']]
X14=[[F(v) for v in r] for r in X14]
B14=[[F(1,5),F(1,5),F(2,5),F(2,5)],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
print('stratum-14 lattice (x15=13/100):',occupancy([vecmat(b,X14) for b in B14]))
t=F(313,1000); X9=[[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
B9=[[F(1),0,0,0],[0,F(1),0,0],[0,0,F(1,2),F(1,2)],[F(1,2),F(1,2),0,F(1,2)]]
print('stratum-9 lattice (t=313/1000):',occupancy([vecmat(b,X9) for b in B9]))
t=F(1,3); X9=[[-t,-(1-t),0,1],[1,0,1-t,t],[1-t,0,-(1+t),0],[0,-(1+t),0,-(1-t)]]
print('68/81 lattice (t=1/3):',occupancy([vecmat(b,X9) for b in B9]))
