import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys; sys.path.insert(0,_os.path.join(_ROOT, 'src')); sys.path.insert(0,'.')
from fractions import Fraction as F
from interval_adm import certify
from cp4.lattice import M_of_z
g=lambda z:z**3-6*z+3
lo,hi=F(5239,10000),F(5241,10000); print('zeta bracketed', g(lo)*g(hi)<0)
B=lambda z:[[x/4 for x in r] for r in M_of_z(z)]
print(certify(B,lo,F(131,250),F(131,250)))
print(certify(B,lo,hi,F(131,250)))
