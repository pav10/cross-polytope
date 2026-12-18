import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import json, sys
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from fractions import Fraction as F
from cp4.lattice import exact_short_vectors, coeff_bounds
from cp4.exact import det
d=json.load(open(_os.path.join(_HERE, 'hd_best5_exact.json')))
Y=[[F(x,d['denominator']) for x in r] for r in d['numerators']]
print('bounds', coeff_bounds(Y,F(2)))
sv=exact_short_vectors(Y,2,cap=20)
print("count <=2", len(sv), [n for _,n in sv if n<2])
D=abs(det(Y)); print(D, float(D))
