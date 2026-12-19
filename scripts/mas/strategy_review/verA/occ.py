import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys
sys.path.insert(0,_os.path.join(_REPO, 'scripts/mas/heavy_strata')); sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
from frames_strata import occupancy
from cp4.lattice import M_of_z, B_of_z, is_admissible_exact
from cp4.exact import det
from cp4.strata import EXCLUDED
for z in [F(1,2),F(51,100),F(131,250),F(11,21),F(11,20),F(57,100),F(3,5),F(2,3)]:
    B=B_of_z(z); d=abs(det(B)); adm=is_admissible_exact(B)
    lam,n,occ=occupancy(M_of_z(z))
    sids=sorted({k[1] for k in occ})
    print('z',z,'det',float(d),'adm',adm,'lambda1(M)',lam,'min pairs',n,'strata of frames',sids,'in EXCLUDED or 8/15:',[s for s in sids if s in EXCLUDED or s in (8,15)],flush=True)
