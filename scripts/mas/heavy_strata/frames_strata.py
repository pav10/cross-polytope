"""[P+C] which strata does a given lattice (basis Y exact, min 8 scaled) occupy via its (not nec. max-det) frames."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, json
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
from cp4.exact import det, inv, vecmat
from cp4.lattice import M_of_z, exact_min_and_minimal
from cp4.strata import canon_group, group
strata=json.load(open(_os.path.join(_ROOT, 'data/strata.json')))
key2sid={(s['p'],tuple(map(tuple,s['residues']))):s['id'] for s in strata}
def occupancy(Y):
    lam,S=exact_min_and_minimal(Y)
    occ=Counter()
    for t in combinations(S,4):
        d=abs(det([list(q) for q in t]))
        if d==0: continue
        p=int(d); Xi=inv([list(q) for q in t])
        G=group([tuple(int(p*x)%p for x in row) for row in Xi],p)
        occ[(p,key2sid.get((p,canon_group(G,p))))]+=1
    return lam,len(S),occ
if __name__=='__main__':
    print(occupancy(M_of_z(F(131,250))))
