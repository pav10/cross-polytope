import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools, json, sympy as sp
sys.path.insert(0,_os.path.join(_ROOT, 'src')); sys.path.insert(0,_HERE)
from cp4.strata import canon_group
from exact_quad import check
b=(-1+sp.sqrt(379))/42; a=1-2*b
Y2=sp.Matrix([[2,0,0,0],[1-b,b-a,b,1-b+a],[2*a,1,-(b-a),b],[b,-b,a,-1]]).applyfunc(sp.expand)
adm,mins,_=check(Y2,verbose=False)
mins=[q for q in mins if tuple(q)>tuple(-x for x in q)]
print(len(mins), mins)
strata=json.load(open(_os.path.join(_ROOT, 'data/strata.json')))
canon={ (s['p'],canon_group([tuple(r) for r in s['residues']],s['p'])): s['id'] for s in strata}
found=set()
for Q in itertools.combinations(mins,4):
    Qm=sp.Matrix([list(q) for q in Q]); d=abs(Qm.det())
    if d!=4: continue
    # frame X = Q Y ; Gamma = Lambda X^-1 = Z^4 Y (QY)^-1 = Z^4 Q^-1
    Qi=Qm.inv()
    G=set()
    for c in itertools.product(range(4),repeat=4):
        r=sp.Matrix([c])*Qi
        G.add(tuple(int((x*4)%4) for x in r))
    found.add(canon.get((4,canon_group(G,4)),'?'))
print('strata of max-det frames:',found)
