import pathlib
_ROOT = pathlib.Path(__file__).resolve().parents[2]
import json, itertools, sys
sys.path.insert(0,str(_ROOT / 'src'))
from fractions import Fraction as F
S=json.load(open(str(_ROOT) + '/data/strata.json'))
def l1(r,p): return F(sum(min(x%p,(-x)%p) for x in r),p)
def gen(gens,p):
    G={(0,0,0,0)}
    while True:
        new={tuple((a+b)%p for a,b in zip(x,g)) for x in G for g in gens}|G
        if new==G: return frozenset(G)
        G=new
perms=list(itertools.permutations(range(4)))
signs=list(itertools.product((1,-1),repeat=4))
def canon(G,p):
    best=None
    for pm in perms:
        for sg in signs:
            H=tuple(sorted(tuple((sg[i]*r[pm[i]])%p for i in range(4)) for r in G))
            if best is None or H<best: best=H
    return best
for p,pair in [(4,(2,2,0,0)),(6,(3,3,0,0))]:
    strata={canon(frozenset(map(tuple,s['residues'])),p):s['id'] for s in S if s['p']==p}
    found={}
    elems=[r for r in itertools.product(range(p),repeat=4)]
    for g in elems:
        G=gen([pair,g],p)
        if len(G)!=p: continue
        if any(l1(r,p)<1 for r in G if any(r)): continue
        c=canon(G,p)
        found[c]=strata.get(c,'NOT IN 39')
    print(p, sorted(set(found.values()),key=str))
    for c,v in found.items():
        if v=='NOT IN 39': print('  ',c)
