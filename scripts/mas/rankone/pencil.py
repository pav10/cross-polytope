"""Lemma 5 test: facet-class pencils (hyperplane flat F, L_F = sigma^perp of dim 3). For each leaf: does some
pencil violate consistency (i) [leaf has no local min], or satisfy (i) with sigma.Lambda = 2Z (ii) [det >= 5/6]?"""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, json, pickle
sys.path.insert(0,'.')
from rankone import *
from math import gcd
from functools import reduce
k=int(sys.argv[1]); p=4
st=json.load(open(_os.path.join(_ROOT, 'data/strata.json')))[11]
GAM=[[F(x,p) for x in r] for r in st['residues']]+[[F(int(i==j)) for j in range(4)] for i in range(4)]
R=pickle.load(open(f'leaves_{k}.pkl','rb')); S=R['S']
C=[[F(x,p) for x in c] for c in S]; FL=flats(C)
rows={json.loads(l)['leaf']:json.loads(l) for l in open(f'pipe_{k}.jsonl')}
def fgcd(vals):
    vals=[abs(v) for v in vals if v!=0]
    if not vals: return F(0)
    den=reduce(lambda a,b:a*b//gcd(a,b),[v.denominator for v in vals],1)
    return F(reduce(gcd,[int(v*den) for v in vals]),den)
from collections import Counter
cnt=Counter()
for i,L in enumerate(R['leaves']):
    if L['dim']<4 or i not in rows: continue
    rho=L.get('rho',{}); verdict='none'
    for SF,U in FL.items():
        if len(U)!=1: continue
        u=U[0]; out=[j for j in range(len(S)) if j not in SF]
        sig=None; ok=True; eps={}
        for j in out:
            s=L['signs'][j]
            if j not in rho and 0 in s: ok=False;break
            if sig is None: sig=s
            if s==sig: eps[j]=1
            elif tuple(-x for x in s)==sig: eps[j]=-1
            else: ok=False;break
        if not ok: continue
        vals={eps[j]*sum(C[j][q]*u[q] for q in range(4)) for j in out}
        if len(vals)>1: verdict='inconsistent'; break
        twok=vals.pop(); g=fgcd([sum(c[q]*u[q] for q in range(4)) for c in GAM])
        if g==abs(twok): verdict='layer2Z'
        elif verdict=='none': verdict='layer_m%d'%int(abs(twok)/g)
    cnt[(verdict, 'empty' if rows[i]['empty'] else 'nonempty', 'e2dead' if rows[i]['e2dead'] else 'surv')]+=1
for kk in sorted(cnt): print(kk,cnt[kk])
