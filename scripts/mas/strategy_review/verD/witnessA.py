import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
# Soundness probe of Stage A (stratum 11) with exact witnesses: every coface of zeta's cell whose tight set T contains
# zeta's max-det frame and has |T|>=10 is the contact set of real admissible lattices near zeta, so canon(T) must be in results/stageA_11.json.
import sys, json, itertools
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from fractions import Fraction as F
import sympy as sp
from collections import Counter
from cp4.strata import stabilizer
from cp4.contacts import canon_set
root=_REPO
d=json.load(open(root+'data/zeta.json')); strata=json.load(open(root+'data/strata.json'))
st=strata[11]; p=st['p']; stab=stabilizer([tuple(r) for r in st['residues']],p)
A=json.load(open(root+'results/stageA_11.json')); sets={tuple(tuple(c) for c in S) for S in A['contact_sets']}
print('stageA sets',len(sets),'stab',len(stab))
S=[tuple(q) for q in d['minimal_pairs_basis_coords']]; SG=[tuple(s) for s in d['facet_signs_at_z_131_250']]
Fm=sp.Matrix(d['maxdet_frame_basis_coords']); Fi=Fm.inv()
num=[tuple(int(x) for x in (sp.Matrix([q])*Fi*p)) for q in S]
target={max(tuple(c),tuple(-x for x in c)) for c in d['S_frame_numerators_over_p_canonical_stratum_coords']}
pm=d['signed_perm_to_canonical']['perm']; sg=d['signed_perm_to_canonical']['signs']
import itertools
found=None
for perm in itertools.permutations(range(4)):
    for sgn in itertools.product((1,-1),repeat=4):
        img=[tuple(sgn[k]*n[perm[k]] for k in range(4)) for n in num]
        if {max(m,tuple(-x for x in m)) for m in img}==target: found=(perm,sgn,img); break
    if found: break
print('signed perm to canonical found:',found[0],found[1])
can=found[2]
full=canon_set(can,stab,p); print('zeta S in stageA list:',full in sets)
frame_idx=[S.index(tuple(r)) for r in d['maxdet_frame_basis_coords']]
N=sp.Matrix([[q[r]*s[j] for r in range(4) for j in range(4)] for q,s in zip(S,SG)])
L=(N.T).nullspace(); G=[(L[0][i],L[1][i]) for i in range(15)]
def feasible(J):
    gs=[G[q] for q in J if G[q]!=(0,0)]
    cands=[]
    for x,y in gs: cands+=[(-y,x),(y,-x),(x,y)]
    for a in cands:
        vals=[g[0]*a[0]+g[1]*a[1] for g in gs]
        if all(v>=0 for v in vals) and any(v>0 for v in vals): return False
    return True
def rk2(vs):
    vs=[v for v in vs if v!=(0,0)]
    if not vs: return 0
    a=vs[0]; return 2 if any(a[0]*b[1]-a[1]*b[0]!=0 for b in vs) else 1
tot=Counter(); hit=Counter(); miss=[]; nofr=Counter()
for mask in range(1<<15):
    J=[q for q in range(15) if mask>>q&1]; T=[q for q in range(15) if not mask>>q&1]
    if len(T)<10 or not feasible(J): continue
    dim=16-(len(T)-2+rk2([G[q] for q in J]))
    if not all(i in T for i in frame_idx): nofr[dim]+=1; continue
    tot[dim]+=1
    if canon_set([can[i] for i in T],stab,p) in sets: hit[dim]+=1
    else: miss.append((dim,T))
print('cofaces with |T|>=10 containing the frame, by dim:',dict(sorted(tot.items())))
print('  found in Stage-A list:',dict(sorted(hit.items())))
print('  not containing the frame (other stratum / frame):',dict(sorted(nofr.items())))
print('missing:',len(miss)); 
for m in miss[:20]: print('  ',m)
json.dump([(dm,T) for dm,T in miss],open('witnessA_missing.json','w'))
cs=Counter()
ids={S:i for i,S in enumerate(sorted(sets))}
hitids=set()
for mask in range(1<<15):
    J=[q for q in range(15) if mask>>q&1]; T=[q for q in range(15) if not mask>>q&1]
    if len(T)<10 or not feasible(J) or not all(i in T for i in frame_idx): continue
    hitids.add(ids[canon_set([can[i] for i in T],stab,p)])
print('distinct Stage-A sets hit by the cofaces:',len(hitids),'of',len(sets),' (zeta id',ids[full],')')
