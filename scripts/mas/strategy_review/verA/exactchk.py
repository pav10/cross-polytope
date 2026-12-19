import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, itertools
from fractions import Fraction as F
sys.path.insert(0,_os.path.join(_REPO, 'src'))
from cp4.lattice import is_admissible_exact, exact_min_and_minimal
from cp4.exact import det as edet
STR=json.load(open(_os.path.join(_REPO, 'data/strata.json')))
def gens(sid):
    st=[s for s in STR if s['id']==sid][0]; p=st['p']; res=[tuple(r) for r in st['residues']]
    cand=[[F(a,p) for a in r] for r in res if any(r)]+[[F(int(i==j)) for j in range(4)] for i in range(4)]
    for comb in itertools.combinations(range(len(cand)),4):
        B=[cand[i] for i in comb]
        if abs(edet(B))==F(1,p): return p,B,res
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def vecs(sid,bound):
    st=[s for s in STR if s['id']==sid][0]; p=st['p']; out=set(); K=int(bound)+2
    for r in st['residues']:
        for z in itertools.product(range(-K,K+1),repeat=4):
            c=tuple(F(a,p)+k for a,k in zip(r,z)); n=sum(abs(x) for x in c)
            if 0<n<=bound: out.add(max(c,tuple(-x for x in c)))
    return sorted(out)
def report(name,sid,X,bounds=(F(2),F(5,2),F(3))):
    p,B,res=gens(sid); Y=mm(B,X); d=abs(edet(X))/p
    rows=[sum(abs(x) for x in r) for r in X]
    msg=f'{name}: stratum {sid} p={p} rows norms {[str(r) for r in rows]} det Lambda = {d} = {float(d):.6f}'
    for b in bounds:
        V=vecs(sid,b); bad=[c for c in V if sum(abs(sum(c[i]*X[i][k] for i in range(4))) for k in range(4))<2]
        msg+=f' | norm<={b}: {len(V)} vecs, violated {len(bad)}'+(f' e.g. {[str(x) for x in bad[0]]}' if bad else '')
    try:
        if d!=0:
            lam,mins=exact_min_and_minimal(Y); msg+=f' | exact lambda1 {lam} ({len(mins)} minimal pairs) admissible {lam>=2}'
    except Exception as e: msg+=f' | exact adm error {e}'
    print(msg)
Q=lambda s: [[F(x) for x in r] for r in s]
# stratum 10, norm<=2 relaxed point (desc_10_2.log)
report('s10 relaxed',10,Q([['-1/3','-1','-2/3','0'],['4/3','0','-2/3','0'],['-2/3','0','0','-4/3'],['0','2/3','-4/3','0']]))
report('s10 adm',10,Q([['-1','0','-1/3','2/3'],['0','0','-4/3','-2/3'],['0','-4/3','-2/3','0'],['2/3','0','0','4/3']]))
report('s17 15/16',17,Q([['-2','0','0','0'],['-1/2','3/2','0','0'],['-1/4','0','-1/4','-3/2'],['-3/4','0','-5/4','0']]))
report('s8 68/81',8,Q([['4/3','2/3','0','0'],['0','0','2/3','-4/3'],['0','-4/3','0','2/3'],['2/3','0','-4/3','0']]))
# stratum 1 singular examples
for X4 in (['0','0','2','0'],['0','0','1','1']):
    report('s1 singular',1,Q([['2','0','0','0'],['0','2','0','0'],['1','1','0','0'],X4]),bounds=(F(2),F(3),F(7,2),F(4)))
print('--- stratum 10 relaxed point (rationalised)')
report('s10 relaxed 115/144?',10,Q([['0','0','1/12','23/12'],['-5/4','0','-1/4','-1/2'],['-1/2','2/3','0','-5/6'],['0','0','-2','0']]))
