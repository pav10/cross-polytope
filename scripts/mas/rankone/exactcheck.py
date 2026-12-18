import json, pickle, sys
sys.path.insert(0,'.')
from reduced_b2 import *
from rankone import in_V
D=sp.Symbol('D'); bad=0; n=0
for k in (832,1468,1331,861):
    R=pickle.load(open(f'leaves_{k}.pkl','rb')); S=R['S']; p=4
    FL=flats([[F(x,p) for x in c] for c in S])
    for l in open(f'cmp2_{k}.jsonl'):
        r=json.loads(l)
        if not r['red_empty']: continue
        L=R['leaves'][r['leaf']]
        res=leaf_rank_one(S,p,L,FL); vecs=res['plain'][1]
        assert all(in_V(L,v,S,p) for v in vecs)
        Rt=r_basis_in_t(L,vecs); eqs,f0,tv=reduced_system(L,Rt)
        G=sp.groebner(eqs+[D-f0],*tv,D,order='grevlex'); n+=1
        if list(G.exprs)!=[1]: bad+=1; print('NOT exact-empty',k,r['leaf'])
print('checked',n,'bad',bad)
