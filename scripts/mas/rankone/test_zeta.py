import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import pickle, sys
sys.path.insert(0,'.')
from rankone import *
R=pickle.load(open(_os.path.join(_ROOT, 'results/stageB_11/set_00200.pkl'),'rb'))
S=R['S']; p=4
C=[[F(x,p) for x in c] for c in S]; FL=flats(C); print('flats',len(FL))
for k,L in enumerate(R['leaves']):
    res=leaf_rank_one(S,p,L,FL)
    ok=all(in_V(L,v,S,p) for v in res['plain'][1])
    print(k,'dim',L['dim'],'R_plain',res['plain'][0],'R_good',res['good'][0],'inV',ok)
