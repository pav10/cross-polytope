import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import pickle,sys,time,json
sys.path.insert(0,_HERE)
from reduced_b2 import *
from cp4.faces import leaf_cell, eutaxy_residual, EUTAXY_TOL
k=int(sys.argv[1]); p=4; T=float(sys.argv[2])
R=pickle.load(open(_os.path.join(_HERE, f'leaves_{k}.pkl'),'rb')); S=R['S']
FL=flats([[F(x,p) for x in c] for c in S])
t0=time.time(); n=rpos=emp=0; nv={}
for i,L in enumerate(R['leaves']):
    if time.time()-t0>T: break
    if L['dim']<4: continue
    Cc,sig,eqs,ineqs=leaf_cell(S,p,L)
    if eutaxy_residual(Cc,sig,eqs,ineqs,two_sided=True)>EUTAXY_TOL: continue
    a=analyse(L,S,p,FL,timeout=60)
    n+=1; rpos+=a['r']>0; emp+=bool(a['empty'] and a.get('empty_exact'))
    nv[a['nvars']]=nv.get(a['nvars'],0)+1
    if not a['empty']: print(' leaf',i,'dim',a['dim'],'r',a['r'],'R',a.get('R')[:80],flush=True)
print(k,'pending-type',n,'r>0',rpos,'exact-empty',emp,'nvars',nv,flush=True)
