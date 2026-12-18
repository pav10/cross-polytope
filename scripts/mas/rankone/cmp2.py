import pickle, sys, time, json, os
sys.path.insert(0,'.')
from reduced_b2 import *
from cp4.faces import leaf_cell, eutaxy_residual, EUTAXY_TOL
from cp4.msolve_backend import critical_value_polynomial_msolve
from hess import analyse_points
k=int(sys.argv[1]); p=4
R=pickle.load(open(f'leaves_{k}.pkl','rb')); S=R['S']
FL=flats([[F(x,p) for x in c] for c in S])
D=sp.Symbol('D'); LO=2*p/3; HI=p*0.80822000090353537
def win(P):
    hits=[]
    for fac,_ in sp.factor_list(P)[1]:
        Pf=sp.Poly(fac,D)
        if Pf.degree()<1: continue
        for (lo,hi),_m in Pf.intervals(eps=sp.Rational(1,10**12)):
            x=float((lo+hi)/2)
            if LO-1e-9<=abs(x)<=HI+1e-9: hits.append(round(x,6))
    return hits
done={json.loads(l)['leaf'] for l in open(f'cmp2_{k}.jsonl')} if os.path.exists(f'cmp2_{k}.jsonl') else set()
fo=open(f'cmp2_{k}.jsonl','a')
for i,L in enumerate(R['leaves']):
    if i in done: continue
    if L['dim']<4: continue
    Cc,sig,eqs,ineqs=leaf_cell(S,p,L)
    if eutaxy_residual(Cc,sig,eqs,ineqs,two_sided=True)>EUTAXY_TOL: continue
    t=time.time()
    try:
        full=critical_value_polynomial_msolve(L['x0'],L['basis'],timeout=300)[0]
        fw=win(sp.prod([f for f,_ in full[1]])); ft=round(time.time()-t,1)
    except Exception as e:
        fw='err '+str(e)[:60]; ft=round(time.time()-t,1)
    t=time.time(); a=analyse(L,S,p,FL,timeout=300); rt=round(time.time()-t,2)
    rw=[] if a['empty'] else (win(sp.sympify(a['R'])) if not a['R'].startswith('err') else a['R'])
    hs=None
    if fw and not isinstance(fw,str):
        try:
            pts=analyse_points(L,timeout=300)
            hs=pts if isinstance(pts,str) else [x for x in pts if LO-1e-6<=abs(x[0])<=HI+1e-6]
        except Exception as e: hs='err '+str(e)[:60]
    o=dict(hess=hs,leaf=i,dim=L['dim'],r=a['r'],nvars=a['nvars'],full_win=fw,full_sec=ft,red_empty=a['empty'],red_win=rw,red_sec=rt)
    fo.write(json.dumps(o)+'\n'); fo.flush()
