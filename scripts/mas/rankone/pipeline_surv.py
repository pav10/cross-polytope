import pickle, sys, time, json, signal
sys.path.insert(0,'.')
from reduced_b2 import *
from cp4.faces import leaf_cell, eutaxy_residual, EUTAXY_TOL
from collections import Counter
k=int(sys.argv[1]); p=4; mind=int(sys.argv[2]) if len(sys.argv)>2 else 4
R=pickle.load(open(f'leaves_{k}.pkl','rb')); S=R['S']
FL=flats([[F(x,p) for x in c] for c in S])
D=sp.Symbol('D'); LO=2*p/3; HI=p*0.80822000090353537
def window(Rs):   # exploration only [Num]: isolating intervals
    if Rs is None or Rs=="1" or Rs.startswith('err'): return None
    hits=[]
    for fac,_ in sp.factor_list(sp.sympify(Rs))[1]:
        Pf=sp.Poly(fac,D)
        if Pf.degree()<1: continue
        for (lo,hi),_m in Pf.intervals(eps=sp.Rational(1,10**12)):
            x=float((lo+hi)/2)
            if LO-1e-9<=abs(x)<=HI+1e-9: hits.append(round(x,6))
    return hits
class TO(Exception): pass
def h(*a): raise TO()
signal.signal(signal.SIGALRM,h)
cnt=Counter(); t0=time.time(); fo=open(f'psurv_{k}.jsonl','w')
for i,L in enumerate(R['leaves']):
    if L['dim']<mind: continue
    Cc,sig,eqs,ineqs=leaf_cell(S,p,L)
    e2=eutaxy_residual(Cc,sig,eqs,ineqs,two_sided=True)>EUTAXY_TOL
    if e2: continue
    signal.alarm(400)
    try:
        a=analyse(L,S,p,FL); a['win']=[] if a['empty'] else window(a.get('R'))
    except TO:
        a={'dim':L['dim'],'r':None,'empty':None,'win':None,'timeout':True}
    signal.alarm(0)
    a['leaf']=i; a['e2dead']=e2
    fo.write(json.dumps(a)+'\n'); fo.flush()
    st='timeout' if a.get('timeout') else ('empty' if a['empty'] else ('window' if a['win'] else ('clear' if a['win']==[] else 'noR')))
    cnt[(L['dim'],'e2dead' if e2 else 'surv', (a['r'] or 0)>0, st)]+=1
for kk in sorted(cnt): print(kk,cnt[kk])
print('sec',round(time.time()-t0,1))
