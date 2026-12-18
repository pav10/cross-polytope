import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import pickle,sys,json,time
sys.path.insert(0,_HERE)
from hess import analyse_points
k=int(sys.argv[1]); T=float(sys.argv[2])
R=pickle.load(open(_os.path.join(_HERE, f'leaves_{k}.pkl'),'rb'))
t0=time.time()
for l in open(_os.path.join(_HERE, f'cmp2_{k}.jsonl')):
    if time.time()-t0>T: break
    r=json.loads(l)
    if not r['red_empty']: continue
    try: pts=analyse_points(R['leaves'][r['leaf']],timeout=60)
    except Exception as e: print(r['leaf'],'err',str(e)[:50]); continue
    if isinstance(pts,str): print(r['leaf'],pts); continue
    nsd=[x for x in pts if x[1]<1e-7]
    print(r['leaf'],'dim',r['dim'],'npts',len(pts),'NSD',nsd,flush=True)
