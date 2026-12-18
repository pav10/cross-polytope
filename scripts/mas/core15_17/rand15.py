import sys, pickle, time, collections
import slp15 as S
from core15_lib import *
from milpsub import NAMED
from milp15 import solve, IDX
S.C = np.array([[float(t) for t in c] for c in NAMED.values()]); S.JR=[S.jac_rows(c) for c in S.C]
rng=np.random.default_rng(int(sys.argv[2])); out=[]; t0=time.time()
for it in range(int(sys.argv[1])):
    obj={k:rng.normal() for k in IDX}
    val,v,m=solve(obj,vecs=list(NAMED.values()),sense=1,tl=20)
    if v is None: continue
    v=v+rng.normal(scale=1e-6,size=12)*0
    if abs(np.linalg.det(S.mat(v)))<1e-6: continue
    v2,d=S.polish(v)
    out.append((d,S.fast_lambda1(S.Bm@S.mat(v2),cap=30),v2))
    if it%20==0: print(it,time.time()-t0,flush=True)
out.sort(key=lambda t:t[0]); pickle.dump(out,open(f'rand15_{sys.argv[2]}.pkl','wb'))
print(sorted(collections.Counter(round(o[0],4) for o in out).items())[:12]); print(out[0])
