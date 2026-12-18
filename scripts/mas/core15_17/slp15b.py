import sys, pickle, time
import slp15 as S
from core15_lib import *
from milpsub import NAMED
mode=sys.argv[1]; N=int(sys.argv[2]); part,nparts=int(sys.argv[3]),int(sys.argv[4])
if mode=='9':
    S.C = np.array([[float(t) for t in c] for c in NAMED.values()]); S.JR=[S.jac_rows(c) for c in S.C]
    files=['gridr_5_3_10_0.pkl','gridr_5_3_10_1.pkl']
else: files=['grid15_10_0.pkl','grid15_10_1.pkl']
Sg,r0=pickle.load(open(files[0],'rb')); r1=pickle.load(open(files[1],'rb'))[1]
res=sorted(r0+r1,key=lambda r:r[0])[:N][part::nparts]
out=[]; t0=time.time()
for n,r in enumerate(res):
    v=np.concatenate([r[3],Sg[r[1]],Sg[r[2]],r[4]])
    v2,val=S.polish(v)
    l1=S.fast_lambda1(S.Bm@S.mat(v2),cap=20)
    out.append((val,l1,v2,r[0]))
    if n%50==0: print(n,len(res),time.time()-t0,flush=True)
out.sort(key=lambda t:t[0]); pickle.dump(out,open(f'slp_{mode}_{part}.pkl','wb'))
import collections
print(collections.Counter(round(o[0],4) for o in out).most_common()[:0])
print(sorted(collections.Counter(round(o[0],4) for o in out).items())[:12])
print('min',out[0][0],out[0][1],np.round(out[0][2],4))
