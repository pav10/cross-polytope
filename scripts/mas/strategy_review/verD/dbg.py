import sys
sys.argv=['x','0','0']
exec(open('witnessB.py').read().split('# enumerate cofaces')[0])
import random
random.seed(0)
masks=[m for m in range(1<<15) if all(not (m>>i&1) for i in frame_idx) and 15-bin(m).count('1')>=10]
random.shuffle(masks)
seen=set();k=0
for m in masks:
    T=[q for q in range(15) if not m>>q&1]
    key=canon_set([can[i] for i in T],stab,p)
    if key in seen: continue
    w=witness(T)
    if w is None: continue
    seen.add(key); k+=1
    if k==3:
        W,eps=w
        print({type(x) for r in W for x in r})
        X0=[[sum(Fm[i][kk]*W[kk][j] for kk in range(4)) for j in range(4)] for i in range(4)]
        X=[[sg[kk]*x for x in X0[pm[kk]]] for kk in range(4)]
        print({type(x) for r in X for x in r})
        Scan=[can[i] for i in T]
        for c in Scan:
            v=[sum(F(c[i],4)*X[i][j] for i in range(4)) for j in range(4)]
            print(c,sum(abs(t) for t in v))
        break
