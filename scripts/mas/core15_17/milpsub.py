from milp15 import *
import itertools, sys
from fractions import Fraction as Fr
t=Fr(1,3); h=Fr(1,2); s6=Fr(1,6)
NAMED = {'A+':(h,t,t,-s6),'A-':(-h,t,t,-s6),'D2':(0,-2*t,t,t),'D3':(0,t,-2*t,t),'D4':(0,t,t,-2*t),
 'al+':(h,2*t,-t,s6),'al-':(-h,2*t,-t,s6),'be+':(h,-t,2*t,s6),'be-':(-h,-t,2*t,s6)}
def run(obj,sense,extra,names,tl=60):
    return solve(obj,extra=extra,sense=sense,vecs=[NAMED[n] for n in names],tl=tl)
if __name__=='__main__':
    full=list(NAMED)
    ab=[({'a1':1,'a2':1,'b1':-1,'b2':-1},-np.inf,0)]
    tests=[('max alpha',{'a1':1,'a2':1},-1,1.0),('min beta',{'b1':1,'b2':1},1,1.5),
           ('max s',{'a1':1,'a2':1,'b1':1,'b2':1},-1,3.0),('min s',{'a1':1,'a2':1,'b1':1,'b2':1},1,1.5)]
    for name,obj,sense,target in tests:
        val,v,m=run(obj,sense,ab,full); print(name,'full',val,flush=True)
        # greedy removal
        cur=full[:]
        for n in full:
            trial=[c for c in cur if c!=n]
            val2,v2,m2=run(obj,sense,ab,trial)
            if val2 is not None and abs(val2-val)<1e-7: cur=trial
        print('  minimal subset',cur,flush=True)
