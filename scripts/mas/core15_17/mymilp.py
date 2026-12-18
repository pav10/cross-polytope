import sys; sys.path.insert(0,'..')
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from milpsub import NAMED
CV=[[float(x) for x in c] for c in NAMED.values()]
# base vars: t, a1..a4, b1..b4, p3  (10); then per (c,k): Lp, Ln, z
def solve(obj, s, sense):
    nb=10; nck=len(CV)*4; n=nb+3*nck
    def Xrow(i,k):  # coefficient vector (len nb) and const for X[i][k]
        v=np.zeros(nb); c=0.
        if i==0:
            if k==0: v[0]=-s; c=2.
            elif k==1: v[0]=1
        elif i in (1,2):
            v[1+4*(i-1)+k]=1
        else:
            if k==2: v[9]=1
            elif k==3: v[9]=-1; c=2.
        return v,c
    A=[];lo=[];hi=[]
    def add(row,l,h): A.append(row); lo.append(l); hi.append(h)
    for i in (1,2):
        r=np.zeros(n); r[1+4*(i-1):5+4*(i-1)]=1; add(r,2,2)
    r=np.zeros(n); r[1]=r[2]=1; r[5]=r[6]=-1; add(r,-np.inf,0)   # alpha<=beta
    M=8.
    for ci,c in enumerate(CV):
        tot=np.zeros(n)
        for k in range(4):
            j=nb+3*(4*ci+k)
            row=np.zeros(n); const=0.
            for i in range(4):
                v,cc=Xrow(i,k); row[:nb]+=c[i]*v; const+=c[i]*cc
            row[j]-=1; row[j+1]+=1; add(row,-const,-const)      # L - Lp + Ln = 0
            r=np.zeros(n); r[j]=1; r[j+2]=-M; add(r,-np.inf,0)
            r=np.zeros(n); r[j+1]=1; r[j+2]=M; add(r,-np.inf,M)
            tot[j]=1; tot[j+1]=1
        add(tot,2,np.inf)
    lb=np.zeros(n); ub=np.full(n,np.inf); ub[1:9]=2; ub[9]=1
    if s==1: lb[0],ub[0]=0,1
    else: lb[0],ub[0]=-1,0
    for q in range(len(CV)*4): ub[nb+3*q+2]=1
    integ=np.zeros(n); integ[nb+2::3]=1
    cost=np.zeros(n)
    for kk,w in obj.items(): cost[kk]=w
    res=milp(sense*cost,constraints=LinearConstraint(np.array(A),lo,hi),bounds=Bounds(lb,ub),integrality=integ,options=dict(time_limit=120))
    return None if res.x is None else sense*res.fun, res.x[:nb] if res.x is not None else None
al={1:1,2:1}; be={5:1,6:1}; ab={1:1,2:1,5:1,6:1}
for name,obj,sense in [('max alpha',al,-1),('min beta',be,1),('max a+b',ab,-1),('min a+b',ab,1)]:
    vals=[solve(obj,s,sense) for s in (1,-1)]
    print(name,[None if v[0] is None else round(v[0],6) for v in vals],[np.round(v[1],4) for v in vals])
