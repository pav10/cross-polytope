"""Exact-structure MILP for the stratum-15 core case [Num]: optimise a linear functional over admissible-under-C frames.
vars: x1,x2 (free), a1..a4, b1..b4, p3,p4 (>=0) ; index map below. x l1 via xp,xm with binaries."""
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import milp, LinearConstraint, Bounds
from core15_lib import vectors
IDX = {'x1':0,'x2':1,'a1':2,'a2':3,'a3':4,'a4':5,'b1':6,'b2':7,'b3':8,'b4':9,'p3':10,'p4':11}
def cx_rows(c):
    M = np.zeros((4,12)); c=[float(t) for t in c]
    M[0,0]=c[0]; M[1,1]=c[0]
    for k in range(4): M[k,2+k]=c[1]; M[k,6+k]=c[2]
    M[2,10]=c[3]; M[3,11]=c[3]
    return M
def solve(obj, bound=Fr(2), extra=(), sense=1, vecs=None, tl=60):
    V = vecs if vecs is not None else [c for c in vectors(bound)]
    n0 = 12; nx = 6  # xp1,xp2,xm1,xm2,s1,s2
    nv = n0 + nx + 8*len(V)
    A=[];lo=[];hi=[]
    def row(d,l,h):
        r=np.zeros(nv)
        for j,v in d.items(): r[j]+=v
        A.append(r);lo.append(l);hi.append(h)
    for k in range(2):
        row({k:1, 12+k:-1, 14+k:1},0,0)          # x = xp - xm
        row({12+k:1, 16+k:-2},-np.inf,0); row({14+k:1,16+k:2},-np.inf,2)
    row({12:1,13:1,14:1,15:1},2,2)
    row({2:1,3:1,4:1,5:1},2,2); row({6:1,7:1,8:1,9:1},2,2); row({10:1,11:1},2,2)
    Mb=10.
    for i,c in enumerate(V):
        M=cx_rows(c); base=18+8*i
        for k in range(4):
            # t_k <= z_k + Mb(1-s), t_k <= -z_k + Mb s
            d={base+k:1, base+4+k:Mb}; 
            for j in range(12): 
                if M[k,j]: d[j]=d.get(j,0)-M[k,j]
            row(d,-np.inf,Mb)
            d={base+k:1, base+4+k:-Mb}
            for j in range(12):
                if M[k,j]: d[j]=d.get(j,0)+M[k,j]
            row(d,-np.inf,0)
        row({base+k:1 for k in range(4)},2,np.inf)
    for d,l,h in extra: row({IDX[k]:v for k,v in d.items()},l,h)
    lb=np.zeros(nv); ub=np.full(nv,np.inf)
    lb[0:2]=-2; ub[0:2]=2; ub[16:18]=1
    integ=np.zeros(nv); integ[16:18]=1
    for i in range(len(V)):
        b=18+8*i; lb[b:b+4]=-np.inf; ub[b+4:b+8]=1; integ[b+4:b+8]=1
    cobj=np.zeros(nv)
    for k,v in obj.items(): cobj[IDX[k]]=sense*v
    r=milp(cobj,constraints=[LinearConstraint(np.array(A),lo,hi)],integrality=integ,bounds=Bounds(lb,ub),options={'time_limit':tl,'mip_rel_gap':1e-9})
    if r.x is None: return None, None, r.message
    return sense*r.fun, r.x[:12], r.message
def show(v): 
    return f"x=({v[0]:.4f},{v[1]:.4f}) a={np.round(v[2:6],4)} b={np.round(v[6:10],4)} p=({v[10]:.4f},{v[11]:.4f})"
