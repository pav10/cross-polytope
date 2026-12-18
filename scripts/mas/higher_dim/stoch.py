import itertools, sympy as sp
def check(n, second):
    worst=None
    for phi in itertools.product(range(n),repeat=n):
        P=sp.zeros(n,n)
        for i,j in enumerate(phi): P[i,j]=1
        a=[1-P[i,i] for i in range(n)]
        b=1-n+sum(P[i,i] for i in range(n))
        if second: b+=sum(a[i]*a[j]-P[i,j]*P[j,i] for i in range(n) for j in range(i+1,n))
        d=P.det()-b
        if worst is None or d<worst[0]: worst=(d,phi)
    return worst
for n in [2,3,4,5]:
    print(n, 'first', check(n,False), 'second', check(n,True) if n<=4 else '')
