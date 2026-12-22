import numpy as np, itertools
z=np.roots([1,0,-6,3]); z=[r.real for r in z if 0.5<r.real<2/3][0]
def M(z): return np.array([[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]])
Y=M(z)
# all short vectors
cont=[]
for q in itertools.product(range(-3,4),repeat=4):
    if q==(0,)*4: continue
    n=np.abs(np.array(q)@Y).sum()
    if n<8+1e-9: cont.append(q)
print(len(cont)//2, min(np.abs(np.array(q)@Y).sum() for q in itertools.product(range(-3,4),repeat=4) if any(q) and q not in cont))
U=np.array([[0,-1,-1,0],[0,0,0,0],[0,0,0,0],[0,1,0,-1]]);V=np.array([[1,0,0,1],[0,0,-1,-1],[0,0,0,0],[-1,0,1,0]])
S=M(1)-M(0)
for H in (S,U,V):
    print(max(abs(np.sign(np.array(q)@Y)@(np.array(q)@H)) for q in cont))
# rank of functionals
L=[]
for q in cont:
    s=np.sign(np.array(q)@Y); L.append(np.outer(q,s).ravel())
print(np.linalg.matrix_rank(np.array(L)))
