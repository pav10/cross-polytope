import itertools, sympy as sp
from fractions import Fraction as Fr
z=sp.symbols('z')
M=sp.Matrix([[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]])
U=sp.Matrix([[0,-1,-1,0],[0,0,0,0],[0,0,0,0],[0,1,0,-1]]); V=sp.Matrix([[1,0,0,1],[0,0,-1,-1],[0,0,0,0],[-1,0,1,0]])
cub=z**3-6*z+3; zeta=sp.CRootOf(cub,1); print('zeta',sp.N(zeta,15))
T=[("0001","++++",29-56*z+26*z**2),("0010","---+",-8+12*z+22*z**2),("0011","-+-+",10-8*z+2*z**2),("0100","--+-",4+4*z+10*z**2),
("0101","-+++",24-28*z+10*z**2),("0110","---+",14+8*z-22*z**2),("0111","-+++",3+4*z-4*z**2),("1000","++--",29-56*z+26*z**2),
("1001","++-+",-9+40*z-22*z**2),("1010","-+-+",10-8*z+2*z**2),("1100","-+--",24-28*z+10*z**2),("1101","-++-",-11+40*z-8*z**2),
("1110","-+--",3+4*z-4*z**2),("1111","-+-+",sp.Integer(3)),("1211","-++-",sp.Integer(3))]
Q=[sp.Matrix([[int(c) for c in q]]) for q,_,_ in T]; S=[sp.Matrix([[1 if c=='+' else -1 for c in s]]) for _,s,_ in T]
a,b=sp.Rational(1,2),sp.Rational(2,3)
# rows of M have norm 8 with constant signs on [a,b]
for i in range(4):
    r=M[i,:]; assert all((r[j].subs(z,a)*r[j].subs(z,b))>0 for j in range(4)); assert sp.simplify(sum(abs(r[j].subs(z,sp.Rational(3,5))) for j in range(4)))==8
# contacts: sigma supports qM(z) on [a,b], value 8; at zeta all coordinates nonzero
for q,s,(qs,ss,lam) in zip(Q,S,T):
    v=q*M; assert sp.expand((v*s.T)[0])==8
    for j in range(4):
        e=sp.expand(v[j]*s[j]); assert e.subs(z,a)>=0 and e.subs(z,b)>=0, (qs,j)
        assert sp.N(v[j].subs(z,zeta),30)!=0
    # lambda > 0 on [a,b]: quadratic min
    crit=[a,b]+[r for r in sp.solve(sp.diff(lam,z),z) if a<=r<=b]
    assert min(lam.subs(z,c) for c in crit)>0, qs
print('15 contacts: norm 8 on [1/2,2/3], sigma supporting, lambda>0, coords nonzero at zeta')
# KKT: D(-det)(M)[H] = sum lam ell_q(H) mod cubic  <=> -adj(M)^T = sum lam q^T sigma
G=-(M.adjugate().T)
R=sum((lam*(q.T*s) for (q,s,(_,_,lam)) in zip(Q,S,T)),sp.zeros(4))
D=(G-R).applyfunc(lambda e: sp.rem(sp.expand(e),cub,z)); assert D==sp.zeros(4); print('KKT identity exact mod cubic')
# rank 13 and kernel
A=sp.Matrix([[ (Q[k].T*S[k])[i,j] for i in range(4) for j in range(4)] for k in range(15)])
print('rank',A.rank()); Mp=M.diff(z)
for H in (Mp,U,V): assert all(sp.expand((Q[k]*H*S[k].T)[0])==0 for k in range(15))
print('kernel contains M\', U, V; independent:',sp.Matrix([list(Mp),list(U),list(V)]).rank())
u,v=sp.symbols('u v')
lhs=sp.expand(-(M+u*U+v*V).det()); rhs=sp.expand(16*(16-12*z+12*z**2-z**4)+16*(z**2-2*z+2)*u**2+16*z**2*u*v+8*(z**2-2*z+4)*v**2)
print('det identity', sp.expand(lhs-rhs)==0)
print('det M = -16(16-12z+12z^2-z^4):', sp.expand(M.det()+16*(16-12*z+12*z**2-z**4))==0)
# completeness on I=[5239/10000,131/250] (at zeta suffices): coefficient bound via inverse; then gap in box
lo,hi=sp.Rational(5239,10000),sp.Rational(131,250); assert lo<zeta<hi
Mi=M.inv().applyfunc(sp.simplify)
bnd=[max(sp.N(8*abs(Mi[i,j].subs(z,zeta)),30) for i in range(4)) for j in range(4)]; print('8 max_i |Minv_ij| at zeta', [round(float(x),4) for x in bnd])
box=[int(sp.floor(x)) for x in bnd]; print('box',box)
cset={tuple(q) for q in Q}
mn=None
for q in itertools.product(*[range(-k,k+1) for k in box]):
    if not any(q): continue
    if tuple(q) in cset or tuple(-x for x in q) in cset: continue
    w=sp.Matrix([q])*M
    val=sum(abs(sp.N(w[j].subs(z,zeta),30)) for j in range(4))
    mn=val if mn is None or val<mn else mn
print('min norm (scale 8) of other vectors in box at zeta', sp.N(mn,12), ' 8+5239/5000=',8+5239/5000)
