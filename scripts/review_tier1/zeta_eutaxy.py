import sympy as sp, itertools
z=sp.symbols('z')
M=sp.Matrix([[2-2*z,2+z,-2-z,-2],[2*z-4,-2*z,2,-2],[-2*z,-2*z,2*z-4,4-2*z],[2-2*z,2+z,2,2+z]])
tab={'0001':('++++',29-56*z+26*z**2),'0010':('---+',-8+12*z+22*z**2),'0011':('-+-+',10-8*z+2*z**2),
'0100':('--+-',4+4*z+10*z**2),'0101':('-+++',24-28*z+10*z**2),'0110':('---+',14+8*z-22*z**2),
'0111':('-+++',3+4*z-4*z**2),'1000':('++--',29-56*z+26*z**2),'1001':('++-+',-9+40*z-22*z**2),
'1010':('-+-+',10-8*z+2*z**2),'1100':('-+--',24-28*z+10*z**2),'1101':('-++-',-11+40*z-8*z**2),
'1110':('-+--',3+4*z-4*z**2),'1111':('-+-+',3),'1211':('-++-',3)}
cub=z**3-6*z+3
A=sp.zeros(4,4); s=0
for qs,(sg,lam) in tab.items():
    q=sp.Matrix([[int(c) for c in qs]]); sig=sp.Matrix([[1 if c=='+' else -1 for c in sg]])
    v=q*M
    assert sp.expand((sig*v.T)[0]-8)==0, qs
    A+=lam*sig.T*v; s+=lam
d=M.det()
R=(A+d*sp.eye(4)).applyfunc(lambda e: sp.rem(sp.expand(e),cub,z))
print('eutaxy residual', R)
print('sum lam - |det|/2', sp.rem(sp.expand(s+d/2),cub,z), sp.rem(sp.expand(s-(128-72*z+48*z**2)),cub,z))
Q=[sp.Matrix([[int(c) for c in qs]]) for qs in tab]
print('max quadruple det', max(abs(sp.Matrix.vstack(*c).det()) for c in itertools.combinations(Q,4)))
