import pathlib
_ROOT = pathlib.Path(__file__).resolve().parents[2]
import sys, json, random
sys.path.insert(0,str(_ROOT / 'src'))
import numpy as np, sympy as sp
from cp4.fast_flat import basis, normals
from cp4.exact_b1 import sign_rows
from cp4.faces import _frame_order
strata=json.load(open(str(_ROOT) + '/data/strata.json'))
cover=[json.loads(l) for l in open(str(_ROOT) + '/results/exact_b1.jsonl')]
flat=[json.loads(l) for l in open(str(_ROOT) + '/results/fast_flat.jsonl')]
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
cands=[(i,j) for i,f in enumerate(flat) for j,(d,r,s) in enumerate(f['results']) if s=='clear' and d-r<=2]
sample=[c for c in cands if flat[c[0]]['results'][c[1]][1]==0][:6]
Dv=sp.Symbol('D')
for i,j in sample:
    row=cover[i]; S=row['S']; p=strata[row['sid']]['p']
    C=np.array([S[k] for k in _frame_order(S,p)],dtype=np.int64)
    U=normals(C); B=(U@C.T!=0).astype(np.int64)
    masks=row['kept'][j]
    x,t,L,r=basis(C,sign_rows(masks),U,B)
    d=len(L); k=d-r
    sig=sign_rows(masks)
    # own checks: rank-one + tangent
    for v in L[:r]:
        M=np.array(v).reshape(4,4); assert np.linalg.matrix_rank(M)==1
    for v in L:
        M=sp.Matrix(4,4,v)
        for c,s in zip(C,sig): assert (sp.Matrix([list(c)])*M*sp.Matrix(list(s)))[0]==0
    s_=sp.symbols('s0:%d'%r); y_=sp.symbols('y0:%d'%max(k,1))[:k]
    Y=sp.Matrix(4,4,x)+sum((s_[a]*sp.Matrix(4,4,L[a]) for a in range(r)),sp.zeros(4))+sum((y_[b]*sp.Matrix(4,4,L[r+b]) for b in range(k)),sp.zeros(4))
    # RANK_ONE Thm4 style: gradient along every tangent basis direction, coefficients in s
    e=sp.Symbol('e')
    eqs=[]
    for v in L:
        g=sp.expand((Y+e*sp.Matrix(4,4,v)).det()).coeff(e,1)
        eqs+= ([sp.expand(cf) for cf in sp.Poly(g,*s_).coeffs()] if s_ else [g])
    f0=sp.expand(Y.det().subs({a:0 for a in s_}))
    eqs=[q for q in eqs if q!=0]
    gens=list(y_)
    if not gens:
        verdict='empty' if any(q!=0 for q in eqs) else ('val',f0)
    else:
        G=sp.groebner(eqs,*gens,order='grevlex') if eqs else None
        if G is not None and list(G.exprs)==[1]: verdict='empty'
        else:
            G2=sp.groebner(eqs+[Dv-f0],*gens,Dv,order='lex')
            q=[g for g in G2.exprs if g.free_symbols<= {Dv}]
            verdict=('elim',sp.factor(q[0]) if q else None)
    if isinstance(verdict,tuple):
        q=verdict[1]
        if verdict[0]=='val': q=Dv-f0
        lo=sp.Rational(2,3)*t**4/(16*p**3); hi=sp.Rational(808221,10**6)*t**4/(16*p**3)
        P=sp.Poly(q,Dv)
        n=P.count_roots(lo,hi)+P.count_roots(-hi,-lo)
        verdict='clear' if n==0 else 'open'
    print(row['sid'],row['index'],j,'d',d,'r',r,'stored',flat[i]['results'][j][2],'mine',verdict,flush=True)
