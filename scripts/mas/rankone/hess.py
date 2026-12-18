"""Lemma 6 test at real critical points (msolve real solving, [Num]): G_kl = tr(X^-1 N_k X^-1 N_l) must be NSD at a
local minimum of |det| on A'.  Prints, per real critical point with det != 0: det, eigenvalues of G."""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, os, re, subprocess, tempfile, numpy as np
sys.path.insert(0,_os.path.join(_ROOT, 'src'))
import sympy as sp
from cp4.critical import det_poly
def real_crit(x0, basis, timeout=300):
    f,t=det_poly(x0,basis); gens=list(t)
    lines=[]
    for q in [sp.diff(f,v) for v in t]:
        P=sp.Poly(q,*gens)
        den=sp.ilcm(1,1,*[sp.fraction(c)[1] for c in P.coeffs()])
        lines.append(str((P*den).as_expr()).replace('**','^').replace(' ',''))
    with tempfile.TemporaryDirectory() as tmp:
        fin,fout=os.path.join(tmp,'in.ms'),os.path.join(tmp,'out.ms')
        open(fin,'w').write(','.join(map(str,gens))+'\n0\n'+',\n'.join(lines)+'\n')
        r=subprocess.run(['msolve','-f',fin,'-o',fout,'-t','1'],capture_output=True,text=True,timeout=timeout)
        out=open(fout).read()
    return out, f, t
def points(out):
    body='\n'.join(l for l in out.splitlines() if not l.startswith('#')).strip().rstrip(':')
    body=body.replace('[','(').replace(']',')')
    try: val=eval(body)
    except Exception: return None
    return val
if False:
    import pickle
    R=pickle.load(open(_os.path.join(_ROOT, 'results/stageB_11/set_00200.pkl'),'rb'))
    L=R['leaves'][4]; out,f,t=real_crit(L['x0'],L['basis']); print(out[:2000])

def analyse_points(L, timeout=300, lo=None, hi=None):
    out,f,t=real_crit(L['x0'],L['basis'],timeout)
    body='\n'.join(l for l in out.splitlines() if not l.startswith('#')).strip().rstrip(':').strip()
    v=eval(body.replace('^','**'))
    if v[0]!=0: return 'posdim'
    pts=v[1][1]
    x0=np.array([float(x) for x in L['x0']]); B=np.array([[float(x) for x in b] for b in L['basis']])
    res=[]
    for P in pts:
        tt=np.array([(a+b)/2 for a,b in P],float)
        X=(x0+tt@B).reshape(4,4); dt=np.linalg.det(X)
        if abs(dt)<1e-9: continue
        Xi=np.linalg.inv(X); Ms=[Xi@b.reshape(4,4) for b in B]
        G=np.array([[np.trace(a@b) for b in Ms] for a in Ms])
        ev=np.linalg.eigvalsh(G)
        res.append((round(dt,6), round(float(ev.max()),6), round(float(max(abs(np.trace(m)) for m in Ms)),9)))
    return res
