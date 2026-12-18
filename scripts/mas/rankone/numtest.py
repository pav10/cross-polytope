import pickle, sys, numpy as np, json
from scipy.optimize import minimize
R=pickle.load(open('leaves_832.pkl','rb'))
rows=[json.loads(l) for l in open('pipe_832.jsonl')]
targets=[r for r in rows if r.get('r') and not r['empty'] and r.get('R') and r['R'] not in ('D',)][:6]
emp=[r for r in rows if r.get('r') and r['empty']][:6]
rng=np.random.default_rng(0)
def run(i):
    L=R['leaves'][i]; x0=np.array([float(x) for x in L['x0']]); B=np.array([[float(x) for x in b] for b in L['basis']])
    f=lambda t: np.linalg.det((x0+t@B).reshape(4,4))
    found=[]
    for _ in range(300):
        t=rng.normal(size=len(B))*rng.choice([0.3,1,3])
        s=np.sign(f(t)) or 1
        res=minimize(lambda t: s*f(t) if s*f(t)>0 else 1e3*(1-s*f(t)), t, method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-12,'maxiter':20000})
        v=s*f(res.x)
        if v>0.05: found.append(round(s*v,4))
    from collections import Counter
    return Counter(found).most_common(6)
for r in targets: print('nonempty', r['leaf'], r['dim'], r['r'], r['R'][:60], run(r['leaf']))
for r in emp: print('empty', r['leaf'], r['dim'], r['r'], run(r['leaf']))
