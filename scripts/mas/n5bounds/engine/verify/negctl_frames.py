"""Independent: from minmap restricted-descent lattices, find frames (n contacts, |det Q| = p) whose group
Z^n Q^{-1} is equivalent to the s5 stratum sid; report |det X| and a float admissibility recheck (own LLL-free
enumeration with a rigorous coefficient box from X^{-1} norms)."""
import json, itertools, os, sys, glob
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frames_in_strata import canon, group, S5, n
HERE = os.path.dirname(os.path.abspath(__file__))
MM = os.path.join(HERE, '../../minmap/results')
sids = [int(x) for x in sys.argv[1].split(',')]
want = {}
for sid in sids:
    s = S5[sid]; p = s['p']
    want[(p, canon({tuple(int(x) % p for x in r) for r in s['residues']}, p))] = sid
best = {}
for f in glob.glob(MM + '/*.jsonl'):
    for line in open(f):
        try: r = json.loads(line)
        except Exception: continue
        if r.get('sid') in sids and r.get('Y') is not None:
            if r['sid'] not in best or r['sdet'] < best[r['sid']]['sdet']: best[r['sid']] = r
out = {}
for sid, r in best.items():
    C = np.array(r['contacts']); Y = np.array(r['Y']); p = S5[sid]['p']
    found = None
    for idx in itertools.combinations(range(len(C)), n):
        Q = C[list(idx)]
        if int(round(abs(np.linalg.det(Q)))) != p: continue
        G = group(Q.tolist(), p)
        if want.get((p, canon(G, p))) == sid:
            found = Q; break
    if found is None:
        print(sid, 'no frame found'); continue
    X = found @ Y
    # admissibility recheck of L = Z^n Y: min l1 norm over coefficient box |a_i| <= 2*||Y^{-1} col||_inf-based bound
    Yi = np.linalg.inv(Y); Bd = [int(np.floor(2 * np.abs(Yi[:, i]).max() + 1e-9)) for i in range(n)]
    # a_i = (x Y^{-1})_i, |a_i| <= ||x||_1 * max_k |Yi[k,i]|  <= 2 max_k|Yi[k,i]| for ||x||_1 <= 2
    m = 1e9
    rngs = [range(-b, b + 1) for b in Bd]
    A = np.array(list(itertools.product(*rngs)))
    A = A[np.any(A != 0, axis=1)]
    nm = np.abs(A @ Y).sum(1); m = nm.min()
    print(sid, 'p', p, 'lattice det', r['det'], 'sdet', r['sdet'], '|detX|', abs(np.linalg.det(X)),
          'row l1', np.abs(X).sum(1).round(9).tolist(), 'min l1 on L', m, 'box', Bd, flush=True)
    out[sid] = dict(detX=abs(float(np.linalg.det(X))), minl1=float(m), Q=found.tolist())
json.dump(out, open(os.path.join(HERE, 'negctl_frames.json'), 'w'))
