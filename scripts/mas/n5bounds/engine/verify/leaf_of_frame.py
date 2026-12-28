"""Independent soundness probe: a known admissible frame X (|det X| > pT) of stratum sid must, after mapping into
the s5 representative and into some case M (column signed permutation), land only in leaves whose certificate is a
determinant lower bound (vdet/tdet/lpdet/lpdetH). A leaf with an emptiness certificate (dom/vinf/vvec/lpinf/mink/
tmink) containing X would contradict admissibility. Also re-evaluates the vector certificates at X numerically."""
import json, itertools, os, sys, pickle
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frames_in_strata import group, S5, n
HERE = os.path.dirname(os.path.abspath(__file__))
F = json.load(open(os.path.join(HERE, 'negctl_frames.json')))
MM = os.path.join(HERE, '../../minmap/results')
import glob
def lattice_Y(sid, Q):
    best = None
    for f in glob.glob(MM + '/*.jsonl'):
        for line in open(f):
            try: r = json.loads(line)
            except Exception: continue
            if r.get('sid') == sid and r.get('Y') is not None and (best is None or r['sdet'] < best['sdet']): best = r
    return np.array(best['Y'])
tol = 1e-7
for sid_s, info in F.items():
    sid = int(sid_s); p = S5[sid]['p']; Gs = {tuple(int(x) % p for x in r) for r in S5[sid]['residues']}
    Q = np.array(info['Q']); Y = lattice_Y(sid, Q); X = Q @ Y
    G = group(Q.tolist(), p)
    D = pickle.load(open(os.path.join(HERE, f'../out/d5/s{sid}.pkl'), 'rb')); N = D['meta']['N']
    hitsk = {}; nland = 0
    for perm in itertools.permutations(range(n)):
        for sg in itertools.product((1, -1), repeat=n):
            T = np.zeros((n, n), int)
            for i in range(n): T[i, perm[i]] = sg[i]
            if {tuple(int(x) % p for x in np.array(r) @ T.T) for r in G} != Gs: continue
            Xp = T @ X
            for r in D['res']:
                M = np.array(r['M'])
                for cp in itertools.permutations(range(n)):
                    # column j of Xp goes to column cp[j]; choose column sign to match M
                    Z = np.zeros((n, n)); ok = True
                    for j in range(n):
                        col = Xp[:, j]; m = M[:, cp[j]]; good = None
                        for s in (1, -1):
                            c = s * col
                            if all(abs(c[i]) < tol or (m[i] != 0 and np.sign(c[i]) == m[i]) for i in range(n)):
                                good = c; break
                        if good is None: ok = False; break
                        Z[:, cp[j]] = good
                    if not ok: continue
                    v = []
                    for i in range(n):
                        Ti = [k for k in range(n) if M[i][k]]
                        v += [abs(Z[i][k]) * N for k in Ti[:-1]]
                    for lo, hi, cert in r['leaves']:
                        if all(l - 1e-6 <= x <= h + 1e-6 for x, l, h in zip(v, lo, hi)):
                            nland += 1; hitsk[cert[0]] = hitsk.get(cert[0], 0) + 1
                            if cert[0] in ('vinf', 'vvec'):
                                a = np.array(cert[1], float) / p
                                print('  VECTOR cert at X: ||aX||_1 =', np.abs(a @ Z).sum(), flush=True)
    print(sid, 'p', p, '|detX|', abs(np.linalg.det(X)), 'pT', p * 781 / 2000, 'landings', nland, 'cert kinds', hitsk, flush=True)
