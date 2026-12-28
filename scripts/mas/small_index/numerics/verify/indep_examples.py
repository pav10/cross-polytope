"""Independent checks of results/examples_p_ge5.json (no certify.py, no strata_n.py):
 - p and #frames from the stored contacts (exact integer dets via sympy);
 - stratum of every max-det frame by brute-force canonical form (min over the 3840 signed permutations)
   against s5.json;
 - [Num] own short-vector enumeration at the stored float Y: minimal vectors == stored contacts, lambda_1 ~ 2;
 - [Num] own float KKT: LP max min-multiplier (pieces with zero coordinates: all sign choices)."""
import json, itertools, sys, collections
import numpy as np, sympy as sp
from scipy.optimize import linprog
EX = json.load(open(sys.argv[1]))
S5 = json.load(open('../../../strategy_review/frontD/s5.json')); S5 = S5['strata'] if isinstance(S5, dict) else S5
n = 5
SP = [(perm, sg) for perm in itertools.permutations(range(n)) for sg in itertools.product((1, -1), repeat=n)]
def canon(G, p):
    best = None
    for perm, sg in SP:
        H = tuple(sorted(tuple((sg[i] * g[perm[i]]) % p for i in range(n)) for g in G))
        if best is None or H < best: best = H
    return best
cmap = collections.defaultdict(dict)
for sid, s in enumerate(S5):
    if s['p'] in (5, 6, 7, 8):
        c = canon([tuple(r) for r in s['residues']], s['p'])
        assert c not in cmap[s['p']], ('duplicate stratum', sid)
        cmap[s['p']][c] = sid
def group(T, p):
    Ti = sp.Matrix(T).inv()
    gens = [tuple(int((Ti[i, j] * p) % p) for j in range(n)) for i in range(n)]
    G = {tuple([0] * n)}; fr = list(G)
    while fr:
        new = []
        for g in fr:
            for h in gens:
                x = tuple((a + b) % p for a, b in zip(g, h))
                if x not in G: G.add(x); new.append(x)
        fr = new
    assert len(G) == p
    return G
def shortvecs(Y, R):
    Yi = np.linalg.inv(Y)
    b = [int(np.floor(R * np.abs(Yi[:, i]).max() + 1e-9)) for i in range(n)]
    grid = np.array(np.meshgrid(*[np.arange(-x, x + 1) for x in b], indexing='ij')).reshape(n, -1).T
    V = grid @ Y; N = np.abs(V).sum(1)
    m = (N <= R) & (np.abs(grid).sum(1) > 0)
    return grid[m], N[m]
pc = collections.Counter(); strc = collections.Counter(); allok = True
for e in EX:
    C = [tuple(q) for q in e['contacts']]; Y = np.array(e['Y'])
    best = 0; cnt = 0; fr = []
    for T in itertools.combinations(C, n):
        d = abs(int(sp.Matrix(T).det()))
        if d > best: best, cnt, fr = d, 1, [T]
        elif d == best: cnt += 1; fr.append(T)
    sids = collections.Counter(cmap[best].get(canon(group(T, best), best)) for T in fr)
    Q, N = shortvecs(Y, 2.05)
    lam1 = N.min(); mins = {tuple(q) for q, x in zip(Q, N) if x < 2 + 1e-7}
    cs = set(C) | {tuple(-x for x in q) for q in C}
    second = N[N > 2 + 1e-7].min() if (N > 2 + 1e-7).any() else None
    # float KKT
    V = np.array(C) @ Y; Z = np.abs(V) < 1e-6; zl = list(zip(*np.nonzero(Z)))
    g = (abs(np.linalg.det(Y)) * np.linalg.inv(Y).T).ravel()
    lmins = []
    for u in itertools.product((1, -1), repeat=len(zl)):
        Sg = np.sign(V); 
        for (k, j), uu in zip(zl, u): Sg[k, j] = uu
        B = np.array([np.outer(C[k], Sg[k]).ravel() for k in range(len(C))])
        m = len(C)
        res = linprog(np.r_[np.zeros(m), -1], A_eq=np.c_[B.T, np.zeros(n * n)], b_eq=g,
                      A_ub=np.c_[-np.eye(m), np.ones(m)], b_ub=np.zeros(m), bounds=[(None, None)] * m + [(None, 1)], method='highs')
        lmins.append(res.x[-1] if res.status == 0 else -1)
    ok = (best == e['p'] and cnt == e['nframes'] and dict((str(k), v) for k, v in sids.items()) == e['frame_strata']
          and abs(lam1 - 2) < 1e-8 and mins == cs and min(lmins) > 0)
    allok &= ok
    pc[best] += 1
    for k in sids: strc[k] += 1
    print(f"det={e['det']:.8f} p={best} frames={cnt} strata={dict(sids)} lam1-2={lam1-2:.1e} mins==contacts={mins==cs} "
          f"2nd={second} zeros={len(zl)} floatKKT_minlam={min(lmins):.3g} {'OK' if ok else 'MISMATCH'}", flush=True)
print('p counts', dict(pc)); print('minima per stratum', dict(strc)); print('ALL OK' if allok else 'SOME MISMATCH')
