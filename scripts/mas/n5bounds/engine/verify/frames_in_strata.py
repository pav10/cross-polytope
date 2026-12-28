"""Independent (no engine code): enumerate all frames of known admissible n=5 lattices (numerical minima of
sum5.json), compute their stratum (residue group of Z^n Q^{-1} up to signed permutations), and report frames
lying in the target strata (the d<=5 list of the engine track). Output: verify/frames_hits.json"""
import json, itertools, os, sys
import numpy as np
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '../../../../..'))
S5 = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/n5triage/s5.json')))['strata']
SUM = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/numerics/results/sum5.json')))
summ = json.load(open(os.path.join(HERE, '..', 'summary_d5.json')))
targets = sorted(int(k) for k in summ)
n = 5
SP = [(pm, sg) for pm in itertools.permutations(range(n)) for sg in itertools.product((1, -1), repeat=n)]

def canon(G, p):
    best = None
    for pm, sg in SP:
        H = []
        for r in G:
            d = [0]*n
            for i in range(n):
                d[pm[i]] = (r[i]*sg[i]) % p
            H.append(tuple(d))
        H = tuple(sorted(H))
        if best is None or H < best: best = H
    return best

def inv_int(Q):
    M = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(Q)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0); M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]; M[c] = [x/pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f*b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]

def group(Q, p):
    Qi = inv_int(Q); gens = [tuple(int(x*p) % p for x in r) for r in Qi]
    for g in gens: assert all((x*p).denominator == 1 for x in Qi[gens.index(g)])
    seen = {tuple([0]*n)}; todo = list(seen)
    while todo:
        v = todo.pop()
        for g in gens:
            w = tuple((a+b) % p for a, b in zip(v, g))
            if w not in seen: seen.add(w); todo.append(w)
    assert len(seen) == p
    return seen

tkeys = {}
for sid in targets:
    s = S5[sid]; p = s['p']
    tkeys.setdefault(p, {})[canon({tuple(int(x) % p for x in r) for r in s['residues']}, p)] = sid
print('target canon keys done', flush=True)
hits = []; cache = {}
for mi, m in enumerate(SUM['minima']):
    C = np.array(m['contacts']); Y = np.array(m['Y'])
    for idx in itertools.combinations(range(len(C)), n):
        Q = C[list(idx)]; p = int(round(abs(np.linalg.det(Q))))
        if p not in tkeys: continue
        G = frozenset(group(Q.tolist(), p))
        if G not in cache: cache[G] = tkeys[p].get(canon(G, p))
        sid = cache[G]
        if sid is not None:
            X = Q @ Y
            hits.append(dict(minimum=mi, det=m['det'], p=p, sid=sid, detX=abs(float(np.linalg.det(X))),
                             rownorms=[float(np.abs(r).sum()) for r in X], Q=Q.tolist()))
    if mi % 25 == 0: print('minimum', mi, 'hits', len(hits), flush=True)
json.dump(hits, open(os.path.join(HERE, 'frames_hits.json'), 'w'))
from collections import Counter
print('hits', len(hits), Counter(h['sid'] for h in hits).most_common())
best = {}
for h in hits:
    if h['sid'] not in best or h['det'] < best[h['sid']]['det']: best[h['sid']] = h
for sid, h in sorted(best.items()):
    print(sid, 'p', h['p'], 'lattice det', round(h['det'], 6), '|detX|', round(h['detX'], 5), 'pT', h['p']*781/2000)
