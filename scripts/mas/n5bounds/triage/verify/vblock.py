"""Independent recheck of the block rule (own code; reads only s5.json). Exact Fractions."""
import json, itertools, sys, os
from fractions import Fraction as F
REPO = '/home/user/cross-polytope'
S = json.load(open(f'{REPO}/scripts/mas/small_index/n5triage/s5.json'))['strata']
n = 5
def shell(G, p):
    out = []
    for g in G:
        g = [x % p for x in g]
        # c = num/p with num_k in {g_k, g_k - p}; norm exactly 1 => sum|num| = p
        for ch in itertools.product(*[(x, x - p) if x else (0,) for x in g]):
            if sum(abs(x) for x in ch) == p and sum(1 for x in ch if x) >= 2:
                out.append(ch)
    return out
def comps_of(sh):
    disj = set()
    for i, j in itertools.combinations(range(n), 2):
        pos = any(c[i] * c[j] > 0 for c in sh); neg = any(c[i] * c[j] < 0 for c in sh)
        if pos and neg: disj.add((i, j))
    # components of graph with edges = pairs not proven disjoint
    par = list(range(n))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for i, j in itertools.combinations(range(n), 2):
        if (i, j) not in disj: par[f(i)] = f(j)
    C = {}
    for i in range(n): C.setdefault(f(i), []).append(i)
    return list(C.values())
def bound(G, p, comps, D4):
    if len(comps) == 1: return F(0)
    D = {1: F(2), 2: F(2), 3: F(38, 27), 4: D4}
    b = F(1)
    for I in comps:
        pa = sum(1 for g in G if all(g[k] % p == 0 for k in range(n) if k not in I))
        b *= pa * D[len(I)]
    return b / p
# sanity: residues are a group of order p
for s in S:
    G = set(tuple(x % s['p'] for x in g) for g in s['residues'])
    assert len(G) == s['p'] and len(s['residues']) == s['p']
    for a in G:
        for b in G: assert tuple((x + y) % s['p'] for x, y in zip(a, b)) in G
rows = []
for i, s in enumerate(S):
    sh = shell(s['residues'], s['p']); cm = comps_of(sh)
    rows.append((i, s['p'], sorted(len(c) for c in cm), bound(s['residues'], s['p'], cm, F(2, 3)),
                 bound(s['residues'], s['p'], cm, F(80822, 100000)), len(sh)))
for T in (F(781, 2000), F(1268, 3125), F(1, 2)):
    print('T', T, 'excl all', sum(r[3] > T for r in rows), 'excl p>=5', sum(r[3] > T for r in rows if r[1] >= 5),
          'excl p<5', sum(r[3] > T for r in rows if r[1] < 5), ' (>=):', sum(r[3] >= T for r in rows))
T = F(781, 2000)
print('p>=5:', sum(r[1] >= 5 for r in rows))
print('new under Z:', [(r[0], r[1], r[2], str(r[4])) for r in rows if r[4] > T and not r[3] > T])
LM = [25, 26, 37, 38, 39, 45, 47, 79]
print('locmin strata:', [(r[0], r[1], r[2], str(r[3]), 'shell', r[5]) for r in rows if r[0] in LM])
json.dump([dict(id=r[0], p=r[1], comps=r[2], b=str(r[3]), bZ=str(r[4]), shell=r[5]) for r in rows], open('vblock.json', 'w'))
