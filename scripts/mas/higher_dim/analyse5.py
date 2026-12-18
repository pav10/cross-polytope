import json, sys, numpy as np
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
sys.path.insert(0, '.')
from strata_n import Sym, lift_candidates
n = int(sys.argv[1]); D = json.load(open(sys.argv[2]))['strata']
sym = Sym(n)
# lower bounds b_d for min det of admissible d-dim lattice (min l1 = 2)
B_P = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}          # [P]/[Cite]: Minkowski, Minkowski octahedron, Cor 1.4
B_Z = dict(B_P); B_Z[4] = F(80822, 100000)                    # conditional on Theorem Z (D* > 0.80822)
T = F(sys.argv[3])  # threshold: 81/100 for n=4, 1/2 for n=5 (axis lattice 2*Gamma_64)
def shell(G, p):
    out = []
    for r in G:
        opts = [[int(r[k]), int(r[k]) - p] if r[k] else [0] for k in range(n)]
        for num in product(*opts):
            if sum(abs(x) for x in num) == p and sum(1 for x in num if x) >= 2:
                m = tuple(-x for x in num); out.append(max(tuple(num), m))
    return sorted(set(out))
def blocks(sh):
    adj = {i: set(range(n)) - {i} for i in range(n)}
    for c in sh:
        for d in sh:
            for i, j in combinations(range(n), 2):
                if c[i] * c[j] > 0 and d[i] * d[j] < 0:
                    adj[i].discard(j); adj[j].discard(i)
    seen = set(); comps = []
    for i in range(n):
        if i in seen: continue
        st = [i]; comp = set()
        while st:
            v = st.pop()
            if v in comp: continue
            comp.add(v); st.extend(adj[v] - comp)
        seen |= comp; comps.append(sorted(comp))
    return comps
def sub_index(G, p, I):
    return sum(1 for r in G if all(r[k] == 0 for k in range(n) if k not in I))
rows = []
for idx, s in enumerate(D):
    p = s['p']; G = np.array(s['residues'])
    sh = shell(G.tolist(), p)
    comps = blocks(sh)
    bP = F(1); bZ = F(1)
    for I in comps:
        pa = sub_index(G.tolist(), p, I)
        bP *= pa * B_P.get(len(I), F(0)); bZ *= pa * B_Z.get(len(I), F(0))
    bP /= p; bZ /= p
    if len(comps) == 1: bP = bZ = F(0)
    pos = [c for c in sh if all(x > 0 for x in c) or all(x < 0 for x in c)]
    layer = any(len([x for x in c if x]) == n for c in pos) and all(sum(r) % p == 0 for r in G.tolist())
    maxsupp = max([sum(1 for x in c if x) for c in sh], default=0)
    typ = 'empty' if not sh else ('blocks' if len(comps) > 1 else ('facet>=3' if maxsupp >= 3 else 'pairs-only'))
    rows.append(dict(id=idx, p=p, shell=len(sh), comps=[len(I) for I in comps], bP=bP, bZ=bZ, layer=layer, typ=typ))
exP = [r for r in rows if r['bP'] > T]; exZ = [r for r in rows if r['bZ'] > T]
print('strata', len(rows))
print('types', Counter(r['typ'] for r in rows))
print('block patterns', Counter(tuple(sorted(r['comps'])) for r in rows))
print('excluded by forced-support blocks (unconditional, > 1/2):', len(exP), ' conditional on Thm Z:', len(exZ))
print('layer hypothesis holds (det >= 35/96 only):', sum(r['layer'] for r in rows))
rem = [r for r in rows if r['bP'] <= T]
print('remaining after blocks:', len(rem), 'types', Counter(r['typ'] for r in rem))
print('remaining by p:', sorted(Counter(r['p'] for r in rem).items()))
json.dump([{k: (str(v) if isinstance(v, F) else v) for k, v in r.items()} for r in rows], open(f'analysis{n}.json', 'w'))
