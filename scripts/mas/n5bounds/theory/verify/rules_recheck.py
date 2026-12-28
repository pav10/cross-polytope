"""Independent recheck (verify track) of R1 (block rule) and R5 (1+4 induction) at T = 781/2000, own code.
Shell: Gamma points c with ||c||_1 = 1, found by enumerating every residue's lifts with entries in (-1,1] U {-1}.
Blocks: components of 'not forced disjoint' (a pair is forced disjoint iff shell vectors force both relative signs).
R1: det >= prod_a |G cap R^{I_a}| D_{|I_a|} / p.  R5: 1+4, det >= 2|H| b(s(H))/p over subgroups H of G_B.
Compares with status_p5.json of the theory track."""
import json, itertools
from fractions import Fraction as F
H = '/home/user/cross-polytope'
S5 = json.load(open(H + '/scripts/mas/small_index/theory/s5.json'))['strata']
S4 = json.load(open(H + '/data/strata.json')); S4 = S4['strata'] if isinstance(S4, dict) else S4
ST = {r['id']: r for r in json.load(open(H + '/scripts/mas/n5bounds/theory/results/status_p5.json'))}
T = F(781, 2000)
D = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}
EXC4 = {20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 28, 31, 12, 13, 16, 18, 19, 6, 7, 25, 30, 8,
        9, 10, 14, 15, 17}   # copied from cp4.strata.EXCLUDED_REALIZATIONS (read, not imported)

def comps(G, p, n):
    rel = {}
    for g in G:
        opts = [[0] if x % p == 0 else [x % p, x % p - p] for x in g]
        for c in itertools.product(*opts):
            if sum(map(abs, c)) != p:
                continue
            S = [i for i in range(n) if c[i]]
            for a, b in itertools.combinations(S, 2):
                rel.setdefault((a, b), set()).add((c[a] > 0) == (c[b] > 0))
    lab = list(range(n))
    for a in range(n):
        for b in range(a + 1, n):
            if len(rel.get((a, b), ())) < 2:
                la, lb = lab[a], lab[b]
                lab = [la if x == lb else x for x in lab]
    out = {}
    for i in range(n):
        out.setdefault(lab[i], []).append(i)
    return sorted(out.values())

def canon(G, p, n):
    return min(tuple(sorted(tuple((sg[k] * g[pm[k]]) % p for k in range(n)) for g in G))
               for pm in itertools.permutations(range(n)) for sg in itertools.product((1, -1), repeat=n))

K4 = {}
for i, s in enumerate(S4):
    K4[(s['p'], canon([tuple(r) for r in s['residues']], s['p'], 4))] = i

def subgroups(E, p, d):
    E = sorted(E); z = tuple([0] * d); out = set()
    for gens in itertools.combinations_with_replacement(E, 3):
        Hs = {z}; ch = True
        while ch:
            ch = False
            for h in list(Hs):
                for g in gens:
                    t = tuple((x + y) % p for x, y in zip(h, g))
                    if t not in Hs:
                        Hs.add(t); ch = True
        out.add(frozenset(Hs))
    return out

r1 = set(); r5 = set(); mism = []
for sid, s in enumerate(S5):
    p = s['p']
    if p < 5:
        continue
    G = [tuple(r) for r in s['residues']]
    C = comps(G, p, 5)
    b = F(0)
    if len(C) > 1:
        b = F(1)
        for I in C:
            b *= sum(1 for g in G if all(g[k] % p == 0 for k in range(5) if k not in I)) * D[len(I)]
        b /= p
    if b > T:
        r1.add(sid)
    elif sorted(map(len, C)) == [1, 4]:
        B = [I for I in C if len(I) == 4][0]
        GB = {tuple(g[k] % p for k in B) for g in G if all(g[k] % p == 0 for k in range(5) if k not in B)}
        best = F(0)
        for Hs in subgroups(GB, p, 4):
            m = len(Hs)
            res = [tuple((x * m // p) % m for x in h) for h in Hs]
            key = (m, canon(res, m, 4))
            if key not in K4:
                continue   # not one of the 39 n=4 strata: use Minkowski 2/3
            bb = F(81, 100) if K4[key] in EXC4 else F(2, 3)
            best = max(best, 2 * m * bb / p)
        if best > T:
            r5.add(sid)
    st = ST[sid]['status']
    mine = 'R1' if sid in r1 else ('R5' if sid in r5 else None)
    if (st in ('R1', 'R5')) != (mine is not None) or (mine and mine != st):
        mism.append((sid, st, mine))
print('R1', len(r1), 'R5', len(r5), sorted(r5))
print('mismatches vs theory track:', mism)
print('local-min strata in my exclusions:', sorted({25, 26, 37, 38, 39, 45, 47, 79} & (r1 | r5)))
