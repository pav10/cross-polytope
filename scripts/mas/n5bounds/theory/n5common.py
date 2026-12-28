"""Common exact data for the n = 5 structural exclusions (track n5bounds/theory).

Everything here is exact (integers / Fractions).  Conventions (STATUS §0, n = 5): frame X with rows minimal,
||X_i||_1 = 2; Gamma = Lambda X^{-1} = Z^5 + G, G = residues mod p (s5.json); det Lambda = |det X| / p.

Constants (lower bounds for D_d = min det of an admissible lattice in (R^d, l1), min norm 2):
  D_1 = D_2 = 2 [P], D_3 = 38/27 [Cite Minkowski 1904], D_4 >= 2/3 [P, Minkowski: vol C_4 = 2/3];
  conditional on Theorem Z: D_4 >= 80822/100000 (D* = 0.80822000090...).
"""
import json, os
from fractions import Fraction as F
from itertools import product, combinations

HERE = os.path.dirname(os.path.abspath(__file__))
S5 = os.path.join(HERE, '..', '..', 'small_index', 'theory', 's5.json')
T = F(781, 2000)
N = 5
D_UNCOND = {0: F(1), 1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}
D_COND = dict(D_UNCOND); D_COND[4] = F(80822, 100000)
# the 8 strata carrying certified p >= 5 local minima (SMALL_INDEX §3) and their best det [Num]
LOCALMIN = {25: 0.40221668, 26: 0.40421258, 37: 0.40623243, 47: 0.40772730, 45: 0.40840989,
            39: 0.41074284, 38: 0.41231584, 79: 0.41329654}


def load():
    D = json.load(open(S5))['strata']
    return [dict(id=i, p=s['p'], G=[tuple(r) for r in s['residues']]) for i, s in enumerate(D)]


def lifts(r, p):
    """all representatives c of residue r with entries in [-1, 1] (as integer numerators over p)."""
    opts = []
    for x in r:
        x %= p
        opts.append([0, p, -p] if x == 0 else [x, x - p])
    return [c for c in product(*opts)]


def shell(G, p, minsupp=1):
    """shell vectors c in Gamma with ||c||_1 = 1 (numerators over p), one per +- pair, support >= minsupp."""
    out = set()
    for r in G:
        for c in lifts(r, p):
            if sum(abs(x) for x in c) == p and sum(1 for x in c if x) >= minsupp:
                m = tuple(-x for x in c)
                out.add(max(c, m))
    return sorted(out)


def relations(sh, n=N):
    """forced sign relations between frame rows from the shell: rel[(i,j)] = set of signs s such that
    X_i and s*X_j must be coordinatewise sign-compatible (both signs => disjoint supports)."""
    rel = {}
    for c in sh:
        S = [i for i in range(n) if c[i]]
        for i, j in combinations(S, 2):
            s = 1 if c[i] * c[j] > 0 else -1
            rel.setdefault((i, j), set()).add(s)
    return rel


def disjoint_pairs(sh, n=N):
    rel = relations(sh, n)
    return sorted(k for k, v in rel.items() if len(v) == 2)


def blocks(sh, n=N):
    dis = set(disjoint_pairs(sh, n))
    adj = {i: {j for j in range(n) if j != i and (min(i, j), max(i, j)) not in dis} for i in range(n)}
    seen, comps = set(), []
    for i in range(n):
        if i in seen:
            continue
        st, comp = [i], set()
        while st:
            v = st.pop()
            if v in comp:
                continue
            comp.add(v); st.extend(adj[v] - comp)
        seen |= comp; comps.append(sorted(comp))
    return comps


def sub_order(G, I, n=N):
    """|G cap R^I| : residues vanishing outside I."""
    return sum(1 for r in G if all(r[k] == 0 for k in range(n) if k not in I))


def block_bound(G, p, comps, Dd):
    if len(comps) == 1:
        return F(0)
    b = F(1)
    for I in comps:
        b *= sub_order(G, I) * Dd[len(I)]
    return b / p


def lee(r, p):
    return F(sum(min(x % p, p - x % p) for x in r), p)
