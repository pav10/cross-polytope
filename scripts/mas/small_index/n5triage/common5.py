"""Shared helpers for the n = 5 small-index triage (exact arithmetic unless marked float).

Conventions (STATUS §0 with 4 -> n): frame X (rows minimal, ||X_i||_1 = 2), Gamma = Lambda X^{-1} ⊇ Z^n of index p,
frame-coordinate points stored as integer numerators p*c.  Strata from scripts/mas/higher_dim/strata_n.py.
"""
import os, sys, json
from fractions import Fraction as F
from itertools import product, combinations
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'src'))
sys.path.insert(0, os.path.join(REPO, 'scripts', 'mas', 'higher_dim'))
from strata_n import Sym, lift_candidates          # noqa: E402
from cp4.exact import det as edet, inv as einv     # noqa: E402

N = 5
T = F(781, 2000)                      # threshold: Cools-Govaert circulant circ(-1,-4,4,5,6), [P+C] frontD/cg5.py
B_P = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}     # unconditional lower bounds D_d (Minkowski; D_4 >= 2/3)
B_Z = dict(B_P); B_Z[4] = F(80822, 100000)              # conditional on Theorem Z (D_4 = D* > 0.80822)


def load_strata(path=None):
    path = path or os.path.join(HERE, 's5.json')
    if not os.path.exists(path):
        path = os.path.join(REPO, 'scripts', 'mas', 'strategy_review', 'frontD', 's5.json')
    return json.load(open(path))['strata']


def shell(G, p, n=N):
    """Forced unit shell with support >= 2 (numerators, one per ± pair) -- as analyse5.py."""
    out = []
    for r in G:
        opts = [[int(r[k]), int(r[k]) - p] if r[k] else [0] for k in range(n)]
        for num in product(*opts):
            if sum(abs(x) for x in num) == p and sum(1 for x in num if x) >= 2:
                m = tuple(-x for x in num); out.append(max(tuple(num), m))
    return sorted(set(out))


def disjoint_pairs(sh, n=N):
    """Pairs of frame rows forced to have disjoint supports (THEORY_REVIEW §2: c_i c_j > 0 and d_i d_j < 0)."""
    out = set()
    for c in sh:
        for d in sh:
            for i, j in combinations(range(n), 2):
                if c[i] * c[j] > 0 and d[i] * d[j] < 0:
                    out.add((i, j))
    return sorted(out)


def blocks(sh, n=N):
    dis = set(disjoint_pairs(sh, n))
    adj = {i: set(range(n)) - {i} for i in range(n)}
    for i, j in dis:
        adj[i].discard(j); adj[j].discard(i)
    seen = set(); comps = []
    for i in range(n):
        if i in seen:
            continue
        st = [i]; comp = set()
        while st:
            v = st.pop()
            if v in comp:
                continue
            comp.add(v); st.extend(adj[v] - comp)
        seen |= comp; comps.append(sorted(comp))
    return comps


def sub_index(G, p, I, n=N):
    return sum(1 for r in G if all(r[k] == 0 for k in range(n) if k not in I))


def block_bounds(G, p, n=N):
    sh = shell(G, p, n)
    comps = blocks(sh, n)
    bP = F(1); bZ = F(1)
    for I in comps:
        pa = sub_index(G, p, I, n)
        bP *= pa * B_P[len(I)] if len(I) in B_P else F(0)
        bZ *= pa * B_Z[len(I)] if len(I) in B_Z else F(0)
    bP /= p; bZ /= p
    if len(comps) == 1:
        bP = bZ = F(0)
    maxsupp = max([sum(1 for x in c if x) for c in sh], default=0)
    typ = 'empty' if not sh else ('blocks' if len(comps) > 1 else ('facet>=3' if maxsupp >= 3 else 'pairs-only'))
    return dict(shell=sh, comps=comps, bP=bP, bZ=bZ, typ=typ, maxsupp=maxsupp)


def group_from_Qinv(Q):
    """Q: integer n×n coefficient rows (frame vectors in a basis), p = |det Q|.  Residue group of Gamma = Z^n Q^{-1}
    as numerators mod p (exact)."""
    n = len(Q)
    p = abs(edet([[F(x) for x in r] for r in Q]))
    assert p.denominator == 1
    p = int(p)
    Qi = einv([[F(x) for x in r] for r in Q])
    gens = []
    for r in Qi:
        g = tuple(int(x * p) % p for x in r)
        assert all((x * p).denominator == 1 for x in r)
        gens.append(g)
    seen = {tuple([0] * n)}; pend = [tuple([0] * n)]
    while pend:
        v = pend.pop()
        for g in gens:
            w = tuple((a + b) % p for a, b in zip(v, g))
            if w not in seen:
                seen.add(w); pend.append(w)
    return p, np.array(sorted(seen), dtype=np.int64)
