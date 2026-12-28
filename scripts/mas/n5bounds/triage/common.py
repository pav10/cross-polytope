"""Shared helpers for the n = 5 triage (exact integer/Fraction arithmetic for all structural data).
Frame coordinates: Gamma = Z^n + G, G given by residues mod p; a point c = num/p with integer num.
"""
import json, os, itertools
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
T5 = F(781, 2000)                      # Cools-Govaert circulant det (n = 5), [P+C] STRATEGY_REVIEW §4
B_P = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}   # unconditional lower bounds for D_d (HIGHER_DIM §1.5)


def load_strata(n):
    if n == 4:
        S = json.load(open(os.path.join(REPO, 'data', 'strata.json')))
        return [{'id': i, 'p': s['p'], 'residues': s['residues']} for i, s in enumerate(S)]
    S = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/n5triage/s5.json')))['strata']
    return [{'id': i, 'p': s['p'], 'residues': s['residues']} for i, s in enumerate(S)]


def points_upto(G, p, n, r):
    """All numerators num (num = p*c, c in Gamma) with 0 < ||num||_1 <= r*p, one per +-pair
    (first nonzero coordinate positive).  r a Fraction.  Exact (integers)."""
    G = np.array(G, dtype=np.int64) % p
    R = r * p                                   # Fraction bound on ||num||_1
    tmax = int(np.floor(float(r))) + 1
    T = np.array(list(itertools.product(range(-tmax, tmax + 1), repeat=n)), dtype=np.int64)
    out = set()
    for g in G:
        V = g[None, :] + p * T
        N = np.abs(V).sum(1)
        V = V[(N > 0) & (N * R.denominator <= R.numerator)]
        for v in V:
            t = tuple(int(x) for x in v)
            fnz = next(x for x in t if x)
            if fnz < 0:
                t = tuple(-x for x in t)
            out.add(t)
    return sorted(out, key=lambda t: (sum(abs(x) for x in t), t))


def shell(G, p, n):
    """Shell vectors (||c||_1 = 1) of support >= 2, numerators, one per pair."""
    return [c for c in points_upto(G, p, n, F(1)) if sum(abs(x) for x in c) == p and sum(1 for x in c if x) >= 2]


def blocks(sh, n):
    """Components of the row graph: rows i, j have disjoint supports if some shell c has c_i c_j > 0 and some d has
    d_i d_j < 0 (THEORY_REVIEW §2, analyse5.py)."""
    adj = {i: set(range(n)) - {i} for i in range(n)}
    for c in sh:
        for d in sh:
            for i, j in itertools.combinations(range(n), 2):
                if c[i] * c[j] > 0 and d[i] * d[j] < 0:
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


def block_bound(G, p, n, comps):
    """det Lambda >= prod p_a D_{d_a} / p (HIGHER_DIM §1.5), exact; 0 for a single block."""
    if len(comps) == 1:
        return F(0)
    b = F(1)
    for I in comps:
        pa = sum(1 for r in G if all(r[k] % p == 0 for k in range(n) if k not in I))
        b *= pa * B_P[len(I)]
    return b / p


def column_patterns(sh, n):
    """Sign vectors s in {-1,0,1}^n allowed for one column of X by the forced shell: for every shell c, the
    nonzero values sign(c_i)*s_i over supp c all have the same sign (no cancellation, THEORY_REVIEW §2)."""
    pats = []
    for s in itertools.product((-1, 0, 1), repeat=n):
        ok = True
        for c in sh:
            vals = {np.sign(c[i]) * s[i] for i in range(n) if c[i] and s[i]}
            if 1 in vals and -1 in vals:
                ok = False; break
        if ok:
            pats.append(s)
    return pats


def effective_dim(pats, n):
    """max over n columns (each an allowed pattern) covering every row of (total support) - n.
    Also returns the maximal column support m and the number of allowed patterns of support m (up to the global
    sign of the column, which is a symmetry: X -> X diag(+-1) preserves all l1 norms)."""
    masks = {}
    for s in pats:
        mk = sum(1 << i for i in range(n) if s[i])
        sz = bin(mk).count('1')
        masks[mk] = max(masks.get(mk, -1), sz)
    full = (1 << n) - 1
    dp = {0: 0}
    for _ in range(n):
        nd = {}
        for cov, tot in dp.items():
            for mk, sz in masks.items():
                k = cov | mk
                if nd.get(k, -1) < tot + sz:
                    nd[k] = tot + sz
        dp = nd
    m = max(masks.values())
    nmax = sum(1 for s in pats if sum(1 for x in s if x) == m) // 2
    return dp.get(full, -10 ** 9) - n, m, nmax
