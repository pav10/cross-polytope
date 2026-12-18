"""Rank-one directions in the direction space of a supporting-facet B1 leaf (exact, Fractions).
R_plain = span of rank-one u v^T in dir A'  (Lemma R: slice / dimension drop);
R_good  = span of rank-one u v^T in dir A' that also keep every closed (tie-side) coordinate of every
          non-frame contact c with c.u != 0 fixed (v_j = 0 where sigma_cj = rho_cj)  (Thm R1: leaf excluded).
"""
import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, _os.path.join(_ROOT, 'src'))
from cp4.exact import nullspace, rank

def flats(C):
    """All flats of the central arrangement {c^perp} in u-space: (S_F as frozenset of indices, basis of U_F)."""
    out = {}
    n = len(C)
    out[frozenset()] = [[F(int(i == j)) for j in range(4)] for i in range(4)]
    for r in (1, 2, 3):
        for sub in itertools.combinations(range(n), r):
            rows = [C[i] for i in sub]
            if rank(rows) != r:
                continue
            U = nullspace(rows, 4)
            SF = frozenset(i for i in range(n) if all(sum(C[i][k] * u[k] for k in range(4)) == 0 for u in U))
            if SF not in out:
                out[SF] = U
    return out

def leaf_rank_one(S, p, leaf, FL=None):
    C = [[F(x, p) for x in c] for c in S]
    if FL is None:
        FL = flats(C)
    rho = leaf.get('rho', {})
    res = {}
    for mode in ('plain', 'good'):
        vecs = []
        pairs = []
        for SF, U in FL.items():
            cons = []
            for i in range(len(S)):
                if i in SF:
                    continue
                s = leaf['signs'][i]
                cons.append([F(x) for x in s])
                if i in rho:
                    if mode == 'good':
                        for j in range(4):
                            if s[j] == rho[i][j]:
                                cons.append([F(int(k == j)) for k in range(4)])
                else:
                    for j in range(4):
                        if s[j] == 0:
                            cons.append([F(int(k == j)) for k in range(4)])
            L = nullspace(cons, 4) if cons else [[F(int(i == j)) for j in range(4)] for i in range(4)]
            if L:
                pairs.append((SF, len(U), len(L)))
                for u in U:
                    for v in L:
                        vecs.append([u[a] * v[b] for a in range(4) for b in range(4)])
        r = rank(vecs) if vecs else 0
        res[mode] = (r, vecs)
    return res

def in_V(leaf, vec, S, p):
    """check vec (16 entries, D = u v^T) satisfies homogeneous leaf equations: basis span test"""
    B = [list(b) for b in leaf['basis']]
    return rank(B + [vec]) == rank(B) if B else all(x == 0 for x in vec)
