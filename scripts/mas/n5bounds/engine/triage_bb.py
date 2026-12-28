"""Triage of the n = 5 strata for the box branch-and-bound: forced unit shell, disjoint-support pairs, sign
constraints, effective parameter dimension, block bound at T = 781/2000.  Exact (integers/Fractions).

Facts used (THEORY_REVIEW §2, dimension-free [P]): if c in Gamma has ||c||_1 = 1 then ||cX||_1 <= sum |c_i| 2 = 2,
and admissibility forces equality, i.e. for every column k the numbers c_i X_ik (i in supp c) are all >= 0 or all
<= 0 (no cancellation).  Two shell vectors c, d with c_i c_j > 0 and d_i d_j < 0 force supp X_i n supp X_j = 0.
A row on the closed face F(T, s) of the l1 sphere of radius 2 has |T| - 1 parameters; the effective dimension of a
stratum is max over support assignments (T_1..T_n) compatible with the disjoint pairs of sum (|T_r| - 1).

Usage: python3 triage_bb.py [out.json]   (~seconds)
"""
import json, sys, os
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
S5 = os.path.join(REPO, 'scripts/mas/small_index/n5triage/s5.json')
N = 5
T = F(781, 2000)
B_P = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}


def shell(G, p, n=N):
    """All c in Gamma with ||c||_1 = 1 and support >= 2, numerators over p, one per +- pair."""
    out = set()
    for r in G:
        opts = [[int(r[k]), int(r[k]) - p] if r[k] else [0] for k in range(n)]
        for num in product(*opts):
            if sum(abs(x) for x in num) == p and sum(1 for x in num if x) >= 2:
                m = tuple(-x for x in num); out.add(max(tuple(num), m))
    return sorted(out)


def disjoint_pairs(sh, n=N):
    out = set()
    for c in sh:
        for d in sh:
            for i, j in combinations(range(n), 2):
                if c[i] * c[j] > 0 and d[i] * d[j] < 0:
                    out.add((i, j))
    return sorted(out)


def eff_dim(dis, n=N):
    """max sum(|T_r|-1) over nonempty supports with T_i n T_j = 0 for (i,j) in dis; and the number of maximal
    support assignments (a coarse case count before signs and symmetry)."""
    best = -1
    subsets = [s for s in range(1, 1 << n)]
    pc = [bin(s).count('1') for s in range(1 << n)]
    # columns are independent: each column k chooses the set of rows using it, which must be an independent set
    # of the conflict graph; dim = sum_k |R_k| - n, rows nonempty.  max = n * alpha - n if alpha-sets can cover.
    adj = [0] * n
    for i, j in dis:
        adj[i] |= 1 << j; adj[j] |= 1 << i
    ind = [s for s in range(1, 1 << n) if all(not (s >> i & 1) or not (adj[i] & s) for i in range(n))]
    maxind = [s for s in ind if not any(t != s and (t & s) == s for t in ind)]
    alpha = max(pc[s] for s in ind)
    # maximum: each column takes a maximum independent set; rows must be covered by the union over columns.
    best = 0
    for cols in product(maxind, repeat=n):
        u = 0
        for s in cols:
            u |= s
        if u == (1 << n) - 1:
            best = max(best, sum(pc[s] for s in cols) - n)
    return best, alpha, len(maxind)


def sub_index(G, I, n=N):
    return sum(1 for r in G if all(r[k] == 0 for k in range(n) if k not in I))


def blocks(dis, n=N):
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


def main():
    D = json.load(open(S5))['strata']
    rows = []
    for sid, s in enumerate(D):
        p, G = s['p'], s['residues']
        sh = shell(G, p); dis = disjoint_pairs(sh)
        comps = blocks(dis)
        b = F(0)
        if len(comps) > 1:
            b = F(1)
            for I in comps:
                b *= sub_index(G, I) * B_P.get(len(I), F(0))
            b /= p
        d, alpha, nmax = eff_dim(dis)
        maxsupp = max([sum(1 for x in c if x) for c in sh], default=0)
        rows.append(dict(id=sid, p=p, nshell=len(sh), ndis=len(dis), dis=dis, comps=comps, block=str(b),
                         block_excl=b > T, dim=d, alpha=alpha, maxsupp=maxsupp))
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'triage_bb.json')
    json.dump(dict(T=str(T), rows=rows), open(out, 'w'))
    hi = [r for r in rows if r['p'] >= 5]
    print('strata', len(rows), 'with p>=5', len(hi), 'block-excluded (p>=5) at T', sum(r['block_excl'] for r in hi))
    rem = [r for r in hi if not r['block_excl']]
    print('remaining p>=5:', len(rem))
    print('effective dim histogram (remaining p>=5):', sorted(Counter(r['dim'] for r in rem).items()))
    for r in sorted(rem, key=lambda r: (r['dim'], r['p']))[:40]:
        print(r['id'], 'p', r['p'], 'dim', r['dim'], 'shell', r['nshell'], 'dis', r['dis'], 'comps', r['comps'],
              'maxsupp', r['maxsupp'])


if __name__ == '__main__':
    main()
