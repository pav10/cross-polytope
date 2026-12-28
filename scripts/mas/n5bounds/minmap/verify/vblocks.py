"""Independent recomputation of the block rule (HIGHER_DIM 1.5) on the 913 n=5 strata of s5.json.
Own shell / support-graph / sub-index code (no common5). Exact Fractions.  Usage: python3 vblocks.py"""
import json, os, sys, itertools
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(HERE, '../../../strategy_review/frontD/s5.json')))['strata']
D = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}
n = 5
def bound(G, p):
    # all c in Gamma with ||c||_1 = 1, support >= 2, as numerator vectors (one of +-)
    shell = set()
    for r in G:
        for a in itertools.product(*[(x, x - p) if x else (0,) for x in r]):
            if sum(map(abs, a)) == p and sum(1 for x in a if x) >= 2:
                shell.add(max(a, tuple(-x for x in a)))
    # i,j forced disjoint supports iff some c with c_i c_j > 0 and some d with d_i d_j < 0
    pos = {(i, j) for c in shell for i in range(n) for j in range(i + 1, n) if c[i] * c[j] > 0}
    neg = {(i, j) for c in shell for i in range(n) for j in range(i + 1, n) if c[i] * c[j] < 0}
    dis = pos & neg
    # components of graph with edges = NOT forced disjoint
    par = list(range(n))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in dis: par[f(i)] = f(j)
    comps = {}
    for i in range(n): comps.setdefault(f(i), []).append(i)
    comps = list(comps.values())
    if len(comps) == 1: return F(0), shell
    b = F(1)
    for I in comps:
        pa = sum(1 for r in G if all(r[k] == 0 for k in range(n) if k not in I))
        if len(I) not in D: return F(0), shell
        b *= pa * D[len(I)]
    return b / p, shell
out = []
for i, s in enumerate(S):
    G = [tuple(r) for r in s['residues']]; p = s['p']
    assert len(set(G)) == p
    b, _ = bound(G, p)
    out.append((i, p, b))
T1 = F(781, 2000)
hd = F(202877254869413651663551801857, 5 * 10**29)
for name, T in [('781/2000', T1), ('hd_best5 det', hd), ('0.40576', F(40576, 100000))]:
    ex = [i for i, p, b in out if b > T]
    print(name, 'excluded', len(ex), 'p<5 among them', sum(1 for i in ex if out[i][1] < 5),
          'p>=5 remaining', sum(1 for i, p, b in out if p >= 5) - sum(1 for i in ex if out[i][1] >= 5))
ex1 = sorted(i for i, p, b in out if b > T1)
ex0 = sorted(i for i, p, b in out if b > F(40576, 100000))
print('new at 781/2000:', [(i, out[i][1], str(out[i][2]), float(out[i][2])) for i in ex1 if i not in ex0])
theirs = json.load(open(os.path.join(HERE, '../results/excluded_blocks.json')))
print('matches minmap excluded_blocks.json:', sorted(theirs) == ex1)
print('min bP among excluded:', min(out[i][2] for i in ex1), float(min(out[i][2] for i in ex1)))
json.dump({str(i): str(b) for i, p, b in out}, open(os.path.join(HERE, 'vblocks.json'), 'w'))
