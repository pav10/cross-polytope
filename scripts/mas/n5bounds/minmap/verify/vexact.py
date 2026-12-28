"""Independent exact re-check of the 615 per-stratum upper bounds in ../results/minmap.json (claim 2) and a
soundness cross-check against the block rule (vblocks.json).  Own code for: frame index (exact int64 Leibniz
determinants over all 5-subsets of minimal vectors), residue group of Gamma = Z^5 Q^{-1} (sympy exact inverse),
canonical form under the hyperoctahedral group, and the stratum lookup.  Admissibility by
cp4.lattice.exact_short_vectors (rigorous coefficient box).  Usage: python3 vexact.py [--top K]"""
import os, sys, json, itertools
from fractions import Fraction as F
import numpy as np, sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../../../src'))
from cp4.lattice import exact_short_vectors
from cp4.exact import det as edet
n = 5
S = json.load(open(os.path.join(HERE, '../../../strategy_review/frontD/s5.json')))['strata']
bP = {int(k): F(v) for k, v in json.load(open(os.path.join(HERE, 'vblocks.json'))).items()}
T = F(781, 2000)
PERMS = np.array(list(itertools.permutations(range(n))))
SIGNS = np.array(list(itertools.product([1, -1], repeat=n)))
LEIB = [(np.array(pm), (-1) ** sum(1 for i in range(n) for j in range(i + 1, n) if pm[i] > pm[j]))
        for pm in itertools.permutations(range(n))]
def dets(A):  # A: (k,5,5) int64 -> exact dets
    out = np.zeros(A.shape[0], dtype=np.int64)
    for pm, sg in LEIB:
        t = np.ones(A.shape[0], dtype=np.int64)
        for i in range(n):
            t = t * A[:, i, pm[i]]
        out += sg * t
    return out
def canon(G, p):
    G = np.array(G, dtype=np.int64)
    best = None
    for pm in PERMS:
        for sg in SIGNS:
            H = (G[:, pm] * sg) % p
            key = tuple(sorted(map(tuple, H.tolist())))
            if best is None or key < best: best = key
    return best
CAN = {}
def sid_of(Q):
    M = sp.Matrix(Q); p = abs(int(M.det())); Mi = M.inv()
    gens = [tuple(int((Mi[i, j] * p) % p) for j in range(n)) for i in range(n)]
    for i in range(n):
        for j in range(n): assert (Mi[i, j] * p).q == 1
    G = {(0,) * n}; fr = [(0,) * n]
    while fr:
        v = fr.pop()
        for g in gens:
            w = tuple((a + b) % p for a, b in zip(v, g))
            if w not in G: G.add(w); fr.append(w)
    assert len(G) == p
    if p not in CAN:
        CAN[p] = {}
        for i, s in enumerate(S):
            if s['p'] == p:
                k = canon(s['residues'], p)
                assert k not in CAN[p], ('duplicate strata', i, CAN[p].get(k))
                CAN[p][k] = i
    return CAN[p].get(canon(sorted(G), p), None)
R = [r for r in json.load(open(os.path.join(HERE, '../results/minmap.json')))['rows'] if r.get('exact_ok')]
if '--top' in sys.argv: R = R[:int(sys.argv[sys.argv.index('--top') + 1])]
nok = 0; viol = []; lows = []; cache = {}
for r in R:
    Y = [[F(x) for x in row] for row in r['Y_exact']]
    sv = exact_short_vectors(Y, 2)
    m = min(v for _, v in sv)
    assert m == 2, ('not admissible/normalised', r['sid'], m)
    Mv = np.array([q for q, v in sv if v == 2], dtype=np.int64)
    C = np.array(list(itertools.combinations(range(len(Mv)), n)))
    d = np.abs(dets(Mv[C]))
    p = int(d.max()); assert p >= 5, (r['sid'], p)
    frames = C[d == p]
    sids = {}
    for fr in frames:
        Q = [list(map(int, Mv[k])) for k in fr]
        key = tuple(sorted(map(tuple, Q)))
        s = sid_of(Q); sids[s] = sids.get(s, 0) + 1
    dY = abs(edet(Y))
    ok = (int(r['sid']) in sids) and dY == F(r['exact_det']) and p == int(r['exact_p'])
    if not ok: print('MISMATCH', r['sid'], sids, p, r['exact_p'], float(dY), r['exact_det_float']); continue
    for s in sids:
        if s is None or bP[s] > dY: viol.append((r['sid'], s, float(dY)))
    lows.append((dY, r['sid'], p, sids))
    nok += 1
lows.sort()
print('rows', len(R), 'verified', nok, ' block-rule violations', viol)
print('all > T:', all(x[0] > T for x in lows), ' min exact det', float(lows[0][0]), lows[0][1:])
for x in lows[:10]: print('  ', '%.10f' % float(x[0]), 'margin %+.3f%%' % (100 * float(x[0] / T - 1)), x[1:], x[0] if x[0].denominator < 10**6 else '')
