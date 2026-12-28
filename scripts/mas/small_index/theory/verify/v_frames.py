"""Independent check of the exact frame data (claim 2).  Own enumeration, own minors, own residue groups,
own canonical form under signed permutations (brute force), compared with sN.json residue lists.
Usage: python3 v_frames.py"""
import os, sys, json, itertools, math
from fractions import Fraction as F
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); TH = os.path.join(HERE, '..'); ROOT = os.path.join(TH, '..', '..', '..', '..')
def fdet(A):
    A = [[F(x) for x in r] for r in A]; m = len(A); d = F(1)
    for c in range(m):
        pv = next((r for r in range(c, m) if A[r][c] != 0), None)
        if pv is None: return F(0)
        if pv != c: A[c], A[pv] = A[pv], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, m):
            f = A[r][c] / A[c][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d
def finv(A):
    m = len(A); B = [[F(x) for x in r] + [F(int(i == j)) for j in range(m)] for i, r in enumerate(A)]
    for c in range(m):
        pv = next(r for r in range(c, m) if B[r][c] != 0); B[c], B[pv] = B[pv], B[c]
        x = B[c][c]; B[c] = [t / x for t in B[c]]
        for r in range(m):
            if r != c and B[r][c] != 0:
                f = B[r][c]; B[r] = [a - f * b for a, b in zip(B[r], B[c])]
    return [r[m:] for r in B]
def canon(q):
    for t in q:
        if t: return tuple(q) if t > 0 else tuple(-x for x in q)
def short(Y, R):
    n = len(Y); Yi = finv(Y); b = [math.floor(R * max(abs(Yi[i][j]) for i in range(n))) for j in range(n)]
    Yf = np.array([[float(x) for x in r] for r in Y]); out = {}
    G = np.array(np.meshgrid(*[np.arange(-k, k + 1) for k in b], indexing='ij')).reshape(n, -1).T
    nn = np.abs(G @ Yf).sum(1)
    for q in G[nn <= float(R) * (1 + 1e-6)]:
        q = tuple(int(t) for t in q)
        if any(q) and canon(q) == q:
            v = sum(abs(sum(F(q[i]) * Y[i][j] for i in range(n))) for j in range(n))
            if v <= R: out[q] = v
    return out
def resid_group(QT):
    n = len(QT); p = abs(int(fdet(QT))); Qi = finv(QT)      # Gamma = Z^n QT^{-1}: rows of QT^{-1}
    gens = [tuple(int(x * p) % p for x in r) for r in Qi]
    G = {tuple([0] * n)}; fr = list(G)
    while fr:
        new = []
        for g in fr:
            for h in gens:
                s_ = tuple((a + b) % p for a, b in zip(g, h))
                if s_ not in G: G.add(s_); new.append(s_)
        fr = new
    assert len(G) == p
    return p, G
def canon_group(G, p, n):
    best = None
    for perm in itertools.permutations(range(n)):
        for sg in itertools.product([1, -1], repeat=n):
            H = tuple(sorted(tuple((sg[j] * g[perm[j]]) % p for j in range(n)) for g in G))
            if best is None or H < best: best = H
    return best
def analyse(name, S, n, strata):
    dist = {}; best = 0; frames = []
    for T in itertools.combinations(S, n):
        d = abs(int(fdet(T))); dist[d] = dist.get(d, 0) + 1
        if d > best: best, frames = d, [T]
        elif d == best: frames.append(T)
    occ = {}
    if strata is not None:
        keys = {}
        for i, s in enumerate(strata):
            if s['p'] == best: keys[canon_group([tuple(r) for r in s['residues']], best, n)] = i
        for T in frames:
            p, G = resid_group(T); k = keys[canon_group(G, p, n)]; occ[k] = occ.get(k, 0) + 1
    print(f'{name}: pairs {len(S)}, p {best}, frames {len(frames)}, strata {occ}, minors {dict(sorted(dist.items()))}')
circ = lambda c, s=1: [[F(c[(j - i) % len(c)], s) for j in range(len(c))] for i in range(len(c))]
st = {n: json.load(open(os.path.join(TH, f's{n}.json')))['strata'] for n in (3, 4, 5)}
Y = circ((3, -2, 1), 3); S = short(Y, F(2)); assert min(S.values()) == 2
print('38/27 check: det =', abs(fdet(Y)))
analyse('circ(3,-2,1)/3', sorted(q for q, v in S.items() if v == 2), 3, st[3])
Z = json.load(open(os.path.join(ROOT, 'data', 'zeta.json')))
analyse('zeta (data/zeta.json pairs)', [tuple(q) for q in Z['minimal_pairs_basis_coords']], 4, st[4])
print('   zeta.json says p =', Z['maxdet_frame_index_p'], 'stratum', Z['stratum_id'])
Y = circ((-1, -4, 4, 5, 6), 10); S = short(Y, F(2)); assert min(S.values()) == 2
print('circulant det =', abs(fdet(Y)))
analyse('circ(-1,-4,4,5,6)/10', sorted(q for q, v in S.items() if v == 2), 5, st[5])
H = json.load(open(os.path.join(ROOT, 'scripts', 'mas', 'higher_dim', 'hd_best5_exact.json')))
Y = [[F(x, H['denominator']) for x in r] for r in H['numerators']]
S = short(Y, F(2001, 1000)); m = min(S.values())
print('hd_best5 exact minimum', m, 'pairs at minimum', sum(1 for v in S.values() if v == m), ' det', float(abs(fdet(Y))))
Sn = sorted(q for q, v in S.items() if v <= m * F(10002, 10000))
analyse('hd_best5 near-contacts rel 2e-4', Sn, 5, st[5])
