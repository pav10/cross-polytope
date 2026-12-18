"""Independent exact re-check of the stratum-8 leaf certificates (own X(v), own determinant, own relaxation rows).
Does not import the repository checker.  usage: s8_indep.py NSAMPLE SEED"""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, pickle, itertools, random, json
from fractions import Fraction as Fr
from s8 import CASES            # case list only (supports / signs); arithmetic below is independent
TH = Fr(81, 25)                 # 3.24
st = [s for s in json.load(open(_os.path.join(_REPO, 'data/strata.json'))) if s['id'] == 8][0]
RES = {tuple(r) for r in st['residues']}
def inG(c): return tuple(int(4 * x) % 4 for x in c) in RES and all((4 * x).denominator == 1 for x in c)
# own vector list: all c in Gamma_8, 0 < |c|_1 <= 2, except +-e_i, one per +- pair, sorted as (norm, c)
V = set()
for z in itertools.product(range(-8, 9), repeat=4):
    c = tuple(Fr(t, 4) for t in z); n = sum(abs(t) for t in c)
    if 0 < n <= 2 and inG(c) and sorted(map(abs, c)) != [0, 0, 0, 1]: V.add(max(c, tuple(-t for t in c)))
V = sorted(V, key=lambda c: (sum(abs(t) for t in c), c)); assert len(V) == 52
def layout(rows):
    """parameter index blocks and simplex rows"""
    blocks = []; j = 0
    for T, s in rows: blocks.append(list(range(j, j + len(T) - 1))); j += len(T) - 1
    return blocks, j
def Xof(rows, v):
    blocks, nv = layout(rows); X = [[Fr(0)] * 4 for _ in range(4)]
    for r, (T, s) in enumerate(rows):
        js = blocks[r]
        for i, jj in enumerate(js): X[r][T[i]] = s[i] * v[jj]
        X[r][T[-1]] = s[-1] * (2 - sum(v[jj] for jj in js))
    return X
def det(M):                     # fraction-free Laplace along the first row, recursive
    if len(M) == 1: return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)) if M[0][j] != 0)
def affine(rows, c):
    """coefficients of (cX(v))_k = const_k + sum_j coef_kj v_j, from X at 0 and unit vectors"""
    nv = layout(rows)[1]; z = [Fr(0)] * nv; X0 = Xof(rows, z)
    cst = [sum(c[i] * X0[i][k] for i in range(4)) for k in range(4)]; co = [[Fr(0)] * nv for _ in range(4)]
    for j in range(nv):
        e = list(z); e[j] = Fr(1); X1 = Xof(rows, e)
        for k in range(4): co[k][j] = sum(c[i] * X1[i][k] for i in range(4)) - cst[k]
    return cst, co
def rng_lin(cst, co, lo, hi):
    return (cst + sum(min(a * l, a * h) for a, l, h in zip(co, lo, hi)), cst + sum(max(a * l, a * h) for a, l, h in zip(co, lo, hi)))
def check(rows, lo, hi, cert):
    blocks, nv = layout(rows); verts = [[lo[j] if e[j] == 0 else hi[j] for j in range(nv)] for e in itertools.product([0, 1], repeat=nv)]
    if cert[0] == 'vdet':
        D = [det(Xof(rows, v)) for v in verts]; return min(D) > TH or max(D) < -TH
    if cert[0] == 'vinf':
        cst, co = affine(rows, V[cert[1]]); return sum(max(abs(a), abs(b)) for a, b in (rng_lin(cst[k], co[k], lo, hi) for k in range(4))) < 2
    A = []                      # rows (r, q): r.v <= q valid for admissible v in the box
    for js in blocks:
        if js: A.append(([Fr(1) if j in js else Fr(0) for j in range(nv)], Fr(2)))
    if not A: A.append(([Fr(0)] * nv, Fr(0)))
    for c in V:
        cst, co = affine(rows, c); row = [Fr(0)] * nv; const = Fr(0)
        for k in range(4):
            a, b = rng_lin(cst[k], co[k], lo, hi)
            if a >= 0: row = [x + y for x, y in zip(row, co[k])]; const += cst[k]
            elif b <= 0: row = [x - y for x, y in zip(row, co[k])]; const -= cst[k]
            else: const += max(-a, b)
        A.append(([-x for x in row], const - 2))          # row.v + const >= 2
    rat = lambda z: Fr(max(0., float(z))).limit_denominator(10 ** 9)
    def comb_min(start, y):
        comb = list(start); rhs = Fr(0)
        for (r, q), yt in zip(A, y):
            if yt: comb = [a + yt * b for a, b in zip(comb, r)]; rhs += yt * q
        return sum(min(a * l, a * h) for a, l, h in zip(comb, lo, hi)) - rhs
    if cert[0] == 'lpinf': return comb_min([Fr(0)] * nv, [rat(z) for z in cert[1][:len(A)]]) > 0
    sg = int(cert[1]); g = [Fr(float(z)).limit_denominator(10 ** 6) for z in cert[2]]; y = [rat(z) for z in cert[3]]
    c0 = [(l + h) / 2 for l, h in zip(lo, hi)]; f0 = det(Xof(rows, c0))
    R = max(abs(det(Xof(rows, v)) - f0 - sum(gj * (vj - cj) for gj, vj, cj in zip(g, v, c0))) for v in verts)
    return sg * (f0 - sum(gj * cj for gj, cj in zip(g, c0))) + comb_min([sg * gj for gj in g], y) - R > TH
N = int(sys.argv[1]); random.seed(int(sys.argv[2])); tot = 0; fail = 0; volok = 0; kinds = {}; nleaf = 0
for ci, rows in enumerate(CASES):
    L = pickle.load(open(f's8cert/case_{ci}.pkl', 'rb')); nv = layout(rows)[1]; nleaf += len(L)
    vol = sum(Fr(1) if nv == 0 else __import__('math').prod([h - l for l, h in zip(lo, hi)]) for lo, hi, _ in L)
    volok += (vol == Fr(2) ** nv)
    for lo, hi, ce in random.sample(L, min(N, len(L))):
        tot += 1; kinds[ce[0]] = kinds.get(ce[0], 0) + 1
        if not check(rows, lo, hi, ce): fail += 1; print('FAIL', ci, ce[0])
print('cases', len(CASES), 'leaves total', nleaf, '| volume sum = root volume in', volok, 'cases | independently re-checked', tot, kinds, 'failures', fail)
