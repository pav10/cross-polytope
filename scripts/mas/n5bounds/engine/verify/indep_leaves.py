"""Own exact re-check (sympy Matrix det, own X(v) construction) of the non-LP leaf certificates of a pickle:
dom, vdet, mink, vinf (by vertex enumeration of the convex l1 norm, stronger than needed), vvec. Exact rationals."""
import sys, pickle, itertools, json, os
from fractions import Fraction as Fr
import sympy as sp
D = pickle.load(open(sys.argv[1], 'rb')); m = D['meta']; n, N, p = m['n'], m['N'], m['p']
TH = Fr(m['TH']); G = {tuple(x % p for x in r) for r in m['G']}
S5 = json.load(open(os.path.join(os.path.dirname(__file__), '../../../small_index/n5triage/s5.json')))['strata']
assert G == {tuple(int(x) % p for x in r) for r in S5[m['sid']]['residues']} and TH == p * Fr(781, 2000)
def Xof(M, v):
    X = []; j = 0
    for i in range(n):
        T = [k for k in range(n) if M[i][k]]; row = [Fr(0)] * n; s = Fr(0)
        for k in T[:-1]:
            row[k] = M[i][k] * Fr(v[j], N); s += Fr(v[j], N); j += 1
        row[T[-1]] = M[i][T[-1]] * (2 - s); X.append(row)
    return X
cnt = {}; bad = 0
for r in D['res']:
    M = r['M']; d = sum(sum(1 for x in row if x) - 1 for row in M)
    for lo, hi, cert in r['leaves']:
        k = cert[0]
        if k in ('lpinf', 'lpdet', 'lpdetH', 'tdet', 'tmink'): continue
        V = [tuple(hi[j] if b[j] else lo[j] for j in range(d)) for b in itertools.product((0, 1), repeat=d)]
        if k == 'dom':
            # some row's lower corner sum > 2N: then every point violates the row domain
            j = 0; ok = False
            for row in M:
                t = sum(1 for x in row if x) - 1
                if t > 0 and sum(lo[j:j + t]) > 2 * N: ok = True
                j += t
        elif k in ('vdet', 'mink'):
            ds = [Fr(str(sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in Xof(M, v)]).det())) for v in V]
            ok = all(cert[1] * x > TH for x in ds) if k == 'vdet' else all(abs(x) < Fr(p * 2 ** n, sp.factorial(n)) for x in ds)
        else:
            a = [Fr(int(x), p) for x in cert[1]]
            ok = any(cert[1]) and tuple(int(x) % p for x in cert[1]) in G
            # ||aX||_1 convex in v: max over vertices < 2
            ok = ok and all(sum(abs(sum(a[i] * X[i][c] for i in range(n))) for c in range(n)) < 2 for X in (Xof(M, v) for v in V))
        cnt[k] = cnt.get(k, 0) + 1; bad += (not ok)
print(sys.argv[1], 'checked', cnt, 'failures', bad)
