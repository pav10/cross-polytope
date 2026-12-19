import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import itertools, json
from fractions import Fraction as Fr
S = json.load(open(_os.path.join(_REPO, 'data/strata.json')))
def vecs(sid, bound):
    st = S[sid]; p = st['p']; out = set(); K = int(bound) + 2
    for r in st['residues']:
        for z in itertools.product(range(-K, K + 1), repeat=4):
            c = tuple(Fr(a, p) + k for a, k in zip(r, z)); n = sum(abs(x) for x in c)
            if 0 < n <= bound: out.add(max(c, tuple(-x for x in c)))
    return sorted(out, key=lambda c: (sum(abs(x) for x in c), c))
def det(M):
    import sympy; return Fr(str(sympy.Matrix(4, 4, lambda i, j: sympy.Rational(M[i][j].numerator, M[i][j].denominator)).det()))
def nrm(c, X): return sum(abs(sum(c[i] * X[i][k] for i in range(4))) for k in range(4))
def report(sid, X, bounds):
    p = S[sid]['p']; X = [[Fr(x) for x in r] for r in X]
    print('stratum', sid, 'row norms', [str(sum(abs(x) for x in r)) for r in X], 'det/p =', det(X) / p, float(det(X) / p))
    for b in bounds:
        V = vecs(sid, Fr(b)); bad = [(c, nrm(c, X)) for c in V if nrm(c, X) < 2]
        print('  bound', b, 'vectors', len(V), 'violated', len(bad), [(tuple(str(t) for t in c), str(n)) for c, n in bad[:4]])
report(10, [['-23/12', '1/12', '0', '0'], ['1/2', '-1/4', '0', '-5/4'], ['-5/6', '0', '-2/3', '1/2'], ['0', '2', '0', '0']], ['2', '9/4', '5/2', '3'])
report(1, [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [1, 1, 0, 0]], ['2', '3', '7/2', '4'])
