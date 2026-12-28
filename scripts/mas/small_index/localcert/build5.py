"""Synthetic n = 5 leaves around the Cools-Govaert circulant circ(-1,-4,4,5,6) (det 781/2000 at min norm 2).
Frame = a max-det 5-subset of the 25 minimal pairs (index 3); contacts in frame coordinates; supporting facets =
signs at the circulant (zeros -> +1 for non-frame contacts, exact faces for frame rows).  A sub-leaf keeps the frame and
a subset of the non-frame contacts; its affine family contains the circulant frame X*."""
import itertools, random, sys, os
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..')); sys.path.insert(0, os.path.join(ROOT, 'src'))
from cp4.exact import solve_affine
from lc import Leaf

def circ(c):
    n = len(c); return [[c[(j - i) % n] for j in range(n)] for i in range(n)]

def exact_inv(M):
    n = len(M); A = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]

def det(M):
    import sympy; return Fr(str(sympy.Matrix(M).det()))

def circulant_data(c=(-1, -4, 4, 5, 6)):
    n = len(c); Y = np.array(circ(c))
    Q = [q for q in itertools.product(range(-2, 3), repeat=n) if any(q)]
    N = {q: int(np.abs(np.array(q) @ Y).sum()) for q in Q}
    m = min(N.values())
    S, seen = [], set()
    for q in Q:
        if N[q] == m and tuple(-x for x in q) not in seen:
            seen.add(q); S.append(q)
    sc = Fr(2, m)
    V = [[sc * int(x) for x in (np.array(q) @ Y)] for q in S]      # minimal vectors, norm 2
    best = max(itertools.combinations(range(len(S)), n), key=lambda T: abs(det([S[i] for i in T])))
    X = [V[i] for i in best]
    Xi = exact_inv(X)
    p = abs(det([S[i] for i in best]))
    C = [tuple(sum(v[k] * Xi[k][j] for k in range(n)) for j in range(n)) for v in V]   # frame coordinates
    return n, int(p), X, C, V, best

def make_leaf(n, p, X, C, V, frame, keep, name):
    """frame rows first (unit vectors), then non-frame contacts in keep."""
    idx = list(frame) + [i for i in keep if i not in frame]
    Cs = [C[i] for i in idx]
    sig = []
    for k, i in enumerate(idx):
        v = V[i]
        if k < n:
            sig.append(tuple((x > 0) - (x < 0) for x in v))
        else:
            sig.append(tuple(1 if x >= 0 else -1 for x in v))
    rows, rhs = [], []
    for c, sg in zip(Cs, sig):
        # sigma . (c X) = 2 and exact zeros
        r = [Fr(0)] * (n * n)
        for i in range(n):
            for j in range(n):
                r[i * n + j] = c[i] * sg[j]
        rows.append(r); rhs.append(Fr(2))
        for j in range(n):
            if sg[j] == 0:
                r = [Fr(0)] * (n * n)
                for i in range(n):
                    r[i * n + j] = c[i]
                rows.append(r); rhs.append(Fr(0))
    x0, basis = solve_affine(rows, rhs)
    return Leaf(n, p, Cs, sig, x0, basis, name=name)

if __name__ == '__main__':
    n, p, X, C, V, fr = circulant_data()
    print('pairs', len(V), 'p', p, 'frame', fr, 'det X', det(X), 'det Lambda', det(X) / p)
    print('zeros in contacts', sum(1 for v in V for x in v if x == 0))
    full = make_leaf(n, p, X, C, V, fr, range(len(V)), 'full')
    print('full leaf dim', full.d)
