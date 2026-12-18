"""Exact admissibility check for lattices with entries in Q(sqrt(D)) (sympy), with the rigorous coefficient box
|q_j| <= R max_i |(Y^-1)_ij| (box computed in high precision with a margin)."""
import itertools, sympy as sp, mpmath as mp
mp.mp.dps = 60
def check(Y, R=2, cap=20, verbose=True):
    Y = sp.Matrix(Y); n = Y.shape[0]
    Yi = Y.inv()
    Yin = [[mp.mpf(sp.N(Yi[i, j], 70)) for j in range(n)] for i in range(n)]
    b = [int(mp.floor(R * max(abs(Yin[i][j]) for i in range(n)) + mp.mpf('1e-40'))) for j in range(n)]
    assert max(b) <= cap, b
    Yn = [[mp.mpf(sp.N(Y[i, j], 70)) for j in range(n)] for i in range(n)]
    short = []; minimal = []
    for q in itertools.product(*[range(-k, k + 1) for k in b]):
        if not any(q): continue
        v = [sum(q[i] * Yn[i][j] for i in range(n)) for j in range(n)]
        nv = sum(abs(x) for x in v)
        if nv > R + mp.mpf('1e-30'):
            continue
        # exact
        ve = [sp.nsimplify(sum(q[i] * Y[i, j] for i in range(n))) for j in range(n)]
        ve = [sp.radsimp(sp.expand(x)) for x in ve]
        ne = sp.expand(sum(sp.Abs(x) for x in ve))
        ne = sp.nsimplify(ne)
        d = sp.simplify(ne - 2)
        if d == 0:
            minimal.append(q)
        elif d.is_negative:
            short.append((q, ne))
        elif not d.is_positive:
            raise ValueError(('undecided', q, d))
    adm = not short
    if verbose: print('box', b, 'admissible', adm, 'minimal vectors (with signs):', len(minimal), 'det', sp.nsimplify(sp.simplify(abs(Y.det()))), float(abs(Y.det())))
    return adm, minimal, short
