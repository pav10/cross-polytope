import sys, itertools
import numpy as np
from fractions import Fraction as Fr
from bbgen import Problem
G = [(Fr(0), Fr(1, 3), Fr(1, 3), Fr(1, 3)), (Fr(1, 2), Fr(0), Fr(1, 2), Fr(1, 2))]
def frac(x): return x - (x.numerator // x.denominator)
def vectors(bound, R=3):
    res = {tuple(frac(i*u + j*v) for u, v in zip(*G)) for i in range(3) for j in range(2)}
    out = set()
    for off in res:
        for z in itertools.product(range(-R, R+1), repeat=4):
            c = tuple(o + k for o, k in zip(off, z)); n = sum(abs(t) for t in c)
            if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                if c[0] == 0 and abs(sum(c[1:])) >= 1: continue      # automatic (facet functional)
                out.add(max(c, tuple(-t for t in c)))
    return sorted(out, key=lambda c: (sum(abs(t) for t in c), c))
def problem(pattern, bound, TH=4.86):
    sig = {0: [1, 1, 1, 1], 1: [1, 1, 1, -1], 2: [1, 1, -1, -1]}[pattern]
    nv = 12; E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4))
    for r in range(4):
        sc = sig if r == 0 else [1, 1, 1, 1]
        for k in range(3): E[r, k, 3*r + k] = sc[k]
        E[r, 3, 3*r:3*r+3] = -sc[3]; e0[r, 3] = 2*sc[3]
    A0 = []; b0 = []
    for r in range(4):
        row = np.zeros(nv); row[3*r:3*r+3] = 1; A0.append(row); b0.append(2)
    def u(k):   # u_k as (coef, const)
        row = np.zeros(nv)
        if k < 3: row[k] = 1; return row, 0.
        row[0:3] = -1; return row, 2.
    def ge(i, j):   # u_i >= u_j  ->  u_j - u_i <= 0
        ri, ci = u(i); rj, cj = u(j); A0.append(rj - ri); b0.append(ci - cj)
    if pattern == 0: ge(0, 1); ge(1, 2); ge(2, 3)
    if pattern == 1: ge(0, 1); ge(1, 2)
    if pattern == 2:
        ge(0, 1); ge(2, 3); r = u(2)[0] + u(3)[0] - u(0)[0] - u(1)[0]; A0.append(r); b0.append(u(0)[1] + u(1)[1] - u(2)[1] - u(3)[1])
    row = np.zeros(nv); row[6] = 1; row[9] = -1; A0.append(row); b0.append(0)   # X3(1) <= X4(1)
    CV = [[float(t) for t in c] for c in vectors(Fr(bound))]
    return Problem(E, e0, CV, A0, b0, np.zeros(nv), np.full(nv, 2.), TH), len(CV)
if __name__ == '__main__':
    pat = int(sys.argv[1]); bound = sys.argv[2]; mode = sys.argv[3]
    P, nc = problem(pat, bound, float(sys.argv[5]) if len(sys.argv) > 5 else 4.86)
    print('pattern', pat, 'vectors', nc, flush=True)
    if mode == 'knuth': print(P.knuth(int(sys.argv[4]), np.random.default_rng(0)))
    else: P.run(float(sys.argv[4]))
