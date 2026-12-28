"""Exact: 2*Gamma_18 (n=4, p=18, det 8/9) satisfies BOTH first-order necessary conditions of a local minimum
for EVERY choice of supporting facets: (i) THEORY Thm 5.1 (E_sigma ∩ Y.Sym_4 = 0), (ii) Thm 5.2 (eutaxy,
lambda >= 0).  (ii) uses one multiplier vector supported on the 8 contacts without zero coordinates (independent
of sigma).  Yet it is not a local minimum (second_order_axis18.py).  So no argument using only the first-order
conditions (perfection + eutaxy) + max-det frame structure can prove p <= 17 in n = 4.  Usage: python3 first_order_axis18.py"""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fractions import Fraction as F
from vertex_cert import case, sgn, setup
from cp4.exact import det, inv, vecmat, rank, solve_affine
Y, S = case('axis4_18'); n = 4; V, gi, opts = setup(Y, S)
Yi = inv(Y); s0 = sgn(det(Y))
g = [Yi[c][r] for r in range(n) for c in range(n)]
full = [k for k, v in enumerate(V) if all(x != 0 for x in v)]
# (ii) eutaxy with mu supported on full-support contacts (their l_q does not depend on sigma)
Lf = [[F(S[k][r] * sgn(V[k][c])) for r in range(n) for c in range(n)] for k in full]
AT = [[Lf[k][i] for k in range(len(full))] for i in range(n * n)]
sol = solve_affine(AT, g)
print('eutaxy solve_affine returns', type(sol))
mu = sol[0] if isinstance(sol, tuple) else sol
print('mu on the 8 full-support contacts:', [str(x) for x in mu])
assert all(x > 0 for x in mu)
assert all(sum(AT[i][k] * mu[k] for k in range(len(full))) == g[i] for i in range(n * n))
lam_sum = sum(mu)
# (i) perfection for every facet choice: the 16 x 10 matrix l_{q,sigma}(Y E_ab) has rank 10
symb = []
for a in range(n):
    for b in range(a, n):
        E = [[F(0)] * n for _ in range(n)]; E[a][b] = F(1); E[b][a] = F(1)
        symb.append([[sum(Y[i][k] * E[k][j] for k in range(n)) for j in range(n)] for i in range(n)])  # Y.E
PR = 2 ** 61 - 1
def rank_mod(M):
    D = 1
    for row in M:
        for x in row: D = D * x.denominator // __import__('math').gcd(D, x.denominator)
    A = [[int(x * D) % PR for x in row] for row in M]; r = 0; cols = len(A[0])
    for c in range(cols):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv_ = pow(A[r][c], PR - 2, PR)
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c] * inv_ % PR
                A[i] = [(a - f * b) % PR for a, b in zip(A[i], A[r])]
        r += 1
    return r
total = 1
for o in opts: total *= len(o)
minrank = 99
# precompute a[k][c][e] = (q_k . (Y E_e))_c, integer after scaling by Dn
from math import lcm as _lcm
Dn = 1
for H in symb:
    for r_ in H:
        for x in r_: Dn = _lcm(Dn, x.denominator)
a = [[[int(sum(S[k][rr] * H[rr][c] for rr in range(n)) * Dn) for H in symb] for c in range(n)] for k in range(len(S))]
for flat in range(total):
    ch = []; r = flat
    for o in opts: ch.append(o[r % len(o)]); r //= len(o)
    M = [[sum(ch[k][c] * a[k][c][e] for c in range(n)) for e in range(len(symb))] for k in range(len(S))]
    rk = rank_mod([[F(x) for x in row] for row in M])   # rank mod prime <= rank over Q
    if rk < 10: rk = rank([[F(x) for x in row] for row in M])
    minrank = min(minrank, rk)
    if rk < 10:
        print('perfection FAILS for choice', flat); break
print(f'facet choices {total}: min rank of l_sigma on Y.Sym_4 = {minrank} (10 needed): '
      f'{"PERFECT for every choice" if minrank == 10 else "not perfect"}')
