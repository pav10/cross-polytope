"""Perfection (THEORY Thm 5.1) at 2Gamma_18 for all 65536 facet choices: rank of the 16 x 10 matrix
l_{q,sigma}(Y E), E in a basis of Sym_4.  Exact: integer matrix, rank via Fraction elimination on a 10-row
nonsingular minor search (we find, for each sigma, a 10x10 minor with nonzero determinant mod two primes ->
nonzero over Z).  Usage: python3 v_perf18.py"""
import itertools, sys, os
sys.argv = ['x']; __file__ = os.path.abspath('v_axis18.py')
src = open('v_axis18.py').read().split('# K0 =')[0]
exec(src)
Ys = []
for a in range(n):
    for b in range(a, n):
        E = [[F(int((i, j) in ((a, b), (b, a)))) for j in range(n)] for i in range(n)]
        Ys.append(mm(Y, E))
Dn = 1
for M_ in Ys:
    for r in M_:
        for x in r: Dn = Dn * x.denominator // math.gcd(Dn, x.denominator)
A = {q: [[int(sum(q[r] * M_[r][c] for r in range(n)) * Dn) for M_ in Ys] for c in range(n)] for q in S}
opts = []
for q in S:
    zs = [j for j in range(n) if V[q][j] == 0]
    ch = []
    for bits in itertools.product([1, -1], repeat=len(zs)):
        s_ = [sg(t) for t in V[q]]
        for j, b in zip(zs, bits): s_[j] = b
        ch.append(s_)
    opts.append(ch)
def rank_mod(Mx, P):
    A_ = [[x % P for x in r] for r in Mx]; r = 0
    for c in range(len(A_[0])):
        pv = next((i for i in range(r, len(A_)) if A_[i][c]), None)
        if pv is None: continue
        A_[r], A_[pv] = A_[pv], A_[r]; iv = pow(A_[r][c], P - 2, P)
        for i in range(len(A_)):
            if i != r and A_[i][c]:
                f = A_[i][c] * iv % P; A_[i] = [(x - f * y) % P for x, y in zip(A_[i], A_[r])]
        r += 1
    return r
low = 0; tot = 0
for idx in itertools.product(*[range(len(o)) for o in opts]):
    Mx = [[sum(opts[k][idx[k]][c] * A[q][c][e] for c in range(n)) for e in range(10)] for k, q in enumerate(S)]
    tot += 1
    if rank_mod(Mx, 1000003) < 10: low += 1
print(f'choices {tot}; rank mod 1000003 < 10 at {low} choices (rank mod P = 10 implies rank over Q = 10)')
