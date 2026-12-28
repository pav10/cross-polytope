"""Exact first-order (vertex) certificate of a STRICT local minimum of det among admissible lattices.

Lambda = Z^n Y exact rational, lambda_1 = 2, S = all minimal pairs.  Near Y the admissible set is
    U_sigma P_sigma,   P_sigma = {Y + H : sigma_q . q(Y+H) >= 2  for all q in S},
sigma running over all choices of supporting facets (sigma_q,j = sgn v_q,j where v_q,j != 0, free where 0)
(THEORY Lemma 5.0 for the other vectors; ||w||_1 = max over sigma).  P_sigma - Y = C_sigma = {H : l_{q,sigma}(H) >= 0},
l_{q,sigma}(H) = sigma_q . (qH).  If for EVERY sigma the functionals l_{q,sigma} span R^{n^2} and the relative
gradient g (g(H) = tr(Y^{-1} H) * sign det Y) is a combination  g = sum mu_q l_{q,sigma}  with all mu_q > 0, then
g(H) >= c|H| on every C_sigma, so |det| grows linearly on the admissible set: Y is a strict local minimum.
(When |S| = n^2 the combination is unique; we only handle that case: |S| = n^2 and rank n^2.)
Exact: integer Bareiss elimination, Fraction back substitution.  Usage: python3 vertex_cert.py <case> [jobs]
cases: axis4_18 (2*Gamma_18 of n=4), circ5 (Cools-Govaert n=5, check of the method)
"""
import os, sys, json, itertools, time
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'src')); sys.path.insert(0, HERE)
from cp4.exact import det, inv, vecmat
from cp4.lattice import exact_short_vectors
from math import lcm


def sgn(x):
    return (x > 0) - (x < 0)


def solve_int(A, b):
    """A: N x N int, b: N int. Returns exact Fraction solution or None if singular (Bareiss)."""
    N = len(A)
    M = [A[i][:] + [b[i]] for i in range(N)]
    prev = 1
    for k in range(N):
        piv = next((i for i in range(k, N) if M[i][k] != 0), None)
        if piv is None:
            return None
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
        Mk = M[k]; mkk = Mk[k]
        for i in range(k + 1, N):
            Mi = M[i]; mik = Mi[k]
            for j in range(k + 1, N + 1):
                Mi[j] = (Mi[j] * mkk - mik * Mk[j]) // prev
            Mi[k] = 0
        prev = mkk
    x = [F(0)] * N
    for i in range(N - 1, -1, -1):
        s = F(M[i][N]) - sum(M[i][j] * x[j] for j in range(i + 1, N))
        x[i] = s / M[i][i]
    return x


def setup(Y, S):
    n = len(Y)
    V = [vecmat(q, Y) for q in S]
    Yi = inv(Y); s0 = sgn(det(Y))
    g = [Yi[c][r] for r in range(n) for c in range(n)]       # grad |det| / |det| = Y^{-T}: g(H) = tr(Y^{-1}H)
    D = 1
    for x in g: D = lcm(D, x.denominator)
    gi = [int(x * D) for x in g]
    opts = []
    for v in V:
        z = [j for j in range(n) if v[j] == 0]
        opts.append([tuple(sgn(v[j]) if v[j] != 0 else e[z.index(j)] for j in range(n))
                     for e in itertools.product((1, -1), repeat=len(z))])
    return V, gi, opts


def check_chunk(args):
    S, gi, opts, idxs = args
    n = len(S[0]); N = n * n
    worst = None; bad = []
    for flat in idxs:
        # decode mixed radix
        choice = []; r = flat
        for o in opts:
            choice.append(o[r % len(o)]); r //= len(o)
        L = [[S[k][rr] * choice[k][c] for rr in range(n) for c in range(n)] for k in range(len(S))]
        AT = [[L[k][i] for k in range(len(S))] for i in range(N)]   # columns = functionals
        mu = solve_int(AT, gi)
        if mu is None:
            bad.append((flat, 'singular')); continue
        m = min(mu)
        if m <= 0:
            bad.append((flat, str(m)))
        if worst is None or m < worst:
            worst = m
    return worst, bad


def certify(Y, S, jobs=2, label=''):
    n = len(Y)
    assert len(S) == n * n, 'only the |S| = n^2 case is implemented'
    V, gi, opts = setup(Y, S)
    total = 1
    for o in opts: total *= len(o)
    print(f'{label}: |S| = {len(S)}, facet choices = {total}', flush=True)
    chunks = [list(range(i, min(total, i + 2048))) for i in range(0, total, 2048)]
    t0 = time.time(); worst = None; bad = []
    with Pool(jobs) as P:
        for k, (w, b) in enumerate(P.imap_unordered(check_chunk, [(S, gi, opts, c) for c in chunks])):
            bad += b
            if w is not None and (worst is None or w < worst): worst = w
            if k % 4 == 0:
                print(f'  {k+1}/{len(chunks)} chunks, worst mu {float(worst) if worst is not None else None}, '
                      f'bad {len(bad)}, t={time.time()-t0:.0f}s', flush=True)
    ok = not bad and worst is not None and worst > 0
    print(f'{label}: VERTEX CERTIFICATE {"PASS" if ok else "FAIL"}; min multiplier over all choices {worst} '
          f'(= {float(worst) if worst is not None else None}); bad {bad[:5]}', flush=True)
    return ok, worst, bad


def case(name):
    if name == 'axis4_18':
        from axis_test import gamma_basis
        st = json.load(open(os.path.join(HERE, 's4.json')))['strata']
        s = st[38]; assert s['p'] == 18
        Y = [[2 * x for x in r] for r in gamma_basis(s['residues'], 18, 4)]
    elif name == 'circ5':
        c = (-1, -4, 4, 5, 6); n = 5
        Y = [[F(c[(j - i) % n], 10) for j in range(n)] for i in range(n)]   # lambda_1 = 20 -> 2
    else:
        raise SystemExit('unknown case')
    sv = exact_short_vectors(Y, 2, 16)
    assert min(nn for _, nn in sv) == 2
    S = [list(q) for q, nn in sv if nn == 2]
    return Y, S


if __name__ == '__main__':
    name = sys.argv[1]; jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    Y, S = case(name)
    print('det', det(Y), float(det(Y)))
    ok, worst, bad = certify(Y, S, jobs, name)
    json.dump({'case': name, 'det': str(abs(det(Y))), 'pairs': len(S), 'pass': ok, 'min_mu': str(worst),
               'bad': bad[:20]}, open(os.path.join(HERE, f'vertex_cert_{name}.json'), 'w'), indent=1)
