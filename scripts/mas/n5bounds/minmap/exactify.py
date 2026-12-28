"""Exact upper bounds per stratum [P+C]: turn a float end point (contacts C, basis Y) into an EXACT rational
admissible lattice on the same contact face, and report its exact det, its exact minimal vectors, its max-det index
p and the strata of all its max-det frames.

Method (exact arithmetic only for the claims):
  1. face equations s_q.(qY) = 2 (q in C, s_q = float sign pattern) and (qY)_j = 0 on the float zero coordinates,
     solved exactly (cp4.exact.solve_affine): y = y0 + sum t_k K_k;
  2. t_k := rational approximation (denominator <= 10^DEN) of the float free coordinates;  Y_e exact;
  3. Y_e <- U Y_e with an integer unimodular U (float LLL, |det U| = 1 checked exactly);
  4. cp4.lattice.exact_short_vectors(Y_e, 2): all nonzero q with ||qY_e||_1 <= 2, exactly.  ADMISSIBLE iff every
     norm is >= 2.  The minimal vectors are those of norm exactly 2;  p = max |det| of n-subsets of them (exact
     integers), frames = the subsets attaining it, stratum of each frame = canonical form of Z^n T^{-1}.
  The claim printed is: "an admissible lattice of det = r (exact rational) has max-det index p and its max-det
  frames in strata {...}", hence inf det over lattices with a max-det frame in each of those strata is <= r.
Usage: python3 exactify.py IN.jsonl OUT.jsonl [line ...]   or import exact_point."""
import sys, os, json, itertools
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'src'))
sys.path.insert(0, HERE)
from cp4.exact import solve_affine, det as edet, rref                     # noqa: E402
from cp4.lattice import exact_short_vectors                               # noqa: E402
from minmap import lll, stratum_of, N                                     # noqa: E402


def int_det(M):
    M = [list(map(int, r)) for r in M]; n = len(M); sgn = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]; sgn = -sgn
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sgn * M[n - 1][n - 1]


def exact_point(C, Yf, den=10 ** 9):
    n = len(Yf); Yf = np.array(Yf, float)
    C = [tuple(int(x) for x in q) for q in C]
    V = np.array(C) @ Yf
    Z = np.abs(V) < 1e-6
    S = [[0 if Z[k][j] else int(np.sign(V[k][j])) for j in range(n)] for k in range(len(C))]
    rows = [[C[k][r] * S[k][j] for r in range(n) for j in range(n)] for k in range(len(C))]
    rhs = [2] * len(C)
    for k in range(len(C)):
        for j in range(n):
            if Z[k][j]:
                rows.append([C[k][r] if jj == j else 0 for r in range(n) for jj in range(n)]); rhs.append(0)
    sol = solve_affine(rows, rhs)
    if sol is None:
        return {'status': 'face_inconsistent'}
    y0, K = sol
    piv = rref(rows)[1]
    free = [j for j in range(n * n) if j not in piv]
    assert len(free) == len(K)
    t = [F(float(Yf.ravel()[j])).limit_denominator(den) for j in free]
    y = [y0[i] + sum(K[k][i] * t[k] for k in range(len(K))) for i in range(n * n)]
    Ye = [[F(y[i * n + j]) for j in range(n)] for i in range(n)]
    # unimodular reduction
    Yfl = np.array([[float(x) for x in r] for r in Ye])
    U = np.rint(lll(Yfl) @ np.linalg.inv(Yfl)).astype(int)
    if abs(int_det(U.tolist())) != 1:
        return {'status': 'lll_not_unimodular'}
    Ye = [[sum(int(U[i][k]) * Ye[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    try:
        sv = exact_short_vectors(Ye, 2)
    except ValueError as e:
        return {'status': 'short_cap', 'err': str(e)}
    if any(nv < 2 for _, nv in sv):
        return {'status': 'not_admissible', 'min': float(min(nv for _, nv in sv))}
    M = [q for q, nv in sv if nv == 2]
    best = 0; frames = []
    for T in itertools.combinations(M, n):
        d = abs(int_det(T))
        if d > best:
            best, frames = d, [T]
        elif d == best:
            frames.append(T)
    st = {}
    for T in frames:
        s = stratum_of([list(r) for r in T])
        st[str(s)] = st.get(str(s), 0) + 1
    dt = abs(edet(Ye))
    return {'status': 'EXACT', 'det': str(dt), 'det_float': float(dt), 'pairs': len(M), 'p': best,
            'nframes': len(frames), 'frame_strata': st, 'facedim': len(K),
            'Y_exact': [[str(x) for x in r] for r in Ye]}


if __name__ == '__main__':
    L = [json.loads(x) for x in open(sys.argv[1]) if x.strip()]
    idx = [int(x) for x in sys.argv[3:]] or range(len(L))
    fo = open(sys.argv[2], 'a')
    for i in idx:
        d = L[i]
        r = exact_point(d['contacts'], d['Y'])
        r['line'] = i; r['src'] = sys.argv[1]; r['float_det'] = d.get('det')
        fo.write(json.dumps(r) + '\n'); fo.flush()
        print(i, r['status'], r.get('det_float'), r.get('p'), r.get('frame_strata'), flush=True)
