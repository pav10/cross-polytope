"""[P+C] Stratum 15, X1-axis case (X1 = 2e_1): |det M| >= 2.59.. > 3 D*, i.e. det Lambda > D*.
Proof structure in axis-fiber.md section 4. This script:
 (1) checks exactly, on random rational frames of the case, that ||cX||_1 >= 2 for c in {D2,D3,D4,A-,alpha-,beta-}
     is equivalent to the per-coordinate 'min' inequalities used;
 (2) for Case I (p,q <= 1/2) and the 8 branch polytopes of Case II (p >= 1/2), enumerates the vertices EXACTLY
     (integer constraint rows; float screening of all 8-subsets, |det|<1/2 => singular since integer; exact Fraction
     solve and exact feasibility check of every candidate within 1e-6), and evaluates
         LB = min_V prod(d) - max_V (1/2) sum_{pairs} (e_ij + e_ji)^2      (prod(d)^(1/3) concave, the sum convex).
Variables z = (p, q, eAB, eAC, eBA, eBC, eCA, eCB); dA = 2-p-eAB-eAC, dB = 2-q-eBA-eBC, dC = 2-eCA-eCB."""
import itertools, random, sys
import numpy as np
from fractions import Fraction as F
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'src'))
from cp4.exact import det as edet

V = ['p', 'q', 'eAB', 'eAC', 'eBA', 'eBC', 'eCA', 'eCB']
def lin(**kw):                     # linear form as dict -> vector (const, coeffs)
    c = kw.pop('const', 0); return (F(c), [F(kw.get(v, 0)) for v in V])
def add(*fs):
    c = sum(f[0] for f in fs); return (c, [sum(f[1][i] for f in fs) for i in range(8)])
def sc(k, f): return (k * f[0], [k * x for x in f[1]])
dA = lin(const=2, p=-1, eAB=-1, eAC=-1); dB = lin(const=2, q=-1, eBA=-1, eBC=-1); dC = lin(const=2, eCA=-1, eCB=-1)
E = {v: lin(**{v: 1}) for v in V}
# constraints  f >= 0
def base():
    C = [E[v] for v in V]                                          # nonnegativity
    C += [add(dA, sc(-1, E['eBA']), sc(-1, E['eCA'])),             # dominance (closed)
          add(dB, sc(-1, E['eAB']), sc(-1, E['eCB'])),
          add(dC, sc(-1, E['eAC']), sc(-1, E['eBC']))]
    return C
def system(T1, T2, T3, case):
    """T_i in {'a','b'}: 'a' = resolved branch, 'b' = failure branch (with its branch condition)."""
    C = base()
    # D4: [kA] T1 + 2eCB + eAC + eBC <= 1
    t1 = sc(2, E['eCA']) if T1 == 'a' else add(dA, E['eBA'])
    C.append(add(lin(const=1), sc(-1, t1), sc(-2, E['eCB']), sc(-1, E['eAC']), sc(-1, E['eBC'])))
    C.append(add(dA, E['eBA'], sc(-2, E['eCA'])) if T1 == 'a' else add(sc(2, E['eCA']), sc(-1, dA), sc(-1, E['eBA'])))
    # D2: eBA + eCA + 2eAB + 2eAC <= 1   (min(q,2p) dropped)
    C.append(add(lin(const=1), sc(-1, E['eBA']), sc(-1, E['eCA']), sc(-2, E['eAB']), sc(-2, E['eAC'])))
    # D3: [kA] T2 + eAB + eCB + 2eBC <= 1
    t2 = sc(2, E['eBA']) if T2 == 'a' else add(dA, E['eCA'])
    C.append(add(lin(const=1), sc(-1, t2), sc(-1, E['eAB']), sc(-1, E['eCB']), sc(-2, E['eBC'])))
    C.append(add(dA, E['eCA'], sc(-2, E['eBA'])) if T2 == 'a' else add(sc(2, E['eBA']), sc(-1, dA), sc(-1, E['eCA'])))
    # A-: 2(p+q) + eCA + eCB + 2eAC + 2eBC <= 2
    C.append(add(lin(const=2), sc(-2, E['p']), sc(-2, E['q']), sc(-1, E['eCA']), sc(-1, E['eCB']), sc(-2, E['eAC']), sc(-2, E['eBC'])))
    # alpha-: 4p + 2eBA + 4eAB + eCB + 2eBC <= 4
    C.append(add(lin(const=4), sc(-4, E['p']), sc(-2, E['eBA']), sc(-4, E['eAB']), sc(-1, E['eCB']), sc(-2, E['eBC'])))
    # beta-: 4q + [kA] T3 + 2eAB + 2eAC <= 4
    t3 = add(sc(4, E['eBA']), E['eCA']) if T3 == 'a' else sc(2, dA)
    C.append(add(lin(const=4), sc(-4, E['q']), sc(-1, t3), sc(-2, E['eAB']), sc(-2, E['eAC'])))
    C.append(add(sc(2, dA), sc(-4, E['eBA']), sc(-1, E['eCA'])) if T3 == 'a' else add(sc(4, E['eBA']), E['eCA'], sc(-2, dA)))
    if case == 'I':
        C += [lin(const=F(1, 2), p=-1), lin(const=F(1, 2), q=-1)]
    else:
        C += [lin(const=F(-1, 2), p=1)]
    return C

def vertices(C):
    m = len(C)
    A = np.array([[float(x) for x in f[1]] for f in C]); b = np.array([-float(f[0]) for f in C])   # A z >= b
    # integer scaling for the singularity test
    Ai = []
    for f in C:
        den = 1
        for x in f[1]: den = den * x.denominator // np.gcd(den, x.denominator)
        Ai.append([float(x * den) for x in f[1]])
    Ai = np.array(Ai)
    out = set()
    subs = np.array(list(itertools.combinations(range(m), 8)))
    for s in range(0, len(subs), 50000):
        S = subs[s:s + 50000]
        dets = np.linalg.det(Ai[S])
        ok = np.abs(dets) > 0.5
        S = S[ok]
        if len(S) == 0: continue
        Z = np.linalg.solve(A[S], b[S][..., None])[..., 0]
        feas = (Z @ A.T - b >= -1e-6).all(axis=1)
        for idx in S[feas]:
            # exact solve
            M = [list(C[i][1]) + [-C[i][0]] for i in idx]
            n = 8
            for col in range(n):
                piv = next(r for r in range(col, n) if M[r][col] != 0)
                M[col], M[piv] = M[piv], M[col]
                pv = M[col][col]; M[col] = [x / pv for x in M[col]]
                for r in range(n):
                    if r != col and M[r][col] != 0:
                        fct = M[r][col]; M[r] = [x - fct * y for x, y in zip(M[r], M[col])]
            z = tuple(M[r][n] for r in range(n))
            if all(f[0] + sum(a * x for a, x in zip(f[1], z)) >= 0 for f in C):
                out.add(z)
    return out

def ev(f, z): return f[0] + sum(a * x for a, x in zip(f[1], z))
def check_identities(trials=3000):
    """||cX||_1 >= 2 <=> per-coordinate inequality, exactly, on random rational frames X1 = 2e1, rows 2-4 >= 0, sum 2."""
    rnd = random.Random(1)
    vecs = {'D4': (0, F(1, 3), F(1, 3), F(-2, 3)), 'D2': (0, F(-2, 3), F(1, 3), F(1, 3)), 'D3': (0, F(1, 3), F(-2, 3), F(1, 3)),
            'A-': (F(-1, 2), F(1, 3), F(1, 3), F(-1, 6)), 'al-': (F(-1, 2), F(2, 3), F(-1, 3), F(1, 6)),
            'be-': (F(-1, 2), F(-1, 3), F(2, 3), F(1, 6))}
    for _ in range(trials):
        rows = []
        for r in range(3):
            w = [F(rnd.randint(0, 12)) for _ in range(4 if r < 2 else 3)]
            if sum(w) == 0: w[0] = F(1)
            s = sum(w); w = [2 * x / s for x in w]
            rows.append(w if r < 2 else [F(0)] + w)
        X = [[F(2), F(0), F(0), F(0)]] + rows
        p, q = X[1][0], X[2][0]; A, B, C = X[1][1:], X[2][1:], X[3][1:]
        mn = lambda u, v: sum(min(a, b) for a, b in zip(u, v))
        form = {'D4': mn([a + b for a, b in zip(A, B)], [2 * c for c in C]) <= 1,
                'D2': min(q, 2 * p) + mn([b + c for b, c in zip(B, C)], [2 * a for a in A]) <= 1,
                'D3': min(p, 2 * q) + mn([a + c for a, c in zip(A, C)], [2 * b for b in B]) <= 1,
                'A-': 2 * (p + q) + mn([2 * (a + b) for a, b in zip(A, B)], C) <= 2,
                'al-': 4 * p + mn([4 * a + c for a, c in zip(A, C)], [2 * b for b in B]) <= 4,
                'be-': 4 * q + mn([4 * b + c for b, c in zip(B, C)], [2 * a for a in A]) <= 4}
        for k, c in vecs.items():
            nrm = sum(abs(sum(c[i] * X[i][j] for i in range(4))) for j in range(4))
            assert (nrm >= 2) == form[k], (k, X)
    print('identities OK')

if __name__ == '__main__':
    check_identities()
    worst = None
    cases = [('I', 'a', 'a', 'a')] + [('II',) + t for t in itertools.product('ab', repeat=3)]
    for case, T1, T2, T3 in cases:
        Vt = vertices(system(T1, T2, T3, case))
        if not Vt:
            print(case, T1, T2, T3, 'empty'); continue
        P = min(ev(dA, z) * ev(dB, z) * ev(dC, z) for z in Vt)
        S = max(F(1, 2) * ((z[2] + z[4]) ** 2 + (z[3] + z[6]) ** 2 + (z[5] + z[7]) ** 2) for z in Vt)
        print(case, T1, T2, T3, 'vertices', len(Vt), 'min prod d', P, float(P), 'max second', S, float(S), 'LB', float(P - S), flush=True)
        worst = P - S if worst is None else min(worst, P - S)
    print('worst LB on |det M|:', worst, float(worst), ' -> det Lambda >=', float(worst / 3))
