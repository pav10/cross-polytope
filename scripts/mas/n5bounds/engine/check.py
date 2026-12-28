"""Exact checker for run.py output (independent of bbn.py: own strata loading, shell constraints, allowed columns,
frame automorphisms, case coverage, X(v), determinants, relaxation rows, cover replay).  Python ints / Fractions.

Usage: python3 check.py file.pkl [--jobs 2]
Prints CASES-COVER, per-case CHECKED lines and 'CHECK PASS' iff
  (1) the threshold equals the one claimed (printed), (2) every pattern whose columns are maximal allowed sign
      vectors (rows nonzero) is equivalent under column signed permutations and Gamma-automorphisms to a case,
  (3) in every case the leaves tile the root box [0, 2N]^d by the deterministic bisection rule,
  (4) every leaf certificate holds in exact arithmetic.
"""
import sys, json, os, pickle, itertools, time
from math import isqrt, factorial
from fractions import Fraction as Fr
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))


def stratum(n, sid):
    if n == 4:
        s = [x for x in json.load(open(os.path.join(REPO, 'data/strata.json'))) if x['id'] == sid][0]
    else:
        s = json.load(open(os.path.join(REPO, 'scripts/mas/small_index/n5triage/s5.json')))['strata'][sid]
    return s['p'], {tuple(int(x) % s['p'] for x in r) for r in s['residues']}


def unit_shell(G, p, n):
    """c in Gamma with ||c||_1 = 1, numerators; by brute force over the box |a_k| <= p."""
    out = []
    for a in itertools.product(range(-p, p + 1), repeat=n):
        if sum(map(abs, a)) == p and tuple(x % p for x in a) in G and sum(1 for x in a if x) >= 2:
            out.append(a)
    return out


def column_ok(u, sh):
    for c in sh:
        s = set()
        for i, ui in enumerate(u):
            if c[i] and ui:
                s.add((c[i] > 0) == (ui > 0))
        if len(s) > 1:
            return False
    return True


def maximal_columns(sh, n):
    allu = [u for u in itertools.product((-1, 0, 1), repeat=n) if any(u) and column_ok(u, sh)]
    S = set(allu)
    def below(u, w): return u != w and all(x == 0 or x == y for x, y in zip(u, w))
    return [u for u in allu if not any(below(u, w) for w in S)]


def automorphisms(G, p, n):
    out = []
    for perm in itertools.permutations(range(n)):
        for sg in itertools.product((1, -1), repeat=n):
            # row map (T X)_i = sg_i X_perm(i);  c -> c T with (cT)_perm(i) = c_i sg_i
            def act(c):
                d = [0] * n
                for i in range(n):
                    d[perm[i]] = c[i] * sg[i]
                return tuple(x % p for x in d)
            if all(act(r) in G for r in G):
                out.append((perm, sg))
    return out


def colcanon(P):
    n = len(P); cols = []
    for k in range(n):
        u = [P[i][k] for i in range(n)]
        f = [x for x in u if x]
        if f and f[0] < 0:
            u = [-x for x in u]
        cols.append(tuple(u))
    return tuple(sorted(cols))


def rowact(P, perm, sg):
    return [[sg[i] * x for x in P[perm[i]]] for i in range(len(P))]


def check_cover_cases(meta, cases_M):
    n, p, G = meta['n'], meta['p'], meta['G']
    sh = unit_shell(G, p, n)
    U = maximal_columns(sh, n)
    Un = sorted({u if [x for x in u if x][0] > 0 else tuple(-x for x in u) for u in U})
    auts = automorphisms(G, p, n)
    caseset = {colcanon(M) for M in cases_M}
    cnt = 0
    for combo in itertools.combinations_with_replacement(range(len(Un)), n):
        P = [[Un[j][i] for j in combo] for i in range(n)]
        if not all(any(r) for r in P):
            continue
        cnt += 1
        if not any(colcanon(rowact(P, pm, sg)) in caseset for pm, sg in auts):
            return False, cnt, len(sh), len(U), len(auts)
    return True, cnt, len(sh), len(U), len(auts)


# ---------------------------------------------------------------- exact per-case objects
def det_int(A):
    """Bareiss fraction-free determinant of an integer matrix."""
    M = [list(r) for r in A]; n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


class Exact:
    def __init__(self, M, meta):
        self.n = n = meta['n']; self.N = meta['N']; self.p = meta['p']; self.G = meta['G']; self.TH = Fr(meta['TH'])
        self.rows = []
        for i in range(n):
            T = [k for k in range(n) if M[i][k]]
            self.rows.append((T, [M[i][k] for k in T]))
        self.groups = []; j = 0
        for T, _ in self.rows:
            self.groups.append(list(range(j, j + len(T) - 1))); j += len(T) - 1
        self.d = j
        # affine form of N*X_ik: (const, {param: coef})
        self.aff = [[(0, {}) for _ in range(n)] for _ in range(n)]
        for i, (T, s) in enumerate(self.rows):
            g = self.groups[i]
            for t in range(len(T) - 1):
                self.aff[i][T[t]] = (0, {g[t]: s[t]})
            self.aff[i][T[-1]] = (2 * self.N * s[-1], {jj: -s[-1] for jj in g})

    def X(self, v):
        return [[c + sum(cf * v[j] for j, cf in dd.items()) for (c, dd) in row] for row in self.aff]

    def L(self, a):
        """N * p * (cX)_k as affine forms (const, coef list)."""
        out = []
        for k in range(self.n):
            c0 = 0; co = [0] * self.d
            for i in range(self.n):
                if a[i]:
                    c, dd = self.aff[i][k]; c0 += a[i] * c
                    for j, cf in dd.items():
                        co[j] += a[i] * cf
            out.append((c0, co))
        return out

    def verts(self, lo, hi):
        return [tuple(hi[j] if b[j] else lo[j] for j in range(self.d)) for b in itertools.product((0, 1), repeat=self.d)]

    def member(self, a):
        return any(a) and tuple(x % self.p for x in a) in self.G

    def rng(self, f, lo, hi):
        c0, co = f
        return (c0 + sum(min(x * l, x * h) for x, l, h in zip(co, lo, hi)),
                c0 + sum(max(x * l, x * h) for x, l, h in zip(co, lo, hi)))

    def relax(self, a, lo, hi):
        """Exact row (coef, rhs): sum_k u_k(v) >= 2pN written as coef.v <= rhs, u_k >= |L_k| linear on the box."""
        lim = 2 * self.p * self.N
        coef = [Fr(0)] * self.d; const = Fr(0)
        for f in self.L(a):
            l, h = self.rng(f, lo, hi); c0, co = f
            if l >= 0:
                s, t = Fr(1), Fr(0)
            elif h <= 0:
                s, t = Fr(-1), Fr(0)
            else:
                s = Fr(h + l, h - l); t = Fr(-2 * h * l, h - l)
            for j in range(self.d):
                coef[j] += s * co[j]
            const += s * c0 + t
        return [-x for x in coef], const - lim        # sum u >= lim  <=>  (-coef).v <= const - lim

    def taylor(self, lo, hi):
        """Exact row-Hadamard data at the centre: (det(X_c) as Fraction, exact gradient list, remainder upper bound)."""
        n, d = self.n, self.d
        X2 = self.X([l + h for l, h in zip(lo, hi)])          # = X at 2c up to the constant part, fix below
        # X(2c) doubles the parameter part only; build 2*X_c directly instead
        X2 = [[2 * c0 + sum(cf * (lo[j] + hi[j]) for j, cf in dd.items()) for (c0, dd) in row] for row in self.aff]
        f = Fr(det_int(X2), 2 ** n)
        g = [Fr(0)] * d
        for i, gr in enumerate(self.groups):
            for j in gr:
                u = [2 * dd.get(j, 0) for (c0, dd) in self.aff[i]]
                Y = [r if k != i else u for k, r in enumerate(X2)]
                g[j] = Fr(det_int(Y), 2 ** n)
        K = 2 ** 24
        def sqrt_up(q):
            q = Fr(q)
            return Fr(isqrt((q.numerator * K * K) // q.denominator) + 1, K)
        R = [sqrt_up(Fr(sum(x * x for x in r), 4)) for r in X2]
        hh = [Fr(h - l, 2) for l, h in zip(lo, hi)]
        r = [sqrt_up(sum(hh[j] ** 2 for j in gr) + sum(hh[j] for j in gr) ** 2) if gr else Fr(0) for gr in self.groups]
        P = Fr(1); P0 = Fr(1)
        for a, b in zip(R, r):
            P *= a + b; P0 *= a
        S1 = Fr(0)
        for i in range(n):
            t = r[i]
            for j in range(n):
                if j != i:
                    t *= R[j]
            S1 += t
        return f, g, P - P0 - S1

    def check_leaf(self, lo, hi, cert):
        N, n, p = self.N, self.n, self.p
        lim = 2 * p * N
        thr = self.TH * N ** n
        kind = cert[0]
        if kind == 'dom':
            g = self.groups[cert[1]]
            return len(g) > 0 and sum(lo[j] for j in g) > 2 * N
        if kind == 'vdet':
            s = cert[1]
            return all(s * det_int(self.X(V)) > thr for V in self.verts(lo, hi))
        if kind == 'mink':
            # Minkowski: |det X| >= p 2^n / n!  <=>  |det Xint| n! >= p 2^n N^n ; all vertices below => box empty
            return all(abs(det_int(self.X(V))) * factorial(n) < p * 2 ** n * N ** n for V in self.verts(lo, hi))
        if kind == 'tmink':
            f, g, Bd = self.taylor(lo, hi)
            up = abs(f) + sum(abs(gj) * Fr(h - l, 2) for gj, l, h in zip(g, lo, hi)) + Bd
            return up * factorial(n) < p * 2 ** n * N ** n
        if kind == 'tdet':
            s = cert[1]
            f, g, Bd = self.taylor(lo, hi)
            lin = -sum(abs(gj) * Fr(h - l, 2) for gj, l, h in zip(g, lo, hi))
            return s * f + lin - Bd > thr
        if kind in ('vinf', 'vvec'):
            a = tuple(int(x) for x in cert[1])
            if not self.member(a):
                return False
            Ls = self.L(a)
            if kind == 'vinf':
                return sum(max(abs(l), abs(h)) for l, h in (self.rng(f, lo, hi) for f in Ls)) < lim
            for V in self.verts(lo, hi):
                if sum(abs(c0 + sum(x * y for x, y in zip(co, V))) for c0, co in Ls) >= lim:
                    return False
            return True
        if kind in ('lpinf', 'lpdet', 'lpdetH'):
            vy, zg = (cert[1], cert[2]) if kind == 'lpinf' else (cert[3], cert[4])
            comb = [Fr(0)] * self.d; rhs = Fr(0)
            for a, y in vy:
                a = tuple(int(x) for x in a)
                if not self.member(a):
                    return False
                y = Fr(round(float(y) * 2 ** 40), 2 ** 40)
                if y < 0:
                    return False
                coef, r = self.relax(a, lo, hi)
                for j in range(self.d):
                    comb[j] += y * coef[j]
                rhs += y * r
            ng = [g for g in self.groups if g]
            if len(zg) != len(ng):
                return False
            for g, z in zip(ng, zg):
                z = Fr(round(float(z) * 2 ** 40), 2 ** 40)
                if z < 0:
                    return False
                for j in g:
                    comb[j] += z
                rhs += z * 2 * N
            if kind == 'lpinf':
                mn = sum(min(c * l, c * h) for c, l, h in zip(comb, lo, hi))
                return mn > rhs
            s = cert[1]
            c0 = [Fr(l + h, 2) for l, h in zip(lo, hi)]
            if kind == 'lpdetH':
                f, g, Bd = self.taylor(lo, hi)
                g = [s * x for x in g]
                tot = [gj + cj for gj, cj in zip(g, comb)]
                mn = sum(min(c * l, c * h) for c, l, h in zip(tot, lo, hi)) - rhs
                return s * f - Bd + mn - sum(gj * cj for gj, cj in zip(g, c0)) > thr
            g = [Fr(round(float(x) * 2 ** 30), 2 ** 30) for x in cert[2]]
            m = min(s * det_int(self.X(V)) - sum(gj * (Vj - cj) for gj, Vj, cj in zip(g, V, c0))
                    for V in self.verts(lo, hi))
            tot = [gj + cj for gj, cj in zip(g, comb)]
            mn = sum(min(c * l, c * h) for c, l, h in zip(tot, lo, hi)) - rhs
            return m + mn - sum(gj * cj for gj, cj in zip(g, c0)) > thr
        return False


def replay(E, leaves, root=None):
    """Deterministic bisection replay; returns (ok, nfail, nleaves)."""
    it = iter(leaves); cur = [next(it, None)]; bad = [0]; cnt = [0]
    def rec(lo, hi):
        lf = cur[0]
        if lf is None:
            return False
        if list(lf[0]) == lo and list(lf[1]) == hi:
            cnt[0] += 1
            if not E.check_leaf(lo, hi, lf[2]):
                bad[0] += 1
            cur[0] = next(it, None)
            return True
        w = [h - l for l, h in zip(lo, hi)]
        if not w or max(w) <= 1:
            return False
        j = w.index(max(w)); mid = (lo[j] + hi[j]) // 2
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        return rec(lo, h2) and rec(l3, hi)
    sys.setrecursionlimit(100000)
    lo0, hi0 = root if root is not None else ([0] * E.d, [2 * E.N] * E.d)
    ok = rec(list(lo0), list(hi0)) and cur[0] is None
    return ok, bad[0], cnt[0]


META = None


def work(r):
    E = Exact(r['M'], META)
    t0 = time.time()
    if r['status'] != 'closed':
        return r['case'], False, 0, 0, 0.0, 'not closed'
    root = r.get('root')
    if root is not None and not META.get('local'):
        return r['case'], False, 0, 0, 0.0, 'root box given but run not marked local'
    ok, bad, cnt = replay(E, [(list(map(int, lo)), list(map(int, hi)), c) for lo, hi, c in r['leaves']],
                          None if root is None else (list(map(int, root[0])), list(map(int, root[1]))))
    return r['case'], ok and bad == 0, bad, cnt, time.time() - t0, ''


def main():
    global META
    D = pickle.load(open(sys.argv[1], 'rb'))
    jobs = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 1
    meta = D['meta']
    p, G = stratum(meta['n'], meta['sid'])
    assert p == meta['p'] and G == {tuple(x % p for x in r) for r in meta['G']}
    meta = dict(meta); meta['G'] = G
    META = meta
    print(f"n={meta['n']} stratum {meta['sid']} p={p} TH={meta['TH']} = {Fr(meta['TH']) / p} * p  N={meta['N']}",
          flush=True)
    t0 = time.time()
    cov = check_cover_cases(meta, [r['M'] for r in D['res']])
    print(f'CASES-COVER {cov[0]} (patterns {cov[1]}, shell {cov[2]}, maximal columns {cov[3]}, |Aut| {cov[4]}, '
          f'cases {len(D["res"])}/{meta["ncases"]}) [{time.time()-t0:.1f}s]', flush=True)
    allok = cov[0] and len(D['res']) == meta['ncases']
    if meta.get('local'):
        print('LOCAL RUN: the pattern cover is not claimed; only the leaves and the tiling of the given root box are '
              'checked', flush=True)
        allok = True
    if jobs > 1:
        with Pool(jobs) as pool:
            out = pool.map(work, D['res'], chunksize=1)
    else:
        out = [work(r) for r in D['res']]
    for c, ok, bad, cnt, t, msg in out:
        print(f'case {c}: CHECKED {ok} leaves {cnt} failures {bad} {t:.1f}s {msg}', flush=True)
        allok &= ok
    print(('LOCAL ' if meta.get('local') else '') + ('CHECK PASS' if allok else 'CHECK FAIL'), f'[{time.time()-t0:.0f}s]')


if __name__ == '__main__':
    main()
