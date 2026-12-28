"""Exact branch-and-bound for BLOCK strata (rule R4, REPORT §4).  Dimension-generic (n = 4 validation, n = 5).

Reduction [P] (REPORT §4.1).  If the forced shell splits the frame rows into blocks (THEORY_REVIEW §2), then after a
signed permutation of the ambient coordinates X is block diagonal; a block of size 1 is an axis row 2e_k.  For
c in Gamma, ||cX||_1 = 2||c_R||_1 + sum_a ||c_{B_a} X_a||_1 (R = axis rows, B_a = the other blocks), so
Lambda = Gamma X is admissible iff for every residue g in G and every lift c_B of its block part
        sum_a ||c_{B_a} X_a||_1  >=  2 - 2 Lee(g_R)                                                   (A)
(Lee(g_R) = the least ||c_R||_1 over lifts of the axis part; the case c_B = 0 holds by the Lee criterion), and
det Lambda = 2^{|R|} prod_a |det X_a| / p.

B&B [P+C].  Each non-axis row lies on a closed facet {eps.x = 2, eps_k x_k >= 0} of the l1 sphere of its block; rows
are parametrised by the first d-1 absolute values (dyadic boxes).  The first row of every block is put on the
all-plus facet (signed permutations of a block's coordinates are isometries).  A box is CLOSED if
  (det)  the vertex principle (det is affine in each row; each row ranges over the image of its box) gives
         2^{|R|} prod_a min|det X_a| > p*T,  or
  (inf)  some constraint (A) from a finite list has an interval upper bound of its left side below its right side,
  (emp)  a row's box misses its facet simplex (sum of the lower ends > 2).
All tests are exact integer arithmetic (parameters are multiples of 2^-K).  A completed run is a proof that every
admissible realization of the stratum has det Lambda > T.

Usage: python3 blockbb.py n SID T [--strata FILE] [--K 22] [--maxbox N] [--normmax 3] [--json OUT]
"""
import sys, json, time, argparse, itertools
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])


def lee_num(r, idx, p):
    return sum(min(r[k] % p, p - r[k] % p) for k in idx)


def setup(n, G, p, normmax):
    sh = shell_n(G, p, n)
    comps = blocks_n(sh, n)
    R = [I[0] for I in comps if len(I) == 1]
    Bs = [I for I in comps if len(I) > 1]
    cols = [k for B in Bs for k in B]          # non-axis frame coordinates, block by block
    cons = {}
    for r in G:
        L = lee_num(r, R, p)
        rhs = 2 * p - 2 * L                    # (2 - 2Lee) * p
        if rhs <= 0:
            continue
        opts = []
        for k in cols:
            x = r[k] % p
            opts.append([x + p * t for t in range(-3, 3) if abs(x + p * t) <= normmax * p])
        for c in itertools.product(*opts):
            if not any(c) or sum(abs(v) for v in c) > normmax * p:
                continue
            key = max(tuple(c), tuple(-v for v in c))
            if key not in cons or cons[key] < rhs:
                cons[key] = rhs
    C = np.array(list(cons.keys()), dtype=np.int64)
    rhs = np.array([cons[k] for k in cons], dtype=np.int64)
    return R, Bs, cols, C, rhs, sh


def shell_n(G, p, n):
    out = set()
    for r in G:
        opts = [[0] if x % p == 0 else [x % p, x % p - p] for x in r]
        for c in itertools.product(*opts):
            if sum(abs(x) for x in c) == p and sum(1 for x in c if x) >= 2:
                out.add(max(c, tuple(-x for x in c)))
    return sorted(out)


def blocks_n(sh, n):
    rel = {}
    for c in sh:
        S = [i for i in range(n) if c[i]]
        for i, j in itertools.combinations(S, 2):
            rel.setdefault((i, j), set()).add(1 if c[i] * c[j] > 0 else -1)
    dis = {k for k, v in rel.items() if len(v) == 2}
    adj = {i: {j for j in range(n) if j != i and (min(i, j), max(i, j)) not in dis} for i in range(n)}
    seen, comps = set(), []
    for i in range(n):
        if i in seen:
            continue
        st, comp = [i], set()
        while st:
            v = st.pop()
            if v in comp:
                continue
            comp.add(v); st.extend(adj[v] - comp)
        seen |= comp; comps.append(sorted(comp))
    return comps


D_LOW = {1: F(2), 2: F(2), 3: F(38, 27), 4: F(2, 3)}   # [P], [P], [Cite Minkowski], [P Minkowski]


def subgroups(elems, p):
    zero = tuple([0] * len(next(iter(elems))))
    def close(gens):
        H = {zero}; fr = [zero]
        while fr:
            new = []
            for h in fr:
                for g in gens:
                    t = tuple((x + y) % p for x, y in zip(h, g))
                    if t not in H:
                        H.add(t); new.append(t)
            fr = new
        return frozenset(H)
    seen = {frozenset([zero])}; st = [frozenset([zero])]
    while st:
        H = st.pop()
        for g in elems:
            if g not in H:
                K = close([x for x in H if any(x)] + [g])
                if K not in seen:
                    seen.add(K); st.append(K)
    return seen


def r2_floor(G, p, R, Bs, B, n):
    """Lemma R2 (REPORT §2): |det X_B| >= max_H |H| (1 - w(H))^d D_d."""
    others = [k for I in Bs if I is not B for k in I]
    w = {}
    for r in G:
        if any(r[k] % p for k in others):
            continue
        y = tuple(r[k] % p for k in B); v = F(lee_num(r, R, p), p)
        if y not in w or v < w[y]:
            w[y] = v
    best = F(0)
    for H in subgroups(set(w), p):
        wH = max([w[h] for h in H if any(h)], default=F(0))
        if wH < 1:
            best = max(best, len(H) * (1 - wH) ** len(B) * D_LOW[len(B)])
    return best


class Problem:
    def __init__(self, n, G, p, T, K=22, normmax=3, couple=True):
        self.n, self.p, self.T, self.K = n, p, T, K
        self.G = [tuple(x % p for x in r) for r in G]
        self.S = 1 << K                       # parameter scale: value 1 <-> S
        self.R, self.Bs, self.cols, self.C, self.rhs, self.sh = setup(n, G, p, normmax)
        self.rhs_s = self.rhs * self.S        # compare with C (over p) * x (over S)
        self.Cpos = np.maximum(self.C, 0); self.Cneg = np.minimum(self.C, 0)
        # need: 2^{|R|} prod |det X_a| > p T  <=>  prod |det X_a| > need
        self.need = F(p) * T / (2 ** len(self.R))
        self.signs = {d: np.array(list(itertools.product((1, -1), repeat=d)), dtype=np.int64) for d in range(1, n + 1)}
        self.floor = [r2_floor(G, p, self.R, self.Bs, B, n) for B in self.Bs]
        self.couple = couple
        if couple and len(self.Bs) > 1:
            self.setup_couple()
        self.rowsof = []                       # global row index list per block (local order = block order)
        self.colpos = {}                       # frame coordinate -> position in cols
        for j, k in enumerate(self.cols):
            self.colpos[k] = j

    # a box: for each block a, for each row (local i), eps (tuple of +-1, length d), lo, hi lists (length d-1)
    def row_interval(self, eps, lo, hi):
        """intervals of the d entries of a row (scaled by S)."""
        d = len(eps); S2 = 2 * self.S
        out = []
        for k in range(d - 1):
            a, b = eps[k] * lo[k], eps[k] * hi[k]
            out.append((min(a, b), max(a, b)))
        a, b = eps[d - 1] * (S2 - sum(hi)), eps[d - 1] * (S2 - sum(lo))
        out.append((min(a, b), max(a, b)))
        return out

    def row_corners(self, eps, lo, hi):
        d = len(eps); S2 = 2 * self.S
        res = []
        for ch in itertools.product(*[(lo[k], hi[k]) if lo[k] != hi[k] else (lo[k],) for k in range(d - 1)]):
            v = [eps[k] * ch[k] for k in range(d - 1)] + [eps[d - 1] * (S2 - sum(ch))]
            res.append(v)
        return res

    def det_bound(self, box):
        """lower bound (Fraction) for prod_a |det X_a| over the box (vertex principle), and per-block signs."""
        tot = F(1)
        for a, B in enumerate(self.Bs):
            d = len(B)
            corners = [self.row_corners(*box[a][i]) for i in range(d)]
            mn, mx = None, None
            for combo in itertools.product(*corners):
                v = idet(combo)
                if mn is None or v < mn: mn = v
                if mx is None or v > mx: mx = v
            if mn > 0:
                b = F(mn, self.S ** d)
            elif mx < 0:
                b = F(-mx, self.S ** d)
            else:
                b = F(0)
            b = max(b, self.floor[a])
            if self.couple and len(self.Bs) > 1 and b * tot * self.restfloor[a] <= self.need:
                b = max(b, self.dyn_floor(box, a))
            tot *= b
        return tot

    # ---- coupling floor (Lemma R2 with the other blocks' coset maxima; REPORT §4.3) ----
    def setup_couple(self):
        G, p = self.G, self.p
        self.lifts = []          # per block b: (matrix of lifts (L, d_b), class index per lift, number of classes, class map)
        for b, B in enumerate(self.Bs):
            cls = {}
            rows, idx = [], []
            for r in G:
                gb = tuple(r[k] % p for k in B)
                if not any(gb) or gb in cls:
                    continue
                cls[gb] = len(cls)
                for c in itertools.product(*[[x] if x == 0 else [x, x - p] for x in gb]):
                    rows.append(c); idx.append(cls[gb])
            self.lifts.append((np.array(rows, dtype=np.int64).reshape(-1, len(B)), np.array(idx), len(cls), cls))
        self.fib = []            # per block a: (class of pi_a g per g, 2S*Lee_R(g), per other block b: class index or -1)
        self.subs = []
        for a, B in enumerate(self.Bs):
            hcls = {}; hidx = []; base = []; oth = []
            for r in G:
                h = tuple(r[k] % p for k in B)
                if h not in hcls:
                    hcls[h] = len(hcls)
                hidx.append(hcls[h]); base.append(2 * self.S * lee_num(r, self.R, p))
                row = []
                for b, Bb in enumerate(self.Bs):
                    if b == a:
                        continue
                    gb = tuple(r[k] % p for k in Bb)
                    row.append((b, self.lifts[b][3].get(gb, -1)))
                oth.append(row)
            subs = []
            for H in subgroups(set(hcls), p):
                nz = [hcls[h] for h in H if any(h)]
                if nz:
                    subs.append((len(H), np.array(nz)))
            self.fib.append((np.array(hidx), np.array(base, dtype=np.int64), oth, len(hcls)))
            self.subs.append(subs)
        self.restfloor = []
        for a in range(len(self.Bs)):
            f = F(1)
            for b in range(len(self.Bs)):
                if b != a:
                    f *= self.floor[b]
            self.restfloor.append(f)

    def block_max(self, box, b, L):
        """exact max over the box of ||c X_b||_1 for each lift row c of L (scaled by p*S)."""
        d = len(self.Bs[b]); sv = self.signs[d]
        Mx = np.zeros((d, len(sv)), dtype=np.int64); Mn = np.zeros((d, len(sv)), dtype=np.int64)
        for i in range(d):
            V = np.array(self.row_corners(*box[b][i]), dtype=np.int64)
            vals = V @ sv.T
            Mx[i] = vals.max(0); Mn[i] = vals.min(0)
        return (np.maximum(L, 0) @ Mx + np.minimum(L, 0) @ Mn).max(1)

    def dyn_floor(self, box, a):
        d = len(self.Bs[a]); p, S = self.p, self.S
        mb = {}
        for b in range(len(self.Bs)):
            if b == a:
                continue
            L, idx, ncls, _ = self.lifts[b]
            vals = self.block_max(box, b, L)
            m = np.full(ncls, np.iinfo(np.int64).max, dtype=np.int64)
            np.minimum.at(m, idx, vals)
            mb[b] = m
        hidx, base, oth, nh = self.fib[a]
        Wg = base.copy()                                   # 2pS * w_g  (Lee part: 2S*LeeNum ; m part: p*S units)
        for gi, row in enumerate(oth):
            for b, ci in row:
                if ci >= 0:
                    Wg[gi] += mb[b][ci]
        Wh = np.full(nh, np.iinfo(np.int64).max, dtype=np.int64)
        np.minimum.at(Wh, hidx, Wg)
        den = 2 * p * S
        best, arg = 0.0, None
        for sz, nz in self.subs[a]:
            W = int(Wh[nz].max())
            if W < den:
                v = sz * (1 - W / den) ** d
                if v > best:
                    best, arg = v, (sz, W)
        if arg is None:
            return F(0)
        return arg[0] * (1 - F(arg[1], den)) ** d * D_LOW[d]

    def infeasible(self, box):
        """exact max of ||c_B X||_1 over the (superset) box: ||z||_1 = max_s s.z per block, and for fixed s the
        maximum is separable over rows and attained at a corner of each row box."""
        U = np.zeros(len(self.C), dtype=object)
        off = 0
        for a, B in enumerate(self.Bs):
            d = len(B)
            sv = self.signs[d]                                   # (2^d, d)
            Mx = np.zeros((d, len(sv)), dtype=np.int64); Mn = np.zeros((d, len(sv)), dtype=np.int64)
            for i in range(d):
                V = np.array(self.row_corners(*box[a][i]), dtype=np.int64)   # (corners, d)
                vals = V @ sv.T                                              # (corners, 2^d)
                Mx[i] = vals.max(0); Mn[i] = vals.min(0)
            Cp = self.Cpos[:, off:off + d]; Cn = self.Cneg[:, off:off + d]
            Ua = (Cp @ Mx + Cn @ Mn).max(1)
            U = U + Ua if a else Ua
            off += d
        bad = np.nonzero(U < self.rhs_s)[0]
        return int(bad[0]) if len(bad) else -1

    def empty(self, box):
        S2 = 2 * self.S
        if any(sum(r[1]) > S2 for blk in box for r in blk):
            return True
        # symmetry: first row of every block has nonincreasing entries (column permutations of the block fix the
        # all-plus facet and are isometries)
        for blk in box:
            eps, lo, hi = blk[0]
            d = len(eps)
            his = list(hi) + [S2 - sum(lo)]; los = list(lo) + [S2 - sum(hi)]
            for k in range(d - 1):
                if his[k] < los[k + 1]:
                    return True
        return False

    def centre_feasible(self, box):
        """float check of the box centre against the finite constraint list (search only)."""
        m = len(self.cols); X = np.zeros((m, m)); off = 0; dets = []
        for a, B in enumerate(self.Bs):
            d = len(B)
            for i in range(d):
                eps, lo, hi = box[a][i]
                mid = [(l + h) / 2 / self.S for l, h in zip(lo, hi)]
                if sum(mid) > 2:
                    return None
                v = [eps[k] * mid[k] for k in range(d - 1)] + [eps[d - 1] * (2 - sum(mid))]
                X[off + i, off:off + d] = v
            dets.append(abs(np.linalg.det(X[off:off + d, off:off + d])))
            off += d
        Y = self.C / self.p
        if (np.abs(Y @ X).sum(1) >= self.rhs / self.p - 1e-12).all():
            return float(np.prod(dets))
        return None

    def roots(self):
        per_block = []
        for B in self.Bs:
            d = len(B)
            facets = list(itertools.product((1, -1), repeat=d))
            first = [tuple([1] * d)]
            fl = []
            for i in B[1:]:
                # if G is invariant under negating frame coordinate i, X_i -> -X_i is a symmetry: eps_i[0] = +1
                fl.append([e for e in facets if e[0] == 1] if self.flip_ok(i) else facets)
            opts = []
            for combo in itertools.product(first, *fl):
                opts.append([(eps, [0] * (d - 1), [2 * self.S] * (d - 1)) for eps in combo])
            per_block.append(opts)
        for combo in itertools.product(*per_block):
            yield [list(blk) for blk in combo]

    def flip_ok(self, i):
        G = set(self.G)
        return all(tuple((-x if k == i else x) % self.p for k, x in enumerate(r)) in G for r in G)

    def split(self, box):
        best = None
        for a, blk in enumerate(box):
            for i, (eps, lo, hi) in enumerate(blk):
                for k in range(len(lo)):
                    w = hi[k] - lo[k]
                    if best is None or w > best[0]:
                        best = (w, a, i, k)
        w, a, i, k = best
        if w <= 1:
            return None
        eps, lo, hi = box[a][i]; mid = (lo[k] + hi[k]) // 2
        b1 = [list(blk) for blk in box]; b2 = [list(blk) for blk in box]
        h1 = list(hi); h1[k] = mid; l2 = list(lo); l2[k] = mid
        b1[a][i] = (eps, list(lo), h1); b2[a][i] = (eps, l2, list(hi))
        self.last_split = (a, i, k)
        return b1, b2


def idet(M):
    d = len(M)
    if d == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if d == 3:
        a, b, c = M
        return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0]))
    s = 0
    for j in range(d):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        s += (-1) ** j * M[0][j] * idet(minor)
    return s


def run(n, G, p, T, K=22, maxbox=10 ** 7, normmax=3, log=None, tlim=None, cert=None):
    """cert: a list; if given, the DFS tokens are appended (E, D, I<j>, S<a><i><k>; preorder, second child first)."""
    P = Problem(n, G, p, T, K, normmax)
    t0 = time.time()
    stats = dict(boxes=0, det=0, inf=0, emp=0, unresolved=0, candidates=[], roots=0)
    if not P.Bs:
        return P, stats
    stack = [(b, F(1)) for b in P.roots()]; stats['roots'] = len(stack)
    tok = cert.append if cert is not None else (lambda x: None)
    closedvol = F(0); total = F(len(stack))
    while stack:
        box, vol = stack.pop()
        stats['boxes'] += 1
        if stats['boxes'] > maxbox or (tlim and time.time() - t0 > tlim):
            stats['unresolved'] += 1 + len(stack); break
        if P.empty(box):
            stats['emp'] += 1; closedvol += vol; tok('E'); continue
        j = P.infeasible(box)
        if j >= 0:
            stats['inf'] += 1; closedvol += vol; tok('I%d,' % j); continue
        if P.det_bound(box) > P.need:
            stats['det'] += 1; closedvol += vol; tok('D'); continue
        cf = P.centre_feasible(box)
        if cf is not None and cf <= float(P.need):
            stats['candidates'].append(cf)
            if len(stats['candidates']) >= 3:
                stats['unresolved'] += 1 + len(stack); break
        sp = P.split(box)
        if sp is None:
            stats['unresolved'] += 1; continue
        tok('S%d%d%d' % P.last_split)
        stack.extend([(sp[0], vol / 2), (sp[1], vol / 2)])
        if log and stats['boxes'] % 50000 == 0:
            print('  heartbeat boxes', stats['boxes'], 'stack', len(stack), 'closed %.6f' % float(closedvol / total),
                  '%.0fs' % (time.time() - t0), file=log, flush=True)
    stats['secs'] = round(time.time() - t0, 2)
    stats['closed_fraction'] = float(closedvol / total) if total else 1.0
    stats['closed'] = stats['unresolved'] == 0 and not stats['candidates']
    return P, stats


def write_cert(path, n, sid, p, T, P, toks):
    import gzip
    roots = [[[list(r[0]) for r in blk] for blk in box] for box in P.roots()]   # facets only (boxes are full)
    roots.reverse()                                                               # processing order (stack pops last)
    cons = [[int(x) for x in c] + [int(r)] for c, r in zip(P.C, P.rhs)]
    floors = [str(f) for f in P.floor]
    with gzip.open(path, 'wt') as f:
        json.dump(dict(n=n, sid=sid, p=p, T=str(T), K=P.K, R=P.R, blocks=P.Bs, cols=P.cols, roots=roots,
                       cons=cons, floors=floors, tokens=''.join(toks)), f)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('sid', type=int); ap.add_argument('T')
    ap.add_argument('--strata', default=None); ap.add_argument('--K', type=int, default=22)
    ap.add_argument('--maxbox', type=int, default=2 * 10 ** 6); ap.add_argument('--normmax', default='3')
    ap.add_argument('--tlim', type=float, default=None); ap.add_argument('--cert', default=None)
    a = ap.parse_args()
    if a.strata is None:
        a.strata = {5: __file__.rsplit('/', 1)[0] + '/../../small_index/theory/s5.json',
                    4: __file__.rsplit('/', 1)[0] + '/../../../../data/strata.json'}[a.n]
    D = json.load(open(a.strata)); D = D['strata'] if isinstance(D, dict) else D
    s = D[a.sid]; G = [tuple(r) for r in s['residues']]; p = s['p']
    toks = [] if a.cert else None
    P, st = run(a.n, G, p, F(a.T), a.K, a.maxbox, F(a.normmax), log=sys.stdout, tlim=a.tlim, cert=toks)
    if a.cert and st['closed']:
        write_cert(a.cert, a.n, a.sid, p, a.T, P, toks)
    print(json.dumps(dict(n=a.n, sid=a.sid, p=p, T=a.T, R=P.R, blocks=P.Bs, ncons=len(P.C), **st)))


if __name__ == '__main__':
    main()
