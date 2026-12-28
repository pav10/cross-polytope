"""Independent exact checker for blocklp certificates (rule R4'; also accepts blockbb certificates).
Does not import blockbb or blocklp.  Derived from check_blockbb.py; additions:
  P<a><i><k>,<c>,  split of parameter (a,i,k) at the integer c (lo < c < hi), children [lo,c] and [c,hi];
  L  leaf: the next multiplier list m_j >= 0 of cert['lp']; the checker builds its own secant rows
     r_j(t) = sum_k sec_jk(z_jk(t)) - rhs_j  (constraint j) and the structural rows (facet simplex, nonincreasing first
     row), and checks max over the box of sum_j m_j r_j(t) < 0 in exact rationals.

It recomputes from the stratum file alone: the forced shell and the blocks, the root facet combinations, the
validity of every constraint used (a residue with that block part and a small enough axis Lee weight), the R2
floors (own subgroup enumeration), and then replays the DFS split tree, checking every leaf exactly (integers):
  E  a row box misses its facet simplex, or the first row of a block cannot be nonincreasing;
  D  2^{|R|} prod_a max(vertex-principle lower bound of |det X_a|, floor_a) > p*T  (Leibniz determinants);
  I  the maximum over ALL corner combinations of all rows of sum ||c_B X||_1 is below the constraint's right side.
Usage: python3 check_blockbb.py CERT.json.gz [strata.json]     -> prints CHECK PASS / FAIL
"""
import sys, json, gzip, itertools, os
from fractions import Fraction as F

D_LOW = {2: F(2), 3: F(38, 27), 4: F(2, 3)}


def perm_sign(pm):
    s, seen = 1, [False] * len(pm)
    for i in range(len(pm)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j] = True; j = pm[j]; L += 1
            if L % 2 == 0:
                s = -s
    return s


def det(M):
    d = len(M); tot = 0
    for pm in itertools.permutations(range(d)):
        t = perm_sign(pm)
        for i in range(d):
            t *= M[i][pm[i]]
            if t == 0:
                break
        tot += t
    return tot


def lee(x, p):
    x %= p
    return min(x, p - x)


def comps_of(G, p, n):
    sh = []
    for r in G:
        for c in itertools.product(*[[0] if x % p == 0 else [x % p, x % p - p] for x in r]):
            if sum(abs(v) for v in c) == p and sum(1 for v in c if v) >= 2:
                sh.append(c)
    both = {}
    for c in sh:
        for i in range(n):
            for j in range(i + 1, n):
                if c[i] and c[j]:
                    both.setdefault((i, j), set()).add(c[i] * c[j] > 0)
    disj = {k for k, v in both.items() if len(v) == 2}
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in disj:
                parent[find(i)] = find(j)
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(i)
    return sorted(sorted(g) for g in groups.values())


def floor_of(G, p, R, Bs, B):
    others = [k for I in Bs if I != B for k in I]
    w = {}
    for r in G:
        if any(r[k] % p for k in others):
            continue
        y = tuple(r[k] % p for k in B)
        v = F(sum(lee(r[k], p) for k in R), p)
        w[y] = min(w.get(y, F(99)), v)
    el = list(w)
    zero = tuple([0] * len(B))
    best = F(0)
    seen = set()
    for gens in itertools.combinations_with_replacement(el, 3):
        H = {zero}
        changed = True
        while changed:
            changed = False
            for h in list(H):
                for g in gens:
                    t = tuple((a + b) % p for a, b in zip(h, g))
                    if t not in H:
                        H.add(t); changed = True
        H = frozenset(H)
        if H in seen:
            continue
        seen.add(H)
        if not all(h in w for h in H):
            raise SystemExit('closure left the fibre set')
        wH = max([w[h] for h in H if h != zero], default=F(0))
        if wH < 1:
            best = max(best, len(H) * (1 - wH) ** len(B) * D_LOW[len(B)])
    return best


def corners(eps, lo, hi, S2):
    d = len(eps); out = []
    for ch in itertools.product(*[(lo[k], hi[k]) for k in range(d - 1)]):
        out.append([eps[k] * ch[k] for k in range(d - 1)] + [eps[d - 1] * (S2 - sum(ch))])
    return out


def main():
    cert = json.load(gzip.open(sys.argv[1], 'rt'))
    n, sid, p = cert['n'], cert['sid'], cert['p']
    here = os.path.dirname(os.path.abspath(__file__))
    sf = sys.argv[2] if len(sys.argv) > 2 else {5: here + '/../../small_index/theory/s5.json',
                                                 4: here + '/../../../../data/strata.json'}[n]
    D = json.load(open(sf)); D = D['strata'] if isinstance(D, dict) else D
    G = [tuple(x % D[sid]['p'] for x in r) for r in D[sid]['residues']]
    assert D[sid]['p'] == p, 'index mismatch'
    T = F(cert['T']); S = 1 << cert['K']; S2 = 2 * S
    comps = comps_of(G, p, n)
    R = sorted(I[0] for I in comps if len(I) == 1)
    Bs = cert['blocks']
    assert sorted(map(sorted, Bs)) == sorted(I for I in comps if len(I) > 1), 'blocks differ'
    assert sorted(cert['R']) == R, 'axis rows differ'
    cols = [k for B in Bs for k in B]
    assert cert['cols'] == cols
    # constraints
    Gset = set(G)
    for row in cert['cons']:
        c, rhs = row[:-1], row[-1]
        if all(x == 0 for x in c):
            # c_B = 0 gives ||c_B X||_1 = 0: only rhs <= 0 is a valid row (VERIFY.md, zero-row hole)
            assert rhs <= 0, ('invalid zero constraint', row)
            continue
        ok = False
        for g in G:
            if all((g[k] - c[j]) % p == 0 for j, k in enumerate(cols)):
                if 2 * p - 2 * sum(lee(g[k], p) for k in R) >= rhs:
                    ok = True; break
        assert ok, ('invalid constraint', row)
    floors = [floor_of(G, p, R, Bs, B) for B in Bs]
    for f, fc in zip(floors, cert['floors']):
        assert f >= F(fc), 'floor mismatch'
    # roots
    def flip_ok(i):
        return all(tuple((-x if k == i else x) % p for k, x in enumerate(r)) in Gset for r in G)
    gen = []
    per = []
    for B in Bs:
        d = len(B); fac = list(itertools.product((1, -1), repeat=d))
        opts = [[tuple([1] * d)]] + [[e for e in fac if e[0] == 1] if flip_ok(i) else fac for i in B[1:]]
        per.append([list(x) for x in itertools.product(*opts)])
    for combo in itertools.product(*per):
        gen.append(tuple(tuple(tuple(e) for e in blk) for blk in combo))
    croots = [tuple(tuple(tuple(e) for e in blk) for blk in box) for box in cert['roots']]
    assert len(set(croots)) == len(croots) and set(croots) == set(gen), 'roots differ'
    need = F(p) * T / 2 ** len(R)
    toks = cert['tokens']; pos = [0]

    # coupling floor data (own enumeration): subgroups of pi_a(G) and lifts {x, x-p} of every block class
    proj = []
    for a, B in enumerate(Bs):
        el = sorted({tuple(r[k] % p for k in B) for r in G})
        zero = tuple([0] * len(B)); subs = set()
        for gens in itertools.combinations_with_replacement(el, 3):
            H = {zero}; ch = True
            while ch:
                ch = False
                for h in list(H):
                    for g in gens:
                        t = tuple((x + y) % p for x, y in zip(h, g))
                        if t not in H:
                            H.add(t); ch = True
            subs.add(frozenset(H))
        proj.append(subs)

    def block_max_exact(box, b, c):
        d = len(Bs[b]); cs = [corners(*box[b][i], S2) for i in range(d)]
        return max(sum(abs(sum(c[i] * cmb[i][k] for i in range(d))) for k in range(d))
                   for cmb in itertools.product(*cs))

    def dyn(box, a):
        if len(Bs) < 2:
            return F(0)
        d = len(Bs[a]); mcache = {}
        def m(b, gb):
            if not any(gb):
                return 0
            if (b, gb) not in mcache:
                mcache[(b, gb)] = min(block_max_exact(box, b, c)
                                      for c in itertools.product(*[[x] if x == 0 else [x, x - p] for x in gb]))
            return mcache[(b, gb)]
        W = {}
        for r in G:
            h = tuple(r[k] % p for k in Bs[a])
            v = F(sum(lee(r[k], p) for k in R), p)
            for b, Bb in enumerate(Bs):
                if b != a:
                    v += F(m(b, tuple(r[k] % p for k in Bb)), 2 * p * S)
            W[h] = min(W.get(h, F(99)), v)
        best = F(0)
        for H in proj[a]:
            wH = max([W[h] for h in H if any(h)], default=F(0))
            if wH < 1:
                best = max(best, len(H) * (1 - wH) ** d * D_LOW[d])
        return best

    def leaf_D(box):
        tot = F(1)
        for a, B in enumerate(Bs):
            d = len(B)
            cs = [corners(*box[a][i], S2) for i in range(d)]
            vals = [det(list(cmb)) for cmb in itertools.product(*cs)]
            if min(vals) > 0:
                b = F(min(vals), S ** d)
            elif max(vals) < 0:
                b = F(-max(vals), S ** d)
            else:
                b = F(0)
            tot *= max(b, floors[a])
        if tot > need:
            return True
        tot = F(1)
        for a, B in enumerate(Bs):
            d = len(B)
            cs = [corners(*box[a][i], S2) for i in range(d)]
            vals = [det(list(cmb)) for cmb in itertools.product(*cs)]
            b = F(min(vals), S ** d) if min(vals) > 0 else (F(-max(vals), S ** d) if max(vals) < 0 else F(0))
            tot *= max(b, floors[a], dyn(box, a))
        return tot > need

    def leaf_I(box, j):
        row = cert['cons'][j]; c, rhs = row[:-1], row[-1]
        rows = [corners(*box[a][i], S2) for a, B in enumerate(Bs) for i in range(len(B))]
        best = None
        for cmb in itertools.product(*rows):
            tot = 0; off = 0; ri = 0
            for a, B in enumerate(Bs):
                d = len(B)
                for k in range(d):
                    tot += abs(sum(c[off + i] * cmb[ri + i][k] for i in range(d)))
                off += d; ri += d
            if best is None or tot > best:
                best = tot
        return best < rhs * S

    def leaf_E(box):
        for blk in box:
            for (eps, lo, hi) in blk:
                if sum(lo) > S2:
                    return True
        for blk in box:
            eps, lo, hi = blk[0]; d = len(eps)
            his = list(hi) + [S2 - sum(lo)]; los = list(lo) + [S2 - sum(hi)]
            if any(his[k] < los[k + 1] for k in range(d - 1)):
                return True
        return False

    vidx = {}
    for a, B in enumerate(Bs):
        for i in range(len(B)):
            for k in range(len(B) - 1):
                vidx[(a, i, k)] = len(vidx)
    nv = len(vidx); nc = len(cert['cons'])
    srows = []
    for a, B in enumerate(Bs):
        d = len(B)
        for i in range(d):                                  # last entry of the facet row >= 0
            v = [0] * nv
            for k in range(d - 1):
                v[vidx[(a, i, k)]] = -1
            srows.append((v, S2))
        for k in range(d - 2):                              # first row nonincreasing (all-plus facet)
            v = [0] * nv; v[vidx[(a, 0, k)]] = 1; v[vidx[(a, 0, k + 1)]] = -1
            srows.append((v, 0))
        v = [0] * nv
        for k in range(d - 1):
            v[vidx[(a, 0, k)]] += 1
        v[vidx[(a, 0, d - 2)]] += 1
        srows.append((v, -S2))
    lpq = cert.get('lp', []); lpos = [0]

    def leaf_L(box):
        mult = lpq[lpos[0]]; lpos[0] += 1
        lo = [0] * nv; hi = [0] * nv
        for a, B in enumerate(Bs):
            for i in range(len(B)):
                for k in range(len(B) - 1):
                    lo[vidx[(a, i, k)]] = box[a][i][1][k]; hi[vidx[(a, i, k)]] = box[a][i][2][k]
        tot = [F(0)] * nv; t0 = F(0)
        for j, ms in mult:
            m = F(ms)
            assert m >= 0, 'negative multiplier'
            if j < nc:
                row = cert['cons'][j]; c, rhs = row[:-1], row[-1]
                coef = [F(0)] * nv; c0 = F(-rhs * S)
                off = 0
                for a, B in enumerate(Bs):
                    d = len(B)
                    for k in range(d):
                        zc = [0] * nv; z0 = 0
                        for i in range(d):
                            eps = box[a][i][0]; ci = c[off + i]
                            if k < d - 1:
                                zc[vidx[(a, i, k)]] += ci * eps[k]
                            else:
                                for kk in range(d - 1):
                                    zc[vidx[(a, i, kk)]] -= ci * eps[d - 1]
                                z0 += ci * eps[d - 1] * S2
                        l = z0 + sum(x * (lo[v] if x > 0 else hi[v]) for v, x in enumerate(zc))
                        u = z0 + sum(x * (hi[v] if x > 0 else lo[v]) for v, x in enumerate(zc))
                        if l >= 0:
                            al, be = F(1), F(0)
                        elif u <= 0:
                            al, be = F(-1), F(0)
                        else:                                # |z| <= secant through (l,-l), (u,u) on [l,u]
                            al, be = F(u + l, u - l), F(-2 * u * l, u - l)
                        for v, x in enumerate(zc):
                            coef[v] += al * x
                        c0 += al * z0 + be
                    off += d
            else:
                v, cc = srows[j - nc]; coef = [F(x) for x in v]; c0 = F(cc)
            for q in range(nv):
                tot[q] += m * coef[q]
            t0 += m * c0
        mx = t0 + sum(x * (hi[q] if x > 0 else lo[q]) for q, x in enumerate(tot))
        return mx < 0

    nleaf = 0; nL = 0
    for root in cert['roots']:
        stack = [[[(tuple(e), [0] * (len(e) - 1), [S2] * (len(e) - 1)) for e in blk] for blk in root]]
        while stack:
            box = stack.pop()
            t = toks[pos[0]]
            if t == 'S':
                a, i, k = int(toks[pos[0] + 1]), int(toks[pos[0] + 2]), int(toks[pos[0] + 3]); pos[0] += 4
                eps, lo, hi = box[a][i]; mid = (lo[k] + hi[k]) // 2
                assert lo[k] < mid < hi[k]
                b1 = [list(blk) for blk in box]; b2 = [list(blk) for blk in box]
                h1 = list(hi); h1[k] = mid; l2 = list(lo); l2[k] = mid
                b1[a][i] = (eps, list(lo), h1); b2[a][i] = (eps, l2, list(hi))
                stack.append(b1); stack.append(b2)          # b2 is processed first
                continue
            if t == 'P':
                a, i, k = int(toks[pos[0] + 1]), int(toks[pos[0] + 2]), int(toks[pos[0] + 3])
                assert toks[pos[0] + 4] == ','
                e1 = toks.index(',', pos[0] + 5); c = int(toks[pos[0] + 5:e1]); pos[0] = e1 + 1
                eps, lo, hi = box[a][i]
                assert lo[k] < c < hi[k], 'bad cut'
                b1 = [list(blk) for blk in box]; b2 = [list(blk) for blk in box]
                h1 = list(hi); h1[k] = c; l2 = list(lo); l2[k] = c
                b1[a][i] = (eps, list(lo), h1); b2[a][i] = (eps, l2, list(hi))
                stack.append(b1); stack.append(b2)
                continue
            nleaf += 1
            if t == 'L':
                pos[0] += 1; nL += 1; assert leaf_L(box), 'L leaf fails'
                continue
            if t == 'E':
                pos[0] += 1; assert leaf_E(box), 'E leaf fails'
            elif t == 'D':
                pos[0] += 1; assert leaf_D(box), 'D leaf fails'
            elif t == 'I':
                e = toks.index(',', pos[0]); j = int(toks[pos[0] + 1:e]); pos[0] = e + 1
                assert leaf_I(box, j), 'I leaf fails'
            else:
                raise SystemExit('bad token')
    assert pos[0] == len(toks), 'trailing tokens'
    assert lpos[0] == len(lpq), 'unused LP certificates'
    print('CHECK PASS n=%d sid=%d p=%d T=%s leaves=%d (L %d): every admissible realization has det > T' % (n, sid, p, T, nleaf, nL))


if __name__ == '__main__':
    main()
