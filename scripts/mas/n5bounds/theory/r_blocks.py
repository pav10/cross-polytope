"""Rules R1 (block rule) and R2 (axis rows with exact fiber weights) for the n = 5 strata.  Exact arithmetic.

R1 [P] (THEORY_REVIEW §2, HIGHER_DIM §1.5):  det Lambda >= prod_a p_a D_{d_a} / p over the forced blocks.
R2 [P] (this track, REPORT §2):  rows forced disjoint from all other rows are axis rows 2e_k (up to sign);
  for every other block B_a and every subgroup H of Y_a (block-a projections of the residues that vanish on
  the other non-axis blocks) with w(H) = max_{h != 0} w(h) < 1,
      |det X_a| >= |H| (1 - w(H))^{d_a} D_{d_a},
  where w(y) = min Lee weight of the axis part over the fiber of y.  det Lambda = 2^{|R|} prod_a |det X_a| / p.

Usage: python3 r_blocks.py [T]  -> r_blocks.json (per stratum: p, type, R1 uncond/cond, R2 uncond/cond).
"""
import sys, json
from fractions import Fraction as F
from collections import Counter
from n5common import load, shell, blocks, block_bound, D_UNCOND, D_COND, T as T0, LOCALMIN, N


def subgroups(elems, p):
    """all subgroups of the finite group `elems` (tuples mod p, closed under addition)."""
    zero = tuple([0] * len(next(iter(elems))))
    def close(gens):
        H = {zero}
        frontier = [zero]
        while frontier:
            new = []
            for h in frontier:
                for g in gens:
                    s = tuple((a + b) % p for a, b in zip(h, g))
                    if s not in H:
                        H.add(s); new.append(s)
            frontier = new
        return frozenset(H)
    seen = {frozenset([zero])}
    stack = [frozenset([zero])]
    while stack:
        H = stack.pop()
        for g in elems:
            if g in H:
                continue
            K = close(list(H) + [g]) if len(H) < 2 else close([x for x in H if x != zero] + [g])
            if K not in seen:
                seen.add(K); stack.append(K)
    return seen


def lee_part(r, idx, p):
    return F(sum(min(r[k] % p, p - r[k] % p) for k in idx), p)


def r2_bound(G, p, comps, Dd):
    R = [I[0] for I in comps if len(I) == 1]
    Bs = [I for I in comps if len(I) > 1]
    if not R:
        return None, None
    total = F(2) ** len(R)
    detail = []
    for B in Bs:
        others = [k for I in Bs if I is not B for k in I]
        E = [r for r in G if all(r[k] % p == 0 for k in others)]
        w = {}
        for r in E:
            y = tuple(r[k] % p for k in B)
            v = lee_part(r, R, p)
            if y not in w or v < w[y]:
                w[y] = v
        best, bestH = F(0), None
        for H in subgroups(set(w), p):
            nz = [h for h in H if any(h)]
            wH = max([w[h] for h in nz], default=F(0))
            if wH >= 1:
                continue
            b = len(H) * (1 - wH) ** len(B) * Dd[len(B)]
            if b > best:
                best, bestH = b, (len(H), wH)
        total *= best
        detail.append((len(B), bestH[0], str(bestH[1]), str(best)))
    return total / p, detail


def main():
    T = F(sys.argv[1]) if len(sys.argv) > 1 else T0
    rows = []
    for s in load():
        p, G = s['p'], s['G']
        sh = shell(G, p, 2)
        comps = blocks(sh)
        maxsupp = max([sum(1 for x in c if x) for c in sh], default=0)
        typ = 'empty' if not sh else ('blocks' if len(comps) > 1 else ('facet>=3' if maxsupp >= 3 else 'pairs-only'))
        r1u = block_bound(G, p, comps, D_UNCOND); r1c = block_bound(G, p, comps, D_COND)
        r2u, det_u = r2_bound(G, p, comps, D_UNCOND) if len(comps) > 1 else (None, None)
        r2c, det_c = r2_bound(G, p, comps, D_COND) if len(comps) > 1 else (None, None)
        bu = max(r1u, r2u or 0); bc = max(r1c, r2c or 0)
        # sanity: realization-wide bounds cannot exceed the axis lattice 2*Gamma (det 32/p), a realization of every stratum
        assert bu <= F(32, p) and bc <= F(32, p), s['id']
        rows.append(dict(id=s['id'], p=p, typ=typ, pattern=sorted(len(I) for I in comps), maxsupp=maxsupp,
                         R1u=r1u, R1c=r1c, R2u=r2u, R2c=r2c, best_u=bu, best_c=bc, r2detail=det_u,
                         ex_u=bu > T, ex_c=bc > T))
    big = [r for r in rows if r['p'] >= 5]
    print('T =', T, '; strata', len(rows), '; with p >= 5:', len(big))
    for key, lab in (('R1u', 'R1 uncond'), ('R1c', 'R1 cond(Thm Z)')):
        print(lab, 'excludes', sum(1 for r in big if r[key] > T))
    print('R1+R2 uncond excludes', sum(r['ex_u'] for r in big), '; cond', sum(r['ex_c'] for r in big))
    newu = [r for r in big if r['ex_u'] and not r['R1u'] > T]
    print('  new by R2 (uncond):', len(newu), Counter(tuple(r['pattern']) for r in newu))
    rem = [r for r in big if not r['ex_u']]
    print('remaining (uncond):', len(rem), Counter(r['typ'] for r in rem))
    print('remaining blocks by pattern:', Counter(tuple(r['pattern']) for r in rem if r['typ'] == 'blocks'))
    for sid in LOCALMIN:
        r = rows[sid]
        assert not (r['best_u'] > F(str(LOCALMIN[sid]))), sid
        print('localmin stratum', sid, 'p', r['p'], r['typ'], 'bound', float(r['best_u']), 'excluded' if r['ex_u'] else 'kept')
    json.dump([{k: (str(v) if isinstance(v, F) else v) for k, v in r.items()} for r in rows],
              open('r_blocks.json', 'w'), indent=0)


if __name__ == '__main__':
    main()
