"""Enumerate strata in dimension n: finite subgroups G of (Q/Z)^n (stored as residues mod p=|G|)
with every nonzero element of Lee weight >= p (i.e. Gamma = Z^n + G has no nonzero point of l1 norm < 1),
up to signed permutations.  Complete by a non-increasing-prime subgroup chain (every subgroup of an
admissible G is admissible).  Exact integer arithmetic.  Usage: python3 strata_n.py n Pmax [out.json]"""
import sys, json, time, math
import numpy as np
from itertools import permutations, product, combinations_with_replacement

def primes_upto(m):
    return [q for q in range(2, m + 1) if all(q % d for d in range(2, int(q ** .5) + 1))]

def minprime(m):
    for d in range(2, m + 1):
        if m % d == 0:
            return d
    return 10 ** 9

class Sym:
    def __init__(self, n):
        self.n = n
        self.perms = np.array(list(permutations(range(n))))
        self.signs = np.array(list(product((1, -1), repeat=n)))
    def canon(self, G, p):
        # G: (m, n) int array residues mod p.  canonical key = min over signed perms of sorted codes
        n = self.n
        best = None
        w = (p ** np.arange(n)).astype(np.int64)
        for pm in self.perms:
            Gp = G[:, pm]                                  # (m,n)
            T = (Gp[None, :, :] * self.signs[:, None, :]) % p   # (2^n, m, n)
            codes = np.sort((T * w).sum(-1), axis=1)       # (2^n, m)
            # lexicographic min row
            idx = np.lexsort(codes.T[::-1])
            row = tuple(codes[idx[0]].tolist())
            if best is None or row < best:
                best = row
        return best
    def stab_order(self, G, p):
        n = self.n; w = (p ** np.arange(n)).astype(np.int64)
        base = np.sort((G * w).sum(-1)); cnt = 0
        for pm in self.perms:
            T = (G[:, pm][None] * self.signs[:, None, :]) % p
            codes = np.sort((T * w).sum(-1), axis=1)
            cnt += int((codes == base[None]).all(1).sum())
        return cnt

def lee_ok(Hs, cand, P, ell):
    """Hs (h,n) residues mod P of H (scaled), cand (N,n) residues mod P; check cosets k*x+H, k=1..ell//2."""
    ok = np.ones(len(cand), bool)
    for k in range(1, ell // 2 + 1):
        idx = np.nonzero(ok)[0]
        if len(idx) == 0:
            break
        CH = 4000
        for s in range(0, len(idx), CH):
            sub = idx[s:s + CH]
            E = (Hs[None, :, :] + k * cand[sub][:, None, :]) % P
            L = np.minimum(E, P - E).sum(-1).min(1)
            ok[sub] &= L >= P
    return ok

def cyclic_prime(q, n):
    """canonical reps r in [0,(q-1)/2]^n nondecreasing, all multiples Lee >= q"""
    half = q // 2
    out = []
    vals = range(half + 1)
    buf = []
    def flush(buf):
        A = np.array(buf, dtype=np.int64)
        ok = np.ones(len(A), bool)
        for k in range(1, half + 1):
            idx = np.nonzero(ok)[0]
            if len(idx) == 0: break
            E = (k * A[idx]) % q
            ok[idx] = np.minimum(E, q - E).sum(1) >= q
        return A[ok]
    for r in combinations_with_replacement(vals, n):
        if sum(r) < q:
            continue
        buf.append(r)
        if len(buf) >= 200000:
            out.extend(flush(buf).tolist()); buf = []
    if buf:
        out.extend(flush(buf).tolist())
    return out

def closure(gens, p, n):
    seen = {tuple([0] * n)}; pend = [tuple([0] * n)]
    while pend:
        v = pend.pop()
        for g in gens:
            w = tuple((a + b) % p for a, b in zip(v, g))
            if w not in seen:
                seen.add(w); pend.append(w)
    return np.array(sorted(seen), dtype=np.int64)

def enumerate_strata(n, Pmax, verbose=True):
    sym = Sym(n)
    t0 = time.time()
    # level dict: order -> {canon_key: G array}
    reps = {1: {(0,): np.zeros((1, n), dtype=np.int64)}}
    for q in primes_upto(Pmax):
        for r in cyclic_prime(q, n):
            G = closure([tuple(r)], q, n)
            key = sym.canon(G, q)
            reps.setdefault(q, {}).setdefault(key, G)
        if verbose:
            print(f'cyclic prime {q}: {len(reps.get(q, {}))} orbits  t={time.time()-t0:.1f}s', flush=True)
    for p in range(2, Pmax + 1):
        # extend reps of order p (with minprime >= ell) by ell, for ell <= minprime(p), p*ell <= Pmax
        if p not in reps:
            continue
        mp = minprime(p)
        for ell in primes_upto(min(mp, Pmax // p)):
            P = p * ell
            for key, H in list(reps[p].items()):
                Hs = (H * ell) % P
                # coset reps of H / ell H
                lH = {tuple(((ell * h) % p).tolist()) for h in H}
                creps = []; covered = set()
                for h in H:
                    t = tuple(h.tolist())
                    if t in covered: continue
                    creps.append(h)
                    for u in lH:
                        covered.add(tuple((np.array(t) + np.array(u)) % p))
                Z = np.array(list(product(range(ell), repeat=n)), dtype=np.int64)
                cand = np.concatenate([(np.array(h)[None, :] + p * Z) % P for h in creps])
                ok = lee_ok(Hs, cand, P, ell)
                for x in cand[ok]:
                    # group H + <x>
                    G = np.unique(np.concatenate([(Hs + k * x[None]) % P for k in range(ell)]), axis=0)
                    if len(G) != P:
                        continue
                    ck = sym.canon(G, P)
                    reps.setdefault(P, {}).setdefault(ck, G)
        if verbose and p in reps:
            print(f'order {p}: {len(reps[p])} orbits   t={time.time()-t0:.1f}s', flush=True)
    return reps, sym

def lift_candidates(G, p, n):
    """Gamma ∩ [-1,1]^n ∩ {||c||_1>=1} mod ±, numerators; and forced (=1)."""
    out = set()
    for r in G:
        for sh in product((-1, 0), repeat=n):
            num = tuple(int(r[k] + p * sh[k]) for k in range(n))
            if not any(num): continue
            if sum(abs(x) for x in num) < p: continue
            m = tuple(-x for x in num); out.add(max(num, m))
        # also +p shifts for r=0 coordinates (c_k = ±1)
    # coordinates with residue 0 can be -1,0,1: handle by adding all
    out2 = set()
    for r in G:
        choices = [((r[k],) if r[k] else (0,)) for k in range(n)]
        opts = [[int(r[k]), int(r[k]) - p] if r[k] else [0, p, -p] for k in range(n)]
        for num in product(*opts):
            if not any(num): continue
            if sum(abs(x) for x in num) < p: continue
            m = tuple(-x for x in num); out2.add(max(num, m))
    cand = sorted(out2)
    forced = [c for c in cand if sum(abs(x) for x in c) == p]
    return cand, forced

if __name__ == '__main__':
    n = int(sys.argv[1]); Pmax = int(sys.argv[2])
    reps, sym = enumerate_strata(n, Pmax)
    res = []
    for p in sorted(reps):
        for key, G in sorted(reps[p].items()):
            res.append({'p': p, 'residues': G.tolist()})
    print('total orbits', len(res))
    from collections import Counter
    print(sorted(Counter(r['p'] for r in res).items()))
    if len(sys.argv) > 3:
        json.dump({'n': n, 'Pmax': Pmax, 'strata': res}, open(sys.argv[3], 'w'))
