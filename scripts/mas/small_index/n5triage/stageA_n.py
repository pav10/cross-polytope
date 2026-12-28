"""Dimension-generic Stage A prototype (contact sets S of a critical lattice in one stratum), after src/cp4/contacts.py.

Rules (all dimension-free, HIGHER_DIM §1.1, STATUS §3 Lemma A.1 / Cor A.2, FRAME_SWAP):
 (A1) S ⊇ forced = {c in Gamma : ||c||_1 = 1} (frame included)
 (A2) every n-subset of S has |det| <= 1 in frame coordinates (numerators: <= p^n)
 (A3) hull closure: Gamma ∩ int conv(±S) = {0}; boundary points of Gamma are forced into S
 (A4) vol conv(±S) <= 2^n / p
 (A5) |S| >= n(n+1)/2 (Swinnerton-Dyer); optional cap max_size (n = 4: Miller's 20; n = 5: none known -> pool)
 (A6) frame swaps: an n-subset Q with |det| = 1 gives the max-det frame QX with Gamma' = Gamma Q^{-1}; S dies if
      Gamma' is impossible (Lee weight < p), excluded, or an earlier stratum in the canonical order.
Floats: hull facets/volume (tolerance 1e-9) and a float screen of the n-subset dets (exact recheck of the
|det| = p^n quadruples).  This is a SEARCH/ESTIMATE prototype: outputs are not certificates.

estimate(): Knuth's tree-size estimator (random root-to-leaf probes, weight = product of branching factors),
as scripts/merged_run.py --estimate does for the n = 4 merged search."""
import time, random
import numpy as np
from itertools import combinations
from fractions import Fraction as F
from scipy.spatial import ConvexHull
from common5 import Sym, edet
from cp4.exact import inv as einv

TOL = 1e-9


def lee_group(gens, p, n):
    """Closure of gens mod p; None if some nonzero element has Lee weight < p (Gamma has a point of norm < 1)."""
    z = tuple([0] * n)
    seen = {z}; pend = [z]
    while pend:
        v = pend.pop()
        for g in gens:
            w = tuple((a + b) % p for a, b in zip(v, g))
            if w not in seen:
                if sum(min(x, p - x) for x in w) < p:
                    return None
                seen.add(w); pend.append(w)
    return np.array(sorted(seen), dtype=np.int64)


class SwapRule:
    """Generic rule (A6).  strata: list of dicts with 'p','residues'; ids = list positions (or s['id']).
    order: list of stratum ids (canonical order of the strata still to be searched); excluded: set of ids."""

    def __init__(self, n, strata, sid, order, excluded=frozenset()):
        self.n = n; self.sym = Sym(n)
        self.st = strata[sid]; self.p = self.st['p']; self.sid = sid
        self.key = {}
        for i, s in enumerate(strata):
            if s['p'] == self.p:
                self.key[self.sym.canon(np.array(s['residues']), s['p'])] = s.get('id', i)
        self.rank = {s: k for k, s in enumerate(order)}
        self.excluded = set(excluded)
        self.cache = {}
        self.gens = [tuple(F(int(x), self.p) for x in r) for r in self.st['residues'] if any(r)] + \
                    [tuple(F(int(r == k)) for k in range(n)) for r in range(n)]

    def target(self, Q):
        n, p = self.n, self.p
        Ti = einv([[F(x, p) for x in q] for q in Q])
        imgs = []
        for g in self.gens:
            w = [sum(g[k] * Ti[k][j] for k in range(n)) for j in range(n)]
            assert all((x * p).denominator == 1 for x in w)
            imgs.append(tuple(int(x * p) % p for x in w))
        G = lee_group(imgs, p, n)
        if G is None:
            return 'impossible'
        if len(G) != p:
            raise AssertionError('index changed under a unimodular swap')
        return self.key[self.sym.canon(G, p)]

    def ok(self, Q):
        k = frozenset(tuple(q) for q in Q)
        if k not in self.cache:
            t = self.target(Q)
            self.cache[k] = (t != 'impossible' and t not in self.excluded
                             and self.rank.get(t, -1) >= self.rank[self.sid])
        return self.cache[k]

    def single_swaps(self, c):
        n, p = self.n, self.p
        out = []
        for i in range(n):
            if abs(c[i]) == p:
                Q = [tuple(p * int(r == j) for j in range(n)) for r in range(n)]
                Q[i] = tuple(c); out.append(Q)
        return out

    def pool_excluded(self, cand):
        return {k for k, c in enumerate(cand) if any(not self.ok(Q) for Q in self.single_swaps(c))}


class StageA:
    def __init__(self, n, p, cand, forced, swap=None, min_size=None, max_size=None, count_prune=True):
        self.n, self.p = n, p
        self.count_prune = count_prune
        self.cand = [tuple(int(x) for x in c) for c in cand]
        self.idx = {c: i for i, c in enumerate(self.cand)}
        self.forced = [tuple(int(x) for x in c) for c in forced]
        self.swap = swap
        self.min_size = min_size if min_size is not None else n * (n + 1) // 2
        self.max_size = max_size if max_size is not None else len(self.cand)
        self.vol_lim = 2.0 ** n / p + TOL
        self.C = np.array(self.cand, float) / p
        self.lim = p ** n
        self.stats = dict(nodes=0, dead_det=0, dead_interior=0, dead_volume=0, dead_size=0, dead_excl_forced=0,
                          dead_swap=0, dead_count=0, leaves=0, results=0)

    # ---------------- tests
    def classify(self, S):
        P = np.array(S, float) / self.p
        h = ConvexHull(np.vstack([P, -P]))
        A = h.equations[:, :-1]; b = h.equations[:, -1]
        mx = (self.C @ A.T + b).max(axis=1)
        return np.where(mx < -TOL)[0], np.where(np.abs(mx) <= TOL)[0], h.volume

    def _subsets(self, S, new):
        if len(S) < self.n - 1:
            return None, None
        T = np.array(list(combinations(S, self.n - 1)), float)
        M = np.concatenate([T, np.broadcast_to(np.array(new, float), (T.shape[0], 1, self.n))], axis=1)
        return M, np.abs(np.linalg.det(M))

    def dets_ok(self, S, new):
        M, d = self._subsets(S, new)
        return M is None or bool(np.all(d <= self.lim + 0.5))

    def swap_ok(self, S, new):
        if self.swap is None:
            return True
        M, d = self._subsets(S, new)
        if M is None:
            return True
        for k in np.nonzero(np.abs(d - self.lim) < 0.5)[0]:
            Q = [tuple(int(round(x)) for x in row) for row in M[k]]
            if abs(edet([list(q) for q in Q])) == self.lim and not self.swap.ok(Q):
                return False
        return True

    def close(self, S, excluded):
        S = list(S)
        while True:
            interior, boundary, vol = self.classify(S)
            if len(interior):
                self.stats['dead_interior'] += 1; return None
            if vol > self.vol_lim:
                self.stats['dead_volume'] += 1; return None
            Sset = set(S)
            new = [self.cand[i] for i in boundary if self.cand[i] not in Sset]
            if not new:
                return S
            for c in new:
                if self.idx[c] in excluded:
                    self.stats['dead_excl_forced'] += 1; return None
                if not self.dets_ok(S, c):
                    self.stats['dead_det'] += 1; return None
                if not self.swap_ok(S, c):
                    self.stats['dead_swap'] += 1; return None
                S.append(c)
                if len(S) > self.max_size:
                    self.stats['dead_size'] += 1; return None

    def root(self):
        S0 = []
        for c in self.forced:
            if not self.dets_ok(S0, c) or not self.swap_ok(S0, c):
                return None
            S0.append(c)
        excl0 = frozenset(self.swap.pool_excluded(self.cand)) if self.swap is not None else frozenset()
        self.pool_excluded = len(excl0)
        if any(self.idx[c] in excl0 for c in S0):
            return None
        S0 = self.close(S0, excl0)
        if S0 is None:
            return None
        return (tuple(S0), excl0, 0)

    def children(self, node):
        """Returns ('leaf', S) or ('dead',) or ('kids', [nodes])."""
        S, excluded, k = node
        Sset = set(S)
        while k < len(self.cand) and (self.cand[k] in Sset or k in excluded):
            k += 1
        if k == len(self.cand):
            return ('leaf', S)
        # count prune: even taking every undecided candidate cannot reach min_size
        und = sum(1 for j in range(k, len(self.cand)) if j not in excluded and self.cand[j] not in Sset)
        if self.count_prune and len(S) + und < self.min_size:
            self.stats['dead_count'] += 1
            return ('dead',)
        c = self.cand[k]
        kids = []
        if len(S) < self.max_size and self.dets_ok(S, c):
            if self.swap_ok(S, c):
                S1 = self.close(list(S) + [c], excluded)
                if S1 is not None:
                    kids.append((tuple(S1), excluded, k + 1))
            else:
                self.stats['dead_swap'] += 1
        else:
            self.stats['dead_det'] += 1
        kids.append((S, excluded | {k}, k + 1))
        return ('kids', kids)

    def run(self, node_limit=None, time_limit=None, log_every=None, on_leaf=None):
        t0 = time.time()
        r = self.root()
        out = []
        if r is None:
            return out, dict(self.stats, root_dead=True, complete=True)
        stack = [r]
        while stack:
            node = stack.pop()
            self.stats['nodes'] += 1
            if log_every and self.stats['nodes'] % log_every == 0:
                print(f"  [heartbeat] {time.time()-t0:.0f}s {self.stats}", flush=True)
            if (node_limit and self.stats['nodes'] > node_limit) or (time_limit and time.time() - t0 > time_limit):
                return out, dict(self.stats, complete=False, seconds=time.time() - t0)
            ch = self.children(node)
            if ch[0] == 'leaf':
                self.stats['leaves'] += 1
                if len(ch[1]) >= self.min_size:
                    self.stats['results'] += 1
                    out.append(ch[1])
                    if on_leaf: on_leaf(ch[1])
            elif ch[0] == 'kids':
                stack.extend(reversed(ch[1]))      # include branch first (as contacts.py)
        return out, dict(self.stats, complete=True, seconds=time.time() - t0)

    def probe(self, rng):
        """One Knuth probe: returns (estimated nodes, estimated result leaves, depth, size of final S)."""
        r = self.root()
        if r is None:
            return 0.0, 0.0, 0, 0
        w = 1.0; nodes = 0.0; node = r; depth = 0
        while True:
            nodes += w
            ch = self.children(node)
            if ch[0] == 'leaf':
                return nodes, (w if len(ch[1]) >= self.min_size else 0.0), depth, len(ch[1])
            if ch[0] == 'dead':
                return nodes, 0.0, depth, len(node[0])
            kids = ch[1]
            w *= len(kids)
            node = kids[rng.randrange(len(kids))]
            depth += 1

    def estimate(self, probes, seed=1, max_seconds=None, log_every=None):
        rng = random.Random(seed)
        t0 = time.time(); N_, L_, D_, Z_ = [], [], [], []
        for i in range(probes):
            a, b, d, z = self.probe(rng)
            N_.append(a); L_.append(b); D_.append(d); Z_.append(z)
            if log_every and (i + 1) % log_every == 0:
                print(f"  [heartbeat] probe {i+1} {time.time()-t0:.0f}s nodes~{np.mean(N_):.3g} "
                      f"results~{np.mean(L_):.3g}", flush=True)
            if max_seconds and time.time() - t0 > max_seconds:
                break
        N_ = np.array(N_); L_ = np.array(L_)
        return dict(probes=len(N_), seconds=time.time() - t0, nodes_mean=float(N_.mean()),
                    nodes_se=float(N_.std() / np.sqrt(len(N_))), nodes_median=float(np.median(N_)),
                    nodes_max=float(N_.max()), results_mean=float(L_.mean()),
                    results_se=float(L_.std() / np.sqrt(len(L_))), frac_result_probes=float((L_ > 0).mean()),
                    depth_mean=float(np.mean(D_)), final_size_mean=float(np.mean(Z_)))
