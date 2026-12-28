"""Dimension-generic Stage B1 prototype (face data of a contact set S) for Knuth tree-size estimates.
A simplified version of src/cp4/faces.py (supporting=True, ball=True, static order, determine=True):
  * unknown X (n x n), variables x[n*i+j];
  * frame contacts e_i first: relative-interior faces s in {-1,0,1}^n \\ 0 (sum_j s_j X_ij = 2, s_j X_ij > 0,
    X_ij = 0 where s_j = 0), reduced by the stabiliser chain of the ambient signed-permutation group (columns);
  * non-frame contacts: a facet sigma in {+-1}^n with a HALF-OPEN cell, fixed tie rule
    (sigma_j = +1: (cX)_j >= 0;  sigma_j = -1: (cX)_j < 0)  (STATUS Lemma B.4; every point in exactly one cell);
  * ball rows ||cX||_1 <= 2 for every undecided contact (Lemma B.5); |X_ij| <= 2;
  * LP feasibility with a common strict slack t (float, HiGHS): SEARCH ONLY, not a certificate;
  * determine-then-check: once the equalities have rank n^2, X is solved and the remaining contacts are only
    checked (||cX||_1 = 2 within 1e-7);
  * leaves: all contacts decided, dim A <= n(n-1)/2 (Thm B.1 in dimension n; HIGHER_DIM §1.3).
Not included (each only shrinks the tree): frame-symmetry isomorph rejection (frame_group), covector pre-filter,
eutaxy leaf prune, the tie-side choice per node."""
import time, random
import numpy as np
from itertools import product, permutations
from scipy.optimize import linprog

try:
    import highspy  # noqa: F401
except Exception:
    pass


class B1:
    def __init__(self, n, S, p, max_dim=None):
        self.n = n; self.p = p
        frame = [tuple(p * int(i == j) for j in range(n)) for i in range(n)]
        Sset = [tuple(int(x) for x in c) for c in S]
        assert all(f in Sset for f in frame), 'S must contain the frame'
        others = [c for c in Sset if c not in frame]
        self.C = [np.array(c, float) / p for c in frame + others]
        self.nframe = n
        self.max_dim = max_dim if max_dim is not None else n * (n - 1) // 2
        self.amb = [(pm, sg) for pm in permutations(range(n)) for sg in product((1, -1), repeat=n)]
        self.faces = [s for s in product((-1, 0, 1), repeat=n) if any(s)]
        self.facets = list(product((1, -1), repeat=n))
        self.taus = np.array(list(product((1, -1), repeat=n)), float)
        self.stats = dict(lp=0, lp_s=0.0, nodes=0, leaves=0, dead_lp=0, dead_dim=0, determined=0)

    # rows are vectors over n*n variables
    def lin(self, c, w):
        return np.outer(c, w).ravel()

    def act(self, g, s):
        pm, sg = g
        return tuple(sg[k] * s[pm[k]] for k in range(self.n))

    def rows_face(self, k, s):
        c = self.C[k]; n = self.n
        eq = [(self.lin(c, np.array(s, float)), 2.0)]
        st = []; ns = []
        for j in range(n):
            e = np.zeros(n); e[j] = 1.0
            r = self.lin(c, e)
            if s[j] == 0:
                eq.append((r, 0.0))
            else:
                st.append(s[j] * r)
        return eq, st, ns

    def rows_facet(self, k, sg):
        c = self.C[k]; n = self.n
        eq = [(self.lin(c, np.array(sg, float)), 2.0)]
        st = []; ns = []
        for j in range(n):
            e = np.zeros(n); e[j] = 1.0
            r = self.lin(c, e)
            (ns if sg[j] > 0 else st).append(sg[j] * r)
        return eq, st, ns

    def lp(self, eqs, st, ns, undecided):
        n2 = self.n ** 2
        t0 = time.time()
        A_ub = []; b_ub = []
        for r in st:
            A_ub.append(np.append(-r, 1.0)); b_ub.append(0.0)
        for r in ns:
            A_ub.append(np.append(-r, 0.0)); b_ub.append(0.0)
        for k in undecided:
            c = self.C[k]
            for tau in self.taus:
                A_ub.append(np.append(self.lin(c, tau), 0.0)); b_ub.append(2.0)
        A_eq = [np.append(r, 0.0) for r, _ in eqs] or None
        b_eq = [b for _, b in eqs] or None
        cobj = np.zeros(n2 + 1); cobj[-1] = -1.0
        bounds = [(-2, 2)] * n2 + [(None, 1.0)]
        res = linprog(cobj, A_ub=np.array(A_ub) if A_ub else None, b_ub=b_ub if A_ub else None,
                      A_eq=np.array(A_eq) if A_eq else None, b_eq=b_eq, bounds=bounds, method='highs')
        self.stats['lp'] += 1; self.stats['lp_s'] += time.time() - t0
        if res.status != 0:
            return None
        if st and -res.fun <= 1e-9:
            return None
        return res.x[:-1]

    def rank(self, eqs):
        if not eqs:
            return 0
        return int(np.linalg.matrix_rank(np.array([r for r, _ in eqs]), tol=1e-9))

    def children(self, node):
        """node = (k, group, eqs, st, ns).  Returns ('leaf', dim) | ('dead',) | ('kids', list)."""
        k, group, eqs, st, ns = node
        n = self.n; K = len(self.C)
        rk = self.rank(eqs)
        if rk == n * n:
            # determine-then-check
            self.stats['determined'] += 1
            A = np.array([r for r, _ in eqs]); b = np.array([v for _, v in eqs])
            x = np.linalg.lstsq(A, b, rcond=None)[0]
            if np.abs(A @ x - b).max() > 1e-7:
                return ('dead',)
            if any(r @ x <= 1e-9 for r in st) or any(r @ x < -1e-9 for r in ns):
                return ('dead',)
            X = x.reshape(n, n)
            for j in range(k, K):
                if abs(np.abs(self.C[j] @ X).sum() - 2) > 1e-7:
                    return ('dead',)
            return ('leaf', 0)
        if k == K:
            d = n * n - rk
            if d > self.max_dim:
                self.stats['dead_dim'] += 1
                return ('dead',)
            return ('leaf', d)
        kids = []
        if k < self.nframe:
            seen = set()
            for s in self.faces:
                if s in seen:
                    continue
                orb = {self.act(g, s) for g in group}
                seen |= orb
                e, a, b = self.rows_face(k, s)
                E = eqs + e; A = st + a; B = ns + b
                if self.lp(E, A, B, range(k + 1, K)) is None:
                    self.stats['dead_lp'] += 1; continue
                stab = [g for g in group if self.act(g, s) == s]
                kids.append((k + 1, stab, E, A, B))
        else:
            for sg in self.facets:
                e, a, b = self.rows_facet(k, sg)
                E = eqs + e; A = st + a; B = ns + b
                if self.lp(E, A, B, range(k + 1, K)) is None:
                    self.stats['dead_lp'] += 1; continue
                kids.append((k + 1, group, E, A, B))
        return ('kids', kids) if kids else ('dead',)

    def root(self):
        return (0, self.amb, [], [], [])

    def probe(self, rng):
        node = self.root(); w = 1.0; nodes = 0.0; depth = 0
        while True:
            nodes += w
            ch = self.children(node)
            if ch[0] == 'leaf':
                return nodes, w, ch[1], depth
            if ch[0] == 'dead':
                return nodes, 0.0, None, depth
            kids = ch[1]; w *= len(kids)
            node = kids[rng.randrange(len(kids))]; depth += 1

    def estimate(self, probes, seed=1, max_seconds=None, log_every=None):
        rng = random.Random(seed); t0 = time.time()
        Nn, Ll, Dd = [], [], []
        for i in range(probes):
            a, b, d, dep = self.probe(rng)
            Nn.append(a); Ll.append(b); Dd.append(dep)
            if log_every and (i + 1) % log_every == 0:
                print(f'  [heartbeat] probe {i+1} {time.time()-t0:.0f}s nodes~{np.mean(Nn):.3g} leaves~{np.mean(Ll):.3g}'
                      f' lp {self.stats["lp"]} ({self.stats["lp_s"]/max(1,self.stats["lp"])*1e3:.1f} ms)', flush=True)
            if max_seconds and time.time() - t0 > max_seconds:
                break
        Nn = np.array(Nn); Ll = np.array(Ll)
        return dict(probes=len(Nn), seconds=time.time() - t0, nodes_mean=float(Nn.mean()),
                    nodes_se=float(Nn.std() / np.sqrt(len(Nn))), nodes_median=float(np.median(Nn)),
                    leaves_mean=float(Ll.mean()), leaves_se=float(Ll.std() / np.sqrt(len(Ll))),
                    depth_mean=float(np.mean(Dd)), lp_calls=self.stats['lp'],
                    lp_ms=self.stats['lp_s'] / max(1, self.stats['lp']) * 1e3,
                    lp_per_node=None)


def run_full(b, time_limit=None, node_limit=None, log_every=None):
    """Complete depth-first B1 (same children as the estimator).  Returns (leaves list of (dim, depth), stats)."""
    t0 = time.time(); leaves = []; stack = [b.root()]; nodes = 0
    while stack:
        node = stack.pop(); nodes += 1
        if log_every and nodes % log_every == 0:
            print(f'  [heartbeat] {time.time()-t0:.0f}s nodes={nodes} leaves={len(leaves)} lp={b.stats["lp"]}', flush=True)
        if (time_limit and time.time() - t0 > time_limit) or (node_limit and nodes > node_limit):
            return leaves, dict(b.stats, nodes=nodes, complete=False, seconds=time.time() - t0)
        ch = b.children(node)
        if ch[0] == 'leaf':
            leaves.append(ch[1])
        elif ch[0] == 'kids':
            stack.extend(ch[1])
    return leaves, dict(b.stats, nodes=nodes, complete=True, seconds=time.time() - t0)
