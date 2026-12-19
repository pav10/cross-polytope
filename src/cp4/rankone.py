"""Reduced Stage B2 for leaves whose direction space contains rank-one matrices (docs/RANK_ONE.md).

Leaf L: affine family A' = x0 + V, V = span(basis) (16-vectors, x[4i+j] = X[i][j]), f = det on A'.
R = span of the rank-one matrices u v^T in V (u: frame-coordinate row space, v: ambient columns).

* Lemma 1 / Cor 2 [P]: u v^T is in V iff for every contact c, c.u = 0 or v lies in L_c, where L_c = sigma_c^perp
  for a non-frame contact and L_{e_i} = s_i^perp ∩ {v_j = 0 : (s_i)_j = 0} for frame row i.  So
  R = sum over the flats F of the contact arrangement {c^perp} of U_F (x) L_F, L_F = ∩_{c not in S_F} L_c.
  Every generator is in addition checked EXACTLY to lie in V (soundness of Theorem 4 needs only R ⊆ V).
* Theorem 4 [P]: if X is a local minimum of |det| on A' with det X != 0 (every critical lattice whose max-det frame
  reaches L, by Thm B.1' of STATUS §3), then X + R consists of critical points of f with f ≡ det X.  So with a slice
  A'' complementary to R, (t''(Y), det X) is a zero of
      I_L = ( s-coefficients of df/dt_k (Y(t'') + sum_i s_i R_i), k = 1..d ;  D - f(Y(t'')) ).
  I_L = (1) => no critical lattice reaches L (status 'flat-empty').  Otherwise every |det X| is a root of the
  generator of I_L ∩ Q[D] (the equality case included).  A leaf with r > 0 never holds a strict local minimum.

Certificates: 'empty' is decided by msolve and CONFIRMED by an exact sympy grevlex basis == [1] ([P+C]); a nonzero
eliminant comes from msolve ([Num], as cp4.msolve_backend, gate G11)."""
import itertools
from fractions import Fraction as F
import sympy as sp
from .exact import nullspace, rank, rref
from .critical import det_poly
from .msolve_backend import eliminate, D


def _contacts(S, p):
    return [[F(x, p) for x in c] for c in S]


def flats(S, p):
    """Flats of the central arrangement {c^perp : c in S} in u-space (R^4), from all independent subsets of <= 3
    contacts plus the whole space: dict S_F (frozenset of contact indices with c.u = 0 on U_F) -> basis of U_F."""
    C = _contacts(S, p)
    n = len(C)
    out = {frozenset(): [[F(int(i == j)) for j in range(4)] for i in range(4)]}
    for r in (1, 2, 3):
        for sub in itertools.combinations(range(n), r):
            rows = [C[i] for i in sub]
            if rank(rows) != r:
                continue
            U = nullspace(rows, 4)
            SF = frozenset(i for i in range(n) if all(sum(C[i][k] * u[k] for k in range(4)) == 0 for u in U))
            out.setdefault(SF, U)
    return out


def _in_V(basis, vec):
    B = [list(b) for b in basis]
    return rank(B + [vec]) == rank(B) if B else not any(vec)


def rank_one_span(S, p, leaf, FL=None):
    """R for a B1 leaf (dict with 'signs', 'basis', 'rho').  Returns (r, Rt): r = dim R and a basis of R in the
    leaf's t-coordinates (r lists of length d, exact Fractions).  Every rank-one generator is checked to lie in V."""
    if FL is None:
        FL = flats(S, p)
    rho = leaf.get('rho', {})
    gens = []
    for SF, U in FL.items():
        cons = []
        for i in range(len(S)):
            if i in SF:
                continue
            s = leaf['signs'][i]
            cons.append([F(x) for x in s])                    # v ⊥ facet (sign vector) of contact i
            if i not in rho:                                    # frame row: exact face, zeros stay zero
                cons += [[F(int(k == j)) for k in range(4)] for j in range(4) if s[j] == 0]
        L = nullspace(cons, 4) if cons else [[F(int(i == j)) for j in range(4)] for i in range(4)]
        for u in U:
            for v in L:
                gens.append([u[a] * v[b] for a in range(4) for b in range(4)])
    sel = []
    for g in gens:
        if rank(sel + [g]) > len(sel):
            if not _in_V(leaf['basis'], g):
                raise AssertionError('rank-one generator not in the leaf direction space (Lemma 1 violated)')
            sel.append(g)
    if not sel:
        return 0, []
    B = [list(b) for b in leaf['basis']]
    d = len(B)
    Rt = []
    for g in sel:                                               # solve sum_k a_k B_k = g exactly
        M = [[B[k][e] for k in range(d)] + [g[e]] for e in range(16)]
        Rm, piv = rref(M)
        assert d not in piv, 'generator not in span(basis)'
        a_ = [F(0)] * d
        for row, c in zip(Rm, piv):
            a_[c] = row[d]
        assert all(sum(a_[k] * B[k][e] for k in range(d)) == g[e] for e in range(16))
        Rt.append(a_)
    return len(Rt), Rt


def reduced_ideal(leaf, Rt):
    """Generators of I_L (Theorem 4) and the slice variables.  Returns (polys, tvars); polys include D - f(Y)."""
    d, r = leaf['dim'], len(Rt)
    f, u = det_poly(leaf['x0'], leaf['basis'])
    Rm = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in Rt])
    _, piv = Rm.rref()
    keep = [k for k in range(d) if k not in piv]
    t = sp.symbols(f'y0:{d}')
    s = sp.symbols(f's0:{r}')
    sub = {u[k]: (t[k] if k in keep else 0) + sum(s[i] * Rm[i, k] for i in range(r)) for k in range(d)}
    polys = []
    for k in range(d):
        g = sp.expand(sp.diff(f, u[k]).xreplace(sub))
        if g != 0:
            polys += [c for c in sp.Poly(g, *s).coeffs()] if r else [g]
    f0 = sp.expand(f.xreplace(sub).xreplace({si: 0 for si in s}))
    return [sp.expand(q) for q in polys if q != 0] + [D - f0], [t[k] for k in keep]


def reduced_b2(leaf, Rt, timeout=None, mem_gb=None, confirm_empty=True):
    """('empty', None) | ('eliminant', factor_list in D).  'empty' is confirmed exactly (sympy grevlex == [1])."""
    polys, tv = reduced_ideal(leaf, Rt)
    if not tv:
        G = sp.groebner(polys, D, order='grevlex')
        if list(G.exprs) == [1]:
            return 'empty', None
        return 'eliminant', sp.factor_list(G.exprs[0], D)
    res = eliminate(polys, tv, timeout=timeout, mem_gb=mem_gb)
    if res is not None and not res[1]:                          # constant eliminant: the unit ideal
        res = None
    if res is None:                                             # msolve: empty variety
        if confirm_empty:
            G = sp.groebner(polys, *tv, D, order='grevlex')
            if list(G.exprs) != [1]:
                raise RuntimeError('msolve reported an empty variety, sympy disagrees')
        return 'empty', None
    return 'eliminant', res
