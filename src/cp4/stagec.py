"""Stage C: decide the B1 leaves that B2 flags ('window': a critical value of |det X| in [2p/3, p*D*);
'zeta': the value p*D*).  A flagged critical value is not yet a lattice: the critical point must also lie in the
leaf's half-open cell, be admissible and have exactly S as its contact set.

Two methods, both [Num] (float LPs and mpmath; the verdicts are not yet exact certificates):

* cover(): recursive bisection of the leaf cell in the family coordinates t.  A box is closed when
    (a) it misses the cell (LP infeasible);
    (b) the interval value of some dF/dt_i excludes 0 (no critical point of det in it);
    (c) the interval value of |det| avoids the window;
    (d) one Gamma-vector c not in S has max ||cX||_1 <= 2 over (box ∩ cell) (16 LPs): every X there has a short
        vector or a contact outside S.
  A leaf whose boxes all close has no critical point that is an admissible lattice with contacts S.
* critical_points() + check_point(): the real critical points (zero-dimensional critical ideal; grevlex + FGLM,
  shape lemma, mpmath roots at 60 digits), each checked for the cell, admissibility (coefficient bound from the
  inverse, never a fixed box) and the contact set.
"""
import itertools
import numpy as np
import sympy as sp
import mpmath as mpm
from fractions import Fraction as F
from sympy.matrices.normalforms import hermite_normal_form

from . import faces as FC
from .lp import solve as lp_solve
from .critical import det_poly

D = sp.Symbol('D')
DSTAR_STR = '0.80822000090353537301'
KILL_TOL = 1e-9          # (d): ||cX|| <= 2 (+ float tolerance) means a short vector or an extra contact
TAU = [t for t in itertools.product((1, -1), repeat=4) if t[0] == 1]
EPS = mpm.mpf(10) ** -30


def window(p):
    return mpm.mpf(2 * p) / 3, p * mpm.mpf(DSTAR_STR)


def gamma_points(residues, p, box=2):
    """All +-classes of nonzero c in Gamma = Z^4 + <residues/p> with |c_i| <= box, shortest first."""
    R = [tuple(F(x, p) for x in r) for r in residues] or [(F(0),) * 4]
    out = set()
    for r in R:
        for sh in itertools.product(range(-box, box + 1), repeat=4):
            c = tuple(r[i] + sh[i] for i in range(4))
            if any(c) and max(abs(x) for x in c) <= box:
                out.add(max(c, tuple(-x for x in c)))
    return sorted(out, key=lambda c: (sum(abs(x) for x in c), c))


def gamma_basis(residues, p):
    gens = [[p * int(i == j) for j in range(4)] for i in range(4)] + [list(r) for r in residues if any(r)]
    H = hermite_normal_form(sp.Matrix(gens).T)
    B = [[sp.Rational(H[j, i], p) for j in range(4)] for i in range(H.shape[1]) if any(H[:, i])]
    assert len(B) == 4
    return B


class Leaf:
    """A leaf's family X = x0 + N t restricted to its half-open cell, as LP data in t."""

    def __init__(self, S, p, residues, leaf, gpts=None):
        self.S, self.p, self.L, self.d = S, p, leaf, leaf['dim']
        self.x0 = np.array([float(v) for v in leaf['x0']])
        self.N = np.array([[float(v) for v in b] for b in leaf['basis']]).T.reshape(16, self.d)
        C, sig, eqs, ine = FC.leaf_cell(S, p, leaf)
        G = np.vstack([FC._fl(r) for r in ine])
        self.A_ub = -(G @ self.N); self.b_ub = G @ self.x0
        self.Sset = {max(tuple(F(x, p) for x in c), tuple(F(-x, p) for x in c)) for c in S}
        self.gp = gpts if gpts is not None else gamma_points(residues, p)
        self.gpa = np.array([[float(v) for v in c] for c in self.gp])
        self.mask = np.array([c not in self.Sset for c in self.gp])

    def X(self, t):
        return (self.x0 + self.N @ t).reshape(4, 4)

    def lp(self, obj, box):
        ok, x, fun = lp_solve(obj, A_ub=self.A_ub, b_ub=self.b_ub, bounds=[(lo, hi) for lo, hi in box])
        return (x, fun) if ok else (None, None)

    def maxnorm(self, c, box):
        """max ||cX||_1 over box ∩ cell (None if empty): max over tau of max |tau.(cX)|."""
        best = -1.0
        for tau in TAU:
            w = np.outer(c, tau).ravel()
            a = w @ self.N; a0 = w @ self.x0
            for sg in (1, -1):
                x, fun = self.lp(-sg * a, box)
                if x is None:
                    return None
                best = max(best, -fun + sg * a0)
        return best


def bbox(leaf, R=50):
    """Bounding box of the cell in t, or None if the family misses the cell."""
    out = []
    for k in range(leaf.d):
        e = np.zeros(leaf.d); e[k] = 1
        a, b = leaf.lp(e, [(-R, R)] * leaf.d)[1], leaf.lp(-e, [(-R, R)] * leaf.d)[1]
        if a is None or b is None:
            return None
        out.append((a - 1e-9, -b + 1e-9))
    return out


def interval_fns(f, t):
    iv = lambda e: sp.lambdify(t, e, modules=[{'mpf': mpm.iv.mpf}, 'mpmath'])
    return [iv(sp.diff(f, v)) for v in t], iv(f)


def _has0(v):
    return (0 in v) if isinstance(v, mpm.ctx_iv.ivmpf) else v == 0


def _ends(v):
    return (mpm.mpf(v.a), mpm.mpf(v.b)) if isinstance(v, mpm.ctx_iv.ivmpf) else (mpm.mpf(v), mpm.mpf(v))


def cover(leaf, box, grad=None, fdet=None, min_width=1e-5, budget=20000, ncand=12):
    """Returns (closed, open boxes, unexplored boxes, pieces)."""
    lo_w, hi_w = window(leaf.p)
    stack, closed, open_, n = [box], 0, [], 0
    while stack and n < budget:
        b = stack.pop(); n += 1
        x, _ = leaf.lp(np.zeros(leaf.d), b)
        if x is None:
            closed += 1; continue
        ivs = [mpm.iv.mpf([lo, hi]) for lo, hi in b]
        if grad is not None and any(not _has0(g(*ivs)) for g in grad):
            closed += 1; continue
        if fdet is not None:
            a, c = _ends(fdet(*ivs))
            if (c < lo_w or a >= hi_w) and (-a < lo_w or -c >= hi_w):
                closed += 1; continue
        norms = np.abs(leaf.gpa @ leaf.X(np.array(x))).sum(1); norms[~leaf.mask] = np.inf
        if any((m := leaf.maxnorm(leaf.gpa[i], b)) is not None and m <= 2 + KILL_TOL
               for i in np.argsort(norms)[:ncand]):
            closed += 1; continue
        w = [hi - lo for lo, hi in b]; j = int(np.argmax(w))
        if w[j] < min_width:
            open_.append({'box': b, 'point': list(map(float, x)), 'min_norm_nonS': float(norms.min())}); continue
        mid = (b[j][0] + b[j][1]) / 2
        b1 = list(b); b1[j] = (b[j][0], mid); b2 = list(b); b2[j] = (mid, b[j][1]); stack += [b1, b2]
    return closed, open_, stack, n


# ---------------------------------------------------------------- critical points (zero-dimensional ideals)
def _real_roots(poly, var):
    P = sp.Poly(poly, var)
    if P.degree() <= 0:
        return []
    cs = [mpm.mpf(sp.Rational(c).p) / sp.Rational(c).q for c in P.all_coeffs()]
    rts = mpm.polyroots(cs, maxsteps=400, extraprec=400)
    return [mpm.re(r) for r in rts if abs(mpm.im(r)) < mpm.mpf(10) ** -30]


def critical_points(f, t):
    """All real critical points of f as dicts {D: value, t_i: value} (mpmath), or None if the ideal
    (grad f, D - f) is not zero-dimensional.  Lex basis by FGLM; shape-lemma fast path, else triangular solve."""
    with mpm.workdps(60):
        G = sp.groebner([sp.diff(f, v) for v in t] + [D - f], *t, D, order='grevlex')
        if not G.is_zero_dimensional:
            return None
        ex = [sp.sympify(g) for g in G.fglm('lex').exprs]
        shape = {}
        for v in t:
            for g in ex:
                if v in g.free_symbols and g.free_symbols <= {v, D}:
                    P = sp.Poly(g, v)
                    if P.degree() == 1 and P.LC().is_number:
                        shape[v] = sp.lambdify(D, -P.all_coeffs()[1] / P.LC(), 'mpmath'); break
        if len(shape) == len(t):
            uni = [g for g in ex if g.free_symbols <= {D}][0]
            return [{D: r, **{v: shape[v](r) for v in t}} for r in _real_roots(uni, D)]
        sols = [dict()]
        for var in [D] + list(reversed(t)):
            new = []
            for s in sols:
                sub = [sp.expand(g.subs({k: sp.Float(v, 60) for k, v in s.items()})) for g in ex
                       if g.free_symbols <= set(s) | {var}]
                sub = [g for g in sub if g.free_symbols == {var}]
                if not sub:
                    continue
                g0 = min(sub, key=lambda g: sp.Poly(g, var).degree())
                for r in _real_roots(g0, var):
                    if all(abs(sp.Poly(g, var).eval(sp.Float(r, 60))) <
                           1e-25 * max(1, max(abs(float(c)) for c in sp.Poly(g, var).coeffs())) for g in sub):
                        s2 = dict(s); s2[var] = r; new.append(s2)
            sols = new
        return sols


def point_x(leaf, tvals):
    """16 mpf entries of X = x0 + sum t_k N_k."""
    q = lambda v: mpm.mpf(F(v).numerator) / F(v).denominator
    return [q(leaf['x0'][i]) + mpm.fsum(tv * q(b[i]) for tv, b in zip(tvals, leaf['basis'])) for i in range(16)]


def _cell_rows(S, p, leaf):
    order = FC._frame_order(S, p)
    C = [tuple(F(x, p) for x in S[i]) for i in order]
    rho = leaf.get('rho', {}); strict, non = [], []
    for k in range(len(C)):
        o = order[k]; s = leaf['signs'][o]
        if o in rho:
            _, a, b = FC._rows_half(C[k], s, rho[o]); strict += a; non += b
        else:
            _, a = FC._rows_for(C[k], s); strict += a
    return strict, non


def check_point(S, p, residues, leaf, x, max_box=12):
    """x: 16 mpf (X row-major, 60 digits).  Returns (verdict, detail)."""
    with mpm.workdps(60):
        strict, non = _cell_rows(S, p, leaf)
        val = lambda r: mpm.fsum(mpm.mpf(F(c).numerator) / F(c).denominator * x[i] for i, c in enumerate(r))
        for r in strict:
            if val(r) <= EPS:
                return 'outside cell', f'strict sign row = {mpm.nstr(val(r), 6)}'
        for r in non:
            if val(r) < -EPS:
                return 'outside cell', f'sign row = {mpm.nstr(val(r), 6)}'
        X = mpm.matrix([[x[4 * i + j] for j in range(4)] for i in range(4)])
        B = gamma_basis(residues, p)
        Y = mpm.matrix([[mpm.mpf(b.p) / b.q for b in row] for row in B]) * X
        Yi = mpm.inverse(Y)
        # ||qY||_1 <= 2  =>  |q_j| = |(qY) Yi e_j| <= 2 max_i |Yi_ij|
        bnd = [int(mpm.floor(2 * max(abs(Yi[i, j]) for i in range(4)))) for j in range(4)]
        if max(bnd) > max_box:
            return 'manual', f'coefficient box {bnd}'
        best, contacts = None, set()
        for q in itertools.product(*[range(-b, b + 1) for b in bnd]):
            if not any(q) or next(v for v in q if v) < 0:
                continue
            n = mpm.fsum(abs(mpm.fsum(q[i] * Y[i, j] for i in range(4))) for j in range(4))
            c = tuple(int(sum(sp.Rational(q[i]) * B[i][j] for i in range(4)) * p) for j in range(4))
            c = max(c, tuple(-a for a in c))
            if best is None or n < best[0]:
                best = (n, c)
            if abs(n - 2) <= EPS:
                contacts.add(c)
        if best[0] < 2 - EPS:
            return 'not admissible', f'vector {best[1]}/{p} has norm {mpm.nstr(best[0], 12)}'
        Sset = {max(tuple(c), tuple(-a for a in c)) for c in S}
        if contacts != Sset:
            return 'contacts != S', (f'{len(contacts)} contacts, extra {sorted(contacts - Sset)[:3]}, '
                                     f'missing {sorted(Sset - contacts)[:3]}')
        return 'admissible with contacts S', f'min norm {mpm.nstr(best[0], 12)}'


def points_in_window(S, p, residues, leaf, include_top=True):
    """Check every real critical point with |det| in [2p/3, p D*] (the top value only if include_top).
    Returns None if the critical ideal is positive-dimensional, else a list of (value, verdict, detail)."""
    f, t = det_poly(leaf['x0'], leaf['basis'])
    pts = critical_points(f, t)
    if pts is None:
        return None
    lo, hi = window(p); out = []
    with mpm.workdps(60):
        for s in pts:
            v = abs(s[D])
            if v < lo - EPS or v > hi + mpm.mpf(10) ** -18 or (not include_top and v > hi - mpm.mpf(10) ** -18):
                continue
            verdict, detail = check_point(S, p, residues, leaf, point_x(leaf, [s[k] for k in t]))
            out.append((mpm.nstr(s[D], 20), verdict, detail))
    return out
