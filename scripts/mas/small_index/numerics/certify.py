"""Exact certificate that a numerically found lattice is (near) a STRICT LOCAL MINIMUM of det among admissible
lattices for C_n, and its max-det index p.  [P+C] when it prints CERTIFIED.

Input: a result line of sidescent.py (contacts C = integer coefficient rows q, one per +-pair, and the float basis Y).
Contacts with a zero coordinate are not handled (reported 'zeros').

Method (exact rational arithmetic, Fraction intervals; floats only to locate):
 1. Face A = {Y : s_q . (qY) = 2 for q in C}  (s_q = sign pattern of qY_num, all nonzero), solved exactly:
    y = y0 + sum_k t_k K_k (rref parametrisation, d = dim A).
 2. f(t) = det Y(t) (sympy, exact).  d = 0: Y* = y0 exactly.  d > 0: Krawczyk test on a box T around the float
    critical point: K(T) inside int(T)  =>  a unique zero t* of grad f in T.
 3. On the whole box T (so at t*):
    (a) every coordinate of qY, q in C, has the strict sign s_q  (so ||qY||_1 = 2 on A n T);
    (b) no other lattice vector has ||.||_1 <= 2: exact short vectors of the centre Yc to radius 2+w, and a
        rigorous perturbation bound eps*n*||q||_1 for the box;
    (c) KKT: grad|det| = sum lambda_q a_q with all lambda_q > 0 (interval enclosure; a fixed exact element of
        the left kernel is added when the a_q are dependent);
    (d) the Hessian of |det| restricted to A is positive definite (exact PD of the centre Hessian minus mu*I,
        plus a Frobenius bound on the box).
    (a)-(d) at t* are the second-order sufficient conditions (linear constraints, strict complementarity)
    for a strict local minimum of |det Y| subject to ||qY||_1 >= 2 for all q.
 4. p = max |det| of n-subsets of C (integers), with the number of max-det frames.
Usage: python3 certify.py results.jsonl [line numbers ...]    (or import certify_line)."""
import sys, os, json, itertools
from fractions import Fraction as F
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'src'))
from cp4.exact import solve_affine, det as edet, inv as einv
from cp4.lattice import exact_short_vectors

DEN = 2 ** 160


def rd(x, up):
    """outward rounding of a Fraction to denominator DEN"""
    v = x * DEN
    k = (v.numerator // v.denominator) + (1 if up and v.denominator != 1 else 0)
    return F(k, DEN)


class I:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi=None):
        s.lo = F(lo); s.hi = F(lo if hi is None else hi)
    def __add__(s, o):
        o = o if isinstance(o, I) else I(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-(o if isinstance(o, I) else I(o)))
    def __rsub__(s, o): return I(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        ps = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        return I(rd(min(ps), False), rd(max(ps), True))
    __rmul__ = __mul__
    def __repr__(s): return '[%.6g,%.6g]' % (float(s.lo), float(s.hi))
    def mag(s): return max(abs(s.lo), abs(s.hi))


def poly_terms(P, vs):
    return [(m, F(int(sp.fraction(c)[0]), int(sp.fraction(c)[1]))) for m, c in sp.Poly(P, *vs).terms()]


def ieval(terms, box):
    acc = I(0)
    for mon, c in terms:
        t = I(c)
        for x, e in zip(box, mon):
            for _ in range(e): t = t * x
        acc = acc + t
    return acc


def feval(terms, pt):
    return sum(float(c) * np.prod([pt[i] ** e for i, e in enumerate(mon)]) for mon, c in terms)



def int_det(M):
    """exact integer determinant (fraction-free Bareiss)"""
    M = [list(map(int, r)) for r in M]; n = len(M); sgn = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None: return 0
            M[k], M[sw] = M[sw], M[k]; sgn = -sgn
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sgn * M[n - 1][n - 1]


def ring_det(M, zero):
    """Laplace expansion along rows with memo over column subsets; entries are ring elements."""
    n = len(M); memo = {}
    def rec(r, cols):
        if r == n: return zero + 1
        key = (r, cols)
        if key in memo: return memo[key]
        acc = zero; sgn = 1
        for c in range(n):
            if cols >> c & 1: continue
            if M[r][c] != 0:
                term = M[r][c] * rec(r + 1, cols | (1 << c))
                # sign = (-1)^(number of free columns before c)
                k = sum(1 for cc in range(c) if not (cols >> cc & 1))
                acc = acc + term if k % 2 == 0 else acc - term
        memo[key] = acc
        return acc
    return rec(0, 0)


def rterms(p, nv):
    if nv == 0:
        c = p if not hasattr(p, 'terms') else (p.terms()[0][1] if p.terms() else 0)
        try:
            return [((), F(int(c.numerator), int(c.denominator)))]
        except AttributeError:
            return [((), F(c))]
    return [(m, F(int(c.numerator), int(c.denominator))) for m, c in p.terms()]


def exact_pd(M):
    """Sylvester criterion, exact"""
    k = len(M)
    return all(sp.Matrix(M)[:i, :i].det() > 0 for i in range(1, k + 1))


def certify_line(d, verbose=True, radius=F(1, 10 ** 25)):
    out = {}
    n = d['n']; C = [tuple(int(x) for x in q) for q in d['contacts']]; Yf = np.array(d['Y'])
    V = np.array(C) @ Yf
    Z = np.abs(V) < 1e-6
    S = [[0 if Z[k][j] else int(np.sign(V[k][j])) for j in range(n)] for k in range(len(C))]
    zlist = [(k, j) for k in range(len(C)) for j in range(n) if Z[k][j]]
    out['zeros'] = len(zlist)
    if len(zlist) > 10:
        return {'status': 'too_many_zeros', 'zeros': len(zlist)}
    # 1. face equations: s_q.(qY) = 2 and (qY)_j = 0 on the zero coordinates
    arow = [[int(C[k][r] * S[k][j]) for r in range(n) for j in range(n)] for k in range(len(C))]
    erow = {(k, j): [int(C[k][r]) if jj == j else 0 for r in range(n) for jj in range(n)] for (k, j) in zlist}
    rows = arow + [erow[z] for z in zlist]
    rhs = [2] * len(C) + [0] * len(zlist)
    sol = solve_affine(rows, rhs)
    if sol is None:
        return {'status': 'face_inconsistent'}
    y0, K = sol
    dim = len(K)
    out['facedim'] = dim
    ts = sp.symbols('t0:%d' % max(dim, 1))[:dim]
    Ysym = sp.Matrix(n, n, lambda i, j: sp.Rational(y0[i * n + j].numerator, y0[i * n + j].denominator)
                     + sum(sp.Rational(K[k][i * n + j].numerator, K[k][i * n + j].denominator) * ts[k] for k in range(dim)))
    from cp4.exact import rref
    _piv = rref(rows)[1]
    free = [j for j in range(n * n) if j not in _piv]
    assert len(free) == dim and all(K[k][free[k]] == 1 for k in range(dim))
    from sympy.polys.rings import ring
    from sympy import QQ
    Rg = ring(','.join('t%d' % k for k in range(max(dim, 1))), QQ)
    R, tv = Rg[0], Rg[1:]
    tv = tv[:dim]
    Yr = [[R(QQ(y0[i * n + j].numerator, y0[i * n + j].denominator)) + sum((R(QQ(K[k][i * n + j].numerator, K[k][i * n + j].denominator)) * tv[k] for k in range(dim)), R(0)) for j in range(n)] for i in range(n)]
    if dim == 0:
        Yc = [[y0[i * n + j] for j in range(n)] for i in range(n)]
        box = []
    else:
        fr = ring_det(Yr, R(0))
        gr = [fr.diff(t) for t in tv]
        hr = [[g.diff(t) for t in tv] for g in gr]
        gT = [rterms(g, dim) for g in gr]
        hT = [[rterms(h, dim) for h in row] for row in hr]
        grad = [g.as_expr() for g in gr]
        hess = [[h.as_expr() for h in row] for row in hr]
        ts = [sp.Symbol('t%d' % k) for k in range(dim)]
        # float Newton from Y_num
        t = np.array([Yf.ravel()[i] for i in free])
        for _ in range(50):
            gv = np.array([feval(g, t) for g in gT]); Hv = np.array([[feval(h, t) for h in r] for r in hT])
            dt = np.linalg.solve(Hv, gv); t = t - dt
            if np.abs(dt).max() < 1e-15: break
        # mpmath refinement
        import mpmath as mp
        mp.mp.dps = 60
        tm = [mp.mpf(x) for x in t]
        gl = [sp.lambdify(ts, g, 'mpmath') for g in grad]
        hl = [[sp.lambdify(ts, h, 'mpmath') for h in r] for r in hess]
        for _ in range(8):
            gv = mp.matrix([g(*tm) for g in gl]); Hv = mp.matrix([[h(*tm) for h in r] for r in hl])
            dt = mp.lu_solve(Hv, gv); tm = [tm[i] - dt[i] for i in range(dim)]
        tc = [F(int(mp.nint(x * DEN)), DEN) for x in tm]
        out['grad_at_centre'] = float(max(abs(g(*tm)) for g in gl))
        # Krawczyk
        box = [I(c - radius, c + radius) for c in tc]
        Jc = np.array([[float(feval(h, [float(x) for x in tc])) for h in r] for r in hT])
        Yinv = np.linalg.inv(Jc)
        Yq = [[F(x).limit_denominator(10 ** 30) for x in r] for r in Yinv]
        fm = [ieval(g, [I(c) for c in tc]) for g in gT]
        JT = [[ieval(h, box) for h in r] for r in hT]
        ok = True
        for i in range(dim):
            acc = I(tc[i])
            for j in range(dim): acc = acc - Yq[i][j] * fm[j]
            for j in range(dim):
                m_ij = I(1 if i == j else 0)
                for k in range(dim): m_ij = m_ij - Yq[i][k] * JT[k][j]
                acc = acc + m_ij * (box[j] - tc[j])
            if not (acc.lo > box[i].lo and acc.hi < box[i].hi):
                ok = False
        out['krawczyk'] = ok
        if not ok:
            out['status'] = 'krawczyk_fail'; return out
        Yc = [[sp.Rational(1) * 0 for _ in range(n)] for _ in range(n)]
        Yc = [[y0[i * n + j] + sum(K[k][i * n + j] * tc[k] for k in range(dim)) for j in range(n)] for i in range(n)]
    # interval Y over the box
    YT = [[I(y0[i * n + j]) + sum((K[k][i * n + j] * box[k] for k in range(dim)), I(0)) for j in range(n)] for i in range(n)]
    eps = max((max(abs(YT[i][j].lo - Yc[i][j]), abs(YT[i][j].hi - Yc[i][j])) for i in range(n) for j in range(n)), default=F(0))
    # (a) signs
    for k, q in enumerate(C):
        for j in range(n):
            if S[k][j] == 0: continue
            v = sum((q[r] * YT[r][j] for r in range(n)), I(0))
            if not ((S[k][j] > 0 and v.lo > 0) or (S[k][j] < 0 and v.hi < 0)):
                out['status'] = 'sign_fail'; out['bad'] = [k, j, S[k][j], repr(v)]; return out
    # (b) admissibility on the box
    w = F(1, 50)
    sv = exact_short_vectors(Yc, 2 + w)
    Ci = einv(Yc); beta = max(sum(abs(x) for x in row) for row in Ci)
    if n * eps * beta * (2 + w) >= w / 2:
        out['status'] = 'box_too_big'; return out
    Cset = set(C) | set(tuple(-x for x in q) for q in C)
    nmin_other = None
    for q, nrm in sv:
        if q in Cset:
            assert nrm == 2, (q, nrm)
            continue
        slack = nrm - 2 - n * eps * sum(abs(x) for x in q)
        nmin_other = nrm if nmin_other is None else min(nmin_other, nrm)
        if slack <= 0:
            out['status'] = 'adm_fail'; out['bad_q'] = q; return out
    found = set(q for q, nrm in sv if nrm == 2)
    if found != set(q if q in found else tuple(-x for x in q) for q in C) and len(found) != len(C):
        out['status'] = 'contact_mismatch'; return out
    out['next_norm'] = float(nmin_other) if nmin_other is not None else None
    # (c) KKT on the box.  grad|det| = sgn * det * Y^{-T}; use adjugate polynomials evaluated on the box
    detc = edet(Yc); sg = 1 if detc > 0 else -1
    out['det'] = float(abs(detc)); out['det_centre'] = str(abs(detc)) if dim == 0 else None
    # adjugate entries as polynomials in t
    if dim == 0:
        Yi = einv(Yc)
        g = [I(sg * detc * Yi[j][i]) for i in range(n) for j in range(n)]
    else:
        g = [None] * (n * n)
        for i in range(n):
            for j in range(n):
                # d det / d Y_ij = cofactor C_ij
                M = [row[:] for row in Yr]; M[i] = [R(1) if jj == j else R(0) for jj in range(n)]
                g[i * n + j] = sg * ieval(rterms(ring_det(M, R(0)), dim), box)
    m = len(C)
    rk = sp.Matrix(rows).rank()
    out['lambda_min'] = None; out['hess_min'] = None; out['pieces'] = 2 ** len(zlist)
    # Hessian bilinear form of det along directions W (rational n^2 vectors), as polynomials in t
    def hess_on(W):
        Wr = [[[R(QQ(w[i * n + j].numerator, w[i * n + j].denominator)) for j in range(n)] for i in range(n)] for w in W]
        k2 = len(W); H = [[None] * k2 for _ in range(k2)]
        for a_ in range(k2):
            for b_ in range(a_, k2):
                acc = R(0)
                for i in range(n):
                    for k in range(n):
                        if i == k: continue
                        M = [row[:] for row in Yr]; M[i] = Wr[a_][i]; M[k] = Wr[b_][k]
                        acc = acc + ring_det(M, R(0))
                H[a_][b_] = H[b_][a_] = rterms(acc, dim)
        return H
    for useq in itertools.product((1, -1), repeat=len(zlist)):
        uz = dict(zip(zlist, useq))
        Bu = [list(arow[k]) for k in range(m)]
        for (k, j), u in uz.items():
            Bu[k] = [x + u * y for x, y in zip(Bu[k], erow[(k, j)])]
        A = sp.Matrix(Bu)
        rkB = A.rank()
        _, piv = A.T.rref(); piv = list(piv)
        Ab = sp.Matrix([Bu[i] for i in piv])
        # g must lie in the row space of Bu: residual check on the box (enclosure must contain 0)
        P = (Ab * Ab.T).inv() * Ab
        lam = [I(0) for _ in range(m)]
        for a_, i in enumerate(piv):
            acc = I(0)
            for c in range(n * n):
                if P[a_, c] != 0:
                    acc = acc + F(int(sp.fraction(P[a_, c])[0]), int(sp.fraction(P[a_, c])[1])) * g[c]
            lam[i] = acc
        # exact: g(t*) in rowspace(Bu)?  Required for KKT. Check W^T g(t*) = 0 for W = ker(Bu) on the box:
        # the enclosure contains 0 is necessary but not sufficient; we demand that ker(Bu) = face directions
        # plus directions where it is forced, so instead verify ker(Bu) is contained in the face (then automatic).
        W = [[F(int(sp.fraction(x)[0]), int(sp.fraction(x)[1])) for x in v] for v in A.nullspace()]
        Wf = sp.Matrix([[sp.Rational(x) for x in v] for v in W]) if W else None
        if W:
            # is every W in ker(rows)?  (then t* critical on the face  =>  g orthogonal to W)
            if any(any(sum(sp.Rational(r[i]) * w[i] for i in range(n * n)) != 0 for r in rows) for w in W):
                out['status'] = 'piece_kernel_larger'; out['piece'] = useq; return out
        if rkB < m:
            NK = A.T.nullspace()
            from scipy.optimize import linprog
            lc = np.array([float((x.lo + x.hi) / 2) for x in lam])
            Nm = np.array([[float(v[i]) for v in NK] for i in range(m)])
            res = linprog(np.r_[np.zeros(len(NK)), -1], A_ub=np.c_[-Nm, np.ones(m)], b_ub=lc,
                          bounds=[(None, None)] * len(NK) + [(None, 1)], method='highs')
            if res.status != 0 or res.x[-1] <= 0:
                out['status'] = 'kkt_fail_dep'; out['piece'] = useq; return out
            mu = [F(x).limit_denominator(10 ** 8) for x in res.x[:-1]]
            for i in range(m):
                lam[i] = lam[i] + sum(mu[k] * F(int(sp.fraction(NK[k][i])[0]), int(sp.fraction(NK[k][i])[1])) for k in range(len(NK)))
        lmin = float(min(x.lo for x in lam))
        out['lambda_min'] = lmin if out['lambda_min'] is None else min(out['lambda_min'], lmin)
        if any(x.lo <= 0 for x in lam):
            out['status'] = 'kkt_fail'; out['piece'] = useq; return out
        if W:
            hT2 = hess_on(W); k2 = len(W)
            cen = [I(c) for c in tc] if dim else []
            Hc = [[sg * ieval(hT2[i][j], cen).lo for j in range(k2)] for i in range(k2)]
            HT = [[sg * ieval(hT2[i][j], box) for j in range(k2)] for i in range(k2)]
            evmin = min(np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in Hc])))
            if evmin <= 0:
                out['status'] = 'hess_not_pd'; out['hess_min'] = evmin; out['piece'] = useq; return out
            muq = F(evmin / 2).limit_denominator(10 ** 12)
            if not exact_pd([[Hc[i][j] - (muq if i == j else 0) for j in range(k2)] for i in range(k2)]):
                out['status'] = 'hess_exact_fail'; return out
            rad2 = sum(max(abs(HT[i][j].lo - Hc[i][j]), abs(HT[i][j].hi - Hc[i][j])) ** 2 for i in range(k2) for j in range(k2))
            if rad2 >= muq ** 2:
                out['status'] = 'hess_box_fail'; return out
            out['hess_min'] = evmin if out['hess_min'] is None else min(out['hess_min'], evmin)
    # 4. index
    best = 0; cnt = 0
    for T in itertools.combinations(C, n):
        dd = abs(int_det(T))
        if dd > best: best, cnt = dd, 1
        elif dd == best: cnt += 1
    out.update({'p': best, 'nframes': cnt, 'pairs': m, 'rank': int(rk), 'status': 'CERTIFIED'})
    if dim > 0:
        out['det_box'] = [float(abs(edet([[YT[i][j].lo for j in range(n)] for i in range(n)]))), radius.__float__()]
    return out


if __name__ == '__main__':
    lines = open(sys.argv[1]).read().split('\n')
    idx = [int(x) for x in sys.argv[2:]] or range(len(lines))
    for i in idx:
        if not lines[i].strip(): continue
        d = json.loads(lines[i])
        r = certify_line(d)
        print(i, json.dumps(r), flush=True)
