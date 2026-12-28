"""Rule R4' : blockbb (rule R4) plus a multi-constraint LP infeasibility test with exact Farkas certificates.

Soundness [P].  On a box (fixed facets eps, parameter t in a dyadic box), every entry of X is affine in t, so for a
constraint (A) with lift vector c the column values z_k(t) = (c_B X)_k are affine in t, with exact ranges [l_k, u_k]
over the box.  |z| <= sec_k(z) on [l_k, u_k], where sec_k is z, -z, or the secant through (l, |l|), (u, |u|).  Hence
every admissible realization in the box satisfies the LINEAR inequalities
        r_j(t) := sum_k sec_{jk}(z_{jk}(t)) - rhs_j >= 0                                    (one per constraint j)
and the structural rows  2 - sum(t_row) >= 0 (last entry of a facet row >= 0) and the nonincreasing first row of each
block (the symmetry normalisation of blockbb).  If multipliers m_j >= 0 give max_{t in box} sum_j m_j r_j(t) < 0, no
admissible realization lies in the box (an L leaf).  The multipliers come from a float LP (max sigma s.t. r_j/|r_j| >=
sigma); they are stored as the exact dyadic rationals of the floats, and the inequality is checked in exact rational
arithmetic (here before emitting the token, and again by check_blocklp.py).  Floats never decide.

Usage: python3 blocklp.py n SID T [--cert F] [--tlim s] [--maxbox N] [--lpdepth k]
"""
import sys, json, time, argparse, itertools, gzip
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import blockbb as bb


class LPProblem(bb.Problem):
    def setup_lp(self):
        # variable layout: (a, i, k) for k < d-1
        self.vidx = {}
        for a, B in enumerate(self.Bs):
            d = len(B)
            for i in range(d):
                for k in range(d - 1):
                    self.vidx[(a, i, k)] = len(self.vidx)
        self.nv = len(self.vidx)
        self.vkey = {v: key for key, v in self.vidx.items()}

    def entry_affine(self, box):
        """per block a, row i, column k: (coef vector over vars (int), const (int)) of X_int[a][i][k]."""
        S2 = 2 * self.S
        E = {}
        for a, B in enumerate(self.Bs):
            d = len(B)
            for i in range(d):
                eps = box[a][i][0]
                for k in range(d - 1):
                    v = np.zeros(self.nv, dtype=np.int64); v[self.vidx[(a, i, k)]] = eps[k]
                    E[(a, i, k)] = (v, 0)
                v = np.zeros(self.nv, dtype=np.int64)
                for k in range(d - 1):
                    v[self.vidx[(a, i, k)]] = -eps[d - 1]
                E[(a, i, d - 1)] = (v, eps[d - 1] * S2)
        return E

    def bounds(self, box):
        lo = np.zeros(self.nv, dtype=np.int64); hi = np.zeros(self.nv, dtype=np.int64)
        for a, B in enumerate(self.Bs):
            d = len(B)
            for i in range(d):
                for k in range(d - 1):
                    lo[self.vidx[(a, i, k)]] = box[a][i][1][k]; hi[self.vidx[(a, i, k)]] = box[a][i][2][k]
        return lo, hi

    def lp_rows(self, box):
        """float rows (A, c0) with r(t) = A t + c0 in integer units (t integer, scale S); constraint rows first."""
        E = self.entry_affine(box)
        lo, hi = self.bounds(box)
        nc = len(self.C)
        # Z coefficient tensor: for each constraint j and global column (a,k): coef (nc, nv) and const (nc)
        rowsA = np.zeros((nc, self.nv)); rows0 = -self.rhs_s.astype(float)
        off = 0
        for a, B in enumerate(self.Bs):
            d = len(B)
            for k in range(d):
                Zc = np.zeros((nc, self.nv), dtype=np.int64); Z0 = np.zeros(nc, dtype=np.int64)
                for i in range(d):
                    v, c0 = E[(a, i, k)]
                    Zc += np.outer(self.C[:, off + i], v); Z0 += self.C[:, off + i] * c0
                pos = np.maximum(Zc, 0); neg = np.minimum(Zc, 0)
                l = pos @ lo + neg @ hi + Z0; u = pos @ hi + neg @ lo + Z0
                lf, uf = l.astype(float), u.astype(float)
                al = np.where(l >= 0, 1.0, np.where(u <= 0, -1.0, (uf + lf) / np.where(u > l, uf - lf, 1.0)))
                be = np.where((l < 0) & (u > 0), -2 * uf * lf / np.where(u > l, uf - lf, 1.0), 0.0)
                rowsA += al[:, None] * Zc; rows0 += al * Z0 + be
            off += d
        # structural rows
        extra = []
        S2 = 2 * self.S
        for a, B in enumerate(self.Bs):
            d = len(B)
            for i in range(d):
                v = np.zeros(self.nv)
                for k in range(d - 1):
                    v[self.vidx[(a, i, k)]] = -1
                extra.append((v, float(S2)))
            for k in range(d - 2):
                v = np.zeros(self.nv); v[self.vidx[(a, 0, k)]] = 1; v[self.vidx[(a, 0, k + 1)]] = -1
                extra.append((v, 0.0))
            v = np.zeros(self.nv)
            for k in range(d - 1):
                v[self.vidx[(a, 0, k)]] += 1
            v[self.vidx[(a, 0, d - 2)]] += 1
            extra.append((v, -float(S2)))          # t_{d-2} - (2S - sum t) >= 0
        A = np.vstack([rowsA] + [e[0][None, :] for e in extra])
        c0 = np.concatenate([rows0, [e[1] for e in extra]])
        return A, c0, lo, hi

    def lp_test(self, box):
        A, c0, lo, hi = self.lp_rows(box)
        # drop rows satisfied on the whole box
        mn = np.where(A > 0, A * lo, A * hi).sum(1) + c0
        keep = np.nonzero(mn < 0)[0]
        if len(keep) == 0:
            return None
        A, c0 = A[keep], c0[keep]
        sc = np.abs(A).max(1) * self.S
        sc[sc == 0] = 1.0
        An, cn = A / sc[:, None], c0 / sc
        # variables t_real = t / S in [lo/S, hi/S]; row: An S t_real + cn >= sigma
        m, nv = An.shape
        Aub = np.hstack([-An * self.S, np.ones((m, 1))])
        res = linprog(np.r_[np.zeros(nv), -1.0], A_ub=Aub, b_ub=cn,
                      bounds=[(l / self.S, h / self.S) for l, h in zip(lo, hi)] + [(None, 1.0)], method='highs')
        if res.status != 0 or -res.fun > -1e-9:
            return None
        y = -res.ineqlin.marginals
        mult = []
        for j in np.nonzero(y > 1e-13)[0]:
            mult.append((int(keep[j]), F(float(y[j] / sc[j]))))
        if mult and exact_check(self, box, mult):
            return mult
        return None


def obbt(P, box):
    """float LP bound tightening (search only): returns list of (var, new_lo, new_hi) in integer units, or None if the
    relaxation is infeasible (then lp_test should close the box)."""
    import highspy
    A, c0, lo, hi = P.lp_rows(box)
    mn = np.where(A > 0, A * lo, A * hi).sum(1) + c0
    keep = np.nonzero(mn < 0)[0]
    if len(keep) == 0:
        return []
    A, c0 = A[keep], c0[keep]
    sc = np.abs(A).max(1) * P.S; sc[sc == 0] = 1.0
    An, cn = A * P.S / sc[:, None], c0 / sc          # rows An t_real + cn >= 0
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    lp = highspy.HighsLp()
    m, nv = An.shape
    lp.num_col_ = nv; lp.num_row_ = m
    lp.col_cost_ = np.zeros(nv); lp.col_lower_ = lo / P.S; lp.col_upper_ = hi / P.S
    lp.row_lower_ = -cn; lp.row_upper_ = np.full(m, highspy.kHighsInf)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = np.arange(0, m * nv + 1, nv); lp.a_matrix_.index_ = np.tile(np.arange(nv), m)
    lp.a_matrix_.value_ = An.ravel()
    h.passModel(lp)
    out = []
    for v in range(nv):
        res = []
        for sense in (1.0, -1.0):
            cost = np.zeros(nv); cost[v] = sense
            h.changeColsCost(nv, np.arange(nv, dtype=np.int32), cost)
            h.run()
            st = h.getModelStatus()
            if st == highspy.HighsModelStatus.kInfeasible:
                return None
            if st != highspy.HighsModelStatus.kOptimal:
                res.append(None); continue
            res.append(sense * h.getInfo().objective_function_value)
        out.append((v, res[0], res[1]))
    return out


# ---------------- exact evaluation (shared formula; check_blocklp.py re-implements it independently) -------------
def exact_check(P, box, mult):
    nc = len(P.C)
    S2 = 2 * P.S
    lo, hi = P.bounds(box)
    tot = [F(0)] * P.nv; tot0 = F(0)
    for j, m in mult:
        if j < nc:
            coef = [F(0)] * P.nv; c0 = F(-int(P.rhs_s[j]))
            off = 0
            for a, B in enumerate(P.Bs):
                d = len(B)
                for k in range(d):
                    zc = [0] * P.nv; z0 = 0
                    for i in range(d):
                        cij = int(P.C[j, off + i]); eps = box[a][i][0]
                        if cij == 0:
                            continue
                        if k < d - 1:
                            zc[P.vidx[(a, i, k)]] += cij * eps[k]
                        else:
                            for kk in range(d - 1):
                                zc[P.vidx[(a, i, kk)]] -= cij * eps[d - 1]
                            z0 += cij * eps[d - 1] * S2
                    l = z0 + sum(c * (int(lo[v]) if c > 0 else int(hi[v])) for v, c in enumerate(zc))
                    u = z0 + sum(c * (int(hi[v]) if c > 0 else int(lo[v])) for v, c in enumerate(zc))
                    if l >= 0:
                        al, be = F(1), F(0)
                    elif u <= 0:
                        al, be = F(-1), F(0)
                    else:
                        al, be = F(u + l, u - l), F(-2 * u * l, u - l)
                    for v, c in enumerate(zc):
                        if c:
                            coef[v] += al * c
                    c0 += al * z0 + be
                off += d
        else:
            coef, c0 = struct_row(P, j - nc)
        for v in range(P.nv):
            tot[v] += m * coef[v]
        tot0 += m * c0
    mx = tot0 + sum(c * (int(hi[v]) if c > 0 else int(lo[v])) for v, c in enumerate(tot))
    return mx < 0


def struct_row(P, e):
    S2 = 2 * P.S
    rows = []
    for a, B in enumerate(P.Bs):
        d = len(B)
        for i in range(d):
            v = [F(0)] * P.nv
            for k in range(d - 1):
                v[P.vidx[(a, i, k)]] = F(-1)
            rows.append((v, F(S2)))
        for k in range(d - 2):
            v = [F(0)] * P.nv; v[P.vidx[(a, 0, k)]] = F(1); v[P.vidx[(a, 0, k + 1)]] = F(-1)
            rows.append((v, F(0)))
        v = [F(0)] * P.nv
        for k in range(d - 1):
            v[P.vidx[(a, 0, k)]] += 1
        v[P.vidx[(a, 0, d - 2)]] += 1
        rows.append((v, F(-S2)))
    return rows[e]


def run(n, G, p, T, K=22, maxbox=10 ** 7, normmax=3, log=None, tlim=None, cert=None, lpcert=None, lpmin=0,
        use_obbt=False, cutfrac=0.1, retight=False):
    P = LPProblem(n, G, p, T, K, normmax)
    P.setup_lp()
    t0 = time.time()
    stats = dict(boxes=0, det=0, inf=0, emp=0, lp=0, cuts=0, lpfail=0, unresolved=0, candidates=[], roots=0)
    stack = [(b, F(1), 0, False) for b in P.roots()]; stats['roots'] = len(stack)
    tok = cert.append if cert is not None else (lambda x: None)
    closedvol = F(0); total = F(len(stack))
    while stack:
        box, vol, dep, tight = stack.pop()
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
        if dep >= lpmin:
            mult = P.lp_test(box)
            if mult is not None:
                stats['lp'] += 1; closedvol += vol
                if lpcert is not None:
                    lpcert.append([[j, str(m)] for j, m in mult])
                tok('L'); continue
            stats['lpfail'] += 1
        if use_obbt and (not tight or retight):
            ob = obbt(P, box)
            cut = None
            if ob:
                lo, hi = P.bounds(box)
                best = 0.0
                for v, L, U in ob:
                    w = hi[v] - lo[v]
                    if w < 4:
                        continue
                    if L is not None:
                        c = int(np.floor(L * P.S - 1e-6 * w)) - 1
                        if lo[v] < c < hi[v] and (c - lo[v]) / w > max(best, cutfrac):
                            best = (c - lo[v]) / w; cut = (v, c, 0)
                    if U is not None:
                        c = int(np.ceil(U * P.S + 1e-6 * w)) + 1
                        if lo[v] < c < hi[v] and (hi[v] - c) / w > max(best, cutfrac):
                            best = (hi[v] - c) / w; cut = (v, c, 1)
            if cut is not None:
                v, c, side = cut
                a, i, k = P.vkey[v]
                eps, lo_, hi_ = box[a][i]
                b1 = [list(blk) for blk in box]; b2 = [list(blk) for blk in box]
                h1 = list(hi_); h1[k] = c; l2 = list(lo_); l2[k] = c
                b1[a][i] = (eps, list(lo_), h1); b2[a][i] = (eps, l2, list(hi_))
                tok('P%d%d%d,%d,' % (a, i, k, c)); stats['cuts'] += 1
                v1, v2 = vol * F(c - lo_[k], hi_[k] - lo_[k]), vol * F(hi_[k] - c, hi_[k] - lo_[k])
                # the remainder is marked "tight" (no second OBBT before a midpoint split)
                stack.extend([(b1, v1, dep + 1, side == 1), (b2, v2, dep + 1, side == 0)])
                continue
        cf = P.centre_feasible(box)
        if cf is not None and cf <= float(P.need):
            stats['candidates'].append(cf)
            if len(stats['candidates']) >= 3:
                stats['unresolved'] += 1 + len(stack); break
        sp = P.split(box)
        if sp is None:
            stats['unresolved'] += 1; continue
        tok('S%d%d%d' % P.last_split)
        stack.extend([(sp[0], vol / 2, dep + 1, False), (sp[1], vol / 2, dep + 1, False)])
        if log and stats['boxes'] % 5000 == 0:
            print('  heartbeat boxes', stats['boxes'], 'stack', len(stack), 'lp', stats['lp'],
                  'closed %.6f' % float(closedvol / total), '%.0fs' % (time.time() - t0), file=log, flush=True)
    stats['secs'] = round(time.time() - t0, 2)
    stats['closed_fraction'] = float(closedvol / total) if total else 1.0
    stats['closed'] = stats['unresolved'] == 0 and not stats['candidates']
    return P, stats


def write_cert(path, n, sid, p, T, P, toks, lps):
    roots = [[[list(r[0]) for r in blk] for blk in box] for box in P.roots()]
    roots.reverse()
    cons = [[int(x) for x in c] + [int(r)] for c, r in zip(P.C, P.rhs)]
    with gzip.open(path, 'wt') as f:
        json.dump(dict(n=n, sid=sid, p=p, T=str(T), K=P.K, R=P.R, blocks=P.Bs, cols=P.cols, roots=roots,
                       cons=cons, floors=[str(x) for x in P.floor], tokens=''.join(toks), lp=lps), f)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('sid', type=int); ap.add_argument('T')
    ap.add_argument('--K', type=int, default=22); ap.add_argument('--maxbox', type=int, default=10 ** 7)
    ap.add_argument('--tlim', type=float, default=None); ap.add_argument('--cert', default=None)
    ap.add_argument('--lpdepth', type=int, default=0); ap.add_argument('--obbt', action='store_true')
    ap.add_argument('--cutfrac', type=float, default=0.1); ap.add_argument('--retight', action='store_true')
    a = ap.parse_args()
    here = __file__.rsplit('/', 1)[0]
    sf = {5: here + '/../../small_index/theory/s5.json', 4: here + '/../../../../data/strata.json'}[a.n]
    D = json.load(open(sf)); D = D['strata'] if isinstance(D, dict) else D
    s = D[a.sid]; G = [tuple(r) for r in s['residues']]; p = s['p']
    toks, lps = ([], []) if a.cert else (None, None)
    P, st = run(a.n, G, p, F(a.T), a.K, a.maxbox, F(3), log=sys.stdout, tlim=a.tlim, cert=toks, lpcert=lps,
                lpmin=a.lpdepth, use_obbt=a.obbt, cutfrac=a.cutfrac, retight=a.retight)
    if a.cert and st['closed']:
        write_cert(a.cert, a.n, a.sid, p, a.T, P, toks, lps)
    print(json.dumps(dict(n=a.n, sid=a.sid, p=p, T=a.T, R=P.R, blocks=P.Bs, ncons=len(P.C), **st)))


if __name__ == '__main__':
    main()
