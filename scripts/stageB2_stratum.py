"""Stage B2 over the B1 leaves of a stratum (Cor B.2 / Thm B.1' of STATUS §3): window check of critical values.

Usage (from the campaign root):
  python3 scripts/stageB2_stratum.py <sid> [--max-dim 3] [--task i --ntasks N] [--seconds T]   # job-array task
  python3 scripts/stageB2_stratum.py <sid> --merge                  # combine -> results/stageB2_<sid>.json
  python3 scripts/stageB2_stratum.py <sid> --pkl F [F ...] [--out F] # single B1 outputs (gates)
  python3 scripts/stageB2_stratum.py <sid> --msolve [--task i --ntasks N]   # msolve pass over 'pending'/'deferred'
  python3 scripts/stageB2_stratum.py <sid> --msolve --merge         # -> results/stageB2m_<sid>.json
--msolve (PLAN §3, [Num]: msolve's eliminant over Q is multi-modular, correct with high probability, no certificate;
validated against sympy, gate G11): reads the per-set results results/stageB2_<sid>/set_*.json of the sympy pass,
takes the leaves recorded there as 'pending' (dim > max_dim, past the eutaxy LP) or 'deferred' (sympy over its
cap), computes R(D) with cp4.msolve_backend (an msolve child with --leaf-seconds / --leaf-mem-gb) and classifies
the roots exactly as below.  Output results/stageB2m_<sid>/set_*.json (only those leaves); 'window' / 'zeta' rows
go to Stage C (scripts/stageC_stratum.py --b2 results/stageB2m_<sid>.json).
A task processes the B1 outputs results/stageB_<sid>/set_*.pkl with index = i (mod N) and writes
results/stageB2_<sid>/set_*.json (rewritten every 25 leaves; resumed; complete sets skipped).
For every leaf (affine family x0 + span(basis), dim d):
  d = 0               the critical value is |det x0| (exact);
  1 <= d <= max_dim   eliminant R(D) of the ideal (grad f, D - f), f = det on the family (cp4.critical, sympy);
                      a positive-dimensional critical ideal is handled by a lex elimination (f is constant on
                      each component of the critical locus, so R is still nonzero; STATUS §3);
  d > max_dim         'pending' (needs msolve; PLAN §3).
Before that, every leaf goes through the two-sided eutaxy LP (STATUS §3 Lemma B.6'; status 'eutaxy2' = no critical
point in the leaf; --no-eutaxy2 to skip it).  Each elimination runs in a child process capped at --leaf-mem-gb (3)
and --leaf-seconds (1800); a leaf that exceeds either is 'deferred' (to msolve, with the 'pending' ones), so one
heavy leaf cannot kill the task (it used to: OOM kills on the cluster, December 2026).
Every real root of R(D) and of R(-D) (the window concerns |det X|; det may be negative on the family) and
|det x0| is compared EXACTLY with the window [2p/3, p*D*), by exact isolating intervals against the CRootOf p*D*
(64 D^3 - 1920 D^2 + 13584 D - 26011 for p = 4, rescaled for other p).  A root equal to p*D* is reported as
'zeta' (the boundary, outside the half-open window) together with the number of complex critical points over its
factor ('zeta_fibre'; = factor degree means one critical point over p*D*: equality classification).  Roots inside
the window are Stage C candidates and are listed, never dropped.  Results are cached by the affine family (RREF)."""
import sys, os, json, glob, pickle, time, argparse
from collections import Counter
from fractions import Fraction as F
import sympy as sp
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from cp4.exact import det as exact_det, rref
from cp4.critical import critical_value_polynomial_any, fibre_point_count
from cp4.msolve_backend import critical_value_polynomial_msolve
import subprocess
from cp4.faces import leaf_cell, eutaxy_residual, EUTAXY_TOL
root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
ap = argparse.ArgumentParser()
ap.add_argument('sid', type=int)
ap.add_argument('--max-dim', type=int, default=3)
ap.add_argument('--pkl', nargs='*')
ap.add_argument('--out')
ap.add_argument('--task', type=int, default=0)
ap.add_argument('--ntasks', type=int, default=1)
ap.add_argument('--seconds', type=float)
ap.add_argument('--merge', action='store_true')
ap.add_argument('--no-eutaxy2', action='store_true')
ap.add_argument('--leaf-mem-gb', type=float, default=3.0)
ap.add_argument('--leaf-seconds', type=float, default=1800.0)
ap.add_argument('--msolve', action='store_true', help="msolve pass over the 'pending'/'deferred' leaves")
a = ap.parse_args()
p = json.load(open(os.path.join(root, 'data', 'strata.json')))[a.sid]['p']
D = sp.Symbol('D')
P4 = 64 * D**3 - 1920 * D**2 + 13584 * D - 26011          # minimal polynomial of 4 D* (PLAN §1, gate G5)
Pp = sp.Poly(sp.numer(sp.together(P4.subs(D, 4 * D / p))), D).primitive()[1]
HI = min(sp.real_roots(Pp), key=lambda r: abs(float(r) - p * 0.80822000090353537301))   # p*D*, exact CRootOf
LO = sp.Rational(2 * p, 3)
EPS = sp.Rational(1, 10**40)
HI_Q = HI.eval_rational(dx=EPS)


def classify_interval(a_, b_, same_minpoly):
    """A real algebraic number known to lie in the rational interval [a_, b_] (width <= EPS), compared EXACTLY with
    the window [LO, p*D*): 'below', 'window', 'zeta' (it is p*D* itself) or 'above'.  A number whose interval
    straddles LO is reported as 'window' (conservative)."""
    if b_ < LO:
        return 'below'
    if b_ < HI_Q - EPS:
        return 'window'
    if a_ > HI_Q + EPS:
        return 'above'
    if same_minpoly:
        return 'zeta'             # a root of p*D*'s minimal polynomial within 2e-40 of p*D*: p*D* itself
    raise ValueError('cannot separate a root from p*D* at 1e-40 although it is not a conjugate')


try:
    import flint
except ImportError:                       # fall back to sympy's exact isolating intervals (slow on large factors)
    flint = None


def _fmpz(P):
    return flint.fmpz_poly([int(c) for c in reversed(P.clear_denoms()[1].primitive()[1].all_coeffs())])


def window_roots(P, same):
    """Real roots of the rational polynomial P (one irreducible factor of R(sgn D)) in the window, rigorously.
    Yields ('window', approx) for a root in [LO, p*D*) (a root whose enclosure straddles LO counts as 'window',
    conservatively) and ('zeta', approx) for a root equal to p*D*.  With python-flint: Arb's certified complex
    root isolation (arb_fmpz_poly_complex_roots; real roots carry an exactly zero imaginary part), compared with
    the window ends as Arb balls, doubling the precision while a root cannot be separated from p*D*.  Without
    flint: sympy's exact isolating intervals of width EPS and classify_interval (the original code)."""
    if flint is None:
        for (lo_, hi_), _m in P.intervals(eps=EPS):
            if hi_ < 0:
                continue
            c = classify_interval(sp.Rational(lo_), sp.Rational(hi_), same)
            if c in ('window', 'zeta'):
                yield c, sp.N((lo_ + hi_) / 2, 20)
        return
    prec, Pz, Hz = 128, _fmpz(P), _fmpz(Pp)
    while True:
        old = flint.ctx.prec; flint.ctx.prec = prec
        try:
            lo = flint.arb(flint.fmpq(LO.p, LO.q))
            hi = min((c.real for c, _ in Hz.complex_roots() if c.imag == 0),
                     key=lambda r: abs(float(r.mid()) - p * 0.80822000090353537301))
            out, undecided = [], False
            for c, _m in Pz.complex_roots():
                if not c.imag == 0:
                    continue                       # nonreal
                r = c.real
                if r < lo or r > hi:
                    continue                       # below or above the window (certain)
                if r < hi:
                    out.append(('window', float(r.mid())))
                elif same:
                    out.append(('zeta', float(r.mid())))
                else:
                    undecided = True
        finally:
            flint.ctx.prec = old
        if not undecided:
            yield from out
            return
        prec *= 2
        if prec > 1 << 16:
            raise ValueError('cannot separate a root from p*D* although it is not a conjugate')


def classify_value(v, minpoly=None):
    """v: a Rational."""
    return classify_interval(v, v, False)


def family_key(L):
    N = [list(b) for b in L['basis']]
    Rm = [tuple(r) for r in (rref(N)[0] if N else []) if any(r)] if N else []
    x = list(L['x0'])
    for r in Rm:
        piv = next(i for i, v in enumerate(r) if v != 0)
        f = x[piv] / r[piv]
        x = [u - f * w for u, w in zip(x, r)]
    return (tuple(Rm), tuple(x))


def b2_leaf_isolated(L):
    """b2_leaf in a forked child with an address-space cap (--leaf-mem-gb) and a time limit (--leaf-seconds).  A
    leaf whose elimination exceeds either is recorded as 'deferred' (to be decided with msolve, like 'pending')
    instead of killing the whole task (sympy Groebner bases can blow up, e.g. in the lex fallback)."""
    if L['dim'] == 0 or L['dim'] > a.max_dim or a.msolve:
        return b2_leaf(L)
    import multiprocessing as mp, resource
    ctx = mp.get_context('fork')
    rd, wr = ctx.Pipe(duplex=False)

    def child():
        lim = int(a.leaf_mem_gb * 2**30)
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
        try:
            wr.send(b2_leaf(L))
        except MemoryError:
            wr.send({'status': 'deferred', 'reason': 'memory', 'values': []})
        except Exception as e:  # noqa
            wr.send({'status': 'error', 'error': repr(e)[:300], 'values': []})
    pr = ctx.Process(target=child)
    pr.start(); wr.close()
    out, reason = None, 'time'
    if rd.poll(a.leaf_seconds):
        try:
            out = rd.recv()
        except EOFError:
            reason = 'child died (memory?)'
    if pr.is_alive():
        pr.kill()
    pr.join()
    if out is None:
        out = {'status': 'deferred', 'reason': reason, 'values': []}
    return out


def b2_leaf(L):
    if L['dim'] == 0:
        x0 = L['x0']
        v = abs(exact_det([[x0[4 * i + j] for j in range(4)] for i in range(4)]))
        vs = sp.Rational(v.numerator, v.denominator)
        c = classify_value(vs)
        return {'status': c, 'values': [str(vs)] if c in ('window', 'zeta') else []}
    if a.msolve:
        try:
            R, _, _, zerodim = critical_value_polynomial_msolve(L['x0'], L['basis'], timeout=a.leaf_seconds,
                                                                mem_gb=a.leaf_mem_gb)
        except subprocess.TimeoutExpired:
            return {'status': 'deferred', 'reason': 'msolve time', 'values': []}
        except (RuntimeError, ValueError) as e:
            return {'status': 'error', 'error': str(e)[:300], 'values': []}
    elif L['dim'] > a.max_dim:
        return {'status': 'pending', 'values': []}
    else:
      try:
        R, _, _, zerodim = critical_value_polynomial_any(L['x0'], L['basis'])
      except ValueError as e:
        return {'status': 'error', 'error': str(e), 'values': []}
    hits, st = [], 'clear'
    fibres = []
    for fac0, _ in R[1]:
      for sgn in (1, -1):            # the window concerns |det X|: roots of R(D) and of R(-D)
        fac = sp.expand(fac0.subs(D, sgn * D))
        P = sp.Poly(fac, D)
        if P.degree() == 0:
            continue
        same = P.monic() == Pp.monic()
        for c, approx in window_roots(P, same):        # certified real-root isolation (Arb), or sympy's
            if c == 'window':
                st = 'window'; hits.append(f'{sp.N(approx, 20)} ({fac})')
            elif c == 'zeta':
                st = 'zeta' if st == 'clear' else st; hits.append(f'p*D* ({fac})')
                # equality classification: number of complex critical points over the roots of this factor
                # (= degree <=> exactly one critical point over p*D* in this family)
                n = fibre_point_count(L['x0'], L['basis'], fac0) if zerodim else None   # fac0: in det, not |det|
                fibres.append({'factor_degree': P.degree(), 'points': n})
    out = {'status': st, 'values': hits, 'zero_dimensional': zerodim}
    if fibres:
        out['zeta_fibre'] = fibres
    return out


def run_file(f, cache, prev=None, save=None, deadline=None, only=None):
    """B2 on one B1 output file; `prev` = partial result to resume, `save(res)` called every 25 leaves.  `only`:
    the leaf indices to process (--msolve: the sympy pass's 'pending'/'deferred' leaves; no eutaxy LP again)."""
    R = pickle.load(open(f, 'rb'))
    if not R['stats'].get('complete'):
        return {'file': os.path.basename(f), 'skipped': 'B1 incomplete'}
    res = list(prev['results']) if prev else []
    S = R.get('S') or [tuple(c) for c in json.load(open(os.path.join(root, 'data', 'zeta.json')))[
        'S_frame_numerators_over_p_canonical_stratum_coords']]          # G6S pickles predate the 'S' field
    targets = list(range(len(R['leaves']))) if only is None else list(only)
    for k in targets[len(res):]:
        if deadline and time.time() > deadline:
            break
        L = R['leaves'][k]
        if not a.no_eutaxy2 and only is None:      # Lemma B.6': two-sided eutaxy relaxation; no critical X in the leaf if infeasible
            C, sig, eqs, ineqs = leaf_cell(S, p, L)
            if eutaxy_residual(C, sig, eqs, ineqs, two_sided=True) > EUTAXY_TOL:
                res.append({'status': 'eutaxy2', 'values': [], 'leaf': k, 'dim': L['dim']})
                continue
        key = family_key(L)
        if key not in cache:
            cache[key] = b2_leaf_isolated(L)
        res.append(dict(cache[key], leaf=k, dim=L['dim']))
        if save and (len(res) % 25 == 0 or cache[key]['status'] in ('deferred', 'error')):
            save({'file': os.path.basename(f), 'set': R.get('set'), 'leaves': len(R['leaves']), 'results': res,
                  'complete': False})
    return {'file': os.path.basename(f), 'set': R.get('set'), 'leaves': len(targets), 'results': res,
            'complete': len(res) == len(targets)}


def digest(r):
    rs = r.get('results', [])
    return {'file': r['file'], 'set': r.get('set'), 'leaves': r.get('leaves'), 'complete': r.get('complete'),
            'skipped': r.get('skipped'), 'status': dict(Counter(x['status'] for x in rs)),
            'flagged': [x for x in rs if x['status'] in ('window', 'zeta', 'error', 'deferred')]}


t0 = time.time()
outdir = os.path.join(root, 'results', f'stageB2_{a.sid}')
indir = outdir                                # --msolve: the sympy pass's per-set results
if a.msolve:
    outdir = os.path.join(root, 'results', f'stageB2m_{a.sid}')


def msolve_targets(f):
    """--msolve: indices of the leaves of B1 output f left 'pending'/'deferred' by the sympy pass."""
    src = os.path.join(indir, os.path.basename(f).replace('.pkl', '.json'))
    if not os.path.exists(src):
        sys.exit(f'{src} missing: --msolve needs the per-set results of the sympy B2 pass')
    r = json.load(open(src))
    if not r.get('complete'):
        sys.exit(f'{src}: the sympy B2 pass is not complete for this set')
    return [x['leaf'] for x in r['results'] if x['status'] in ('pending', 'deferred')]
if a.pkl:                                    # single files (gates): one summary
    cache, out = {}, []
    for f in a.pkl:
        out.append(digest(run_file(f, cache)))
    tot = Counter()
    for o in out:
        tot.update(o['status'])
elif a.merge:                                # combine the per-set results of a job array
    out, tot = [], Counter()
    for f in sorted(glob.glob(os.path.join(outdir, 'set_*.json'))):
        o = digest(json.load(open(f)))
        out.append(o); tot.update(o['status'])
    n_b1 = len(glob.glob(os.path.join(root, 'results', f'stageB_{a.sid}', 'set_*.pkl')))
    if a.msolve:                             # only the sets with pending/deferred leaves have an msolve file
        n_b1 = sum(1 for f in glob.glob(os.path.join(indir, 'set_*.json'))
                   if any(x['status'] in ('pending', 'deferred') for x in json.load(open(f)).get('results', [])))
    tot['sets_done'] = sum(1 for o in out if o['complete']); tot['sets_total'] = n_b1
else:                                        # job-array task: sets k = task (mod ntasks), resumable per set
    os.makedirs(outdir, exist_ok=True)
    files = sorted(glob.glob(os.path.join(root, 'results', f'stageB_{a.sid}', 'set_*.pkl')))
    deadline = t0 + a.seconds if a.seconds else None
    cache, out, tot = {}, [], Counter()
    for i, f in enumerate(files):
        if i % a.ntasks != a.task:
            continue
        only = msolve_targets(f) if a.msolve else None
        if a.msolve and not only:
            continue
        dst1 = os.path.join(outdir, os.path.basename(f).replace('.pkl', '.json'))
        prev = json.load(open(dst1)) if os.path.exists(dst1) else None
        if prev and prev.get('complete'):
            continue
        if prev and prev.get('eutaxy2', True) != (not a.no_eutaxy2):
            sys.exit(f'{dst1}: written with a different --no-eutaxy2 setting')
        if prev and prev.get('max_dim', a.max_dim) != a.max_dim:
            sys.exit(f'{dst1}: written with --max-dim {prev["max_dim"]}, not {a.max_dim}')
        if deadline and time.time() > deadline:
            print('time budget used up; resubmit to continue', flush=True); break

        def save(r, dst1=dst1):
            r = dict(r, max_dim=a.max_dim, eutaxy2=not a.no_eutaxy2)
            json.dump(r, open(dst1 + '.tmp', 'w')); os.replace(dst1 + '.tmp', dst1)
        r = run_file(f, cache, prev, save, deadline, only)
        if 'skipped' not in r:
            save(r)
        o = digest(r); out.append(o); tot.update(o['status'])
        print(f"{o['file']}: {o['leaves']} leaves {o['status']} complete={o['complete']} "
              f"[{time.time()-t0:.0f}s, {len(cache)} families]", flush=True)
summary = {'stratum': a.sid, 'p': p, 'window': f'[{LO}, p*D*)', 'max_dim': a.max_dim, 'msolve': a.msolve, 'totals': dict(tot),
           'seconds': round(time.time() - t0), 'sets': out}
dst = a.out or (os.path.join(root, 'results', f"stageB2{'m' if a.msolve else ''}_{a.sid}.json") if (a.pkl or a.merge)
                else os.path.join(outdir, f'task_{a.task:04d}.json'))
json.dump(summary, open(dst, 'w'), indent=1)
print('B2 totals:', dict(tot), '->', dst, flush=True)
