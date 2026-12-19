"""Stage B2 eliminant with msolve (PLAN §3: leaves of dim 4-6).  [Num]

critical_value_polynomial_msolve(x0, basis) returns the same as cp4.critical.critical_value_polynomial_any:
the factor list of a nonzero R(D) in Q[D] that vanishes at every critical value of f = det(x0 + sum t_k N_k),
computed as the elimination ideal (grad f, D - f) ∩ Q[D] by `msolve -e d` (two-block grevlex, t-block eliminated).
The zero-dimensional flag is returned as None (msolve's elimination does not report it).

Status: msolve works over Q by multi-modular computation and rational reconstruction; its output is correct with
high probability but carries no certificate.  So a B2 verdict from this backend is [Num] (validated against the
exact sympy eliminant on dim <= 3 leaves: verify/run_all.py gate G11).  The msolve binary is located with
$MSOLVE or PATH (Ubuntu: apt-get install msolve; tested with 0.6.5).
"""
import os, re, shutil, subprocess, tempfile
import sympy as sp
from .critical import det_poly

D = sp.Symbol('D')


def msolve_path():
    return os.environ.get('MSOLVE') or shutil.which('msolve')


def _int_line(q, gens):
    P = sp.Poly(sp.expand(q), *gens)
    if P.is_zero:
        return None
    den = sp.ilcm(1, 1, *[sp.fraction(c)[1] for c in P.coeffs()])
    return str((P * den).as_expr()).replace('**', '^').replace(' ', '')


def eliminate(polys, tvars, timeout=None, threads=1, mem_gb=None):
    """Generator of (polys) ∩ Q[D] by `msolve -e len(tvars)` (tvars eliminated, D last) as a sympy factor list,
    or None when msolve reports the empty variety ([-1]).  [Num] (multi-modular, no certificate)."""
    gens = list(tvars) + [D]
    lines = [l for l in (_int_line(q, gens) for q in polys) if l is not None]
    exe = msolve_path()
    if exe is None:
        raise RuntimeError('msolve not found (set $MSOLVE or install it)')
    with tempfile.TemporaryDirectory() as tmp:
        fin, fout = os.path.join(tmp, 'in.ms'), os.path.join(tmp, 'out.ms')
        with open(fin, 'w') as fh:
            fh.write(','.join(map(str, gens)) + '\n0\n' + ',\n'.join(lines) + '\n')
        def cap():
            if mem_gb:
                import resource
                lim = int(mem_gb * 2**30); resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
        r = subprocess.run([exe, '-e', str(len(tvars)), '-g', '2', '-t', str(threads), '-f', fin, '-o', fout],
                           capture_output=True, text=True, timeout=timeout, preexec_fn=cap)
        if r.returncode != 0:
            raise RuntimeError(f'msolve rc {r.returncode}: {r.stderr[:300]}')
        out = open(fout).read()
    body = '\n'.join(l for l in out.splitlines() if not l.startswith('#'))
    body = body.strip()
    if body.startswith('[-1]'):                 # empty variety
        return None
    m = re.match(r'^\[(.*)\]\s*:?\s*$', body, re.S)
    if not m:
        raise RuntimeError(f'unexpected msolve output: {body[:200]}')
    polys = [sp.sympify(s.replace('^', '**'), locals={'D': D}) for s in m.group(1).split(',') if s.strip()]
    polys = [p for p in polys if p != 0]
    if not polys:
        raise ValueError('zero elimination ideal (impossible by algebraic Sard: check the input)')
    if any(p.free_symbols - {D} for p in polys):
        raise RuntimeError('msolve elimination basis is not univariate in D')
    R = polys[0]
    for p in polys[1:]:
        R = sp.gcd(R, p)
    return sp.factor_list(R, D)


def critical_value_polynomial_msolve(x0, basis, timeout=None, threads=1, mem_gb=None):
    f, t = det_poly(x0, basis)
    if not t:
        raise ValueError('dim 0: no elimination needed')
    R = eliminate([sp.diff(f, v) for v in t] + [D - f], t, timeout=timeout, threads=threads, mem_gb=mem_gb)
    if R is None:                               # empty variety: no critical point at all
        return sp.factor_list(sp.Integer(1), D), f, t, None
    return R, f, t, None
