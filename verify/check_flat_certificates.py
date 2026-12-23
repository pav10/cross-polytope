"""Checker for the cofactor certificates of the 9,094 rank-one exclusions (docs/EXACT_B1.md §5b).  [P+C]

EXACT_B1 §5 (paper §8.1, Lemma G-comp) excludes 9,094 kept families by exact ideal computations:
* `empty`: the critical equations g_1, ..., g_m generate the unit ideal;
* `clear`: a nonzero q in Q[D] satisfies q(f_0) in (g_1, ..., g_m), and q has no real root D with
  16 p^3 |D| in [2/3, 808221/10^6] (both signs).

The certificates in results/flat_certificates.jsonl.gz were produced by scripts/flat_certificates.py (Singular).
This checker trusts none of that. For every family it
* rebuilds the equations with the construction of verify/audit_fast_flat.py (Fraction elimination of the affine
  space, the proposed rank-one shears checked exactly to be tangent, of rank one and independent, completion to a
  basis of the tangent space, Leibniz determinant), and compares their digest with the stored one;
* checks the identity sum_i h_i g_i = 1, or = q(f_0), by exact expansion over Q (no Groebner basis);
* for `clear`, counts the real roots of q in both windows exactly (Sturm sequences);
* for a slice whose affine system is inconsistent, checks a rational vector y with y A = 0 and y b != 0.
It also checks that the certified families are exactly the 9,094 exclusions of results/fast_flat.jsonl and
results/exact_budget.json, with the per-stratum counts of the paper.

usage: check_flat_certificates.py [--jobs 4] [--sid S] [--limit N] [--certs results/flat_certificates.jsonl.gz]
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
import gzip
import hashlib
import json
import math
import re
from pathlib import Path
import sys
import time

import flint
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'verify'))
import audit_fast_flat as AF  # noqa: E402
from cp4.exact import solve_affine  # noqa: E402

D = AF.D
CERTS = ROOT / 'results/flat_certificates.jsonl.gz'
# kept families excluded by EXACT_B1 §5 per stratum (paper Table G-counts, column 8.1)
COUNTS = {1: 87, 2: 5255, 3: 324, 4: 2, 5: 2925, 11: 501}


def key(job):
    return (job['sid'], job['index'], job['family'], job['kind'])


def family_equations(job):
    """(gens, scaled generators as Poly over ZZ-scaled QQ, f0, digest) or ('inconsistent', rows, rhs)."""
    if job['kind'] == 'flat':
        eqs, f0, y = AF.flat_family(job['C'], job['p'], job['masks'], job['shears'])
    else:
        out = AF.slice_family(job['C'], job['p'], job['masks'], job['relations'])
        if out is None:
            return None
        eqs, f0, y = out
    gens = list(y)
    ring = gens or [D]
    G = []
    for e in eqs:
        P = sp.Poly(e, *ring, domain='QQ')
        if P.is_zero:
            continue
        den = math.lcm(*[int(c.q) for c in P.coeffs()]) if P.coeffs() else 1
        G.append(P * den)
    F0 = sp.Poly(f0, *ring, domain='QQ')
    text = '\n'.join(str(g.as_expr()) for g in G) + '\n#' + str(F0.as_expr())
    return gens, G, F0, hashlib.sha256(text.encode()).hexdigest()


def slice_rows(job):
    """The affine rows and right-hand side of an inconsistent forced slice (as in AF.slice_family)."""
    A = AF.equations(job['C'], job['masks'])
    S = [AF.signs(m) for m in job['masks']]
    extra = set()
    for centre, terms in job['relations']:
        for i, e in terms:
            for j in range(4):
                if S[i][j] != e * S[centre][j]:
                    extra.add(tuple(job['C'][i][a] if b == j else 0 for a in range(4) for b in range(4)))
    rows = A + [list(e) for e in sorted(extra)]
    return rows, [1] * len(A) + [0] * len(extra)


def parse(s, names, ctx):
    """A polynomial in Singular's short=0 output (terms c*x^a*y^b, rational c) as an fmpq_mpoly."""
    index = {n: i for i, n in enumerate(names)}
    terms = {}
    s = s.replace(' ', '')
    if not s or s == '0':
        return ctx.from_dict({})
    for t in re.findall(r'[+-]?[^+-]+', s):
        sign = -1 if t[0] == '-' else 1
        coeff, exps = Fr(sign), [0] * len(names)
        for f in t.lstrip('+-').split('*'):
            if f[0].isdigit():
                coeff *= Fr(f)
            else:
                v, _, e = f.partition('^')
                exps[index[v]] += int(e) if e else 1
        terms[tuple(exps)] = terms.get(tuple(exps), 0) + coeff
    return ctx.from_dict({k: flint.fmpq(v.numerator, v.denominator) for k, v in terms.items() if v})


def to_flint(P, ctx):
    return ctx.from_dict({m: flint.fmpq(int(c.p), int(c.q)) for m, c in P.terms() if c})


def check(args):
    job, cert = args
    t0 = time.process_time()
    try:
        out = family_equations(job)
        if out is None:
            rows, rhs = slice_rows(job)
            if solve_affine(rows, rhs) is not None or cert.get('kind_cert') != 'inconsistent':
                return key(job), 'slice is consistent or certificate kind wrong'
            y = [Fr(v) for v in cert['y']]
            if len(y) != len(rows):
                return key(job), 'wrong length of y'
            if any(sum(y[i] * rows[i][k] for i in range(len(rows))) for k in range(16)):
                return key(job), 'y A != 0'
            if not sum(a * b for a, b in zip(y, rhs)):
                return key(job), 'y b = 0'
            return key(job), None
        gens, G, F0, digest = out
        if digest != cert['digest']:
            return key(job), 'equation digest differs'
        ring = gens or [D]
        kind = cert['kind_cert']
        if kind == 'constant':
            g = G[cert['i']]
            if not (g.is_ground and not g.is_zero):
                return key(job), 'generator is not a nonzero constant'
            return key(job), None
        if kind == 'value':  # f0 is a number: q = D - f0 and q(f0) = 0 lies in every ideal
            if job['claim'] != 'clear' or not F0.is_ground:
                return key(job), 'value certificate on a nonconstant family'
            q = sp.Poly(D - F0.as_expr(), D, domain='QQ')
            return key(job), None if AF.window_clear(q.as_expr(), job['p']) else 'value in window'
        if kind not in ('unit', 'relation'):
            return key(job), f'unknown certificate {kind}'
        H = cert['h']
        if len(H) != len(G):
            return key(job), 'wrong number of cofactors'
        if not gens:
            return key(job), 'cofactor certificate without variables'
        names = tuple(map(str, gens))
        ctx = flint.fmpq_mpoly_ctx.get(names, 'lex')
        total = ctx.from_dict({})
        for h, g in zip(H, G):
            if h != '0':
                total += parse(h, names, ctx) * to_flint(g, ctx)
        if kind == 'unit':
            target = ctx.from_dict({(0,) * len(names): 1})
        else:
            if job['claim'] != 'clear':
                return key(job), 'relation certificate for an empty claim'
            q = sp.Poly(sp.sympify(cert['q'].replace('^', '**'), locals={'D': D}), D, domain='QQ')
            if q.is_zero or not AF.window_clear(q.as_expr(), job['p']):
                return key(job), 'q is zero or has a root in the window'
            f0 = to_flint(F0, ctx)
            target = ctx.from_dict({})
            for c in q.all_coeffs():  # Horner
                target = target * f0 + flint.fmpq(int(c.p), int(c.q))
        if total != target:
            return key(job), 'identity fails'
        return key(job), None
    except Exception as e:  # every failure is reported, never accepted
        return key(job), f'error {type(e).__name__}: {e}'
    finally:
        pass


def load(path):
    with gzip.open(path, 'rt') as fh:
        return {(r['sid'], r['index'], r['family'], r['kind']): r for r in map(json.loads, fh)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--sid', type=int, action='append')
    ap.add_argument('--limit', type=int)
    ap.add_argument('--every', type=int, default=1, help='check every k-th family of each stratum')
    ap.add_argument('--certs', type=Path, default=CERTS)
    args = ap.parse_args(argv)
    certs = load(args.certs)
    todo = list(AF.jobs(args.sid))
    full = not args.sid and not args.limit and args.every == 1
    if full:
        per = {}
        for j in todo:
            per[j['sid']] = per.get(j['sid'], 0) + 1
        if per != COUNTS or len(todo) != 9094:
            sys.exit(f'FLAT CERTIFICATES: exclusion list {per} does not match the paper {COUNTS}')
        if set(certs) != {key(j) for j in todo}:
            sys.exit('FLAT CERTIFICATES: certified families differ from the exclusion list')
    if args.every > 1:
        seen = {}
        keep = []
        for j in todo:
            n = seen[j['sid']] = seen.get(j['sid'], -1) + 1
            if n % args.every == 0:
                keep.append(j)
        todo = keep
    todo = todo[:args.limit]
    missing = [key(j) for j in todo if key(j) not in certs]
    if missing:
        sys.exit(f'FLAT CERTIFICATES: {len(missing)} families without certificate, e.g. {missing[:3]}')
    print(f'{len(todo)} certificates to check', flush=True)
    bad, t0 = [], time.time()
    with ProcessPoolExecutor(args.jobs) as pool:
        for i, (k, err) in enumerate(pool.map(check, [(j, certs[key(j)]) for j in todo], chunksize=8), 1):
            if err:
                bad.append((k, err))
                print('REJECT', k, err, flush=True)
            if i % 1000 == 0 or i == len(todo):
                print(f'{i}/{len(todo)} {time.time() - t0:.0f}s rejected {len(bad)}', flush=True)
    if bad:
        sys.exit(f'FLAT CERTIFICATES: {len(bad)} of {len(todo)} rejected')
    print(f'FLAT CERTIFICATES PASS {len(todo)}')


if __name__ == '__main__':
    main()
