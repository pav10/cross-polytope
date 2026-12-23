"""Generate cofactor certificates for the 9,094 rank-one exclusions (docs/EXACT_B1.md §5b).

Untrusted producer: Singular (`lift`, `eliminate`) proposes the certificates, and
verify/check_flat_certificates.py checks them by exact expansion. The equations come from the independent
construction of verify/audit_fast_flat.py, through check_flat_certificates.family_equations.

Certificate kinds (field `kind_cert`):
* constant:     generator i is a nonzero constant;
* unit:         cofactors h with sum h_i g_i = 1;
* relation:     q in Q[D] and cofactors h with sum h_i g_i = q(f0); q has no root in the windows;
* value:        f0 is a number outside the windows (q = D - f0, q(f0) = 0);
* inconsistent: the forced slice is empty; y with y A = 0 and y b != 0.

usage: flat_certificates.py [--jobs 4] [--sid S] [--limit N] [--out results/flat_certificates.jsonl]
       (resumes from an existing --out file; when no family is missing, writes the sorted --out.gz that
       verify/check_flat_certificates.py reads; about 4 min on 4 cores, 90 MB uncompressed, 36 MB gzipped)
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import time

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'verify'))
import check_flat_certificates as CK  # noqa: E402
AF = CK.AF
from cp4.exact import nullspace  # noqa: E402

D = CK.D
SINGULAR = shutil.which('Singular')


def sing_str(P):
    return str(P.as_expr()).replace('**', '^').replace(' ', '')


def run_singular(src, timeout):
    r = subprocess.run([SINGULAR, '-q', '--no-warn'], input=src, capture_output=True, text=True, timeout=timeout)
    if '?' in r.stdout or r.returncode:
        raise RuntimeError('Singular: ' + r.stdout[:300])
    return r.stdout


def integral(P):
    den = math.lcm(*[int(c.q) for c in P.coeffs()]) if not P.is_zero else 1
    return P * den, den


def lift(gens, G, T, timeout):
    """Cofactors h with sum h_i G_i = T (T with integer coefficients)."""
    names = ','.join(map(str, gens))
    src = (f'short=0; ring R=0,({names}),dp;\nideal I=' + ','.join(sing_str(g) for g in G) +
           f';\npoly t={sing_str(T)};\nmatrix T=lift(I,t);\nint i;\n'
           'for(i=1;i<=ncols(I);i++){ print("@" + string(T[i,1])); }\nquit;\n')
    out = [l[1:] for l in run_singular(src, timeout).splitlines() if l.startswith('@')]
    if len(out) != len(G):
        raise RuntimeError('lift returned %d cofactors for %d generators' % (len(out), len(G)))
    return out


def eliminate(gens, G, F0, timeout):
    names = ','.join(map(str, gens))
    rel, _ = integral(sp.Poly(D - F0.as_expr(), D, *gens, domain='QQ'))
    src = (f'short=0; ring R=0,(D,{names}),dp;\nideal I=' + ','.join(sing_str(g) for g in G) +
           f',{sing_str(rel)};\nideal J=eliminate(I,' + '*'.join(map(str, gens)) +
           ');\nprint("@" + string(size(J)));\nint i;\nfor(i=1;i<=size(J);i++){ print("@" + string(J[i])); }\nquit;\n')
    out = [l[1:] for l in run_singular(src, timeout).splitlines() if l.startswith('@')]
    if not out or out[0] != '1':
        raise RuntimeError('elimination ideal has %s generators' % (out[:1] or ['?']))
    return sp.Poly(sp.sympify(out[1].replace('^', '**'), locals={'D': D}), D, domain='QQ')


def certify(job, timeout=120):
    t0 = time.process_time()
    row = dict(sid=job['sid'], index=job['index'], family=job['family'], kind=job['kind'], claim=job['claim'])
    try:
        out = CK.family_equations(job)
        if out is None:
            rows, rhs = CK.slice_rows(job)
            # y with y A = 0, y b = 1: a vector of the left null space of [A | b] not orthogonal to (0, ..., 0, 1)
            cols = [list(r) + [b] for r, b in zip(rows, rhs)]
            N = nullspace([[cols[i][k] for i in range(len(cols))] for k in range(16)])
            y = next(v for v in N if sum(a * b for a, b in zip(v, rhs)))
            row.update(kind_cert='inconsistent', y=[str(v) for v in y])
            return row
        gens, G, F0, digest = out
        row['digest'] = digest
        const = [i for i, g in enumerate(G) if g.is_ground]
        if const:
            row.update(kind_cert='constant', i=const[0])
        elif F0.is_ground and job['claim'] == 'clear':
            row.update(kind_cert='value')
        elif job['claim'] == 'empty':
            row.update(kind_cert='unit', h=lift(gens, G, sp.Poly(1, *gens, domain='QQ'), timeout))
        else:
            q = eliminate(gens, G, F0, timeout)
            if q.is_ground:  # the unit ideal
                row.update(kind_cert='unit', h=lift(gens, G, sp.Poly(1, *gens, domain='QQ'), timeout))
            else:
                target = sp.Poly(0, *gens, domain='QQ')
                power = sp.Poly(1, *gens, domain='QQ')
                for c in reversed(q.all_coeffs()):
                    target += power * c
                    power *= F0
                target, den = integral(target)
                q = q * den
                row.update(kind_cert='relation', q=sing_str(q), h=lift(gens, G, target, timeout))
    except Exception as e:
        row.update(kind_cert='missing', error=f'{type(e).__name__}: {e}'[:300])
    row['cpu'] = round(time.process_time() - t0, 3)
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--sid', type=int, action='append')
    ap.add_argument('--limit', type=int)
    ap.add_argument('--out', type=Path, default=ROOT / 'results/flat_certificates.jsonl')
    args = ap.parse_args()
    if not SINGULAR:
        sys.exit('Singular not found (apt-get install singular)')
    done = set()
    if args.out.exists():
        for l in args.out.read_text().splitlines():
            r = json.loads(l)
            if r['kind_cert'] != 'missing':
                done.add((r['sid'], r['index'], r['family'], r['kind']))
    todo = [j for j in AF.jobs(args.sid) if CK.key(j) not in done][:args.limit]
    print(f'{len(done)} done, {len(todo)} to certify', flush=True)
    counts, t0 = {}, time.time()
    with args.out.open('a') as fh, ProcessPoolExecutor(args.jobs) as pool:
        for i, row in enumerate(pool.map(certify, todo, chunksize=4), 1):
            print(json.dumps(row, separators=(',', ':')), file=fh, flush=True)
            counts[row['kind_cert']] = counts.get(row['kind_cert'], 0) + 1
            if row['kind_cert'] == 'missing':
                print('MISSING', row, flush=True)
            if i % 200 == 0 or i == len(todo):
                print(f'{i}/{len(todo)} {time.time() - t0:.0f}s {counts}', flush=True)
    print('done', counts)
    rows = {}
    for l in args.out.read_text().splitlines():
        r = json.loads(l)
        rows[(r['sid'], r['index'], r['family'], r['kind'])] = r
    if not any(r['kind_cert'] == 'missing' for r in rows.values()):
        gz = args.out.with_name(args.out.name + '.gz')
        with gzip.open(gz, 'wt') as fh:
            for k in sorted(rows):
                print(json.dumps(rows[k], separators=(',', ':')), file=fh)
        print(f'wrote {len(rows)} certificates to {gz}')


if __name__ == '__main__':
    main()
