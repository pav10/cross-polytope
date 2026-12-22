"""Second implementation of the fast partial B2 exclusions (docs/EXACT_B1.md §5, §5a).  [Num]

The 9,094 families that EXACT_B1 §5 excludes are rederived here:
* 8,244 unit ideals and 815 window clears in results/fast_flat.jsonl;
* 35 forced-slice exclusions in results/exact_budget.json.

The construction is independent of cp4.fast_flat:
* the affine space uses Fraction elimination (cp4.exact), with Y normalized so that c Y sigma = 1;
* the determinant is a 24-term Leibniz expansion, in transverse coordinates of our own;
* the algebra is done by msolve (multi-modular F4) instead of sympy's Buchberger.

Only the rank-one tangent directions are taken from cp4.fast_flat.basis, as proposals. Each is checked exactly:
tangent to every contact equation, of rank one, and jointly independent. RANK_ONE Lemma 3 holds for any such set.

Verdicts:
* `empty`: the equations generate the unit ideal.
* `clear`: the elimination ideal (equations, D - det Y) ∩ Q[D] is nonzero. Its generator has no real root with
  16 p^3 |D| in [2/3, 808221/10^6], counted exactly for both signs of D. A unit ideal also clears.

msolve gives no certificate, so this check is [Num]. It supports the exact sympy verdicts and does not replace them.

usage: audit_fast_flat.py [--jobs 4] [--sid S] [--limit N] [--out results/audit_fast_flat.jsonl]
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from itertools import combinations, permutations
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
sys.path.insert(0, str(ROOT / 'scripts'))
from cp4.exact import nullspace, rank, solve_affine
from cp4.faces import _frame_order

STRATA = json.loads((ROOT / 'data/strata.json').read_text())
D = sp.Symbol('D')
MSOLVE = os.environ.get('MSOLVE') or shutil.which('msolve')


class Disagree(Exception):
    pass


# -- linear algebra ---------------------------------------------------------
def signs(mask):
    return [-1 if mask >> j & 1 else 1 for j in range(4)]


def equations(C, masks):
    """Rows of c_i Y sigma_i = 1 in row-major Y."""
    return [[c[a] * s[b] for a in range(4) for b in range(4)] for c, s in
            ((c, signs(m)) for c, m in zip(C, masks))]


def is_rank_one(v):
    M = [v[4 * a:4 * a + 4] for a in range(4)]
    return any(v) and all(M[a][b] * M[c][d] == M[a][d] * M[c][b]
                          for a, c in combinations(range(4), 2) for b, d in combinations(range(4), 2))


def tangent_basis(A, shears):
    """Check the proposed shears, then complete them to a basis of {A h = 0}."""
    N = nullspace(A)
    for h in shears:
        if any(sum(a * x for a, x in zip(row, h)) for row in A):
            raise Disagree('proposed shear not tangent')
        if not is_rank_one(h):
            raise Disagree('proposed shear not rank one')
    if shears and rank(shears) != len(shears):
        raise Disagree('proposed shears dependent')
    basis = [list(map(Fr, h)) for h in shears]
    for v in N:
        if rank(basis + [v]) > len(basis):
            basis.append(v)
    assert len(basis) == len(N)
    return basis


# -- polynomials ------------------------------------------------------------
def det_poly(Y0, dirs, gens):
    """det(Y0 + sum g_i dirs_i) by the Leibniz formula, a sympy Poly over QQ."""
    M = [[sp.Poly(Y0[4 * a + b] + sum(g * d[4 * a + b] for g, d in zip(gens, dirs) if d[4 * a + b]),
                  *gens, domain='QQ') if gens else sp.Rational(Y0[4 * a + b])
          for b in range(4)] for a in range(4)]
    total = 0
    for perm in permutations(range(4)):
        sign = 1
        for i, j in combinations(range(4), 2):
            if perm[i] > perm[j]:
                sign = -sign
        term = M[0][perm[0]] * M[1][perm[1]] * M[2][perm[2]] * M[3][perm[3]]
        total = total + (term if sign > 0 else -term)
    return total


def integer_line(P, gens):
    P = sp.Poly(P, *gens, domain='QQ')
    if P.is_zero:
        return None
    den = math.lcm(*[int(c.q) for c in P.coeffs()])
    return str((P * den).as_expr()).replace('**', '^').replace(' ', '')


def msolve(polys, gens, elim=0, timeout=120):
    """Reduced GB (elim=0) or elimination ideal of the first `elim` gens; list of sympy exprs. [Num]"""
    lines = [l for l in (integer_line(q, gens) for q in polys) if l is not None]
    if not lines:
        return [0]
    with tempfile.TemporaryDirectory() as tmp:
        fin, fout = os.path.join(tmp, 'in.ms'), os.path.join(tmp, 'out.ms')
        with open(fin, 'w') as fh:
            fh.write(','.join(map(str, gens)) + '\n0\n' + ',\n'.join(lines) + '\n')
        cmd = [MSOLVE, '-g', '2', '-t', '1', '-f', fin, '-o', fout] + (['-e', str(elim)] if elim else [])
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if r.returncode:
            raise Disagree(f'msolve rc {r.returncode}')
        body = '\n'.join(l for l in open(fout).read().splitlines() if not l.startswith('#')).strip()
    if not (body.startswith('[') and body.endswith(']:')):
        raise Disagree(f'msolve output {body[:80]}')
    names = {str(g): g for g in gens}
    return [sp.sympify(s.replace('^', '**'), locals=names) for s in body[1:-2].split(',') if s.strip()]


def unit(G):
    return any(g.is_number and g != 0 for g in G)


def window_clear(q, p):
    """q in Q[D] nonzero, no root with 16 p^3 |D| in [2/3, 808221/10^6] (closed, both signs)."""
    lo, hi = sp.Rational(1, 24 * p**3), sp.Rational(808221, 16 * 10**6 * p**3)
    P = sp.Poly(q, D, domain='QQ')
    if P.is_zero:
        return False
    if P.degree() == 0:
        return True
    return P.count_roots(lo, hi) == 0 and P.count_roots(-hi, -lo) == 0


def decide(eqs, f0, ygens, p, claim):
    """Return the independent verdict for the claim 'empty' or 'clear'."""
    eqs = [e for e in eqs if not sp.Poly(e, *ygens or [D]).is_zero]
    if any(sp.Poly(e, *ygens or [D]).is_ground for e in eqs):
        return 'empty'  # a nonzero constant equation
    if eqs and ygens:
        if unit(msolve(eqs, ygens)):
            return 'empty'
    if claim == 'empty':
        return 'not-unit'
    if not ygens:
        return 'clear' if window_clear(D - f0.as_expr() if hasattr(f0, 'as_expr') else D - f0, p) else 'window'
    G = msolve(list(eqs) + [D - f0.as_expr()], list(ygens) + [D], elim=len(ygens))
    if unit(G):
        return 'empty'
    qs = [g for g in G if g != 0]
    if not qs:
        return 'no-relation'
    if len(qs) != 1 or sp.Poly(qs[0], D).free_symbols - {D}:
        raise Disagree(f'unexpected elimination ideal {qs}')
    return 'clear' if window_clear(qs[0], p) else 'window'


# -- the two kinds of family ------------------------------------------------
def flat_family(C, p, masks, shears):
    """EXACT_B1 §5: rank-one shears s, transverse y; f_alpha (alpha != 0) and all y-derivatives vanish."""
    A = equations(C, masks)
    sol = solve_affine(A, [1] * len(A))
    if sol is None:
        raise Disagree('affine system inconsistent')
    Y0, _ = sol
    basis = tangent_basis(A, shears)
    r, k = len(shears), len(basis) - len(shears)
    s = sp.symbols(f's0:{r}') if r else ()
    y = sp.symbols(f'y0:{k}') if k else ()
    gens = list(s) + list(y)
    f = det_poly(Y0, basis, gens)
    if not gens:
        return [], sp.Rational(f), ()
    parts = {}
    for mon, c in sp.Poly(f, *gens).terms():
        parts.setdefault(mon[:r], 0)
        parts[mon[:r]] += c * sp.Mul(*[g**e for g, e in zip(y, mon[r:])])
    f0 = parts.pop((0,) * r, sp.Integer(0))
    eqs = list(parts.values()) + [sp.diff(g, v) for g in [f0, *parts.values()] for v in y]
    return [sp.expand(e) for e in eqs], sp.expand(f0), y


def slice_family(C, p, masks, relations):
    """EXACT_B1 §5, forced zeros: on the slice, the u-coefficient of det(Y(y) + u H) vanishes for every
    H in the original tangent space."""
    A = equations(C, masks)
    S = [signs(m) for m in masks]
    extra = set()
    for centre, terms in relations:
        for i, e in terms:
            for j in range(4):
                if S[i][j] != e * S[centre][j]:  # (c_i Y)_j = 0
                    extra.add(tuple(C[i][a] if b == j else 0 for a in range(4) for b in range(4)))
    if not extra:
        raise Disagree('no forced zero')
    rows = A + [list(e) for e in sorted(extra)]
    sol = solve_affine(rows, [1] * len(A) + [0] * len(extra))
    if sol is None:
        return None
    Y0, L = sol
    y = sp.symbols(f'y0:{len(L)}') if L else ()
    u = sp.Symbol('u')
    eqs = []
    for H in nullspace(A):
        g = det_poly(Y0, list(L) + [H], list(y) + [u])
        eqs.append(sp.expand(sp.Poly(g, *y, u).as_expr().coeff(u, 1)))
    f0 = sp.expand(det_poly(Y0, L, list(y)).as_expr()) if y else sp.Rational(det_poly(Y0, L, []))
    return eqs, f0, y


# -- driver -----------------------------------------------------------------
def jobs(sids=None):
    from cp4.fast_flat import basis as ff_basis, normals, mean_indices
    cover = [json.loads(l) for l in (ROOT / 'results/exact_b1.jsonl').read_text().splitlines()]
    flat = [json.loads(l) for l in (ROOT / 'results/fast_flat.jsonl').read_text().splitlines()]
    budget = json.loads((ROOT / 'results/exact_budget.json').read_text())['strata']
    for c, f in zip(cover, flat, strict=True):
        if (c['sid'], c['index']) != (f['sid'], f['index']):
            raise ValueError('archive order mismatch')
        sid, k = c['sid'], c['index']
        if sids and sid not in sids:
            continue
        p = STRATA[sid]['p']
        S = list(map(tuple, c['S']))
        C = [list(S[i]) for i in _frame_order(S, p)]
        Cn = np.array(C, dtype=np.int64)
        U = normals(Cn)
        B = (U @ Cn.T != 0).astype(np.int64)
        slices = dict(map(tuple, budget[str(sid)]['slices'].get(str(k), [])))
        rel = mean_indices(Cn) if slices else None
        for j, (masks, (d, r, status)) in enumerate(zip(c['kept'], f['results'], strict=True)):
            if status in ('empty', 'clear'):
                from cp4.exact_b1 import sign_rows
                x, t, L, rr = ff_basis(Cn, sign_rows(masks), U, B)
                yield dict(sid=sid, index=k, family=j, kind='flat', claim=status, p=p, C=C, masks=masks,
                           shears=[list(map(int, h)) for h in L[:rr]])
            elif j in slices:
                yield dict(sid=sid, index=k, family=j, kind='slice', claim=slices[j], p=p, C=C, masks=masks,
                           relations=[(int(a), [(int(i), int(e)) for i, e in t]) for a, t in rel])


def audit(job):
    start = time.process_time()
    try:
        if job['kind'] == 'flat':
            eqs, f0, y = flat_family(job['C'], job['p'], job['masks'], job['shears'])
        else:
            out = slice_family(job['C'], job['p'], job['masks'], job['relations'])
            if out is None:
                return dict(job_id(job), verdict='empty', agree=True, cpu=0)
            eqs, f0, y = out
        verdict = decide(eqs, f0, y, job['p'], job['claim'])
    except (Disagree, subprocess.TimeoutExpired) as e:
        verdict = f'error: {e}'
    agree = verdict == job['claim'] or (job['claim'] == 'clear' and verdict == 'empty')
    return dict(job_id(job), verdict=verdict, agree=agree, cpu=round(time.process_time() - start, 3))


def job_id(job):
    return dict(sid=job['sid'], index=job['index'], family=job['family'], kind=job['kind'], claim=job['claim'])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--sid', type=int, action='append')
    ap.add_argument('--limit', type=int)
    ap.add_argument('--out', type=Path)
    args = ap.parse_args()
    if not MSOLVE:
        sys.exit('msolve not found')
    todo = list(jobs(args.sid))[:args.limit]
    print(f'{len(todo)} families to audit', flush=True)
    bad, counts, t0 = [], {}, time.time()
    with (args.out or Path(os.devnull)).open('w') as fh, ProcessPoolExecutor(args.jobs) as pool:
        for i, row in enumerate(pool.map(audit, todo, chunksize=8), 1):
            print(json.dumps(row, separators=(',', ':')), file=fh, flush=True)
            key = (row['kind'], row['claim'], row['verdict'])
            counts[key] = counts.get(key, 0) + 1
            if not row['agree']:
                bad.append(row)
                print('DISAGREE', row, flush=True)
            if i % 500 == 0 or i == len(todo):
                print(f'{i}/{len(todo)} {time.time() - t0:.0f}s disagreements {len(bad)}', flush=True)
    for key in sorted(counts):
        print(*key, counts[key])
    if bad:
        sys.exit(f'FAST FLAT AUDIT: {len(bad)} disagreements of {len(todo)}')
    print(f'FAST FLAT AUDIT PASS {len(todo)}')


if __name__ == '__main__':
    main()
