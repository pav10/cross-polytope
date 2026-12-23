"""Independent check of the EXACT_B1 §4 filter: symmetry classes, eutaxy and rank (docs/EXACT_B1.md §4a).

`cp4.exact_b1.filter_masks` reduces the certified B1 masks (§3a) to the 11,080 families. Per set this script:

1. Enumerates the 384 signed permutations P of frame coordinates itself. It keeps those with
   Gamma P = Gamma (mod p) and S P = +-S, and computes each contact action c_i P = eps_i c_pi(i) directly.
   Every action used by `reduce_orbits` must be one of these.
2. Recomputes the symmetry classes with the verified actions. Image rows are eps_i * (sign row pi(i)), the column
   signs are normalised by the first row, and the columns are sorted. Representative = first mask of each class
   in search order.
3. Checks every eutaxy exclusion by its integer certificate (proposed by `cp4.exact_b1.eutaxy_certificate`).
   The identity of §4 is rebuilt here from M_i = sigma_i c_i^T: y b > 4 max_i ||R_i||_1 with z <= 0, in Python integers.
4. Computes the affine dimension of {c_i Y sigma_i = 1} with sympy (rank of the system and of the augmented system).

The masks kept after 2-4 must equal `kept` in results/exact_b1.jsonl.
Masks may only be dropped by a verified symmetry, a verified certificate or a verified dimension > 6.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations, product
import json
import os
from pathlib import Path
import sys
import tempfile
import time

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
sys.path.insert(0, str(ROOT / 'scripts'))
from exact_b1 import STRATA, OPEN, build, execute, inputs
from cp4.faces import _frame_order, frame_stabilizer, contact_action


class AuditError(ValueError):
    pass


def sign_row(mask):
    return tuple(-1 if mask >> j & 1 else 1 for j in range(4))


# -- 1. symmetries ------------------------------------------------------------
def verified_actions(C, residues, p):
    """Contact actions of all signed permutations P with Gamma P = Gamma mod p and C P = +-C."""
    R = {tuple(x % p for x in r) for r in residues}
    index = {tuple(c): i for i, c in enumerate(C)}
    out = set()
    for perm in permutations(range(4)):
        for sg in product((1, -1), repeat=4):
            P = [[sg[i] if perm[i] == j else 0 for j in range(4)] for i in range(4)]
            img = lambda v: tuple(sum(v[i] * P[i][j] for i in range(4)) for j in range(4))
            if {tuple(x % p for x in img(r)) for r in R} != R:
                continue
            act = []
            for c in C:
                d = img(c)
                if d in index:
                    act.append((index[d], 1))
                elif tuple(-x for x in d) in index:
                    act.append((index[tuple(-x for x in d)], -1))
                else:
                    break
            else:
                out.add(tuple(act))
    return out


def used_actions(C, residues, p):
    """The actions reduce_orbits uses (contact 0 not negated), in its (index, eps) form."""
    acts = [tuple((i, e) for i, e in contact_action(C, g)) for g in frame_stabilizer(C, residues, p)]
    return [a for a in acts if a[0][1] > 0]


# -- 2. classes ---------------------------------------------------------------
def canonical(masks, actions):
    rows = [sign_row(m) for m in masks]
    best = None
    for act in actions:
        new = [tuple(e * x for x in rows[i]) for i, e in act]
        cols = sorted(tuple(new[k][j] * new[0][j] for k in range(len(new))) for j in range(4))
        key = tuple(cols)
        if best is None or key < best:
            best = key
    return best


# -- 3. eutaxy ----------------------------------------------------------------
def eutaxy_ok(C, masks, y, z):
    """Check y b > 4 max_i ||R_i||_1 (EXACT_B1 §4) from the definitions, in integers."""
    n = len(C)
    y, z = [int(v) for v in y], [int(v) for v in z]
    if len(y) != 32 + n * (n - 1) or len(z) != 4 * n * n or max(z) > 0:
        return False
    s = [sign_row(m) for m in masks]
    yL = [y[4 * a:4 * a + 4] for a in range(4)]
    yR = [y[16 + 4 * a:16 + 4 * a + 4] for a in range(4)]
    worst = 0
    for i in range(n):
        c, sg = C[i], s[i]
        u = y[32 + i * (n - 1):32 + (i + 1) * (n - 1)]
        zi = z[4 * n * i:4 * n * (i + 1)]
        norm = 0
        for a in range(4):
            for b in range(4):
                v = sum(yL[k][b] * sg[k] for k in range(4)) * c[a]            # d/dZ_ab of y_L . (M_i Z_i)
                v += sg[b] * sum(yR[a][d] * c[d] for d in range(4))          # d/dZ_ab of y_R . (Z_i M_i)
                v += sum(u[j - 1] * (C[j][a] * s[j][b] - C[0][a] * s[0][b]) for j in range(1, n))
                v += sum(zi[4 * j + b] * (-s[j][b] * C[j][a]) for j in range(n))  # rows (j, k=b)
                norm += abs(v)
        worst = max(worst, norm)
    yb = sum(yL[a][a] + yR[a][a] for a in range(4))
    return yb > 4 * worst


# -- 4. rank ------------------------------------------------------------------
def affine_dim(C, masks):
    A = sp.Matrix([[c[a] * s[b] for a in range(4) for b in range(4)]
                   for c, s in zip(C, (sign_row(m) for m in masks))])
    r = A.rank()
    if A.row_join(sp.ones(len(C), 1)).rank() != r:
        return None
    return 16 - r


# -- driver -------------------------------------------------------------------
def audit_set(job):
    binary, sid, k, S, archive, timeout = job
    from cp4.exact_b1 import eutaxy_certificate
    import numpy as np
    t0 = time.process_time()
    st = STRATA[sid]
    p = st['p']
    masks, stats = execute(binary, S, p, timeout)
    C = [tuple(S[i]) for i in _frame_order(S, p)]
    mine = verified_actions(C, st['residues'], p)
    used = used_actions(C, st['residues'], p)
    if not set(used) <= mine:
        raise AuditError(f'{sid}/{k}: reduce_orbits uses an unverified action')
    seen, reps = set(), []
    for m in masks:
        key = canonical(m, used)
        if key not in seen:
            seen.add(key)
            reps.append(m)
    Cn = np.array(C, dtype=np.int64)
    counts = dict(masks=len(masks), actions=len(used), orbits=len(reps), eutaxy=0, rank=0, kept=0)
    kept = []
    for m in reps:
        sg = 1 - 2 * ((np.asarray(m, dtype=np.int64)[:, None] >> np.arange(4)) & 1)
        cert = eutaxy_certificate(Cn, sg)
        if cert is not None and eutaxy_ok(C, m, *cert):
            counts['eutaxy'] += 1
            continue
        d = affine_dim(C, m)
        if d is not None and d > 6:
            counts['rank'] += 1
            continue
        kept.append(list(m))
    counts['kept'] = len(kept)
    old = archive[sid, k]
    match = (kept == old['kept'] and counts['orbits'] == old['orbits']
             and counts['eutaxy'] == old['eutaxy'] and counts['rank'] == old['rank'])
    return dict(sid=sid, index=k, **counts, archive_match=match, cpu=round(time.process_time() - t0, 2))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--sid', type=int, action='append')
    ap.add_argument('--only', type=int)
    ap.add_argument('--timeout', type=int, default=1800)
    ap.add_argument('--out', type=Path)
    ap.add_argument('--archive', type=Path, default=ROOT / 'results/exact_b1.jsonl',
                    help='archive to compare with; its (sid, index) pairs are the sets audited')
    ap.add_argument('--paper-skip', action='store_true', help='read the sets of the paper reduction (PAPER_SKIP)')
    args = ap.parse_args()
    archive = {}
    for line in args.archive.read_text().splitlines():
        r = json.loads(line)
        archive[r['sid'], r['index']] = r
    from cp4.contact_reduction import PAPER_SKIP
    sets = inputs(args.sid or OPEN, PAPER_SKIP) if args.paper_skip else inputs(args.sid or OPEN)
    tasks = [(sid, k, S) for sid, k, S in sets
             if (args.only is None or k == args.only) and (sid, k) in archive]
    if args.only is None and not args.sid and {(sid, k) for sid, k, _ in tasks} != set(archive):
        sys.exit('B1 FILTER AUDIT FAILED: the archive does not match the reduced sets')
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_b1'
        build(binary)
        jobs = [(binary, sid, k, S, archive, args.timeout) for sid, k, S in tasks]
        bad, tot = [], {}
        with (args.out or Path(os.devnull)).open('w') as fh, ProcessPoolExecutor(args.jobs) as pool:
            for i, row in enumerate(pool.map(audit_set, jobs), 1):
                print(json.dumps(row, separators=(',', ':')), file=fh, flush=True)
                for key in ('masks', 'orbits', 'eutaxy', 'rank', 'kept'):
                    tot[key] = tot.get(key, 0) + row[key]
                if not row['archive_match']:
                    bad.append(row)
                print(f"{i}/{len(tasks)} stratum {row['sid']} set {row['index']} masks {row['masks']} "
                      f"orbits {row['orbits']} eutaxy {row['eutaxy']} rank {row['rank']} kept {row['kept']} "
                      f"{'ok' if row['archive_match'] else 'DIFFERS'}", flush=True)
    print('total', tot)
    if bad:
        sys.exit(f'B1 FILTER AUDIT FAILED: {len(bad)} sets differ')
    print(f'B1 FILTER AUDIT PASS {len(tasks)}')


if __name__ == '__main__':
    main()
