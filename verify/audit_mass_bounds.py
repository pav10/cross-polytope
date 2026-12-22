"""Second implementation of the mass-bound exclusions of strata 9, 10, 14 and 17.

The engine is the Rust program in verify/mass_bounds_rs (written from PAIR_BOUNDS §§2-3,
STRATUM14_SIGNS §5 and COMMON_FACET §8). This driver derives every input from the documents and
data/strata.json without importing the original drivers:

* the necessary test vectors (each checked to be a nonzero numerator of Γ, norm in range);
* the sign cases, as orbit representatives of the stated symmetry groups, with a full coverage
  check of all masks;
* the initial bounds, from exact fractions rounded down;
* the negative controls (known admissible frames, verified by exact short-vector enumeration).

Every case must close; node counts are compared with the archived logs of the C++ replay.
Usage: python3 verify/audit_mass_bounds.py [--only 9,10,14,17] [--jobs 4] [--out F] [--quick]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as F
from itertools import permutations, product
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.exact import det, matmul, vecmat  # noqa: E402
from cp4.lattice import exact_short_vectors  # noqa: E402

N = 1 << 23
CRATE = ROOT / 'verify' / 'mass_bounds_rs'
STRATA = json.loads((ROOT / 'data/strata.json').read_text())


def build(fault=False):
    target = CRATE / ('target-fault' if fault else 'target')
    cmd = ['cargo', 'build', '--release', '--quiet', '--target-dir', str(target)]
    if fault:
        cmd += ['--features', 'fault']
    subprocess.run(cmd, cwd=CRATE, check=True)
    return target / 'release' / 'mass_bounds_rs'


def floor_mass(x):
    """Lower bound on N*x for a rational x, rounded down."""
    return math.floor(F(x) * N)


def in_gamma(c, sid):
    p = STRATA[sid]['p']
    return [x % p for x in c] in STRATA[sid]['residues']


def canonical_sign(c):
    return tuple(c) > tuple(-x for x in c)


def payload(index, max_norm, threshold, affine, neg, support, tests, bounds):
    lines = [f'{index} {max_norm} {threshold} {int(affine)}',
             ' '.join(map(str, neg)), ' '.join(map(str, support)), str(len(tests))]
    lines += [' '.join(map(str, (*c, sigma))) for c, sigma in tests]
    lines.append(str(len(bounds)))
    lines += [f'{k} {v}' for k, v in sorted(bounds.items())]
    return '\n'.join(lines) + '\n'


def run(binary, data):
    out = subprocess.run([binary], input=data, capture_output=True, text=True, check=True).stdout
    status, nodes = out.split()
    return status, int(nodes)


# ---------------------------------------------------------------- strata 9 and 10 (PAIR_BOUNDS)

def pair_tests(sid):
    res = STRATA[sid]['residues']
    assert STRATA[sid]['p'] == 4 and [0, 0, 2, 2] in res
    tests = [c for c in product(range(-7, 8), repeat=4)
             if 4 < sum(map(abs, c)) <= 10 and (c[0] or c[1]) and canonical_sign(c)
             and in_gamma(c, sid)]
    tests.sort(key=lambda c: (sum(map(abs, c)), c))
    assert len(tests) == {9: 66, 10: 50}[sid]
    return tests


def pair_cases(sid):
    """Orbit representatives of (split, a, b) under PAIR_BOUNDS §1 (union-find over all 2*256)."""
    reps = []
    for split in (1, 2):
        block = (1 << split) - 1
        blocks = [list(range(split)), list(range(split, 4))]
        perms = []
        for p1 in permutations(blocks[0]):
            for p2 in permutations(blocks[1]):
                perms.append(list(p1) + list(p2))
        if split == 2:   # exchange of the equal blocks (with rows 3,4 exchanged)
            perms += [[q[2], q[3], q[0], q[1]] for q in perms]

        def col(m, perm):
            return sum(((m >> perm[i]) & 1) << i for i in range(4))

        def moves(a, b):
            for perm in perms:
                yield col(a, perm), col(b, perm)
            yield b, a                      # swap rows 1 and 2
            yield a ^ 15, b                 # negate row 1
            yield a, b ^ 15                 # negate row 2
            if sid == 9:                    # flip block 1 and negate row 3
                yield a ^ block, b ^ block

        seen = set()
        for a, b in product(range(16), repeat=2):
            if (a, b) in seen:
                continue
            reps.append((split, a, b))
            todo = [(a, b)]
            while todo:
                x = todo.pop()
                if x in seen:
                    continue
                seen.add(x)
                todo.extend(moves(*x))
        assert len(seen) == 256
    assert len(reps) == {9: 18, 10: 26}[sid]
    return reps


def pair_payload(sid, case, threshold):
    split, a, b = case
    part = (1 << split) - 1
    tests = [(c, -1) for c in pair_tests(sid)]
    return payload(4, 10, threshold, False, [a, b, 0, 0], [15, 15, part, 15 - part], tests, {})


def pair_control(sid):
    """A frame of D = 68/81 (PAIR_BOUNDS §3): its sign pattern must stay open at 85/100."""
    if sid == 9:
        rows = [[-1, -2, 0, 3], [3, 0, 2, 1], [2, 0, -4, 0], [0, -4, 0, -2]]
        basis = [[4, 0, 0, 0], [0, 4, 0, 0], [0, 0, 2, 2], [2, 2, 0, 2]]
    else:
        rows = [[-3, 0, -1, 2], [0, 0, -4, -2], [0, -4, -2, 0], [2, 0, 0, 4]]
        basis = [[4, 0, 0, 0], [0, 4, 0, 0], [2, 2, 1, 1], [0, 0, 0, 4]]
    X = [[F(x, 3) for x in r] for r in rows]
    G = [[F(x, 4) for x in r] for r in basis]
    assert all(in_gamma([4 * x for x in g], sid) for g in G)
    Y = matmul(G, X)
    assert abs(det(Y)) == F(68, 81)
    assert min(n for _, n in exact_short_vectors(Y)) == 2
    # Columns ordered so that rows 3, 4 have disjoint supports on blocks of sizes 2, 2;
    # orient each column so that X3 + X4 is nonnegative.
    cols = sorted(zip(*rows), key=lambda c: not c[2])
    assert all(bool(c[2]) != bool(c[3]) for c in cols)
    masks = [sum(1 << j for j, c in enumerate(cols) if c[i] * (c[2] + c[3]) < 0) for i in range(2)]
    return (2, *masks)


# ----------------------------------------------------------------- stratum 14 (STRATUM14_SIGNS)

U14, W14 = (1, 1, 2, 2), (2, 2, -1, -1)


def tests14():
    assert STRATA[14]['p'] == 5 and in_gamma(U14, 14) and in_gamma(W14, 14)
    vec = [c for c in product(range(-4, 5), repeat=4) if canonical_sign(c) and in_gamma(c, 14)
           and (sum(map(abs, c)) == 7 or sorted(map(abs, c)) == [1, 2, 3, 4])]
    vec.sort(key=lambda c: (sum(map(abs, c)), c))
    assert len(vec) == 12
    return vec


def payload14(masks, split, threshold=81, bounds=None):
    # The two prescribed functionals: all plus on u; on w plus exactly on H.
    H = {1: 0b0001, 2: 0b0011}[split]
    tests = [(U14, 0), (W14, 15 ^ H)] + [(c, -1) for c in tests14()]
    if bounds is None:
        bounds = {}
        if split == 1:
            bounds = {1: floor_mass(F(11, 6) / 2), 16 + 1: floor_mass(F(1, 2) / 2),
                      16 + 14: floor_mass(1 - F(2, 3) / 2)}
    return payload(5, 12, threshold, True, list(masks), [15] * 4, tests, bounds)


def singleton14():
    # H = {0}; row a nonnegative on 0 (bits 1..3 free), row b: col 0 positive and two of its
    # K entries ordered negative then positive (bits 1, 2 fixed as 1, 0; bit 3 free);
    # the masks of c, d up to their exchange.
    cases = [(a, b, c, d) for a in range(0, 16, 2) for b in (0b0010, 0b1010)
             for c in range(16) for d in range(c, 16)]
    assert len(cases) == 2176
    return cases


def balanced14():
    def colswap(m, shift):
        two = (m >> shift) & 3
        return m ^ (3 << shift) if two in (1, 2) else m

    def exchange(key):
        a, b, c, d = key
        rows = (c, d, a ^ 15, b ^ 15)                     # (c, d, -a, -b)
        rows = tuple(r ^ 0b0011 for r in rows)            # negate the old H columns
        return tuple(((r >> 2) | ((r & 3) << 2)) for r in rows)   # exchange the blocks

    def moves(key):
        a, b, c, d = key
        yield (b, a, c, d)
        yield (a, b, d, c)
        yield tuple(colswap(m, 0) for m in key)
        yield tuple(colswap(m, 2) for m in key)
        yield exchange(key)

    reps, seen = [], set()
    for key in product(range(16), repeat=4):
        if any(key[i] >> i & 1 for i in range(4)) or key in seen:
            continue
        reps.append(key)
        todo = [key]
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            todo.extend(moves(x))
    # Coverage: every positive-diagonal mask is in some orbit (here: in `seen`).
    assert all(k in seen for k in product(range(16), repeat=4)
               if not any(k[i] >> i & 1 for i in range(4)))
    assert len(reps) == 501
    return reps


def misses14(key):
    a, b, c, d = key
    return (bin(a & 3).count('1') + bin(b & 3).count('1'),
            bin(c & 12).count('1') + bin(d & 12).count('1'))


def control14():
    rows = [(237, 63, -37, 63), (0, 263, 26, -111), (0, 11, 389, 0), (-26, 11, 89, 274)]
    X = [[F(x, 200) for x in r] for r in rows]
    assert all(sum(map(abs, r)) == 2 for r in X)
    G = [[F(x, 5) for x in U14], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    Y = matmul(G, X)
    assert abs(det(Y)) == F(1390173, 1600000)
    assert min(n for _, n in exact_short_vectors(Y)) == 2
    for v in [U14, W14] + tests14():
        assert sum(map(abs, vecmat(v, X))) >= 10
    assert min(vecmat(U14, X)) > 0
    assert [x > 0 for x in vecmat(W14, X)] == [True, True, False, False]
    masks = [sum(1 << j for j, x in enumerate(r) if x < 0) for r in rows]
    bounds = {}
    for i, r in enumerate(rows):
        for j, x in enumerate(r):
            k = 16 * i + (1 << j)
            bounds[k] = abs(x) * N // 400
            bounds[k ^ 15] = (400 - abs(x)) * N // 400
    return masks, bounds


# ------------------------------------------------------------------ stratum 17 (COMMON_FACET §8)

def tests17():
    assert STRATA[17]['p'] == 6
    t = [c for c in product(range(-6, 7), repeat=4) if 6 < sum(map(abs, c)) <= 12
         and canonical_sign(c) and (c[0] or abs(sum(c)) < 6) and in_gamma(c, 17)]
    t.sort(key=lambda c: (sum(map(abs, c)), c))
    assert len(t) == 26
    return t


def masks17(labelled):
    if not labelled:
        return [0, 1, 3]   # zero, one or two negative entries of row 1, up to column permutations
    # Negative positions among i, j, k (bits 1, 2, 3) up to the exchange j <-> k.
    reps, seen = [], set()
    for m in range(0, 16, 2):
        if m in seen:
            continue
        reps.append(m)
        seen |= {m, (m & 0b0011) | ((m >> 1) & 0b0100) | ((m << 1) & 0b1000)}
    assert reps == [0, 2, 4, 6, 12, 14]
    return reps


def payload17(mask, labelled, threshold, witness=None):
    bounds = {}
    if labelled:   # COMMON_FACET §7: diagonal lower bounds 1, 3/2, 3/4, 3/4 on |X|
        bounds = {1: floor_mass(F(1, 2)), 16 + 2: floor_mass(F(3, 4)),
                  32 + 4: floor_mass(F(3, 8)), 48 + 8: floor_mass(F(3, 8))}
    if witness is not None:
        for k, v in witness.items():
            bounds[k] = max(bounds.get(k, 0), v)
    tests = [(c, -1) for c in tests17()]
    return payload(6, 12, threshold, False, [mask, 0, 0, 0], [15] * 4, tests, bounds)


def witness17():
    X = [[F(t, 4) for t in r] for r in [[8, 0, 0, 0], [2, 6, 0, 0], [1, 0, 6, 1], [3, 0, 0, 5]]]
    G = [[F(t, 6) for t in r] for r in [[3, 0, 3, 3], [0, 2, 2, 2], [0, 0, 6, 0], [0, 0, 0, 6]]]
    Y = matmul(G, X)
    assert abs(det(Y)) == F(15, 16)
    assert min(n for _, n in exact_short_vectors(Y)) == 2
    return {16 * i + (1 << j): floor_mass(X[i][j] / 2) for i in range(4) for j in range(4)}


# --------------------------------------------------------------------------- archive and driver

def archived():
    arch = {}
    for line in (ROOT / 'results/pair_bounds.log').read_text().splitlines():
        m = re.match(r'(9|10) \((\d), (\d+), (\d+)\) closed (\d+)', line)
        if m:
            sid, s, a, b, n = map(int, m.groups())
            arch[('pair', sid, (s, a, b))] = n
    for name, lab in (('stratum17.log', 1), ('stratum17_unlabelled.log', 0),
                      ('stratum17_strong.log', 1)):
        for line in (ROOT / 'results' / name).read_text().splitlines():
            m = re.match(r'mask (\d+) labelled (\d) threshold (\d+) closed (\d+)', line)
            if m:
                mask, labelled, thr, n = map(int, m.groups())
                arch[('s17', mask, labelled, thr)] = n
    groups = {}
    for line in (ROOT / 'results/stratum14_signs.log').read_text().splitlines():
        m = re.match(r'(singleton|balanced) cases (\d+) nodes (\d+)', line)
        if m:
            groups[(m.group(1), int(m.group(2)))] = int(m.group(3))
    return arch, groups


def jobs(only):
    out = []
    if 9 in only or 10 in only:
        for sid in (9, 10):
            if sid in only:
                for case in pair_cases(sid):
                    out.append((('pair', sid, case), pair_payload(sid, case, 81)))
    if 17 in only:
        for lab, thr in ((1, 81), (0, 81), (1, 90)):
            for m in masks17(lab):
                out.append((('s17', m, lab, thr), payload17(m, lab, thr)))
    if 14 in only:
        for key in singleton14():
            out.append((('s14', 'singleton', key), payload14(key, 1)))
        for key in balanced14():
            out.append((('s14', 'balanced', key), payload14(key, 2)))
    return out


def controls(binary):
    """Known admissible frames must stay unresolved where the documents say."""
    for sid in (9, 10):
        status, _ = run(binary, pair_payload(sid, pair_control(sid), 85))
        assert status == 'unresolved', (sid, status)
    status, _ = run(binary, payload17(0, 1, 94, witness17()))
    assert status == 'unresolved'
    masks, bounds = control14()
    assert run(binary, payload14(masks, 2, 86, bounds))[0] == 'closed'
    assert run(binary, payload14(masks, 2, 87, bounds))[0] == 'unresolved'
    print('controls: 9, 10 open at 85; 17 open at 94; L14 closed at 86, open at 87', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--only', default='9,10,14,17')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--out', default=str(ROOT / 'results/audit_mass_bounds.jsonl'))
    ap.add_argument('--quick', action='store_true', help='inputs and controls only')
    args = ap.parse_args()
    only = {int(x) for x in args.only.split(',')}
    binary = build()
    controls(binary)
    todo = jobs(only)
    print('cases', len(todo), flush=True)
    if args.quick:
        print('MASS BOUNDS AUDIT INPUTS PASS')
        return
    out = Path(args.out)
    done = {}
    if out.exists():
        for line in out.read_text().splitlines():
            row = json.loads(line)
            done[json.dumps(row['key'])] = row
    arch, groups = archived()
    t0, finished = time.time(), 0
    with out.open('a') as fh, ThreadPoolExecutor(args.jobs) as pool:
        fut = {}
        for key, data in todo:
            if json.dumps(key) in done:
                continue
            fut[pool.submit(run, binary, data)] = key
        for f in as_completed(fut):
            key = fut[f]
            status, nodes = f.result()
            row = {'key': json.loads(json.dumps(key)), 'status': status, 'nodes': nodes}
            fh.write(json.dumps(row) + '\n')
            fh.flush()
            done[json.dumps(row['key'])] = row
            finished += 1
            if status != 'closed':
                print('UNRESOLVED', key, flush=True)
            if finished % 50 == 0 or len(fut) < 50:
                print(f'heartbeat {finished}/{len(fut)} {time.time() - t0:.0f}s', flush=True)
    rows = [done[json.dumps(k)] for k, _ in todo]
    bad = [r for r in rows if r['status'] != 'closed']
    totals, diffs = {}, []
    for r in rows:
        k = r['key']
        group = (k[0], k[1]) if k[0] != 's17' else ('s17', k[2], k[3])
        if k[0] == 's14':
            if k[1] == 'balanced':
                s, t = misses14(tuple(k[2]))
                g = 'sparse' if s + t >= 3 else 'one_block' if sorted((s, t)) == [0, 2] else 'remaining'
                group = ('s14', g)
        totals[group] = totals.get(group, 0) + r['nodes']
        ref = (arch.get(('pair', k[1], tuple(k[2]))) if k[0] == 'pair'
               else arch.get(tuple(k)) if k[0] == 's17' else None)
        if ref is not None and ref != r['nodes']:
            diffs.append((k, r['nodes'], ref))
    ref14 = {('s14', 'singleton'): groups.get(('singleton', 2176)),
             ('s14', 'sparse'): groups.get(('balanced', 179)),
             ('s14', 'one_block'): groups.get(('balanced', 58)),
             ('s14', 'remaining'): groups.get(('balanced', 264))}
    for g, n in sorted(totals.items(), key=str):
        ref = ref14.get(g)
        print('total', g, n, '' if ref is None else f'(archive {ref})', flush=True)
        if ref is not None and ref != n:
            diffs.append((g, n, ref))
    print('node-count differences from the archive:', len(diffs), diffs[:10], flush=True)
    if bad:
        print('MASS BOUNDS AUDIT FAIL', len(bad))
        sys.exit(1)
    print('MASS BOUNDS AUDIT PASS', len(rows), 'cases closed',
          'identical node counts' if not diffs else 'with node-count differences')


if __name__ == '__main__':
    main()
