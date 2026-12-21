"""Replay the stratum 14 determinant proof in docs/STRATUM14_SIGNS.md."""
import argparse
from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.signs14 import compatible, short_indices

U = (1, 1, 2, 2)
W = (2, 2, -1, -1)


def tests():
    st = json.loads((ROOT / 'data/strata.json').read_text())[14]
    residues = set(map(tuple, st['residues']))
    assert st['p'] == 5 and residues == {tuple(k*x % 5 for x in U) for k in range(5)}
    assert tuple(x % 5 for x in W) in residues
    vectors = [c for c in product(range(-4, 5), repeat=4)
               if c > tuple(-x for x in c) and tuple(x % 5 for x in c) in residues
               and (sum(map(abs, c)) == 7 or sorted(map(abs, c)) == [1, 2, 3, 4])]
    assert len(vectors) == 12
    shell = {U, W, *vectors}
    for a, b, c, d in shell:
        for v in [(b, a, c, d), (a, b, d, c), (-c, -d, a, b)]:
            assert max(v, tuple(-x for x in v)) in shell
    return sorted(vectors, key=lambda x: (sum(map(abs, x)), x))


def representatives():
    # Negative-entry masks with a positive diagonal. Zero entries allow either sign.
    seen = set()
    for masks in product(range(16), repeat=4):
        if any(m & (1 << i) for i, m in enumerate(masks)) or masks in seen:
            continue
        yield masks
        todo = [masks]
        while todo:
            key = todo.pop()
            if key in seen:
                continue
            seen.add(key)
            a, b, c, d = key
            todo.extend([(b, a, c, d), (a, b, d, c)])
            for shift in (0, 2):
                todo.append(tuple(m ^ ((3 << shift) if ((m >> shift) & 3) in (1, 2) else 0)
                                  for m in key))
            # (c,d,-a,-b), negate old H columns, then exchange the blocks.
            todo.append(tuple((m >> 2) | ((m & 3) << 2)
                              for m in (c ^ 3, d ^ 3, a ^ 12, b ^ 12)))


def misses(key):
    a, b, c, d = key
    return (sum((m & 3).bit_count() for m in (a, b)),
            sum((m & 12).bit_count() for m in (c, d)))


def check_orbits(balanced):
    """Cover every positive-diagonal mask by direct row/column permutations."""
    covered = set()
    for key in balanced:
        for swap, r0, r1, c0, c1 in product(range(2), repeat=5):
            image = []
            for i in range(4):
                row = (i ^ (2*swap)) ^ (r0 if i < 2 else r1)
                m = 0
                for j in range(4):
                    col = (j ^ (2*swap)) ^ (c0 if j < 2 else c1)
                    neg = (key[row] >> col) & 1
                    # Pair exchange reverses signs in the two off-diagonal blocks.
                    if swap and (i//2 != j//2):
                        neg ^= 1
                    m |= neg << j
                image.append(m)
            covered.add(tuple(image))
    rows = [[m for m in range(16) if not m & (1 << i)] for i in range(4)]
    assert set(product(*rows)) <= covered


def check_filter():
    # Ignore magnitudes. Orient each column independently to maximize
    # positive entries in its designated block, then try all six partitions.
    cols = [v for v in product((-1, 0, 1), repeat=4) if v > tuple(-x for x in v)]
    def score(v):
        return max(v.count(1), v.count(-1))

    scores = {v: (score(v[:2]), score(v[2:])) for v in cols}
    total = kept = 0
    for C in combinations_with_replacement(cols, 4):
        rows = list(zip(*C))
        if not all(map(any, rows)):
            continue
        total += 1
        a, b = zip(*(scores[v] for v in C))
        expected = any(a[i]+a[j] >= 3 and sum(b)-b[i]-b[j] >= 3
                       for i in range(4) for j in range(i))
        assert compatible(dict(enumerate(rows)), {}) == expected
        kept += expected
    assert (total, kept) == (116336, 41976)
    print('frame sign patterns', total, 'kept', kept, flush=True)

    # A fully positive first block and negative second block force both signs.
    frame = [tuple(5*int(i == j) for j in range(4)) for i in range(4)]
    indices = short_indices([0, 1, 2, 3, 5, 4], frame + [W, U])
    signs = {0: (1, 1, 0, 0), 1: (1, 1, 0, 0),
             2: (0, 0, -1, -1), 3: (0, 0, -1, -1)}
    for u, w in product(product((-1, 1), repeat=4), repeat=2):
        signs.update({4: u, 5: w})
        assert compatible(signs, indices) == (u == (1, 1, -1, -1) and w == (1, 1, 1, 1))


def check_control(binary, data, vectors):
    """L14(13/100) in the two-block orientation, expressed in units of 1/200."""
    from cp4.exact import det, matmul, vecmat
    from cp4.lattice import exact_short_vectors

    rows = [(237, 63, -37, 63), (0, 263, 26, -111),
            (0, 11, 389, 0), (-26, 11, 89, 274)]
    X = [[F(x, 200) for x in row] for row in rows]
    assert all(sum(map(abs, row)) == 2 for row in X)
    basis = [[F(x, 5) for x in U], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    Y = matmul(basis, X)
    assert abs(det(Y)) == F(1390173, 1600000) == abs(det(X))/5
    assert min(n for _, n in exact_short_vectors(Y)) == 2
    for v in [U, W] + vectors:
        assert sum(map(abs, vecmat(v, X))) >= 10
    assert min(vecmat(U, X)) > 0
    assert tuple(x > 0 for x in vecmat(W, X)) == (True, True, False, False)
    masks = [sum(1 << j for j, x in enumerate(row) if x < 0) for row in rows]
    payload = data + '2 1\n' + ' '.join(map(str, masks)) + '\n'
    payload += ' '.join(str(abs(x)) for row in rows for x in row) + '\n'
    result = subprocess.run([binary, '--control'], input=payload, text=True,
                            stdout=subprocess.PIPE, check=True)
    assert 'CONTROL PASS' in result.stdout
    print('L14 control passed at 86 and 87 hundredths', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true', help='only replay the singleton proof')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    check_filter()
    vectors = tests()
    data = str(len(vectors)) + '\n' + ''.join(' '.join(map(str, v))+'\n' for v in vectors)
    single = [(a, b, c, d) for a in range(0, 16, 2) for b in (2, 10)
              for c in range(16) for d in range(c, 16)]
    balanced = list(representatives())
    check_orbits(balanced)
    sparse = [key for key in balanced if sum(misses(key)) >= 3]
    one_block = [key for key in balanced if sorted(misses(key)) == [0, 2]]
    remaining = [key for key in balanced if max(misses(key)) <= 1]
    assert len(remaining) == 264 and sorted(sparse + one_block + remaining) == sorted(balanced)
    assert (len(single), len(balanced), len(sparse), len(one_block)) == (2176, 501, 179, 58)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'signs'
        subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-Wall', '-Wextra',
                        Path(__file__).with_name('stratum14_signs.cpp'), '-o', binary], check=True)

        check_control(binary, data, vectors)
        differential = Path(tmp) / 'check_det'
        subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra',
                        '-fsanitize=undefined', '-fno-sanitize-recover=all',
                        Path(__file__).with_name('check_determinant14.cpp'),
                        '-o', differential], check=True)
        subprocess.run([differential], check=True)

        def run(batch):
            split, masks = batch
            payload = data + f'{split} {len(masks)}\n'
            payload += ''.join(' '.join(map(str, v))+'\n' for v in masks)
            result = subprocess.run([binary], input=payload, stdout=subprocess.PIPE,
                                    text=True, check=True)
            cases, nodes = map(int, result.stdout.split())
            assert cases == len(masks)
            return nodes

        print('singleton cases', len(single), 'nodes', run((1, single)), flush=True)
        if not args.quick:
            with ThreadPoolExecutor(args.jobs) as pool:
                for group in (sparse, one_block, remaining):
                    total = sum(pool.map(run, [(2, [key]) for key in group]))
                    print('balanced cases', len(group), 'nodes', total, flush=True)
    print('STRATUM14 SIGNS PASS' if args.quick else 'STRATUM14 FULL PASS')


if __name__ == '__main__':
    main()
