"""Reproduce PAIR_BOUNDS. Use --quick for orbit checks and negative controls."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.exact import det, matmul
from cp4.lattice import exact_short_vectors


def patterns(sid):
    for p in (1, 2):
        seen = set()
        for a, b in product(range(16), repeat=2):
            if (a, b) in seen:
                continue
            yield p, a, b
            for perm in permutations(range(4)):
                block = set(perm[:p])
                if block != set(range(p)) and block != set(range(p, 4)):
                    continue

                def act(x):
                    return sum(((x >> j) & 1) << i for i, j in enumerate(perm))

                for s in ([0, (1 << p)-1] if sid == 9 else [0]):
                    for u, v in product((0, 15), repeat=2):
                        x, y = act(a) ^ u ^ s, act(b) ^ v ^ s
                        seen.update([(x, y), (y, x)])
        assert len(seen) == 256


def inputs(sid):
    st = json.loads((ROOT / 'data/strata.json').read_text())[sid]
    residues = set(map(tuple, st['residues']))
    assert st['p'] == 4 and len(residues) == 4 and (0, 0, 2, 2) in residues
    assert (2, 2, 0, 2) in residues if sid == 9 else (2, 2, 1, 1) in residues
    for r in residues:
        for s in residues:
            assert tuple((x+y) % 4 for x, y in zip(r, s)) in residues
        a, b, c, d = r
        for image in [(b, a, c, d), (-a, b, c, d), (a, b, d, c), (a, b, -c, d) if sid == 9 else r]:
            assert tuple(x % 4 for x in image) in residues
    tests = [c for c in product(range(-7, 8), repeat=4)
             if 4 < sum(map(abs, c)) <= 10 and (c[0] or c[1])
             and c > tuple(-x for x in c) and tuple(x % 4 for x in c) in residues]
    tests.sort(key=lambda c: (sum(map(abs, c)), c))
    cases = list(patterns(sid))
    assert (len(cases), len(tests)) == {9: (18, 66), 10: (26, 50)}[sid]
    return cases, str(len(tests)) + '\n' + ''.join(' '.join(map(str, c))+'\n' for c in tests)


def control(sid):
    # Frames of covolume 68/81, given in thirds.
    if sid == 9:
        rows = [[-1,-2,0,3], [3,0,2,1], [2,0,-4,0], [0,-4,0,-2]]
        basis = [[4,0,0,0], [0,4,0,0], [0,0,2,2], [2,2,0,2]]
    else:
        rows = [[-3,0,-1,2], [0,0,-4,-2], [0,-4,-2,0], [2,0,0,4]]
        basis = [[4,0,0,0], [0,4,0,0], [2,2,1,1], [0,0,0,4]]
    X = [[F(x, 3) for x in row] for row in rows]
    Y = matmul([[F(x, 4) for x in row] for row in basis], X)
    assert abs(det(Y)) == F(68, 81) and abs(det(X)) == 4*abs(det(Y))
    assert min(n for _, n in exact_short_vectors(Y)) == 2
    cols = sorted(zip(*rows), key=lambda c: not c[2])
    assert all(bool(c[2]) != bool(c[3]) for c in cols)
    return (2, *(sum(1 << j for j, c in enumerate(cols) if c[i]*(c[2]+c[3]) < 0)
                 for i in range(2)))


def run(binary, case, tests, threshold):
    data = ' '.join(map(str, (*case, threshold))) + ' ' + tests
    result = subprocess.run([binary], input=data, capture_output=True, check=True, text=True)
    status, nodes = result.stdout.split()
    if status != ('closed' if threshold == 81 else 'unresolved'):
        raise RuntimeError((case, threshold, status, nodes))
    return int(nodes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'pair_bounds'
        subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-Wall', '-Wextra',
                        Path(__file__).with_name('pair_bounds.cpp'), '-o', binary], check=True)
        jobs = {}
        totals = {9: 0, 10: 0}
        with ThreadPoolExecutor(args.jobs) as pool:
            for sid in totals:
                cases, tests = inputs(sid)
                print(sid, 'patterns', len(cases), flush=True)
                if not args.quick:
                    for case in cases:
                        jobs[pool.submit(run, binary, case, tests, 81)] = sid, case
            for job in as_completed(jobs):
                sid, case = jobs[job]
                totals[sid] += job.result()
                print(sid, case, 'closed', job.result(), flush=True)
        if not args.quick:
            print('nodes', totals)
        for sid in totals:
            print(sid, 'negative control', run(binary, control(sid), inputs(sid)[1], 85), flush=True)
    print('PAIR CONTROLS PASS' if args.quick else 'PAIR BOUNDS PASS')


if __name__ == '__main__':
    main()
