"""Exact stratum 17 exclusion. See COMMON_FACET §§7-8."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.exact import det, matmul
from cp4.lattice import exact_short_vectors


def inputs():
    st = json.loads((ROOT / 'data/strata.json').read_text())[17]
    residues = set(map(tuple, st['residues']))
    assert st['p'] == 6 and residues == {
        (3*a, 2*b, (3*a+2*b) % 6, (3*a+2*b) % 6)
        for a, b in product(range(2), range(3))}
    tests = [c for c in product(range(-6, 7), repeat=4)
             if 6 < sum(map(abs, c)) <= 12 and c > tuple(-x for x in c)
             and (c[0] or abs(sum(c)) < 6) and tuple(x % 6 for x in c) in residues]
    tests.sort(key=lambda c: (sum(map(abs, c)), c))
    assert len(tests) == 26
    return str(len(tests)) + '\n' + ''.join(' '.join(map(str, c))+'\n' for c in tests)


def control():
    X = [[F(t, 4) for t in row] for row in
         [[8, 0, 0, 0], [2, 6, 0, 0], [1, 0, 6, 1], [3, 0, 0, 5]]]
    basis = [[3, 0, 3, 3], [0, 2, 2, 2], [0, 0, 6, 0], [0, 0, 0, 6]]
    Y = matmul([[F(t, 6) for t in row] for row in basis], X)
    assert abs(det(Y)) == F(15, 16) and abs(det(X)) == 6*abs(det(Y))
    assert min(n for _, n in exact_short_vectors(Y)) == 2
    return ' '.join(str(4*x) for row in X for x in row) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strong', action='store_true', help='prove D > 9/10')
    parser.add_argument('--unlabelled', action='store_true', help='omit all main-entry bounds')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    witness = control()
    tests = inputs()
    labelled = int(not args.unlabelled)
    masks = [0, 2, 4, 6, 12, 14] if labelled else [0, 1, 3]
    target = 90 if args.strong else 81
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'stratum17'
        subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-Wall', '-Wextra',
                        Path(__file__).with_name('stratum17.cpp'), '-o', binary], check=True)

        def run(mask, threshold=target):
            data = f'{mask} {labelled} {threshold} ' + tests
            if threshold == 94:
                data += witness
            output = subprocess.run([binary], input=data, capture_output=True, check=True, text=True)
            status, nodes = output.stdout.split()
            if status != ('unresolved' if threshold == 94 else 'closed'):
                raise RuntimeError((mask, threshold, status, nodes))
            print('mask', mask, 'labelled', labelled, 'threshold', threshold, status, nodes, flush=True)
            return int(nodes)

        with ThreadPoolExecutor(args.jobs) as pool:
            print('nodes', sum(pool.map(run, masks)))
        run(0, 94)
    print('STRATUM17 PASS')


if __name__ == '__main__':
    main()
