"""[P+C] checker of the exact per-stratum upper bounds in results/minmap.json, from the stored exact bases only
(no floats): for each row with exact_ok, Y = Y_exact (rationals);  cp4.lattice.exact_short_vectors(Y, 2) lists all
q != 0 with ||qY||_1 <= 2;  checks min norm = 2 (admissible), p = max |det| over 5-subsets of minimal vectors >= 5,
that a frame attaining p lies in stratum sid (canonical stratum_of), and det Y = exact_det.
Claim per row: inf{det L : L admissible, a max-det frame of L in stratum sid} <= exact_det.
Usage: python3 check_exact.py [--top K]"""
import sys, os, json, itertools
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', '..', 'src')); sys.path.insert(0, HERE)
from cp4.lattice import exact_short_vectors
from cp4.exact import det as edet
from exactify import int_det
from minmap import stratum_of
R = json.load(open(os.path.join(HERE, 'results/minmap.json')))['rows']
R = [r for r in R if r.get('exact_ok')]
if '--top' in sys.argv:
    R = R[:int(sys.argv[sys.argv.index('--top') + 1])]
ok = 0
for r in R:
    Y = [[F(x) for x in row] for row in r['Y_exact']]
    sv = exact_short_vectors(Y, 2)
    assert min(nv for _, nv in sv) == 2, r['sid']
    Mv = [q for q, nv in sv if nv == 2]
    p = max(abs(int_det(T)) for T in itertools.combinations(Mv, 5))
    assert p >= 5 and p == r['exact_p'], r['sid']
    assert any(stratum_of([list(x) for x in T]) == r['sid'] for T in itertools.combinations(Mv, 5)
               if abs(int_det(T)) == p), r['sid']
    assert abs(edet(Y)) == F(r['exact_det']), r['sid']
    assert abs(edet(Y)) > F(781, 2000)
    ok += 1
print('CHECKED', ok, 'rows: admissible, p>=5, max-det frame in the stratum, exact det as stored (all > 781/2000)')
