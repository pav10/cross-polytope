"""Exact rational strict local minimum with max-det index p = 7 in n = 5 (a vertex: contact rank 25 = n^2).
Reconstructs Y exactly from the stored contact set and sign pattern (the face equations have a unique solution),
then re-runs certify.py (exact: admissibility by cp4.lattice.exact_short_vectors, positive multipliers, p).
Writes results/vertex_p7.json.  Usage: python3 vertex_example.py"""
import sys, os, json
import numpy as np
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', '..', '..', '..', 'src'))
from cp4.exact import solve_affine, det
from cp4.lattice import exact_min_and_minimal
from certify import certify_line
S = json.load(open(os.path.join(HERE, 'results/sum5.json')))['minima']
r = [r for r in S if r['facedim'] == 0 and r['p'] == 7][0]
n = 5; C = r['contacts']; Yf = np.array(r['Y'])
Sg = np.sign(np.array(C) @ Yf).astype(int)
rows = [[int(C[k][a] * Sg[k][j]) for a in range(n) for j in range(n)] for k in range(len(C))]
y0, K = solve_affine(rows, [2] * len(C))
assert not K
Y = [[y0[i * n + j] for j in range(n)] for i in range(n)]
lam1, mins = exact_min_and_minimal(Y)
print('lambda_1 =', lam1, ' minimal pairs:', len(mins), ' det =', abs(det(Y)), float(abs(det(Y))))
c = certify_line({'n': n, 'contacts': C, 'Y': Yf.tolist()})
print(c)
den = 1
for row in Y:
    for x in row: den = den * x.denominator // __import__("math").gcd(den, x.denominator)
print('common denominator', den)
print('den*Y =', [[int(x * den) for x in row] for row in Y])
json.dump({'Y_num_den': [[int(x * den) for x in row] for row in Y], 'den': den, 'det': str(abs(det(Y))),
           'contacts': C, 'cert': c}, open(os.path.join(HERE, 'results/vertex_p7.json'), 'w'))
