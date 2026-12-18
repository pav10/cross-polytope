import numpy as np, itertools, sys
from fractions import Fraction as F
from math import lcm
B = np.load(sys.argv[1]); n = B.shape[0]
# contacts of the float optimum
Bi = np.linalg.inv(B)
bnd = np.floor(2.3 * np.abs(Bi).max(0)).astype(int)
Q = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
Q = Q[np.any(Q != 0, 1)]; N = np.abs(Q @ B).sum(1)
C = Q[np.abs(N - 2) < 1e-6]; C = C[[tuple(c) > tuple(-c) for c in C]]
print('float det', abs(np.linalg.det(B)), 'min', N.min(), 'contacts (pairs)', len(C))
# max-det frame among contacts
best = 0; bestQ = None
for idx in itertools.combinations(range(len(C)), n):
    d = abs(round(np.linalg.det(C[list(idx)].astype(float))))
    if d > best: best, bestQ = d, idx
print('max |det| of n contacts in basis coords = index p =', best)
# frame coordinates of contacts
X = C[list(bestQ)]; Xi = np.linalg.inv(X.astype(float))
fc = C @ Xi
print('frame coords * p (integers?)', np.allclose(fc * best, np.round(fc * best)), 'max |c_i|', np.abs(fc).max().round(6))
# exact rational upper bound: rationalize, scale up slightly, verify admissibility exactly
Dn = 10 ** 6
R = [[F(round(x * Dn * (1 + 2e-6))), ] for row in B for x in row]
Bq = np.array([[int(round(x * Dn * (1 + 4e-5))) for x in row] for row in B], dtype=object)
import sympy
M = sympy.Matrix(Bq.tolist()); detq = abs(M.det()) / sympy.Integer(Dn) ** n
Minv = M.inv()  # rational
bndq = [int(sympy.floor(2 * Dn * max(abs(Minv[k, i]) for k in range(n)))) for i in range(n)]
print('exact coefficient bounds', bndq)
Qa = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bndq], indexing='ij')).reshape(n, -1).T
Qa = Qa[np.any(Qa != 0, 1)]
Bint = np.array(Bq.tolist(), dtype=np.int64)
V = Qa @ Bint; Nn = np.abs(V).sum(1)
print('exact: #vectors with ||v||_1 < 2:', int((Nn < 2 * Dn).sum()), ' min norm*Dn', Nn.min(), ' det =', detq, float(detq))
