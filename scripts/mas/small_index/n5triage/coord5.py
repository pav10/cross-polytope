"""Coordinate sections (COORDINATE_SECTIONS Lemma 1 in dimension 5) on the 22 strata with p <= 4.  Exact.
Forced axis rows need >= 3 pairwise support-disjoint frame rows (then >= 1 axis row; 2 or 3 only in the size
patterns (1,1,k)).  Prints the disjointness graph, the coordinate subgroups Gamma_T of the forced triples, and
the best bound the lemma can give, using D_2 = 2, D_3 = 38/27 (exact optima: the lemma uses lower bounds, so these
are the strongest possible inputs) and D_4 <= D* (so the r = 1 bound is at most 2*D*/16 < T even conditionally)."""
import json, itertools
from fractions import Fraction as F
from common5 import HERE, T
rows = json.load(open(HERE + '/triage5.json'))['rows']
DSTAR = F(80823, 100000)       # upper bound for D* = 0.80822000090...
for r in rows:
    dis = {tuple(x) for x in r['disjoint']}
    tri = [t for t in itertools.combinations(range(5), 3) if all(pq in dis for pq in itertools.combinations(t, 2))]
    if not tri:
        continue
    p = r['p']; G = [tuple(g) for g in r['residues']]
    for t in tri:
        sub = lambda I: sum(1 for g in G if all(g[k] == 0 for k in range(5) if k not in I))
        print(f"stratum {r['id']}: rows {t} pairwise disjoint; |Gamma_T/Z^T| for T = pairs:",
              {pq: sub(pq) for pq in itertools.combinations(t, 2)}, 'triple:', sub(t))
        # r=1: Lambda_T = 2Z (no residue supported on one coordinate), mu = 1:  2 * D_4 * (1/2)^4
        b1 = 2 * DSTAR / 16
        # r=2 (sizes (1,1,k)): Gamma_ij = Z^2 + Z(1/2,1/2) -> Lambda_T = D_2 lattice, det 2, mu = 1: 2 * D_3 * (1/2)^3
        b2 = 2 * F(38, 27) / 8
        # r=3 (sizes (1,1,1)): Gamma_T index 4 -> 2Gamma_T = D_3 (even-sum), det 2; mu >= 3/2 (point (1/2,1/2,1/2)):
        pairs = {pq: sub(pq) for pq in itertools.combinations(t, 2)}
        b3 = 2 * F(2) * (F(1, 2) / 2) ** 2 if set(pairs.values()) == {2} else None   # D_3 case only (stratum 8)
        if b3 is None:
            print('   r=3: Gamma_T is not the D_3 type; not evaluated (the patterns (1,2,2) with one axis row and')
            print('        (1,1,k) with the axis pair on an index-1 pair (bound 0) remain anyway)')
        print(f"   lemma bounds: r=1 <= {b1} ({float(b1):.4f}), r=2 = {b2} ({float(b2):.4f}), r=3 <= {b3}; T = {T} "
              f"({float(T)}): excludes {any(b is not None and b > T for b in (b1, b2, b3))}")
print('strata with a forced triple:', [r['id'] for r in rows if any(all(tuple(pq) in {tuple(x) for x in r['disjoint']}
      for pq in itertools.combinations(t, 2)) for t in itertools.combinations(range(5), 3))])
