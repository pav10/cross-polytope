"""Stratum 8 by the certified box B&B.  Gamma_8 = Z^4 + Z(0,0,1/2,1/2) + Z(1/2,1/2,0,0).
Unit shell (0,0,1/2,+-1/2), (1/2,+-1/2,0,0) => supp X1 n supp X2 = 0 and supp X3 n supp X4 = 0 (THEORY_REVIEW §2).
Normalisation: column sign flips make X1, X2 >= 0 (supports in A, B with A u B = [4]); column permutations and the
frame symmetry c1 <-> c2 give A = {0} or {0,1}; rows 3,4 on any ordered partition (A', B') with signs s, and the frame
symmetries c3 -> -c3, c4 -> -c4 fix the sign at min A' and min B' to +.  2 x 14 x 4 = 112 cases, 4 parameters each.
usage: s8.py build|check|cover|all [case_lo case_hi] ; TH = 324/100 (det Lambda > 81/100)."""
import sys, itertools, pickle, time
from fractions import Fraction as Fr
import numpy as np
from genbb import gamma_vectors, build
p, CVF = gamma_vectors(8, Fr(2)); assert p == 4
TH = Fr(324, 100)
def cases():
    out = []
    for A in [(0,), (0, 1)]:
        B = tuple(k for k in range(4) if k not in A)
        for m in (1, 2, 3):
            for A2 in itertools.combinations(range(4), m):
                B2 = tuple(k for k in range(4) if k not in A2)
                free = [k for k in range(4) if k not in (A2[0], B2[0])]
                for sg in itertools.product([1, -1], repeat=2):
                    s = {A2[0]: 1, B2[0]: 1, free[0]: sg[0], free[1]: sg[1]}
                    out.append([(A, (1,) * len(A)), (B, (1,) * len(B)), (A2, tuple(s[k] for k in A2)), (B2, tuple(s[k] for k in B2))])
    return out
CASES = cases()
if __name__ == '__main__':
    mode = sys.argv[1]; lo, hi = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, len(CASES))
    print('stratum 8: vectors', len(CVF), 'cases', len(CASES), flush=True)
    tot = dict(nodes=0, leaves=0, fail=0, cover=0); t0 = time.time(); kinds = {}
    for ci in range(lo, hi):
        P, C = build(CASES[ci], CVF, TH)
        L = C.build(600)
        if L is None: print('CASE', ci, 'UNRESOLVED', CASES[ci], flush=True); tot['fail'] += 1; continue
        bad = [i for i, (l, h, ce) in enumerate(L) if not C.check(l, h, ce)]
        for _, _, ce in L: kinds[ce[0]] = kinds.get(ce[0], 0) + 1
        cov = C.cover(L)
        tot['leaves'] += len(L); tot['fail'] += len(bad); tot['cover'] += bool(cov)
        print('CASE', ci, 'leaves', len(L), 'exact failures', len(bad), 'cover', cov, f'{time.time()-t0:.0f}s', flush=True)
        pickle.dump(L, open(f's8cert/case_{ci}.pkl', 'wb'))
    print('TOTAL', tot, kinds, 'cases', hi - lo, f'{time.time()-t0:.0f}s', flush=True)
