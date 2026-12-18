import sys, numpy as np, bb15axis
case, pat, TH = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
P, nc = bb15axis.problem(case, '2', TH, pat)
n, done, bad = P.run(float(sys.argv[4]), minw=float(sys.argv[5]), log=10**9)
print(case, pat, 'TH', TH, 'finished' if done else 'timeout', 'unresolved', len(bad))
if bad:
    lo, hi = bad[0]; c = (lo + hi) / 2; print('centre', np.round(c, 3), 'det', P.det(c[None])[0]); print(np.round(P.X(c), 3))
