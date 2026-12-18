import sys, time, pickle
from core15_lib import *
step = int(sys.argv[1]); part, nparts = int(sys.argv[2]), int(sys.argv[3])
S = [np.array(c, float)*2/step for c in itertools.product(range(step+1), repeat=4) if sum(c) == step]
X = xgrid(50); pc = np.linspace(0, 2, 51); Pp = np.stack([pc, 2-pc], 1)
res = []; t0 = time.time()
pairs = [(i, j) for i in range(len(S)) for j in range(i, len(S))]
for n, (i, j) in enumerate(pairs[part::nparts]):
    D, ok = evaluate(S[i], S[j], X, Pp)
    if ok.any():
        A = np.where(ok, np.abs(D), np.inf); k = np.unravel_index(A.argmin(), A.shape)
        res.append((A[k]/6, i, j, X[k[0]], Pp[k[1]]))
    if n % 5000 == 0: print(n, len(pairs)//nparts, time.time()-t0, flush=True)
res.sort(key=lambda r: r[0])
pickle.dump((S, res), open(f'grid15_{step}_{part}.pkl', 'wb'))
for r in res[:15]: print(round(r[0], 5), S[r[1]], S[r[2]], r[3], r[4])
