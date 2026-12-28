"""[Num] independent corroboration of a local minimum: random perturbations Y + tE (||E||_F = 1), rescaled to
lambda_1 = 2, must never have smaller det.  Usage: python3 perturb_check.py summary.json det_prefix NTRIALS"""
import sys, json
import numpy as np
from sidescent import short, lll

S = json.load(open(sys.argv[1]))['minima']
pref = float(sys.argv[2]); N = int(sys.argv[3])
r = min(S, key=lambda r: abs(r['det'] - pref))
Y = np.array(r['Y']); n = len(Y); d0 = abs(np.linalg.det(Y))
rng = np.random.default_rng(1)
worst = {}
for t in (1e-2, 1e-3, 1e-4, 1e-5):
    w = np.inf
    for _ in range(N):
        E = rng.normal(size=(n, n)); E /= np.linalg.norm(E)
        Yp = lll(Y + t * E)
        Q, Nn = short(Yp, 2.5)
        lam = Nn.min()
        dp = abs(np.linalg.det(Yp)) * (2 / lam) ** n
        w = min(w, (dp - d0) / t)
    worst[t] = w
print('minimum det', d0, 'p', r['p'], 'pairs', r['pairs'])
print('min over trials of (det(normalised perturbation) - det)/t, per t:', worst)
print('all positive:', all(v > 0 for v in worst.values()))
