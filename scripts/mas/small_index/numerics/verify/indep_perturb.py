"""[Num] independent perturbation test (own enumeration, no sidescent.py): Y + tE, ||E||_F = 1, rescaled to
lambda_1 = 2; report min (det' - det)/t. Also the float face Hessian (critical cone = face when multipliers > 0)."""
import json, sys, numpy as np
from scipy.linalg import null_space
EX = json.load(open('../results/examples_p_ge5.json'))
n = 5
def lam1(Y, R=2.6):
    Yi = np.linalg.inv(Y); b = [int(np.floor(R * np.abs(Yi[:, i]).max() + 1e-9)) for i in range(n)]
    G = np.array(np.meshgrid(*[np.arange(-x, x + 1) for x in b], indexing='ij')).reshape(n, -1).T
    G = G[np.abs(G).sum(1) > 0]; return np.abs(G @ Y).sum(1).min()
rng = np.random.default_rng(7)
for target in map(float, sys.argv[1:]):
    e = min(EX, key=lambda e: abs(e['det'] - target)); Y = np.array(e['Y']); d0 = abs(np.linalg.det(Y))
    C = np.array(e['contacts']); V = C @ Y
    B = np.array([np.outer(q, np.sign(v)).ravel() for q, v in zip(C, V)]); K = null_space(B)
    def f(x): return abs(np.linalg.det(Y + (K @ x).reshape(n, n)))
    k = K.shape[1]; h = 1e-4; H = np.zeros((k, k))
    for a in range(k):
        for b in range(k):
            ea, eb = np.eye(k)[a] * h, np.eye(k)[b] * h
            H[a, b] = (f(ea + eb) - f(ea - eb) - f(eb - ea) + f(-ea - eb)) / (4 * h * h)
    out = {}
    for t in (1e-2, 1e-3, 1e-4, 1e-5):
        w = np.inf
        for _ in range(200):
            E = rng.normal(size=(n, n)); E /= np.linalg.norm(E); Yp = Y + t * E
            w = min(w, (abs(np.linalg.det(Yp)) * (2 / lam1(Yp)) ** n - d0) / t)
        out[t] = round(w, 4)
    print(f"det={d0:.8f} p={e['p']} facedim={k} face-Hessian eigs={np.round(np.linalg.eigvalsh(H), 4)} min (det'-det)/t={out}", flush=True)
