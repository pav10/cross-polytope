"""Independent float look at the n=3 det-3/2 end points: KKT multipliers (LP), face Hessian, and a
random-perturbation test (rescaled to lambda_1 = 2)."""
import json, itertools, numpy as np
from scipy.optimize import linprog
from scipy.linalg import null_space
n = 3
L = [json.loads(l) for l in open('../results/r3_random.jsonl')]
L = [d for d in L if d.get('p') == 1]
def short(Y, R):
    Yi = np.linalg.inv(Y); b = [int(np.floor(R * np.abs(Yi[:, i]).max() + 1e-9)) for i in range(n)]
    G = np.array(np.meshgrid(*[np.arange(-x, x + 1) for x in b], indexing='ij')).reshape(n, -1).T
    G = G[np.abs(G).sum(1) > 0]; N = np.abs(G @ Y).sum(1); return G[N <= R], N[N <= R]
def F(Y):
    Q, N = short(Y, 3.0); return abs(np.linalg.det(Y)) * (2 / N.min()) ** n
rng = np.random.default_rng(5)
for d in L:
    Y = np.array(d['Y']); Q, N = short(Y, 2 + 1e-7)
    C = [q for q in Q if next(x for x in q if x) > 0]; V = np.array(C) @ Y
    B = np.array([np.outer(q, np.sign(v)).ravel() for q, v in zip(C, V)])
    g = (abs(np.linalg.det(Y)) * np.linalg.inv(Y).T).ravel(); m = len(C)
    res = linprog(np.r_[np.zeros(m), -1], A_eq=np.c_[B.T, np.zeros(n * n)], b_eq=g, A_ub=np.c_[-np.eye(m), np.ones(m)],
                  b_ub=np.zeros(m), bounds=[(None, None)] * m + [(None, 1)], method='highs')
    K = null_space(B)
    # Hessian of |det| numerically on the face
    def det_at(x): return abs(np.linalg.det(Y + (K @ x).reshape(n, n)))
    h = 1e-4; k = K.shape[1]; Hf = np.zeros((k, k))
    for a in range(k):
        for b in range(k):
            ea = np.eye(k)[a] * h; eb = np.eye(k)[b] * h
            Hf[a, b] = (det_at(ea + eb) - det_at(ea - eb) - det_at(-ea + eb) + det_at(-ea - eb)) / (4 * h * h)
    worst = {}
    for t in (1e-2, 1e-3, 1e-4):
        worst[t] = min((F(Y + t * (E / np.linalg.norm(E))) - abs(np.linalg.det(Y))) / t for E in rng.normal(size=(300, n, n)))
    print(d['status'], 'det', round(abs(np.linalg.det(Y)), 10), 'pairs', m, 'LP status', res.status,
          'max min-multiplier', None if res.status else round(res.x[-1], 4), 'face Hess eig', np.round(np.linalg.eigvalsh(Hf), 4),
          'min (F-det)/t', {k_: round(v, 4) for k_, v in worst.items()})
