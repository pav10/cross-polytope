import numpy as np, itertools, json, sys
sys.path.insert(0, '.')
from strata_n import Sym
B = np.load('best5.npy'); n = 5
Dn = 10 ** 6
Bq = [[int(round(x * Dn * (1 + 4e-5))) for x in row] for row in B]
json.dump({'denominator': Dn, 'numerators': Bq, 'note': 'rows = basis; exact admissible (min l1 >= 2), det 0.40575450973882...'},
          open('hd_best5_exact.json', 'w'))
Bi = np.linalg.inv(B)
bnd = np.floor(2.3 * np.abs(Bi).max(0)).astype(int)
Q = np.array(np.meshgrid(*[np.arange(-b, b + 1) for b in bnd], indexing='ij')).reshape(n, -1).T
Q = Q[np.any(Q != 0, 1)]; N = np.abs(Q @ B).sum(1)
C = Q[np.abs(N - 2) < 1e-6]; C = C[[tuple(c) > tuple(-c) for c in C]]
fr = [idx for idx in itertools.combinations(range(len(C)), n) if abs(round(np.linalg.det(C[list(idx)].astype(float)))) == 4]
print('number of max-det frames', len(fr))
sym = Sym(n); S5 = json.load(open('s5.json'))['strata']
keys = {(s['p'], sym.canon(np.array(s['residues']), s['p'])): i for i, s in enumerate(S5)}
found = set()
for idx in fr:
    X = C[list(idx)].astype(float); Xi = np.linalg.inv(X)
    # Gamma = Lambda X^{-1} in frame coordinates = Z^n Xi (basis coords): generators rows of Xi (times basis)
    G = set()
    for q in itertools.product(range(4), repeat=n):
        c = np.array(q) @ Xi
        r = tuple(int(round(x * 4)) % 4 for x in c)
        G.add(r)
    G = np.array(sorted(G))
    if len(G) != 4: print('bad', len(G)); continue
    found.add(keys[(4, sym.canon(G, 4))])
A = json.load(open('analysis5.json'))
for i in sorted(found):
    print('stratum', i, A[i])
fc = C @ np.linalg.inv(C[list(fr[0])].astype(float))
print('frame-coordinate numerators (x4) of the 23 contacts:'); print((np.round(fc * 4)).astype(int).tolist())
