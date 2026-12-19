import os, pickle, numpy as np
os.environ['K'] = '0'
import signtree as T
from c15 import bb, sos_bound
s = T.s
SAVE = pickle.load(open('probes_-1_0.pkl', 'rb'))
path, w, sg, vals = SAVE[1]
sig, U = path[-1]
A, b = T.poly(sig, U); lo, hi = T.bbox(A, b)
print('bbox lo', np.round(lo, 4)); print('bbox hi', np.round(hi, 4)); print('sig', sig.astype(int).tolist())
rng = np.random.default_rng(0); pts = []
for i in range(400):
    c = rng.normal(size=8); st, fun, y = bb.lp(c, A, b, T.lo0, T.hi0); pts.append(np.array(bb._h.getSolution().col_value))
pts = np.array(pts); V = np.unique(np.round(pts, 9), axis=0); print('distinct vertices found', len(V))
# random convex combinations
W = rng.dirichlet(np.ones(len(V)) * 0.3, size=20000); P = W @ V
D = bb.detX(bb.X_of(np.vstack([V, P]), s)); print('det range over sampled points of the cell:', D.min(), D.max())
nr = np.abs(np.einsum('ci,nik->nck', bb.CV, bb.X_of(np.vstack([V, P]), s))).sum(2); print('min norm over samples', nr.min())
i = np.argmin(np.abs(D)); print('argmin |det| point', np.round(np.vstack([V, P])[i], 4), D[i])
