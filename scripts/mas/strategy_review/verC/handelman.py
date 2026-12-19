"""LP (Handelman / Krivine-Stengle degree 4) bound on a full sign cell of the stratum-15 core case, vs SOS-2.  [Num]
min L(det) s.t. L(g_i g_j g_k g_l) >= 0 over all products of <= 4 irredundant facets g of the cell polytope."""
import os, sys, time, itertools
import numpy as np, scipy.sparse as sp, highspy
os.environ['K'] = '0'; os.environ['SGN'] = '-1'
import signtree as T
from c15 import bb, VSTAR, cell_of, cell_polytope, mom
from sos import multilinear_coeffs
s = -1; M = mom(8, 2); n = 8
sig = cell_of(VSTAR, s); sig = np.where(sig == 0, 1, sig)
A, b = cell_polytope(sig, s); A = np.vstack([A, np.eye(8), -np.eye(8)]); b = np.r_[b, T.hi0, -T.lo0]
# irredundant facets (LP): row i is redundant if max A_i v over the others <= b_i
keep = []
for i in range(len(b)):
    if np.abs(A[i]).max() < 1e-12: continue
    oth = [j for j in range(len(b)) if j != i and (j in keep or j > i)]
    st_, r, _ = bb.lp(-A[i], A[oth], b[oth], np.full(8, -10.), np.full(8, 10.))
    if st_ != 'opt' or -r > b[i] + 1e-9: keep.append(i)
A = A[keep]; b = b[keep]; m = len(b); print('irredundant facets of the cell of v*:', m)
lo, hi = T.bbox(A, b); c = (lo + hi) / 2; W = (hi - lo) / 2
f = multilinear_coeffs(M, lambda U: bb.detX(bb.X_of(c[None] + U * W[None], s)))
b1 = M.basis[1]; b2 = M.basis[2]; idx2 = {int(k): i for i, k in enumerate(b2)}
G1 = np.zeros((m, 9));  G1[:, 0] = b - A @ c; G1[:, 1:] = -(A * W[None]); G1 /= np.abs(G1).max(1)[:, None]
G1 = np.vstack([np.eye(9)[0], G1])                                      # include the constant 1 (products of < 4 factors)
t12 = np.array([[idx2[int(a + c2)] for c2 in b1] for a in b1])          # deg1 x deg1 -> deg2 index
t24 = np.array([[M.idx[int(a + c2)] for c2 in b2] for a in b2])         # deg2 x deg2 -> moment index
pairs = list(itertools.combinations_with_replacement(range(m + 1), 2)); P2 = np.zeros((len(pairs), 45))
for r, (i, j) in enumerate(pairs): np.add.at(P2[r], t12.ravel(), np.outer(G1[i], G1[j]).ravel())
pid = {p: r for r, p in enumerate(pairs)}
quads = list(itertools.combinations_with_replacement(range(m + 1), 4)); print('products of <= 4 facets:', len(quads))
rows = np.zeros((len(quads), M.N)); t = time.time()
for r, q in enumerate(quads): np.add.at(rows[r], t24.ravel(), np.outer(P2[pid[q[:2]]], P2[pid[q[2:]]]).ravel())
rows /= np.abs(rows).max(1)[:, None]
fv = np.zeros(M.N); 
for k, v in f.items(): fv[M.idx[k]] = v
h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('time_limit', 200.0); inf = highspy.kHighsInf
L = highspy.HighsLp(); L.num_col_ = M.N - 1; L.num_row_ = len(quads); L.col_cost_ = fv[1:]; L.col_lower_ = np.full(M.N - 1, -inf); L.col_upper_ = np.full(M.N - 1, inf)
L.row_lower_ = -rows[:, 0]; L.row_upper_ = np.full(len(quads), inf)
S = sp.csr_matrix(rows[:, 1:]); L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise; L.a_matrix_.start_ = S.indptr.astype(np.int32); L.a_matrix_.index_ = S.indices.astype(np.int32); L.a_matrix_.value_ = S.data
h.passModel(L); h.run()
print('Handelman degree-4 LP:', h.getModelStatus(), 'bound', h.getInfo().objective_function_value + fv[0], ' (SOS-2: 5.222400, true 3264/625 = 5.2224; TH 4.86)', f'{time.time()-t:.0f}s')
