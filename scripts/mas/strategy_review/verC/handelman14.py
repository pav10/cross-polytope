"""Degree-4 Handelman LP bound on L14's full sign cell (stratum 14, 12 parameters, 14 vectors).  [Num]
Known: SOS-2 gives 4.344290 (= 5 * 0.868858, the conjectured 14.R minimum, attained at an irrational point inside a 1-dim face)."""
import sys, time, itertools
import numpy as np, scipy.sparse as sp, highspy
import g14
from g14 import bb, Lc, l0, VST, poly, C, nv, det, lo0, hi0
from sos import Mom, multilinear_coeffs
M = Mom(nv, 2); n = nv
Lv = np.round(np.einsum('ckv,v->ck', Lc, VST) + l0, 12); sig = np.sign(Lv); sig = np.where(sig == 0, 1, sig)
A, b = poly(sig, np.zeros((C, 4))); A = np.vstack([A, np.eye(n), -np.eye(n)]); b = np.r_[b, hi0, -lo0]
keep = []
for i in range(len(b)):
    if np.abs(A[i]).max() < 1e-12: continue
    oth = [j for j in range(len(b)) if j != i and (j in keep or j > i)]
    st_, r, _ = bb.lp(-A[i], A[oth], b[oth], np.full(n, -10.), np.full(n, 10.))
    if st_ != 'opt' or -r > b[i] + 1e-9: keep.append(i)
A = A[keep]; b = b[keep]; m = len(b); print('irredundant facets of the cell of L14:', m, flush=True)
lo, hi = g14.bbox(A, b); c = (lo + hi) / 2; W = (hi - lo) / 2
sgd = 1 if det(VST[None])[0] > 0 else -1
f = multilinear_coeffs(M, lambda U: sgd * det(c[None] + U * W[None]))
b1 = M.basis[1]; b2 = M.basis[2]; idx2 = {int(k): i for i, k in enumerate(b2)}; n1 = len(b1); n2 = len(b2)
G1 = np.zeros((m, n1)); G1[:, 0] = b - A @ c; G1[:, 1:] = -(A * W[None]); G1 /= np.abs(G1).max(1)[:, None]
G1 = np.vstack([np.eye(n1)[0], G1])
t12 = np.array([[idx2[int(a + c2)] for c2 in b1] for a in b1]); t24 = np.array([[M.idx[int(a + c2)] for c2 in b2] for a in b2])
pairs = list(itertools.combinations_with_replacement(range(m + 1), 2)); P2 = np.zeros((len(pairs), n2))
for r, (i, j) in enumerate(pairs): np.add.at(P2[r], t12.ravel(), np.outer(G1[i], G1[j]).ravel())
pid = {p: r for r, p in enumerate(pairs)}
quads = list(itertools.combinations_with_replacement(range(m + 1), 4)); print('products of <= 4 facets:', len(quads), 'moments', M.N, flush=True)
t = time.time(); R = []; Cc = []; V = []
flat = t24.ravel()
for r, q in enumerate(quads):
    row = np.bincount(flat, weights=np.outer(P2[pid[q[:2]]], P2[pid[q[2:]]]).ravel(), minlength=M.N)
    row /= np.abs(row).max(); nz = np.nonzero(np.abs(row) > 1e-14)[0]
    R.append(np.full(len(nz), r)); Cc.append(nz); V.append(row[nz])
S = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(Cc))), shape=(len(quads), M.N)); print('rows built', f'{time.time()-t:.0f}s', 'nnz', S.nnz, flush=True)
fv = np.zeros(M.N)
for k, v in f.items(): fv[M.idx[k]] = v
const = -np.asarray(S[:, 0].todense()).ravel(); S1 = S[:, 1:].tocsr()
h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('time_limit', float(sys.argv[1]) if len(sys.argv) > 1 else 200.0); inf = highspy.kHighsInf
L = highspy.HighsLp(); L.num_col_ = M.N - 1; L.num_row_ = len(quads); L.col_cost_ = fv[1:]; L.col_lower_ = np.full(M.N - 1, -inf); L.col_upper_ = np.full(M.N - 1, inf)
L.row_lower_ = const; L.row_upper_ = np.full(len(quads), inf)
L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise; L.a_matrix_.start_ = S1.indptr.astype(np.int32); L.a_matrix_.index_ = S1.indices.astype(np.int32); L.a_matrix_.value_ = S1.data
h.setOptionValue('solver', 'ipm'); h.setOptionValue('run_crossover', 'off')
h.passModel(L); h.run(); val = h.getInfo().objective_function_value + fv[0]
I = h.getInfo(); print('ipm iters', I.ipm_iteration_count, 'primal status', I.primal_solution_status, 'dual status', I.dual_solution_status, 'max primal infeas', I.max_primal_infeasibility, 'max dual infeas', I.max_dual_infeasibility, 'dual obj', getattr(I, 'objective_function_value', None))
print('Handelman degree-4 LP:', h.getModelStatus(), f'bound |det X| >= {val:.6f}, det Lambda >= {val/5:.6f}', ' (SOS-2: 0.868858; TH 0.81)', f'{time.time()-t:.0f}s')
