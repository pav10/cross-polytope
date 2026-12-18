"""Verifier: independent replication of the stratum-15 core sign tree with a Handelman degree-4 LP (HiGHS) instead of
the Clarabel SDP at every node.  [Num] float.  env SGN, TH, MCAP (max facets for the LP), TLIM."""
import os, sys, time, itertools, pickle
import numpy as np, scipy.sparse as sp, highspy
os.environ['K'] = '0'
import signtree as T
from c15 import bb, mom
from sos import multilinear_coeffs
s = T.s; TH = float(os.environ.get('TH', '4.86')); MCAP = int(os.environ.get('MCAP', '22')); TLIM = float(os.environ.get('TLIM', '600'))
M = mom(8, 2); n = 8
b1 = M.basis[1]; b2 = M.basis[2]; idx2 = {int(k): i for i, k in enumerate(b2)}
t12 = np.array([[idx2[int(a + c2)] for c2 in b1] for a in b1]); t24 = np.array([[M.idx[int(a + c2)] for c2 in b2] for a in b2])
def facets(A, b):
    A = np.vstack([A, np.eye(8), -np.eye(8)]); b = np.r_[b, T.hi0, -T.lo0]
    nz = np.abs(A).max(1) > 1e-12; A = A[nz]; b = b[nz]
    # dedupe proportional rows
    sc = np.abs(A).max(1); An = A / sc[:, None]; bn = b / sc
    keep = []
    for i in range(len(bn)):
        oth = [j for j in range(len(bn)) if j != i and (j in keep or j > i)]
        st_, r, _ = bb.lp(-An[i], An[oth], bn[oth], np.full(8, -10.), np.full(8, 10.))
        if st_ != 'opt' or -r > bn[i] + 1e-9: keep.append(i)
    return An[keep], bn[keep]
def hand(A, b, sg, tl=60.0):
    A, b = facets(A, b); m = len(b)
    if m > MCAP: return None, m, 'skipped'
    lo, hi = T.bbox(A, b); c = (lo + hi) / 2; W = (hi - lo) / 2
    f = multilinear_coeffs(M, lambda U: sg * bb.detX(bb.X_of(c[None] + U * W[None], s)))
    G1 = np.zeros((m, 9)); G1[:, 0] = b - A @ c; G1[:, 1:] = -(A * W[None]); G1 /= np.abs(G1).max(1)[:, None]
    G1 = np.vstack([np.eye(9)[0], G1])
    pairs = list(itertools.combinations_with_replacement(range(m + 1), 2)); P2 = np.zeros((len(pairs), 45))
    for r, (i, j) in enumerate(pairs): np.add.at(P2[r], t12.ravel(), np.outer(G1[i], G1[j]).ravel())
    pid = {p: r for r, p in enumerate(pairs)}
    quads = list(itertools.combinations_with_replacement(range(m + 1), 4)); flat = t24.ravel()
    rows = np.zeros((len(quads), M.N))
    for r, q in enumerate(quads): rows[r] = np.bincount(flat, weights=np.outer(P2[pid[q[:2]]], P2[pid[q[2:]]]).ravel(), minlength=M.N)
    rows /= np.abs(rows).max(1)[:, None]
    fv = np.zeros(M.N)
    for k, v in f.items(): fv[M.idx[k]] = v
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('time_limit', tl); inf = highspy.kHighsInf
    L = highspy.HighsLp(); L.num_col_ = M.N - 1; L.num_row_ = len(quads); L.col_cost_ = fv[1:]; L.col_lower_ = np.full(M.N - 1, -inf); L.col_upper_ = np.full(M.N - 1, inf)
    L.row_lower_ = -rows[:, 0]; L.row_upper_ = np.full(len(quads), inf)
    S = sp.csr_matrix(rows[:, 1:]); L.a_matrix_.format_ = highspy.MatrixFormat.kRowwise; L.a_matrix_.start_ = S.indptr.astype(np.int32); L.a_matrix_.index_ = S.indices.astype(np.int32); L.a_matrix_.value_ = S.data
    h.passModel(L); h.run(); ms = str(h.getModelStatus())
    if 'kOptimal' not in ms: return None, m, ms
    return h.getInfo().objective_function_value + fv[0], m, ms
t0 = time.time(); st = dict(nodes=0, lp_dead=0, hand_internal=0, hand_leaf=0, open_leaf=0, skipped=0, notopt=0, unresolved=0); NH = [0]; closed = []; openc = []
def rec(sig, U, depth):
    if time.time() - t0 > TLIM: st['unresolved'] += 1; return
    st['nodes'] += 1
    d = T.determine(sig, U)
    if d is None: st['lp_dead'] += 1; return
    sig, U = d; A, b = T.poly(sig, U); full = not (sig == 0).any()
    v = T.feas_point(A, b); sg = 1 if bb.detX(bb.X_of(v, s)) > 0 else -1
    t1 = time.time(); val, m, ms = hand(A, b, sg); NH[0] += 1
    if val is None: st['skipped' if ms == 'skipped' else 'notopt'] += 1
    print(f'  d{depth} free {int((sig==0).sum())} facets {m} hand {val if val is None else round(val,6)} {ms} {time.time()-t1:.1f}s', flush=True)
    if val is not None and val > TH + 1e-5:
        st['hand_leaf' if full else 'hand_internal'] += 1; closed.append((sig, U, sg, val, full)); return
    if full:
        st['open_leaf'] += 1; openc.append((sig, U, sg, val)); return
    ci, k = T.choose(sig, U)
    for sgn in (1, -1):
        s2 = sig.copy(); s2[ci, k] = sgn; rec(s2, U, depth + 1)
rec(np.zeros((9, 4)), T.root_U(), 0)
print('RESULT s', s, 'TH', TH, st, 'LPs', T.NLP[0], 'Handelman LPs', NH[0], f'{time.time()-t0:.0f}s')
print('closing values', sorted(round(c[3], 4) for c in closed)); print('open full cells', [(None if c[3] is None else round(c[3], 4)) for c in openc])
pickle.dump((closed, openc), open(f'vhand_{s}_{TH}.pkl', 'wb'))
