"""Known-answer gate: follow the path of the candidate v* (det 3264/625 = 5.2224) in the sign tree; SOS-2 bound at each node."""
import os, time, numpy as np
os.environ['K'] = '0'; os.environ['SGN'] = '-1'
import signtree as T
from c15 import bb, sos_bound, VSTAR
s = -1; Lc, l0 = bb.LIN[s]
Lv = np.round(np.einsum('ckv,v->ck', Lc, VSTAR) + l0, 12)
sig, U = T.determine(np.zeros((9, 4)), T.root_U()); d = 0
while True:
    A, b = T.poly(sig, U); inside = bool((A @ VSTAR <= b + 1e-9).all())
    lo, hi = T.bbox(A, b); stt, val = sos_bound(lo, hi, A, b, s, 1, d=2)
    print(f'depth {d}: free {int((sig==0).sum())}, v* inside {inside}, SOS-2 min det >= {val:.6f} ({stt})', flush=True)
    if not (sig == 0).any(): break
    ci, k = T.choose(sig, U); sgn = 1 if Lv[ci, k] >= 0 else -1
    s2 = sig.copy(); s2[ci, k] = sgn; r = T.determine(s2, U)
    if r is None: print('v* child LP-infeasible?!'); break
    sig, U = r; d += 1
