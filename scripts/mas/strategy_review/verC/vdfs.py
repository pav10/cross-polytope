"""Verifier rerun of signdfs with instrumentation: solver statuses, propagated sign fixings, U tightenings."""
import os, sys, time, collections
import numpy as np
os.environ['K'] = '0'
import c15
STAT = collections.Counter(); VALS = []
_orig = c15.sos_bound
def sb(*a, **k):
    st, val = _orig(*a, **k); STAT[st] += 1; VALS.append((st, val)); return st, val
c15.sos_bound = sb
import signtree as T
FIX = [0]; UT = [0]; NEAR = []
_det = T.determine
def determine(sig, U):
    r = _det(sig, U)
    if r is not None:
        FIX[0] += int(((sig == 0) & (r[0] != 0)).sum()); UT[0] += int((r[1] < U - 1e-7).sum())
    return r
T.determine = determine
import signdfs
print('SDP statuses', dict(STAT))
print('propagated sign fixings', FIX[0], 'U tightenings', UT[0])
v = sorted(x for s_, x in VALS if np.isfinite(x)); print('SDP values sorted', np.round(v, 4).tolist())
print('non-Solved:', [(s_, float(x)) for s_, x in VALS if s_ != 'Solved'])
