"""Mutation tests for check.py: python3 mutate.py file.pkl -> writes three corrupted copies and runs the checker."""
import pickle, sys, subprocess, copy
from fractions import Fraction as Fr
D = pickle.load(open(sys.argv[1], 'rb')); base = sys.argv[1][:-4]
A = copy.deepcopy(D); A['meta']['TH'] = Fr(A['meta']['TH']) * Fr(105, 100); pickle.dump(A, open(base + '_mutTH.pkl', 'wb'))
B = copy.deepcopy(D)
r = max(B['res'], key=lambda r: len(r['leaves'])); del r['leaves'][len(r['leaves']) // 2]; pickle.dump(B, open(base + '_mutdrop.pkl', 'wb'))
C = copy.deepcopy(D)
for r in C['res']:
    for k, (lo, hi, c) in enumerate(r['leaves']):
        if c[0] in ('vinf', 'vvec'):
            a = list(c[1]); a[0] += 1; r['leaves'][k] = (lo, hi, (c[0], tuple(a)))
pickle.dump(C, open(base + '_mutvec.pkl', 'wb'))
for s in ('_mutTH', '_mutdrop', '_mutvec'):
    out = subprocess.run([sys.executable, 'check.py', base + s + '.pkl'], capture_output=True, text=True).stdout
    print(s, out.strip().splitlines()[-1], '| failing cases:', sum(1 for l in out.splitlines() if 'CHECKED False' in l))
