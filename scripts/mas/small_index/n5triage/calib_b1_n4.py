"""Calibration of the generic B1 Knuth estimate on n = 4, zeta's contact set (results/stageA_11.json set #200).
Reference: the repo's complete supporting+ball B1 on zeta's S has 55 613 nodes, 15 leaves (CLAUDE.md, gate G6S),
with frame-symmetry isomorph rejection and the covector pre-filter, which this prototype lacks.
Usage: python3 calib_b1_n4.py [probes] [seconds]"""
import sys, json
from common5 import REPO
from b1_n import B1
probes = int(sys.argv[1]) if len(sys.argv) > 1 else 200
secs = float(sys.argv[2]) if len(sys.argv) > 2 else 600
S = json.load(open(REPO + '/results/stageA_11.json'))['contact_sets'][200]
print('zeta S size', len(S))
b = B1(4, S, 4)
e = b.estimate(probes, seed=3, max_seconds=secs, log_every=20)
print('estimate', e, b.stats)
