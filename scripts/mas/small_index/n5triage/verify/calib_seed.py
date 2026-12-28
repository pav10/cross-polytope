"""Re-run of the n5triage B1 calibration (zeta's n=4 S) with other seeds, to test the stability of the 8x factor.
Usage: python3 calib_seed.py seed probes seconds   (writes nothing; prints the estimate)"""
import sys, json, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from common5 import REPO
from b1_n import B1
seed, probes, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
S = json.load(open(REPO + '/results/stageA_11.json'))['contact_sets'][200]
b = B1(4, S, 4)
e = b.estimate(probes, seed=seed, max_seconds=secs, log_every=50)
print('seed', seed, 'estimate', e, flush=True)
