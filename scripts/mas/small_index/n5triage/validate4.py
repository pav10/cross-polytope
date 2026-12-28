"""Gate: the generic Stage A reproduces scripts/stageA_run.py on n = 4 stratum 11 (1 469 canonical sets, 168 523
nodes, 17 872 leaves; results/stageA_11.json), with the same candidate order and the frame-swap order sorted(REMAINING).
Also prints a Knuth estimate of the same tree for calibration.  Usage: python3 validate4.py [sid] [probes]"""
import sys, json, time
from common5 import REPO
from stageA_n import StageA, SwapRule
sys.path.insert(0, REPO + '/src')
from cp4.strata import EXCLUDED, REMAINING, stabilizer
from cp4.contacts import canon_set
sid = int(sys.argv[1]) if len(sys.argv) > 1 else 11
probes = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
D = json.load(open(REPO + '/data/strata.json'))
s = D[sid]
sw = SwapRule(4, D, sid, sorted(REMAINING), EXCLUDED)
A = StageA(4, s['p'], s['candidates'], s['forced'], swap=sw, min_size=10, max_size=20, count_prune=False)
t = time.time(); out, st = A.run(log_every=50000)
stab = stabilizer([tuple(r) for r in s['residues']], s['p'])
canon = {canon_set(list(S), stab, s['p']) for S in out}
print('full run:', st, 'canonical sets', len(canon), f'{time.time()-t:.0f}s')
ref = json.load(open(REPO + f'/results/stageA_{sid}.json'))
refc = {tuple(sorted(tuple(x) for x in S)) for S in ref['contact_sets']}
print('reference: sets', len(refc), 'stats', ref['stats'])
print('IDENTICAL SETS' if canon == refc else f'MISMATCH: only mine {len(canon-refc)}, only ref {len(refc-canon)}')
for cp in (False, True):
    B = StageA(4, s['p'], s['candidates'], s['forced'], swap=sw, min_size=10, max_size=20, count_prune=cp)
    e = B.estimate(probes, seed=7)
    print('Knuth estimate, count_prune', cp, e)
