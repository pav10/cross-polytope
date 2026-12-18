"""Does the |S| <= 20 cap (Miller, [Cite]) ever act in Stage A?  Rerun with max_size = 40 and compare the output sets."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, time
sys.path.insert(0, _os.path.join(_REPO, 'src'))
from cp4.strata import stabilizer
from cp4.contacts import enumerate_contact_sets
from cp4.frameswap import FrameSwapRule
from collections import Counter
sid = int(sys.argv[1]); strata = json.load(open(_os.path.join(_REPO, 'data/strata.json'))); s = next(x for x in strata if x['id'] == sid)
stab = stabilizer([tuple(r) for r in s['residues']], s['p']); t = time.time()
res, st = enumerate_contact_sets(s, stab, max_size=40, swap=FrameSwapRule(strata, sid))
old = json.load(open(f_os.path.join(_REPO, 'results/stageA_{sid}.json')))['contact_sets']
canon = lambda S: tuple(sorted(tuple(c) for c in S))
A = {canon(S) for S in res}; B = {canon(S) for S in old}
print('stratum', sid, 'cap 40:', len(res), 'sets, sizes', dict(sorted(Counter(len(S) for S in res).items())), 'nodes', st['nodes'],
      '| same as cap-20 output:', A == B, '| extra', len(A - B), 'missing', len(B - A), f'{time.time()-t:.0f}s', flush=True)
