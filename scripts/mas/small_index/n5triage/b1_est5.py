"""Generic B1 Knuth estimates in n = 5 on (i) the circulant's contact set in stratum 7 (known answer: a dim-0 leaf
must exist, the circulant's own cell), (ii) contact sets sampled by random Stage-A probes of a stratum.
Usage: python3 b1_est5.py circ [probes] [seconds]
       python3 b1_est5.py sample <sid> <nsets> [probes per set] [seconds per set] [seed]"""
import sys, json, random, time
import numpy as np
from common5 import HERE, N, load_strata, lift_candidates
from stageA_n import StageA, SwapRule
from b1_n import B1
mode = sys.argv[1]
S5 = load_strata(); ORDER = [i for i, s in enumerate(S5) if s['p'] <= 4]
out = []
if mode == 'circ':
    probes = int(sys.argv[2]); secs = float(sys.argv[3])
    import subprocess
    # circulant contacts in stratum-7 coordinates (first frame), reusing run5.to_stratum_coords logic
    sys.argv = ['run5.py', '7']
    import importlib.util
    spec = importlib.util.spec_from_file_location('run5mod', HERE + '/run5.py'); m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    T5 = json.load(open(HERE + '/triage5.json'))
    f = [f for f, sid in T5['circ_frames'] if sid == 7][0]
    S = m.to_stratum_coords([T5['circ_Q'][j] for j in f], T5['circ_Q'])
    b = B1(N, S, 3)
    e = b.estimate(probes, seed=5, max_seconds=secs, log_every=10)
    print('circulant S, |S| =', len(S), 'estimate', e, b.stats, flush=True)
    json.dump(dict(S=S, est=e, stats=b.stats), open(HERE + '/results/b1_circ.json', 'w'), indent=1)
else:
    sid = int(sys.argv[2]); nsets = int(sys.argv[3])
    probes = int(sys.argv[4]) if len(sys.argv) > 4 else 50
    secs = float(sys.argv[5]) if len(sys.argv) > 5 else 120
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 11
    s = S5[sid]; p = s['p']
    cand, forced = lift_candidates(np.array(s['residues']), p, N)
    A = StageA(N, p, cand, forced, swap=SwapRule(N, S5, sid, ORDER))
    rng = random.Random(seed); sets = []
    while len(sets) < nsets:
        r = A.root(); node = r
        while True:
            ch = A.children(node)
            if ch[0] == 'leaf':
                if len(ch[1]) >= A.min_size: sets.append(list(ch[1]))
                break
            if ch[0] == 'dead': break
            node = ch[1][rng.randrange(len(ch[1]))]
    for i, S in enumerate(sets):
        b = B1(N, S, p)
        e = b.estimate(probes, seed=seed + i, max_seconds=secs)
        print(f'set {i}: |S|={len(S)} B1 estimate nodes {e["nodes_mean"]:.3g} (se {e["nodes_se"]:.2g}) leaves '
              f'{e["leaves_mean"]:.3g} probes {e["probes"]} lp {e["lp_calls"]} ({e["lp_ms"]:.1f} ms) {e["seconds"]:.0f}s',
              flush=True)
        out.append(dict(S=S, est=e))
    json.dump(out, open(HERE + f'/results/b1_sample_{sid}_{seed}.json', 'w'), indent=1)
