"""[Num] Triage driver: for every n = 5 stratum with p >= 5 that the exact block rule does not exclude at T = 781/2000,
(1) fixed-list relaxation values v_r (r = 3, 5/2, 2; multi-start SLP), (2) adaptive full-admissibility descent
(every lattice vector with ||cX||_1 < 2 is added as a cut), giving an upper estimate of
m(Gamma) = inf{|det X|/p : Gamma X admissible, ||X_i||_1 = 2}.
Usage: setsid nohup python3 -u triage_run.py OUT.jsonl [KFIX] [KADA] [JOBS] [TLIM_TOTAL_s] [ids] > log 2>&1 &
Resumes: strata already in OUT.jsonl are skipped.  Heartbeat line per stratum."""
import sys, os, json, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"; os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from fractions import Fraction as F
from multiprocessing import Pool
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from common import load_strata, HERE
from relax import run_stratum, adaptive_min, make_list, starts

KFIX = int(sys.argv[2]) if len(sys.argv) > 2 else 9
KADA = int(sys.argv[3]) if len(sys.argv) > 3 else 12


def work(args):
    s, seed = args
    p, G = s['p'], s['residues']
    t0 = time.time()
    try:
        fx = run_stratum(G, p, 5, [F(2), F(5, 2), F(3)], KFIX, seed, 60)
        rng = np.random.default_rng(seed + 7919)
        X0s = starts(rng, 5, KADA)
        if fx['3']['X'] is not None and fx['3']['best'] > 1e-6:
            X0s = [np.array(fx['3']['X'])] + X0s
        C3 = make_list(G, p, 5, F(3)).astype(float) / p
        ad = adaptive_min(G, p, 5, X0s, rng, C3)
        vals = sorted(float(a[0]) for a in ad if a[0] is not None)
        best = min((a for a in ad if a[0] is not None), key=lambda a: a[0], default=None)
        out = {'id': s['id'], 'p': p, 'fixed': fx, 'adaptive': {'best': vals[0] if vals else None, 'vals': [round(v, 6) for v in vals],
               'nfail': sum(1 for a in ad if a[0] is None), 'nstarts': len(ad), 'X': best[1].tolist() if best else None},
               'secs': round(time.time() - t0, 1)}
    except Exception as e:
        out = {'id': s['id'], 'p': p, 'error': repr(e), 'secs': round(time.time() - t0, 1)}
    return out


if __name__ == '__main__':
    outf = sys.argv[1]
    jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    tlim = float(sys.argv[5]) if len(sys.argv) > 5 else 4500
    info = json.load(open(f'{HERE}/results/info5.json'))['strata']
    todo = [r['id'] for r in info if r['p'] >= 5 and not r['block_excl']]
    if len(sys.argv) > 6:
        todo = [int(x) for x in sys.argv[6].split(',')]
    done = set()
    if os.path.exists(outf):
        for line in open(outf):
            try: done.add(json.loads(line)['id'])
            except Exception: pass
    S = load_strata(5)
    tasks = [(S[i], 1000 + i) for i in todo if i not in done]
    print(f'{len(tasks)} strata to do ({len(done)} done)', flush=True)
    t0 = time.time(); k = 0
    with Pool(jobs) as pool, open(outf, 'a') as fo:
        for out in pool.imap_unordered(work, tasks):
            fo.write(json.dumps(out) + '\n'); fo.flush(); k += 1
            fb = out.get('fixed', {}); ad = out.get('adaptive', {})
            print(f"[{time.time()-t0:.0f}s] {k}/{len(tasks)} id={out['id']} p={out['p']} "
                  f"v3={fb.get('3',{}).get('best')} v2={fb.get('2',{}).get('best')} ada={ad.get('best')} "
                  f"fail={ad.get('nfail')} {out['secs']}s {out.get('error','')}", flush=True)
            if time.time() - t0 > tlim:
                print('time limit reached; rerun to resume', flush=True)
                pool.terminate(); break
    print('done', flush=True)
