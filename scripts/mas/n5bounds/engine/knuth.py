"""Knuth tree-size estimate for one case of a stratum (random root-to-leaf dives; estimate = mean of 2^(L+1) - 1).
Usage: python3 knuth.py n sid TH case K [--B 2] [--adapt 20] [--maxdepth 400] [--seed 1] [--tcap 300]
[Num] only: heavy-tailed; report median, mean and max of the probes."""
import sys, time, argparse, random
from fractions import Fraction as Fr
import numpy as np
import bbn
from run import threshold


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('sid', type=int); ap.add_argument('TH')
    ap.add_argument('case', type=int); ap.add_argument('K', type=int)
    ap.add_argument('--B', default='2'); ap.add_argument('--adapt', type=int, default=20)
    ap.add_argument('--maxdepth', type=int, default=400); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--tcap', type=float, default=300); ap.add_argument('--N', type=int, default=1024)
    a = ap.parse_args()
    p, G = bbn.load_stratum(a.n, a.sid)
    sh, U, auts, reps = bbn.cases(G, p, a.n)
    TH = threshold(a.TH, p)
    case = bbn.Case(reps[a.case], G, p, a.n, TH, a.N, bbn.gamma_vectors(G, p, a.n, Fr(a.B)))
    rnd = random.Random(a.seed); ests = []; t0 = time.time(); tests = 0
    for k in range(a.K):
        lo = np.zeros(case.d, np.int64); hi = np.full(case.d, 2 * a.N, np.int64); L = 0
        while True:
            c = case.test(lo, hi); tests += 1
            if c is None and a.adapt is not None and L >= a.adapt and case.adaptive(lo, hi):
                c = case.test(lo, hi); tests += 1
            if c is not None:
                break
            j, w = bbn.split_dim(lo, hi)
            if w <= 1 or L >= a.maxdepth:
                L = None; break
            mid = (lo[j] + hi[j]) // 2
            if rnd.random() < 0.5:
                hi = hi.copy(); hi[j] = mid
            else:
                lo = lo.copy(); lo[j] = mid
            L += 1
        ests.append(None if L is None else 2 ** (L + 1) - 1)
        if time.time() - t0 > a.tcap:
            break
    ok = [e for e in ests if e is not None]
    print(f'KNUTH n={a.n} stratum {a.sid} case {a.case}/{len(reps)} d={case.d} TH={TH}: probes {len(ests)} '
          f'(unfinished {len(ests) - len(ok)}), estimate mean {np.mean(ok):.3g} median {np.median(ok):.3g} '
          f'max {max(ok):.3g}; {1e3 * (time.time() - t0) / tests:.2f} ms/test')


if __name__ == '__main__':
    main()
