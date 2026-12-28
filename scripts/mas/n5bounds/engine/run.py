"""Driver: python3 run.py n sid TH [--B 2] [--N 1024] [--nolp] [--adapt D] [--cap NODES] [--tcap SEC]
                         [--cases i,j,..] [--out file.pkl] [--jobs 1] [--quiet]
TH is the threshold for |det X| (e.g. 81/25, or 'pT' for p * 781/2000, or 'pT*x' for p*781/2000*x).
Prints per-case status and a TOTAL line; writes leaves + certificates to --out (for check.py)."""
import sys, time, pickle, argparse
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
import bbn

T5 = Fr(781, 2000)


def parse():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('sid', type=int); ap.add_argument('TH')
    ap.add_argument('--B', default='2'); ap.add_argument('--N', type=int, default=1024)
    ap.add_argument('--nolp', action='store_true'); ap.add_argument('--adapt', type=int, default=None)
    ap.add_argument('--cap', type=int, default=10 ** 7); ap.add_argument('--tcap', type=float, default=1e9)
    ap.add_argument('--cases', default=None); ap.add_argument('--out', default=None)
    ap.add_argument('--jobs', type=int, default=1); ap.add_argument('--quiet', action='store_true')
    return ap.parse_args()


def threshold(s, p):
    if s.startswith('pT'):
        x = Fr(s[3:]) if len(s) > 2 else Fr(1)
        return p * T5 * x
    return Fr(s)


A = None


CTX = None


def work(i):
    a = A; p, G, reps, vecs, TH = CTX
    case = bbn.Case(reps[i], G, p, a.n, TH, a.N, vecs)
    t0 = time.time()
    r = bbn.solve(case, node_cap=a.cap, time_cap=a.tcap, use_lp=not a.nolp, adapt_depth=a.adapt,
                  keep=a.out is not None, log=None if a.quiet else sys.stdout)
    r['time'] = time.time() - t0; r['case'] = i; r['d'] = case.d; r['M'] = reps[i].tolist()
    r['nvec'] = len(case.vecs)
    if r['status'] != 'closed' and 'where' in r:
        lo, hi = r['where']; r['where'] = (lo.tolist(), hi.tolist())
    print(f"case {i} d={case.d} {r['status']} nodes {r['nodes']} depth {r['depth']} {r['time']:.1f}s "
          f"vecs {len(case.vecs)} {r['stats']}", flush=True)
    return r


def main():
    global A
    A = parse()
    if A.sid < 0:
        return
    p, G = bbn.load_stratum(A.n, A.sid)
    t0 = time.time()
    sh, U, auts, reps = bbn.cases(G, p, A.n)
    vecs = bbn.gamma_vectors(G, p, A.n, Fr(A.B))
    TH = threshold(A.TH, p)
    global CTX
    CTX = (p, G, reps, vecs, TH)
    ds = [int(sum(int(np.count_nonzero(r)) - 1 for r in M)) for M in reps]
    print(f'n={A.n} stratum {A.sid} p={p} shell {len(sh)} maxcols {len(U)} |Aut|={len(auts)} cases {len(reps)} '
          f'dims {sorted(set(ds))} vectors(B={A.B}) {len(vecs)} TH={TH} ({float(TH):.6f}) N={A.N} '
          f'[{time.time()-t0:.1f}s]', flush=True)
    idx = list(range(len(reps))) if A.cases is None else [int(x) for x in A.cases.split(',')]
    if A.jobs > 1:
        with Pool(A.jobs) as pool:
            res = pool.map(work, idx, chunksize=1)
    else:
        res = [work(i) for i in idx]
    ok = sum(r['status'] == 'closed' for r in res)
    nodes = sum(r['nodes'] for r in res); tt = sum(r['time'] for r in res)
    agg = {}
    for r in res:
        for k, v in r['stats'].items():
            agg[k] = agg.get(k, 0) + v
    print(f'TOTAL stratum {A.sid} TH={TH}: {ok}/{len(res)} cases closed, nodes {nodes}, case-time {tt:.1f}s '
          f'({1e3 * tt / max(nodes, 1):.2f} ms/node), leaves {agg}', flush=True)
    if A.out:
        meta = dict(n=A.n, sid=A.sid, p=p, G=G, TH=TH, N=A.N, B=A.B, ncases=len(reps))
        pickle.dump(dict(meta=meta, res=res), open(A.out, 'wb'))


if __name__ == '__main__':
    main()
