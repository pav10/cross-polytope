import sys; sys.path.insert(0, '.')
from s8 import *
def jobp(a):
    i, parts, TH, cap = a
    P = build(parts, TH); o = run(P, cap, minw=1e-7)     # plain STRATUM15_BB relaxation (constant bound), as in bbcertgen
    return i, o['done'], o['nodes'], o.get('bad', -1), o['st']
if __name__ == '__main__':
    C = cases(); tot = 0; nd = 0; agg = dict(vdet=0, vinf=0, lpinf=0, lpdet=0)
    with Pool(3) as pool:
        for i, d, n, bad, st in pool.imap(jobp, [(i, C[i], 3.24, 8) for i in range(len(C))]):
            tot += n; nd += (d and bad == 0)
            for k in agg: agg[k] += st[k]
    print('plain relaxation TH 3.24: complete', nd, 'of', len(C), 'nodes', tot, 'leaves by type', agg)
