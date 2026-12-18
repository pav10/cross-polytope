"""Stratum 8 pilot: both row pairs (1,2) and (3,4) have disjoint supports (unit-shell vectors (1/2,+-1/2,0,0), (0,0,1/2,+-1/2)),
so a frame has only 4 free parameters. Float B&B ([Num]); TH on |det X| (p = 4)."""
import sys, time, itertools; sys.path.insert(0, '.')
from genbb import *
from bbgen import Problem
from chord import P2
from funnel import run
from multiprocessing import Pool
def build(parts, TH, bound='2'):
    """parts: list of 4 (support tuple, sign tuple), one per row."""
    nv = sum(len(T) - 1 for T, s in parts); E = np.zeros((4, 4, nv)); e0 = np.zeros((4, 4)); A0 = []; b0 = []; k = 0
    for r, (T, s) in enumerate(parts):
        m = len(T)
        for i in range(m - 1): E[r, T[i], k + i] = s[i]
        E[r, T[-1], k:k + m - 1] = -s[-1]; e0[r, T[-1]] = 2 * s[-1]
        if m > 1: row = np.zeros(nv); row[k:k + m - 1] = 1; A0.append(row); b0.append(2.)
        k += m - 1
    V = gamma_vectors(8, bound); CV = [[float(t) for t in c] for c in V]
    return Problem(E, e0, CV, np.array(A0).reshape(-1, nv), np.array(b0), np.zeros(nv), np.full(nv, 2.), TH)
def cases():
    out = []
    for I in [(0,), (0, 1)]:
        Ic = tuple(k for k in range(4) if k not in I)
        for m in (1, 2, 3):
            for J in itertools.combinations(range(4), m):
                Jc = tuple(k for k in range(4) if k not in J)
                if m == 2 and J > Jc: continue          # unordered partition for 2|2 ; for 1|3 keep J = the singleton side (rows 3<->4 swap)
                if m == 3: continue
                for sJ in itertools.product([1, -1], repeat=len(J) - 1):
                    for sJc in itertools.product([1, -1], repeat=len(Jc) - 1):
                        out.append([(I, (1,) * len(I)), (Ic, (1,) * len(Ic)), (J, (1,) + sJ), (Jc, (1,) + sJc)])
    return out
def job(a):
    i, parts, TH, cap = a
    P = build(parts, TH); o = run(P2(P, True, 'widest'), cap, minw=1e-7)
    return i, parts, o['done'], o['nodes'], o.get('bad', -1), o['st']
if __name__ == '__main__':
    TH = float(sys.argv[1]); cap = float(sys.argv[2]); C = cases(); print('cases', len(C), 'vectors', len(gamma_vectors(8, '2')))
    sel = [int(t) for t in sys.argv[3].split(',')] if len(sys.argv) > 3 else range(len(C))
    tot = 0; nd = 0; t0 = time.time(); worst = []
    with Pool(4) as pool:
        for i, parts, d, n, bad, st in pool.imap(job, [(i, C[i], TH, cap) for i in sel]):
            tot += n; nd += (d and bad == 0); worst.append((n, i))
            if not (d and bad == 0) or n > 2000: print(i, [(T, s) for T, s in parts[2:]], 'I', parts[0][0], 'done' if d else 'CAP', 'nodes', n, 'unresolved', bad, st, flush=True)
    print('TH', TH, 'cases', len(sel), 'complete', nd, 'total nodes', tot, 'wall %.0fs' % (time.time() - t0), 'largest', sorted(worst)[-5:])
