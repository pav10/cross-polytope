"""Independent consistency test (verify track): for every n = 5 local minimum in small_index/numerics/results/sum5.json
(incl. the Cools-Govaert lattice, det = 781/2000 exactly), enumerate ALL frames of minimal vectors (5 independent
contacts), compute the stratum of Gamma = Lambda X^{-1} = Z^5 C^{-1} (C = integer coefficient matrix of the frame),
identify it in s5.json by my own canonical form (signed permutations, own code), and compare the lattice's det with
the lower bound the theory track claims for that stratum (status_p5.json; R4/R4' claim > T, R1 its R1u, R5 81/200).
A frame of the CG lattice in an excluded stratum, or any lattice below its stratum's claimed bound, refutes.
Does not import the theory track's code."""
import json, sys, itertools
from fractions import Fraction as F
import numpy as np
HERE = '/home/user/cross-polytope/scripts/mas'
S5 = json.load(open(HERE + '/small_index/theory/s5.json'))['strata']
ST = {r['id']: r for r in json.load(open(HERE + '/n5bounds/theory/results/status_p5.json'))}
MIN = json.load(open(HERE + '/small_index/numerics/results/sum5.json'))['minima']
T = F(781, 2000)
n = 5
PERMS = list(itertools.permutations(range(n))); SIGNS = list(itertools.product((1, -1), repeat=n))

def canon(G, p):
    best = None
    for pm in PERMS:
        for sg in SIGNS:
            key = tuple(sorted(tuple((sg[k] * g[pm[k]]) % p for k in range(n)) for g in G))
            if best is None or key < best:
                best = key
    return best

def inv(G, p):  # cheap signed-permutation invariant
    lw = sorted(sum(min(x % p, p - x % p) for x in g) for g in G)
    sp = sorted(sum(1 for x in g if x % p) for g in G)
    return (p, tuple(lw), tuple(sp))

INV = {}
for i, s in enumerate(S5):
    G = [tuple(r) for r in s['residues']]
    INV.setdefault(inv(G, s['p']), []).append(i)
CAN = {}
def sid_of(G, p):
    cands = INV.get(inv(G, p), [])
    if not cands:
        return None
    if all(claimed(i)[0] is None for i in cands):
        return ('unclaimed', cands[0])     # every candidate stratum is open or p < 5: no claim to test
    tg = tuple(G)
    if tg in GC:
        return GC[tg]
    k = canon(G, p)
    for i in cands:
        if i not in CAN:
            CAN[i] = canon([tuple(r) for r in S5[i]['residues']], S5[i]['p'])
        if CAN[i] == k:
            GC[tg] = i
            return i
    return None
GC = {}

def idet(M):
    return int(round(np.linalg.det(np.array(M, dtype=float))))

def group(C):
    p = abs(idet(C))
    A = np.array(C, dtype=object)
    # adjugate via sympy-free exact: use fractions Gauss
    d = idet(C)
    adj = np.rint(np.linalg.inv(np.array(C, dtype=float)) * d).astype(np.int64)
    assert (np.array(C, dtype=np.int64) @ adj == d * np.eye(n, dtype=np.int64)).all()   # exact adjugate check
    gens = [tuple(int((adj[i, j] * (1 if d > 0 else -1)) % p) for j in range(n)) for i in range(n)]
    seen = {tuple([0] * n)}; st = [tuple([0] * n)]
    while st:
        v = st.pop()
        for g in gens:
            w = tuple((a + b) % p for a, b in zip(v, g))
            if w not in seen:
                seen.add(w); st.append(w)
    assert len(seen) == p
    return sorted(seen), p

def claimed(sid):
    r = ST.get(sid)
    if r is None:
        return None, 'p<5'
    s = r['status']
    if s in ('R4', "R4'"):
        return T, s + ' (>T)'
    if s == 'R1':
        return F(r['R1u']), 'R1'
    if s == 'R5':
        return F(81, 200), 'R5'
    return None, s

lo, hi, step = (int(a) for a in sys.argv[1:4]) if len(sys.argv) > 3 else (0, len(MIN), 1)
viol = []; tot_frames = 0; hit = {}
for mi, m in enumerate(MIN):
    if not (lo <= mi < hi and (mi - lo) % step == 0):
        continue
    con = [tuple(c) for c in m['contacts']]
    det = m['det']
    stats = {}
    for S in itertools.combinations(con, 5):
        d = idet(S)
        if d == 0:
            continue
        tot_frames += 1
        G, p = group(S)
        sid = sid_of(G, p)
        assert sid is not None, ('stratum not found', S)
        if isinstance(sid, tuple):
            b, why = None, 'unclaimed'
            sid = 'u'
        else:
            b, why = claimed(sid)
        stats[(sid, why)] = stats.get((sid, why), 0) + 1
        if b is not None:
            hit[sid] = hit.get(sid, 0) + 1
            exact_cg = (m['cert'].get('det_centre') == '781/2000')
            if (exact_cg and b >= T) or (not exact_cg and float(b) >= det - 1e-9):
                viol.append((mi, det, sid, why, str(b), S))
    from collections import Counter as _C
    bys = _C(); [bys.update({k[1]: v}) for k, v in stats.items()]
    print('min', mi, 'det', det, 'p', m['p'], 'frames', sum(stats.values()), 'by status', dict(bys), 'nstrata', len(stats),
          'excluded-strata frames', {k: v for k, v in stats.items() if k[1] not in ('open', 'p<5')}, flush=True)
print('TOTAL frames', tot_frames, 'frames in excluded strata by sid', hit)
print('VIOLATIONS', len(viol))
for v in viol[:20]:
    print(v)
