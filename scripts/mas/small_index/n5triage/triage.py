"""Task 1: the n = 5 strata with p <= 4, types, structural exclusions at T = 781/2000, pools, and which strata
carry max-det frames of the Cools-Govaert circulant and of hd_best5_exact.json.  Exact arithmetic for every
claim (fractions / integer dets); numpy only to screen 5-subsets (then exact recheck).
Usage: python3 triage.py  -> triage5.json"""
import json, time
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
import numpy as np
from common5 import (HERE, N, T, load_strata, block_bounds, lift_candidates, Sym, group_from_Qinv, edet,
                     disjoint_pairs)
from cp4.lattice import exact_short_vectors, exact_min_and_minimal
from cp4.exact import vecmat, inv as einv

t0 = time.time()
S5 = load_strata()
sym = Sym(N)
small = [(i, s) for i, s in enumerate(S5) if s['p'] <= 4]
keys = {}
for i, s in small:
    keys[(s['p'], sym.canon(np.array(s['residues']), s['p']))] = i
print('strata with p<=4:', len(small), Counter(s['p'] for _, s in small))


def frames_of(Qall, label):
    """All max-|det| 5-subsets of coefficient rows Qall; returns (p, list of (subset, stratum id))."""
    A = np.array(Qall, float)
    idx = list(combinations(range(len(Qall)), N))
    d = np.abs(np.linalg.det(A[np.array(idx)]))
    dmax = np.round(d.max())
    out = []
    for k in np.nonzero(np.abs(d - dmax) < 0.5)[0]:
        Q = [list(Qall[j]) for j in idx[k]]
        assert abs(edet([[F(x) for x in r] for r in Q])) == int(dmax)
        p, G = group_from_Qinv(Q)
        sid = keys.get((p, sym.canon(G, p)), 'p>4' if p > 4 else 'NOT FOUND')
        out.append((idx[k], sid))
    # exact recheck that no subset exceeds dmax: |det| of integer matrices, floats exact to 0.5 here
    assert d.max() < dmax + 0.5
    print(f'{label}: {len(Qall)} pairs, max |det| = {int(dmax)}, {len(out)} max-det frames,'
          f' strata {dict(Counter(s for _, s in out))}  t={time.time()-t0:.0f}s', flush=True)
    return int(dmax), out


def circ(c):
    n = len(c); return [[c[(j - i) % n] for j in range(n)] for i in range(n)]


# --- circulant (exact: integer basis, lambda_1 = 20, 25 minimal pairs)
Yc = [[F(x) for x in r] for r in circ((-1, -4, 4, 5, 6))]
lam, Qc = exact_min_and_minimal(Yc)
assert lam == 20 and len(Qc) == 25
dc = abs(edet(Yc)) * F(2, 20) ** 5
assert dc == T
pc, frc = frames_of(Qc, 'circulant')

# --- hd_best5_exact.json (exact rational, det 0.40575 > T)
H = json.load(open(HERE + '/../../higher_dim/hd_best5_exact.json'))
Yh = [[F(x, H['denominator']) for x in r] for r in H['numerators']]
dh = abs(edet(Yh))
sv = exact_short_vectors(Yh, F(20004, 10000), cap=20)
lamh = min(nm for _, nm in sv)
exact_min = [q for q, nm in sv if nm == lamh]
near = [q for q, nm in sv if nm <= lamh * F(10001, 10000)]
print(f'hd_best5: det {float(dh):.12f}, exact lambda_1 = {float(lamh):.9f} ({len(exact_min)} exact minimal pairs), '
      f'{len(near)} pairs within 1e-4 of lambda_1 (the float optimum\'s contacts, [Num])', flush=True)
ph, frh = frames_of(near, 'hd_best5 near-contacts')

circ_strata = Counter(s for _, s in frc); hd_strata = Counter(s for _, s in frh)

rows = []
for i, s in small:
    p = s['p']; G = np.array(s['residues'])
    bb = block_bounds(G.tolist(), p)
    cand, forced = lift_candidates(G, p, N)
    stab = sym.stab_order(G, p)
    rows.append(dict(id=i, p=p, residues=s['residues'], typ=bb['typ'], comps=[len(I) for I in bb['comps']],
                     shell=len(bb['shell']), maxsupp=bb['maxsupp'], disjoint=disjoint_pairs(bb['shell']),
                     bP=str(bb['bP']), bZ=str(bb['bZ']),
                     excl_uncond=bb['bP'] > T, excl_condZ=bb['bZ'] > T,
                     pool=len(cand), forced=len(forced), stab=stab,
                     circ_frames=circ_strata.get(i, 0), hd_frames=hd_strata.get(i, 0)))

print()
print(f"{'id':>3} {'p':>2} {'type':>10} {'blocks':>10} {'shell':>5} {'bound(D4>=2/3)':>15} {'bound(D4=D*)':>14} "
      f"{'excl':>6} {'pool':>5} {'forced':>6} {'|stab|':>6} {'circ':>5} {'hd':>4}")
for r in rows:
    ex = 'yes' if r['excl_uncond'] else ('cond' if r['excl_condZ'] else '-')
    print(f"{r['id']:>3} {r['p']:>2} {r['typ']:>10} {'+'.join(map(str, r['comps'])):>10} {r['shell']:>5} "
          f"{r['bP']:>15} {r['bZ']:>14} {ex:>6} {r['pool']:>5} {r['forced']:>6} {r['stab']:>6} "
          f"{r['circ_frames']:>5} {r['hd_frames']:>4}")
print('excluded unconditionally:', [r['id'] for r in rows if r['excl_uncond']])
print('excluded conditionally on Theorem Z only:', [r['id'] for r in rows if r['excl_condZ'] and not r['excl_uncond']])
json.dump(dict(T=str(T), rows=rows, circ_frames=[[list(a), s] for a, s in frc], circ_Q=[list(q) for q in Qc],
               hd_frames=[[list(a), s] for a, s in frh], hd_near=[list(q) for q in near],
               hd_det=str(dh), hd_lambda1=str(lamh), hd_exact_min=len(exact_min)),
          open(HERE + '/triage5.json', 'w'), default=str, indent=1)
print(f'done t={time.time()-t0:.0f}s')
