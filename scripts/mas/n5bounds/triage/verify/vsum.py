"""Recount the [Num] summary claims from summary5.json, with my own effective-dimension computation (exact)."""
import json, itertools
from fractions import Fraction as F
from collections import Counter
REPO = '/home/user/cross-polytope'; D = f'{REPO}/scripts/mas/n5bounds/triage'
S = json.load(open(f'{REPO}/scripts/mas/small_index/n5triage/s5.json'))['strata']
R = json.load(open(f'{D}/results/summary5.json')); n = 5; Tf = 781 / 2000
def shell(G, p):
    out = []
    for g in G:
        g = [x % p for x in g]
        for ch in itertools.product(*[(x, x - p) if x else (0,) for x in g]):
            if sum(abs(x) for x in ch) == p and sum(1 for x in ch if x) >= 2: out.append(ch)
    return out
def effdim(sh):
    pats = []
    for s in itertools.product((-1, 0, 1), repeat=n):
        if not any(s): continue
        ok = all(not ({(1 if c[i] > 0 else -1) * s[i] for i in range(n) if c[i] and s[i]} >= {1, -1}) for c in sh)
        if ok: pats.append(frozenset(i for i in range(n) if s[i]))
    sup = set(pats); best = -1
    for cols in itertools.combinations_with_replacement(sorted(sup, key=sorted), n):
        if set().union(*cols) == set(range(n)): best = max(best, sum(len(c) for c in cols))
    return best - n
rest = [r for r in R if r['cls'] != 'a']
print('summary classes', Counter(r['cls'] for r in R))
mis = []
for r in rest:
    e = effdim(shell(S[r['id']]['residues'], r['p']))
    if e != r['eff_dim']: mis.append((r['id'], e, r['eff_dim']))
print('eff_dim mismatches', mis[:10], len(mis))
b = [r for r in rest if r['cls'] == 'b']
m = lambda r: r['v3'] / Tf - 1
low = [r for r in b if r['eff_dim'] <= 6]
print('b eff<=6:', len(low), 'min margin %.3f' % min(m(r) for r in low), 'clear at r=2:', sum(r['v2'] > Tf for r in low),
      'r_clear==2:', sum(r['r_clear'] == '2' for r in low))
e3 = [r for r in rest if r['eff_dim'] == 3]
print('eff 3 (all classes):', len(e3), Counter(r['cls'] for r in e3), Counter(tuple(sorted(r['comps'])) for r in e3),
      'p', min(r['p'] for r in e3), max(r['p'] for r in e3), 'margin %.3f %.3f' % (min(m(r) for r in e3), max(m(r) for r in e3)))
nar = sorted([r for r in b if m(r) < 0.10], key=m)
print('b margin<10%:', len(nar), 'p', min(r['p'] for r in nar), max(r['p'] for r in nar), Counter(r['eff_dim'] for r in nar))
print([(r['id'], r['p'], r['eff_dim'], round(100 * m(r), 1), r['r_clear']) for r in nar])
print('b with margin < 12% and eff<=6:', [r['id'] for r in low if m(r) < .12])
de = [r for r in rest if r['cls'] in 'de']; print('d/e', len(de), Counter(r['cls'] for r in de), 'max p', max(r['p'] for r in de))
print('misses (1e-9):', sum(1 for r in rest if r['vsearch3'] > r['ada'] + 1e-9), '(1e-6):', sum(1 for r in rest if r['vsearch3'] > r['ada'] + 1e-6))
print('smallest list clearing in b:', Counter(r['r_clear'] for r in b))
print('b eff dims', sorted(Counter(r['eff_dim'] for r in b).items()))
