"""Independent exact check of the L_3 witnesses of classes (d),(e). Own L_r enumeration and own exact det.
Rebuilds the rational frame from the stored float minimiser (results/triage5.jsonl) by the rounding named in the
witness field; the decisive check (row norms, all c in L_3, det) is done here in Fractions."""
import json, itertools
from fractions import Fraction as F
REPO = '/home/user/cross-polytope'; D = f'{REPO}/scripts/mas/n5bounds/triage'
S = json.load(open(f'{REPO}/scripts/mas/small_index/n5triage/s5.json'))['strata']
runs = {}
for l in open(f'{D}/results/triage5.jsonl'):
    o = json.loads(l); runs[o['id']] = o
C = {c['id']: c for c in json.load(open(f'{D}/results/classes5.json'))}
n = 5; T = F(781, 2000)
def Lr(G, p, r):
    R = r * p; out = set()
    for g in G:
        opts = []
        for x in g:
            x %= p; v = []
            k = x - p * ((x + int(R)) // p + 1)
            for m in range(-10, 11):
                y = x + m * p
                if abs(y) <= R: v.append(y)
            opts.append(v)
        for ch in itertools.product(*opts):
            s = sum(abs(y) for y in ch)
            if 0 < s <= R:
                if s == p and sum(1 for y in ch if y) == 1: continue   # frame rows +-e_i
                fn = next(y for y in ch if y)
                out.add(ch if fn > 0 else tuple(-y for y in ch))
    return sorted(out)
def det(M):
    M = [row[:] for row in M]; N = len(M); d = F(1)
    for i in range(N):
        piv = next((r for r in range(i, N) if M[r][i] != 0), None)
        if piv is None: return F(0)
        if piv != i: M[i], M[piv] = M[piv], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, N):
            f = M[r][i] / M[i][i]
            if f: M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return d
res = {}
for sid, c in sorted(C.items()):
    if c['cls'] not in 'de': continue
    w = c.get('witness'); p = c['p']
    if not w:
        res[sid] = None; print(sid, c['cls'], 'no witness'); continue
    X = runs[sid]['fixed']['3']['X']; den = w['den']
    if den == 'ld100': Xq = [[F(x).limit_denominator(100) for x in r] for r in X]
    else: Xq = [[F(round(x * den), den) for x in r] for r in X]
    Xq = [[x * 2 / sum(abs(y) for y in r) for x in r] for r in Xq]
    assert all(sum(abs(x) for x in r) == 2 for r in Xq)
    L = Lr(S[sid]['residues'], p, F(3))
    mn = min(sum(abs(sum(F(cc[i], p) * Xq[i][k] for i in range(n))) for k in range(n)) for cc in L)
    dp = abs(det(Xq)) / p
    ok = mn >= 2 and dp < T
    res[sid] = dict(L3=len(L), stored_L3=c['L3'], min_norm=str(mn), det_over_p=str(dp), stored=w['det_over_p'], ok=ok)
    print(sid, c['cls'], p, 'L3', len(L), c['L3'], 'min', float(mn), 'det/p', dp if dp.denominator < 10**8 else float(dp), 'match', str(dp) == w['det_over_p'], 'OK' if ok else 'FAIL', flush=True)
json.dump(res, open('vwit.json', 'w'), indent=0)
ok = [s for s, r in res.items() if r and r['ok']]
print('witnesses OK', len(ok), 'det 0:', sum(1 for s in ok if res[s]['det_over_p'] == '0'), 'none:', [s for s, r in res.items() if r is None])
