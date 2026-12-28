"""Classify the n = 5 strata with p >= 5 from results/info5.json (exact structure) and results/triage5.jsonl ([Num]
relaxation values), produce exact rational witnesses where a relaxation value is below T, and write
results/classes5.json and results/table5.md.  Usage: python3 analyze.py [--witness]"""
import sys, json, os
from fractions import Fraction as F
from collections import Counter, defaultdict
import numpy as np
from common import HERE, T5, load_strata
from relax import make_list

Tf = float(T5)
info = {r['id']: r for r in json.load(open(f'{HERE}/results/info5.json'))['strata']}
runs = {}
for line in open(f'{HERE}/results/triage5.jsonl'):
    o = json.loads(line); runs[o['id']] = o
LOCMIN = {25: 0.4022166830572647, 26: 0.40421257906533026, 37: 0.4062324340702094, 47: 0.40772730193175977,
          45: 0.4084098920251464, 39: 0.4107428382713808, 38: 0.4123158436841406, 79: 0.4132965400209623}
DEG = 1e-6


def exact_feasible(X, Cint, p, dens=(None, 1000, 10 ** 6, 10 ** 12)):
    """Try rational roundings of X; rows renormalised exactly to l1 = 2; check ||cX||_1 >= 2 exactly on the list.
    Returns (den, |det X|/p as Fraction) for the first rounding that is exactly feasible, else None."""
    import sympy
    n = len(X)
    for den in dens:
        if den is None:
            Xq = [[F(x).limit_denominator(100) for x in row] for row in X]
        else:
            Xq = [[F(int(round(x * den)), den) for x in row] for row in X]
        if any(sum(abs(y) for y in row) == 0 for row in Xq):
            continue
        Xq = [[x * 2 / sum(abs(y) for y in row) for x in row] for row in Xq]
        ok = True
        for c in Cint:
            v = sum(abs(sum(F(int(c[i]), p) * Xq[i][k] for i in range(n) if c[i])) for k in range(n))
            if v < 2:
                ok = False; break
        if ok:
            d = abs(sympy.Matrix(Xq).det())
            return (den or 'ld100'), F(int(d.p), int(d.q)) / p, Xq
    return None


def classify(r, o):
    if r['block_excl']:
        return 'a'
    if o is None or 'error' in o:
        return '?'
    v3 = vstar(o, '3')
    if v3 is None:
        return '?'
    if v3 < DEG:
        return 'e'
    if v3 <= Tf:
        return 'd'
    if v3 < 1.02 * Tf:
        return 'c'
    return 'b'


def vstar(o, r):
    """Best upper estimate of the r-list relaxation minimum: the fixed-list search value, or the adaptive minimiser
    (admissible, hence feasible for every list) if lower."""
    v = o['fixed'][r]['best']; a = o['adaptive']['best']
    c = [x for x in (v, a) if x is not None]
    return min(c) if c else None


def smallest_r(o):
    for r in ('2', '5/2', '3'):
        v = vstar(o, r)
        if v is not None and v > Tf:
            return r
    return None


if __name__ == '__main__':
    wit = '--witness' in sys.argv
    S = load_strata(5)
    rows = []
    for sid, r in sorted(info.items()):
        if r['p'] < 5:
            continue
        o = runs.get(sid)
        cl = classify(r, o)
        row = dict(id=sid, p=r['p'], typ=r['typ'], comps=r['comps'], eff_dim=r['eff_dim'], cls=cl,
                   block_bound=r['block_bound'])
        if o is not None and 'fixed' in o:
            for k in ('2', '5/2', '3'):
                row['v' + k] = vstar(o, k)
                row['vsearch' + k] = o['fixed'][k]['best']
            row['ada'] = o['adaptive']['best']
            row['ada_nfail'] = o['adaptive']['nfail']
            row['r_clear'] = smallest_r(o)
            row['L3'] = o['fixed']['3']['size']
        if sid in LOCMIN:
            row['locmin'] = LOCMIN[sid]
        rows.append(row)
    if wit:
        for row in rows:
            if row['cls'] in ('d', 'e'):
                o = runs[row['id']]; s = S[row['id']]
                Cint = make_list(s['residues'], s['p'], 5, F(3))
                X = o['fixed']['3']['X']
                w = exact_feasible(X, Cint, s['p'])
                row['witness'] = None if w is None else {'den': w[0], 'det_over_p': str(w[1]), 'float': float(w[1])}
                print(row['id'], row['cls'], row['witness'], flush=True)
    json.dump(rows, open(f'{HERE}/results/classes5.json', 'w'), indent=0)
    C = Counter(r['cls'] for r in rows)
    print('classes:', sorted(C.items()))
    byp = defaultdict(Counter)
    for r in rows:
        byp[r['p']][r['cls']] += 1
    for p in sorted(byp):
        print(p, dict(byp[p]))

    # markdown tables
    def f4(x):
        return '-' if x is None else ('0' if x < DEG else f'{x:.4f}')
    L = ['| id | p | type | blocks | eff dim | v_2 | v_5/2 | v_3 | margin v_3/T-1 | adaptive m est. | class |',
         '|---|---|---|---|---|---|---|---|---|---|---|']
    for r in sorted(rows, key=lambda r: (r['cls'], r['eff_dim'], r['id'])):
        if r['cls'] == 'a':
            continue
        mg = '-' if r.get('v3') is None or r['v3'] < DEG else f"{100*(r['v3']/Tf-1):+.1f}%"
        L.append(f"| {r['id']} | {r['p']} | {r['typ']} | {'+'.join(map(str, r['comps']))} | {r['eff_dim']} | {f4(r.get('v2'))} | "
                 f"{f4(r.get('v5/2'))} | {f4(r.get('v3'))} | {mg} | {f4(r.get('ada'))} | {r['cls']} |")
    open(f'{HERE}/results/table5.md', 'w').write('\n'.join(L) + '\n')
    # per-class/eff-dim summary
    ed = defaultdict(Counter)
    for r in rows:
        ed[r['cls']][r['eff_dim']] += 1
    for c in sorted(ed):
        print('class', c, 'eff_dim', sorted(ed[c].items()))
    ad = [r for r in rows if r.get('ada') is not None]
    print('adaptive estimates: n', len(ad), 'min', min(r['ada'] for r in ad), 'below T:', [r['id'] for r in ad if r['ada'] <= Tf])
    print('within 3%/5%/10% of T:', sum(r['ada'] < 1.03 * Tf for r in ad), sum(r['ada'] < 1.05 * Tf for r in ad), sum(r['ada'] < 1.10 * Tf for r in ad))
    inc = [r['id'] for r in rows if r.get('vsearch3') is not None and r.get('ada') is not None and r['vsearch3'] > r['ada'] + 1e-6]
    print('fixed-list search above adaptive (search misses):', len(inc))
