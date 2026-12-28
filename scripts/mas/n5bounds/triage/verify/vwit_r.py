"""Exact L_r witnesses for the r < 3 claims (47 at 5/2, 79 at 2, 45 at 2, 45 at 5/2). Usage: python3 vwit_r.py"""
from fractions import Fraction as F
exec(open(__file__.replace('vwit_r.py', 'vwit.py')).read().split('res = {}')[0])
for sid, r in [(47, '5/2'), (79, '2'), (45, '2'), (45, '5/2')]:
    X = runs[sid]['fixed'][r]['X']; p = S[sid]['p']; L = Lr(S[sid]['residues'], p, F(r))
    for den in ('ld100', 1000, 10**6, 10**9, 10**12):
        Xq = [[F(x).limit_denominator(100) for x in row] for row in X] if den == 'ld100' else [[F(round(x*den), den) for x in row] for row in X]
        if any(sum(abs(y) for y in row) == 0 for row in Xq): continue
        Xq = [[x*2/sum(abs(y) for y in row) for x in row] for row in Xq]
        if min(sum(abs(sum(F(cc[i], p)*Xq[i][k] for i in range(n))) for k in range(n)) for cc in L) >= 2:
            print(sid, r, 'exact witness, den', den, '|L|', len(L), 'det/p', abs(det(Xq))/p); break
    else: print(sid, r, 'no exact witness (stored float', runs[sid]['fixed'][r]['best'], ')')
