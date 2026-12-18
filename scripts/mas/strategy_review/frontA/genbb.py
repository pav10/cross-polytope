"""Generic certified box B&B for a stratum with each frame row on a closed face of the l1 sphere of radius 2.
rows: list of 4 (support tuple, sign tuple).  Row r = sum_{i<m-1} s_i v_j e_{t_i} + s_{m-1} (2 - sum v) e_{t_{m-1}}.
Uses the repository engine scripts/stratum15_bb/{bbgen,bbcertgen}.py unchanged (read-only import)."""
import os as _os
_REPO = _os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))))
import sys, json, itertools
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, _os.path.join(_REPO, 'scripts/stratum15_bb'))
from bbgen import Problem
from bbcertgen import Cert
STRATA = json.load(open(_os.path.join(_REPO, 'data/strata.json')))

def gamma_vectors(sid, bound, keep_int=True):
    st = [s for s in STRATA if s['id'] == sid][0]; p = st['p']; out = set(); K = int(bound) + 2
    for r in st['residues']:
        for z in itertools.product(range(-K, K + 1), repeat=4):
            c = tuple(Fr(a, p) + k for a, k in zip(r, z)); n = sum(abs(x) for x in c)
            if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                if not keep_int and all(x.denominator == 1 for x in c): continue
                out.add(max(c, tuple(-x for x in c)))
    return p, sorted(out, key=lambda c: (sum(abs(x) for x in c), c))

def build(rows, CVF, TH, extra=()):
    nv = sum(len(T) - 1 for T, _ in rows)
    E = np.zeros((4, 4, nv), dtype=int); e0 = np.zeros((4, 4), dtype=int); A0 = []; b0 = []; j = 0
    for r, (T, s) in enumerate(rows):
        m = len(T); js = list(range(j, j + m - 1)); j += m - 1
        for i in range(m - 1): E[r, T[i], js[i]] = s[i]
        for jj in js: E[r, T[m - 1], jj] = -s[m - 1]
        e0[r, T[m - 1]] = 2 * s[m - 1]
        if m >= 2:
            row = np.zeros(nv, dtype=int); row[js] = 1; A0.append(row); b0.append(2)
    for row, q in extra: A0.append(np.array(row, dtype=int)); b0.append(q)
    if not A0: A0 = [np.zeros(nv, dtype=int)]; b0 = [0]
    A0 = np.array(A0); b0 = np.array(b0)
    P = Problem(E.astype(float), e0.astype(float), [[float(t) for t in c] for c in CVF], A0.astype(float), b0.astype(float),
                np.zeros(nv), np.full(nv, 2.), float(TH))
    C = Cert(P, E, [[Fr(int(z)) for z in r] for r in e0], CVF, [[Fr(int(z)) for z in r] for r in A0], [Fr(int(z)) for z in b0],
             [Fr(0)] * nv, [Fr(2)] * nv, Fr(TH))
    return P, C
