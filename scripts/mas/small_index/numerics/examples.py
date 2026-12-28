"""Collect the certified strict local minima with max-det index p >= PMIN (default 5) from summary files,
re-certify each from its stored contacts (certify.py, exact), identify the stratum of every max-det frame
(Gamma = Z^n T^{-1} for the frame T of contact coefficient rows), and write examples_p_ge5.json.
Usage: python3 examples.py OUT.json summary1.json [summary2.json ...]"""
import sys, os, json, itertools
import numpy as np
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(REPO, 'scripts/mas/higher_dim'))
from certify import certify_line, int_det
from strata_n import Sym
import sympy as sp

PMIN = int(os.environ.get('PMIN', 5))
strata = {}
for n, fn in ((4, os.path.join(REPO, 'data/strata.json')), (5, os.path.join(REPO, 'scripts/mas/strategy_review/frontD/s5.json'))):
    S = json.load(open(fn)); S = S['strata'] if isinstance(S, dict) else S
    strata[n] = [(s.get('id', i), s['p'], s['residues']) for i, s in enumerate(S)]
canon_cache = {}


def stratum_of(T, n):
    """Gamma = Z^n T^{-1}; group G = Gamma/Z^n as residues mod p; canonical key; stratum id."""
    p = abs(int_det(T))
    Ti = sp.Matrix(T).inv()
    gens = [[int((Ti[i, j] * p) % p) for j in range(n)] for i in range(n)]
    G = set([tuple([0] * n)]); frontier = list(G)
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = tuple((a + b) % p for a, b in zip(g, h))
                if x not in G: G.add(x); new.append(x)
        frontier = new
    assert len(G) == p
    sym = Sym(n)
    key = sym.canon(np.array(sorted(G)), p)
    if (n, p) not in canon_cache:
        canon_cache[(n, p)] = {sym.canon(np.array(r), p): sid for sid, pp, r in strata[n] if pp == p}
    return canon_cache[(n, p)].get(key)


out = []
for fn in sys.argv[2:]:
    for r in json.load(open(fn))['minima']:
        if r['p'] < PMIN or r.get('cert', {}).get('status') != 'CERTIFIED':
            continue
        c = certify_line({'n': r['n'], 'contacts': r['contacts'], 'Y': r['Y']})
        assert c['status'] == 'CERTIFIED' and c['p'] == r['p'], c
        n = r['n']; C = r['contacts']
        sids = {}
        for T in itertools.combinations(C, n):
            if abs(int_det(T)) == r['p']:
                sid = stratum_of(list(T), n)
                sids[str(sid)] = sids.get(str(sid), 0) + 1
        e = {'n': n, 'det': c['det'], 'p': c['p'], 'pairs': c['pairs'], 'rank': c['rank'], 'facedim': c['facedim'],
             'nframes': c['nframes'], 'frame_strata': sids, 'lambda_min': c['lambda_min'], 'hess_min': c['hess_min'],
             'next_norm': c['next_norm'], 'found_count': r['count'], 'contacts': C, 'Y': r['Y']}
        out.append(e)
        print(f"n={n} det={e['det']:.8f} p={e['p']} pairs={e['pairs']} rank={e['rank']} facedim={e['facedim']} "
              f"frames={e['nframes']} strata={sids} lam_min={e['lambda_min']:.3g} hess_min={e['hess_min']}", flush=True)
out.sort(key=lambda e: (e['n'], e['det']))
json.dump(out, open(sys.argv[1], 'w'))
print('written', len(out))
