"""Rule R5 (induction through the n = 4 exclusions) for n = 5 strata with a 1+4 block pattern.  REPORT §5.

Lemma R5 [P, given the repo's n = 4 results].  Let the forced shell split the frame into an axis row and a 4-block B.
For every subgroup H of G_B (residues supported on B), L_H = (Z^4 + H) X_B is an admissible lattice in (R^4, l1)
(a sublattice of Lambda in the block's coordinate space) and X_B is a frame of minimal vectors of L_H (rows of norm 2
= the minimum), in the n = 4 stratum s(H) of Z^4 + H.  Hence
     |det X_B| >= |H| * b(s(H)),   det Lambda = 2 |det X_B| / p,
with b(s) = 81/100 if s is in cp4.strata.EXCLUDED_REALIZATIONS (every admissible realization of s has det >= 81/100:
STATUS §3, THEORY_REVIEW, BLOCK_COUPLING, FACET_LAYERS, COORDINATE_SECTIONS, COMMON_FACET, STRATUM8, STRATUM15,
PAIR_BOUNDS, STRATUM14_SIGNS), and b(s) = 2/3 otherwise (Minkowski) [or D* conditional on Theorem Z].
Exact; the n = 4 stratum of Z^4 + H is identified by the canonical form of strata_n.Sym(4) against data/strata.json.
Usage: python3 r_induct.py  -> r_induct.json
"""
import os, sys, json
import numpy as np
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'scripts', 'mas', 'higher_dim')); sys.path.insert(0, os.path.join(ROOT, 'src'))
from strata_n import Sym
from cp4.strata import EXCLUDED_REALIZATIONS
from n5common import load, shell, blocks, T, D_COND
from r_blocks import subgroups

sym = Sym(4)
S4 = json.load(open(os.path.join(ROOT, 'data', 'strata.json')))
key4 = {(s['p'], sym.canon(np.array(s['residues']), s['p'])): i for i, s in enumerate(S4)}


def n4_stratum(H, p):
    m = len(H)
    res = np.array([[(x * m // p) % m for x in h] for h in H])
    for h in H:
        assert all((x * m) % p == 0 for x in h)
    return key4[(m, sym.canon(res, m))]


def main():
    out = []
    Rb = {r['id']: r for r in json.load(open('r_blocks.json'))}
    for s in load():
        p, G = s['p'], s['G']
        if p < 5:
            continue
        comps = blocks(shell(G, p, 2))
        if sorted(len(I) for I in comps) != [1, 4]:
            continue
        B = [I for I in comps if len(I) == 4][0]
        GB = {tuple(r[k] % p for k in B) for r in G if all(r[k] % p == 0 for k in range(5) if k not in B)}
        best_u, best_c, arg = F(0), F(0), None
        for H in subgroups(GB, p):
            sid4 = n4_stratum(sorted(H), p)
            bu = F(81, 100) if sid4 in EXCLUDED_REALIZATIONS else F(2, 3)
            bc = F(81, 100) if sid4 in EXCLUDED_REALIZATIONS else D_COND[4]
            vu, vc = 2 * len(H) * bu / p, 2 * len(H) * bc / p
            if vu > best_u:
                best_u, arg = vu, (len(H), sid4)
            best_c = max(best_c, vc)
        rec = dict(id=s['id'], p=p, R1u=Rb[s['id']]['R1u'], R5u=str(best_u), R5c=str(best_c), H=arg,
                   ex_u=best_u > T, ex_c=best_c > T, prev=Rb[s['id']]['ex_u'])
        out.append(rec)
        print(rec, flush=True)
    print('1+4 strata', len(out), '; R5 uncond excludes', sum(r['ex_u'] for r in out), '(R1 had',
          sum(r['prev'] for r in out), '); new:', sum(r['ex_u'] and not r['prev'] for r in out),
          '; cond:', sum(r['ex_c'] for r in out))
    json.dump(out, open('r_induct.json', 'w'), indent=0)


if __name__ == '__main__':
    main()
