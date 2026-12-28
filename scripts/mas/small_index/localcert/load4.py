"""Loaders for n = 4 B1 leaves (supporting mode) from the repo's pickles."""
import os, sys, pickle, json
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, HERE)
from lc import Leaf

def leaves_from_pickle(path, S=None, p=4):
    R = pickle.load(open(path, 'rb'))
    S = R.get('S', S)
    out = []
    for i, l in enumerate(R['leaves']):
        idx = sorted(l['signs'])
        C = [tuple(Fr(x, p) for x in S[k]) for k in idx]
        sig = [l['signs'][k] for k in idx]
        out.append(Leaf(4, p, C, sig, l['x0'], l['basis'], name=f'{os.path.basename(path)}:{i}'))
    return out, R

def zeta_S():
    z = json.load(open(os.path.join(ROOT, 'data/zeta.json')))
    return [tuple(c) for c in z['S_frame_numerators_over_p_canonical_stratum_coords']]
