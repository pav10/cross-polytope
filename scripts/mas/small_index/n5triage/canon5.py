"""Canonical forms of contact sets modulo the stabiliser of Gamma (signed permutations of frame coordinates).
Usage: python3 canon5.py results/run5_<sid>.json"""
import sys, json
import numpy as np
from common5 import N, load_strata, Sym
S5 = load_strata()
d = json.load(open(sys.argv[1])); sid = d['sid']; s = S5[sid]; p = s['p']
sym = Sym(N); G0 = {tuple(r) for r in s['residues']}
stab = []
for pm in sym.perms:
    for sg in sym.signs:
        if {tuple(int(sg[k]) * r[pm[k]] % p for k in range(N)) for r in G0} == G0:
            stab.append((pm, sg))
def canon(S):
    best = None
    for pm, sg in stab:
        img = sorted(max(t, tuple(-x for x in t)) for t in (tuple(int(sg[k]) * c[pm[k]] for k in range(N)) for c in S))
        if best is None or img < best: best = img
    return tuple(map(tuple, best))
C = {canon(S) for S in d['sets']}
print(f'stratum {sid}: |stab| = {len(stab)}, raw sets {len(d["sets"])}, canonical {len(C)}, sizes', sorted(len(c) for c in C))
json.dump([list(map(list, c)) for c in sorted(C)], open(sys.argv[1].replace('.json', '_canon.json'), 'w'))
