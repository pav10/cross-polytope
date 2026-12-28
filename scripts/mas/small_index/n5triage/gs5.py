"""|G_S|: signed permutations P of frame coordinates with Gamma P = Gamma and S P = ±S (the frame-symmetry group used
by faces.py's isomorph rejection), for the stratum-4 set and the circulant's S (stratum 7).  Exact (integers)."""
import json
from common5 import HERE, N, load_strata, Sym
S5 = load_strata(); sym = Sym(N)
def gs(S, sid):
    s = S5[sid]; p = s['p']; G0 = {tuple(r) for r in s['residues']}
    Sc = {max(tuple(c), tuple(-x for x in c)) for c in S}; n = 0
    for pm in sym.perms:
        for sg in sym.signs:
            if {tuple(int(sg[k]) * r[pm[k]] % p for k in range(N)) for r in G0} != G0: continue
            img = {max(t, tuple(-x for x in t)) for t in (tuple(int(sg[k]) * c[pm[k]] for k in range(N)) for c in Sc)}
            n += img == Sc
    return n
S4 = json.load(open(HERE + '/results/run5_4_canon.json'))[0]
print('stratum-4 set: |G_S| =', gs(S4, 4))
