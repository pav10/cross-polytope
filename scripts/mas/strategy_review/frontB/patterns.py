import sys, itertools; sys.path.insert(0, '.')
from genbb import *
def signed_perms():
    for perm in itertools.permutations(range(4)):
        for sg in itertools.product([1, -1], repeat=4):
            g = np.zeros((4, 4), int)
            for i in range(4): g[i, perm[i]] = sg[i]
            yield g
SP = list(signed_perms())
def stab(sid):
    st = STRATA[sid]; p = st['p']; res = {tuple(r) for r in st['residues']}
    out = []
    for g in SP:
        if all(tuple(int(t) % p for t in (np.array(r) @ g)) in res for r in res): out.append(g)
    return out
def orbits(sid):
    S = stab(sid)            # acts on frame coords c -> c g ; rows of X: X -> g^T X  (g orthogonal: g^-1 = g^T)
    seen = set(); reps = []
    for bits in itertools.product([1, -1], repeat=16):
        key = bits
        if key in seen: continue
        Sg = np.array(bits).reshape(4, 4); orb = set()
        for g in S:
            A = g.T @ Sg
            for h in SP: orb.add(tuple((A @ h).ravel()))
        seen |= orb; reps.append((Sg, len(orb)))
    return reps, len(S)
if __name__ == '__main__':
    for sid in [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 17]:
        reps, ns = orbits(sid)
        print(sid, 'p', STRATA[sid]['p'], '|Stab|', ns, 'sign-matrix orbits', len(reps), 'sizes', sorted([n for _, n in reps])[:5], '...', flush=True)
