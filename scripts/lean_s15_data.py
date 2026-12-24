"""Lean data for stratum 15 (paper v1n, Lemma D1-comp15) from the certified box trees of scripts/stratum15_bb/
(results/stratum15_bb/cert15*.pkl, local; regenerate with scripts/stratum15_bb/run_cert.sh).

Scaling: parameters v' = S v with S = 3 * 5 * 2^6 (DEN | S), so all leaf endpoints and centres are integers and the threshold
S^4 * 243/50 is an integer.  Xs(v') = S X(v) has entries S e0 + E v'; tests are DEN c (DEN = 6) with bound
2 DEN S.  Every leaf is re-checked with the integer tests of lean/CrossPolytope/BoxSearch.lean (`leaf`, Python
mirror in lean_d1s8_data.py), and the tree is rebuilt from the root box with the builder's cutting rule (widest
side relative to the root box) and must use every leaf exactly once.
usage: lean_s15_data.py [x1_0 x4_0 x4_1 core_1 core_-1]   (prints statistics)
       lean_s15_data.py --write [--trees DIR]   lean/CrossPolytope/D1S15Data.lean (the five problems, k = 0..4 in
                                                 the order of NAMES) and the trees DIR/tree15_k.txt (default results/
                                                 lean_s15; not committed, 25 MB), one tag per line, for `boxrun15`"""
import sys, pickle
from fractions import Fraction as Fr
from math import lcm
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
BB = ROOT / 'scripts/stratum15_bb'
sys.path.insert(0, str(BB)); sys.path.insert(0, str(ROOT / 'scripts'))
import lean_d1s8_data as L8  # noqa: E402

S = 3 * 5 * 2 ** 6
TH = Fr(243, 50)
THS = S ** 4 * TH; assert THS.denominator == 1; THS = int(THS)
DEN = 6


def axis_problem(case, pat):
    import bb15axis
    from core15_lib import vectors
    P, _ = bb15axis.problem(case, '2', 4.86, pat)
    CVF = [c for c in vectors(Fr(2)) if not (c[0] == 0 and abs(sum(c[1:])) >= 1)]
    nv = P.nv
    E = [[(int(P.e0[r, k]) * S, [int(P.E[r, k, j]) for j in range(nv)]) for k in range(4)] for r in range(4)]
    assert all(P.E[r, k, j] == int(P.E[r, k, j]) and P.e0[r, k] == int(P.e0[r, k])
               for r in range(4) for k in range(4) for j in range(nv))
    A = [([int(x) for x in a], int(b) * S) for a, b in zip(P.A0, P.b0)]
    assert all(x == int(x) for a in P.A0 for x in a) and all(b == int(b) for b in P.b0)
    C = [[int(x * DEN) for x in c] for c in CVF]
    assert all(x * DEN == int(x * DEN) for c in CVF for x in c)
    lo0 = [Fr(int(z)) for z in P.lo0]; hi0 = [Fr(int(z)) for z in P.hi0]
    return E, A, C, lo0, hi0, nv


def make_prob(E, A, C, nv):
    Xs = lambda v: [[E[r][k][0] + sum(E[r][k][1][j] * v[j] for j in range(nv)) for k in range(4)] for r in range(4)]
    P = L8.mobius(lambda b: L8.det4(Xs(b)), nv)
    return L8.Prob(E, A, C, 2 * DEN * S, THS, P)


def convert(pr, lo, hi, cert):
    """A certificate of bbcertgen / bbcert15 (vdet / vinf / lpinf / lpdet) as a Lean tag."""
    kind = cert[0]; nA = len(pr.A); nr = nA + len(pr.C)
    if kind == 'vdet':
        return ('c2', L8.peval(pr.P, lo) > 0)
    if kind == 'vinf':
        return ('c3s', cert[1])
    rat = lambda z: Fr(max(0., float(z))).limit_denominator(10 ** 9)
    if kind == 'lpinf':
        y = [rat(z) for z in cert[1][:nr]]
        K = lcm(*[t.denominator for t in y if t]) * DEN
        ys = [(i, t * K / (DEN if i >= nA else 1)) for i, t in enumerate(y) if t]
        assert all(l.denominator == 1 for _, l in ys)
        return ('c4', [(i, int(l)) for i, l in ys])
    sg, gf, yf = cert[1], cert[2], cert[3]
    g = [Fr(float(z)).limit_denominator(10 ** 6) for z in gf]; y = [rat(z) for z in yf[:nr]]
    M = lcm(*([t.denominator for t in g] + [t.denominator for t in y if t]))
    G = [g_ * M * S ** 3 for g_ in g]; assert all(x.denominator == 1 for x in G)
    K = M * S ** 3
    ys = [(i, t * K / (DEN if i >= nA else 1)) for i, t in enumerate(y) if t]
    assert all(l.denominator == 1 for _, l in ys)
    return ('c5', sg > 0, M, [int(x) for x in G], [(i, int(l)) for i, l in ys])


def tags_of(pr, leaves_raw, lo0, hi0, conv=convert):
    leaves = {}
    for lo, hi, cert in leaves_raw:
        assert all((x * S).denominator == 1 for x in list(lo) + list(hi))
        leaves[tuple(int(x * S) for x in lo) + tuple(int(x * S) for x in hi)] = cert
    scale = [h - l for l, h in zip(lo0, hi0)]
    tags = []; used = 0; fails = []
    stack = [([int(x * S) for x in lo0], [int(x * S) for x in hi0])]
    # depth first, left child first (as BoxSearch.chk)
    def go(lo, hi):
        nonlocal used
        key = tuple(lo) + tuple(hi)
        if key in leaves:
            used += 1
            t = conv(pr, lo, hi, leaves[key])
            if not pr.leaf(lo, hi, t): fails.append((lo, hi, leaves[key][0]))
            tags.append(t); return
        w = [Fr(h - l) / sc for l, h, sc in zip(lo, hi, scale)]
        j = w.index(max(w)); mid = (lo[j] + hi[j]) // 2
        assert (lo[j] + hi[j]) % 2 == 0 and hi[j] - lo[j] >= 2
        tags.append(('cut', j))
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        go(lo, h2); go(l3, hi)
    sys.setrecursionlimit(10000)
    lo, hi = stack[0]; go(lo, hi)
    assert used == len(leaves), (used, len(leaves))
    return tags, fails


def core_problem(sg):
    import bbcert15 as BC
    E_, e0 = BC.AFF[sg]
    E = [[(int(e0[r, k]) * S, [int(E_[r, k, j]) for j in range(8)]) for k in range(4)] for r in range(4)]
    A = [(list(a), b * S) for a, b in BC.BASE]
    C = [[int(x * DEN) for x in c] for c in BC.CVF]
    assert all(x * DEN == int(x * DEN) for c in BC.CVF for x in c)
    lo0 = [Fr(0)] * 8; hi0 = [Fr(z) for z in (1, 2, 2, 2, 2, 2, 2, 1)]
    if sg == -1: lo0[0], hi0[0] = Fr(-1), Fr(0)
    return E, A, C, lo0, hi0, 8


def core_convert(pr, lo, hi, cert):
    """bbcert15 certificates (for f = -det X): multipliers keyed 's0'-'s2' (rows of A) or by test index."""
    nA = len(pr.A)
    idx = lambda key: int(key[1]) if isinstance(key, str) else nA + key
    def arr(d):
        y = [0.] * (nA + len(pr.C))
        for key, val in d.items(): y[idx(key)] = val
        return y
    kind = cert[0]
    if kind == 'vinf':
        t = ('c3s', cert[1])
        return t if pr.leaf(lo, hi, t) else ('c4', [(nA + cert[1], 1)])
    if kind == 'lpinf':
        return convert(pr, lo, hi, ('lpinf', arr(cert[1])))
    if kind == 'lpdet':   # bbcert15's detX is -det X: flip the sign and the gradient
        return convert(pr, lo, hi, ('lpdet', -cert[1], [-z for z in cert[2]], arr(cert[3])))
    return convert(pr, lo, hi, cert)


def core_case(name):
    sg = int(name.split('_')[1])
    E, A, C, lo0, hi0, nv = core_problem(sg)
    pr = make_prob(E, A, C, nv)
    L = pickle.load(open(ROOT / f'results/stratum15_bb/cert15_{sg}.pkl', 'rb'))
    tags, fails = tags_of(pr, L, lo0, hi0, core_convert)
    return pr, tags, fails, lo0, hi0


def case(name):
    return core_case(name) if name.startswith('core') else axis_case(name)


def axis_case(name):
    case, pat = name.split('_')
    E, A, C, lo0, hi0, nv = axis_problem(case, int(pat))
    pr = make_prob(E, A, C, nv)
    L = pickle.load(open(ROOT / f'results/stratum15_bb/cert15{case}_{pat}.pkl', 'rb'))
    tags, fails = tags_of(pr, L, lo0, hi0)
    return pr, tags, fails, lo0, hi0


NAMES = ['core_1', 'core_-1', 'x1_0', 'x4_0', 'x4_1']


def lean_int(x):
    return f'({x})' if x < 0 else str(x)


def lean_prob(name, pr, lo, hi):
    ls = lambda xs: '[' + ', '.join(map(lean_int, xs)) + ']'
    E = 'mkE15 [' + ', '.join('[' + ', '.join(f'({lean_int(e[0])}, {ls(e[1])})' for e in row) + ']' for row in pr.E) + ']'
    A = '[' + ', '.join(f'({ls(a)}, {lean_int(b)})' for a, b in pr.A) + ']'
    C = '[' + ', '.join('v4 ' + ' '.join(map(lean_int, c)) for c in pr.C) + ']'
    n = name.replace("-", "m")
    return (f'/-- Stratum 15, problem `{name}`. -/\n'
            f'def E15_{n} : Fin 4 → Fin 4 → ℤ × List ℤ := {E}\n'
            f'def A15_{n} : List (List ℤ × ℤ) := {A}\n'
            f'def C15_{n} : List (Fin 4 → ℤ) := {C}\n'
            f'def P15_{n} : List ℤ := {ls(pr.P)}\n'
            f'def p15_{n} : Prob := ⟨E15_{n}, A15_{n}, C15_{n}, {pr.bnd}, {pr.th}, P15_{n}⟩\n'
            f'def lo15_{n} : List ℤ := {ls(lo)}\ndef hi15_{n} : List ℤ := {ls(hi)}\n')


def tag_line(t):
    k = t[0]
    if k in ('cut', 'c1', 'c3s'): return f'{k} {t[1]}'
    if k == 'c2': return f'c2 {int(t[1])}'
    flat = lambda ys: ' '.join(f'{i} {l}' for i, l in ys)
    if k == 'c4': return f'c4 {flat(t[1])}'.rstrip()
    return f'c5 {int(t[1])} {t[2]} {len(t[3])} {" ".join(map(str, t[3]))} {flat(t[4])}'.rstrip()


def write(trees):
    if trees is not None: trees = Path(trees); trees.mkdir(parents=True, exist_ok=True)
    out = ['-- Generated by scripts/lean_s15_data.py --write. Do not edit.', 'import CrossPolytope.BoxSearch', '',
           '/-! Stratum 15 (Lemma D1-comp15): the five box problems, parameters scaled by `S = 960`. -/', '',
           'namespace BoxSearch.S15', '', 'local notation "ℤ" => Int', '',
           '/-- The vector `(a, b, c, d)` (no Mathlib, so that `boxrun15` compiles without it). -/',
           'def v4 (a b c d : ℤ) : Fin 4 → ℤ := fun i => [a, b, c, d].getD i.val 0', '',
           '/-- The entries of `Xs` from a table of rows. -/',
           'def mkE15 (t : List (List (ℤ × List ℤ))) : Fin 4 → Fin 4 → ℤ × List ℤ :=',
           '  fun r k => (t.getD r.val []).getD k.val (0, [])', '']
    for k, name in enumerate(NAMES):
        pr, tags, fails, lo0, hi0 = case(name)
        assert not fails, (name, len(fails))
        lo = [int(x * S) for x in lo0]; hi = [int(x * S) for x in hi0]
        out.append(lean_prob(name, pr, lo, hi))
        if trees is not None: (trees / f'tree15_{k}.txt').write_text('\n'.join(tag_line(t) for t in tags) + '\n')
        print('wrote', name, len(tags), 'tags', flush=True)
    names = ', '.join(f'p15_{n.replace("-", "m")}' for n in NAMES)
    los = ", ".join("lo15_" + n.replace("-", "m") for n in NAMES)
    his = ", ".join("hi15_" + n.replace("-", "m") for n in NAMES)
    out.append(f'def p15 (k : Fin 5) : Prob := [{names}].getD k.val p15_core_1')
    out.append(f'def lo15 (k : Fin 5) : List ℤ := [{los}].getD k.val []')
    out.append(f'def hi15 (k : Fin 5) : List ℤ := [{his}].getD k.val []')
    out += ['', 'end BoxSearch.S15', '']
    (ROOT / 'lean/CrossPolytope/D1S15Data.lean').write_text('\n'.join(out))


if __name__ == '__main__':
    if '--write' in sys.argv:
        a = sys.argv
        write(None if '--no-trees' in a else a[a.index('--trees') + 1] if '--trees' in a else ROOT / 'results/lean_s15')
        sys.exit(0)
    from collections import Counter
    for name in sys.argv[1:] or ['core_1', 'core_-1', 'x1_0', 'x4_0', 'x4_1']:
        pr, tags, fails, lo0, hi0 = case(name)
        print(name, 'tags', len(tags), Counter(t[0] for t in tags), 'fails', len(fails), fails[:3], flush=True)
