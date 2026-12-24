"""Lean data for stratum 8 (paper v1n, Lemma D1-comp8) from the certified box trees of
scripts/mas/strategy_review/frontA/s8.py (bbcertgen leaves with certificates vdet/vinf/lpinf/lpdet).

Scaling: parameters v' = S v with S = 5 * 2^24, so all box endpoints and centres are integers and the
threshold S^4 * 81/25 is an integer.  Xs(v') = S X(v) has entries S e0 + E v'.  Every leaf is re-checked
here with the integer tests of lean/CrossPolytope/BoxSearch.lean (`leaf`), and the tree is replayed
(depth first, left child first) against the leaf set.  Output: lean/CrossPolytope/D1S8Data*.lean.
usage: lean_d1s8_data.py [case ...]   (default: all 112; prints statistics)"""
import sys, pickle, itertools
from fractions import Fraction as Fr
from math import lcm
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
FA = ROOT / 'scripts/mas/strategy_review/frontA'
sys.path.insert(0, str(FA)); sys.path.insert(0, str(ROOT / 'scripts/stratum15_bb'))
import s8 as S8
from genbb import build

S = 5 * 2 ** 24
TH = Fr(81, 25)
THS = S ** 4 * TH; assert THS.denominator == 1; THS = int(THS)
DEN = lcm(*[x.denominator for c in S8.CVF for x in c]); assert DEN == 2
CNUM = [[int(x * DEN) for x in c] for c in S8.CVF]
BND = 2 * DEN * S

# ---------------------------------------------------------------- the Lean checker, in Python
def evals(a, lo, hi):
    if not lo: return list(a)
    k = len(a) // 2; a0, a1 = a[:k], a[k:]
    return (evals([x + lo[0] * y for x, y in zip(a0, a1)], lo[1:], hi[1:]) +
            evals([x + hi[0] * y for x, y in zip(a0, a1)], lo[1:], hi[1:]))
def peval(a, v):
    for x in v:
        k = len(a) // 2; a = [p + x * q for p, q in zip(a[:k], a[k:])]
    return a[0]
def aff_coef(a, c):
    if not a: return [c]
    return aff_coef(a[1:], c) + [a[0]] + [0] * (2 ** (len(a) - 1) - 1)
def lmin(a, lo, hi): return sum(min(x * l, x * h) for x, l, h in zip(a, lo, hi))
def lmax(a, lo, hi): return sum(max(x * l, x * h) for x, l, h in zip(a, lo, hi))

class Prob:
    def __init__(s, E, A, C, bnd, th, P):
        s.E, s.A, s.C, s.bnd, s.th, s.P = E, A, C, bnd, th, P
    def form(s, c, k):
        return (sum(c[r] * s.E[r][k][0] for r in range(4)),
                [sum(c[r] * s.E[r][k][1][j] for r in range(4)) for j in range(len(s.E[0][0][1]))])
    def relax(s, c, lo, hi):
        r = [0] * len(lo); rho = s.bnd
        for k in range(4):
            f = s.form(c, k); L = f[0] + lmin(f[1], lo, hi); U = f[0] + lmax(f[1], lo, hi)
            t = 1 if L >= 0 else (-1 if U <= 0 else 0)
            if t == 0: rho -= max(-L, U)
            else: r = [x + t * y for x, y in zip(r, f[1])]; rho -= t * f[0]
        return r, rho
    def row(s, lo, hi, i):
        if i < len(s.A): a, b = s.A[i]; return [-x for x in a], -b
        return s.relax(s.C[i - len(s.A)], lo, hi)
    def comb(s, lo, hi, ys):
        r = [0] * len(lo); rho = 0
        for i, l in ys:
            assert l >= 0
            ri, pi = s.row(lo, hi, i); r = [x + l * y for x, y in zip(r, ri)]; rho += l * pi
        return r, rho
    def leaf(s, lo, hi, tag):
        kind = tag[0]
        if kind == 'c1': a, b = s.A[tag[1]]; return b < lmin(a, lo, hi)
        if kind == 'c2': return all((s.th < x) if tag[1] else (x < -s.th) for x in evals(s.P, lo, hi))
        if kind == 'c3s':
            c = s.C[tag[1]]; t = 0
            for k in range(4):
                f = s.form(c, k); t += max(f[0] + lmax(f[1], lo, hi), -(f[0] + lmin(f[1], lo, hi)))
            return t < s.bnd
        if kind == 'c4':
            r, rho = s.comb(lo, hi, tag[1]); return lmax(r, lo, hi) < rho
        if kind == 'c5':
            _, pos, M, G, ys = tag; r, rho = s.comb(lo, hi, ys); eta = 1 if pos else -1
            v0 = [(l + h) // 2 for l, h in zip(lo, hi)]
            base = M * peval(s.P, v0) - sum(g * x for g, x in zip(G, v0))
            R = max([0] + [abs(w - base) for w in evals([M * x - y for x, y in zip(s.P, aff_coef(G, 0))], lo, hi)])
            return 0 < M and M * s.th < eta * base - R + lmin([eta * g - x for g, x in zip(G, r)], lo, hi) + rho
        raise ValueError(kind)

def det4(a):
    def d3(c):
        x, y, z = c
        return (a[1][x] * (a[2][y] * a[3][z] - a[2][z] * a[3][y]) - a[1][y] * (a[2][x] * a[3][z] - a[2][z] * a[3][x])
                + a[1][z] * (a[2][x] * a[3][y] - a[2][y] * a[3][x]))
    return a[0][0] * d3((1, 2, 3)) - a[0][1] * d3((0, 2, 3)) + a[0][2] * d3((0, 1, 3)) - a[0][3] * d3((0, 1, 2))

def mobius(f, n):
    """Coefficients (index sum bit_j 2^(n-1-j)) of the multilinear interpolant of f on {0,1}^n."""
    coef = []
    for bits in itertools.product([0, 1], repeat=n):
        Sset = [j for j in range(n) if bits[j]]; s = 0
        for sub in itertools.product([0, 1], repeat=len(Sset)):
            T = [0] * n
            for j, b in zip(Sset, sub): T[j] = b
            s += (-1) ** (len(Sset) - sum(sub)) * f(T)
        coef.append(s)
    return coef

def problem(ci):
    rows = S8.CASES[ci]
    P_, C_ = build(rows, S8.CVF, TH)
    nv = C_.nv; assert nv == 4
    E = [[(int(C_.e0F[r][k]) * S, [int(C_.Ei[r, k, j]) for j in range(nv)]) for k in range(4)] for r in range(4)]
    A = [([int(x) for x in a], int(b) * S) for a, b in zip(C_.A0F, C_.b0F)]
    Xs = lambda v: [[E[r][k][0] + sum(E[r][k][1][j] * v[j] for j in range(nv)) for k in range(4)] for r in range(4)]
    P = mobius(lambda b: det4(Xs(b)), nv)
    return Prob(E, A, CNUM, BND, THS, P), C_

def convert(pr, C_, lo, hi, cert):
    kind = cert[0]
    if kind == 'vdet':
        return ('c2', C_.dex([Fr(x, S) for x in lo]) > 0)
    if kind == 'vinf':
        return ('c3s', cert[1])
    nA = len(pr.A)
    rat = lambda z: Fr(max(0., float(z))).limit_denominator(10 ** 9)
    if kind == 'lpinf':
        y = [rat(z) for z in cert[1][:nA + len(pr.C)]]
        K = lcm(*[t.denominator for t in y if t]) * DEN
        ys = [(i, int(t * K / (DEN if i >= nA else 1))) for i, t in enumerate(y) if t]
        return ('c4', ys)
    sg, gf, yf = cert[1], cert[2], cert[3]
    g = [Fr(float(z)).limit_denominator(10 ** 6) for z in gf]; y = [rat(z) for z in yf[:nA + len(pr.C)]]
    M = lcm(*([t.denominator for t in g] + [t.denominator for t in y if t]))
    G = [g_ * M * S ** 3 for g_ in g]; assert all(x.denominator == 1 for x in G)
    K = M * S ** 3
    ys = [(i, t * K / (DEN if i >= nA else 1)) for i, t in enumerate(y) if t]
    assert all(l.denominator == 1 for _, l in ys)
    return ('c5', sg > 0, M, [int(x) for x in G], [(i, int(l)) for i, l in ys])

def case_tags(ci):
    pr, C_ = problem(ci)
    L = pickle.load(open(FA / f's8cert/case_{ci}.pkl', 'rb'))
    leaves = {}
    for lo, hi, cert in L:
        key = tuple(int(x * S) for x in lo) + tuple(int(x * S) for x in hi)
        assert all((x * S).denominator == 1 for x in list(lo) + list(hi))
        leaves[key] = cert
    tags = []; used = 0; fails = 0
    def go(lo, hi):
        nonlocal used, fails
        key = tuple(lo) + tuple(hi)
        if key in leaves:
            used += 1
            t = convert(pr, C_, lo, hi, leaves[key])
            if not pr.leaf(lo, hi, t): fails += 1
            tags.append(t); return
        w = [h - l for l, h in zip(lo, hi)]; j = w.index(max(w)); mid = (lo[j] + hi[j]) // 2
        assert w[j] >= 2
        tags.append(('cut', j))
        h2 = list(hi); h2[j] = mid; l3 = list(lo); l3[j] = mid
        go(lo, h2); go(l3, hi)
    go([0] * 4, [2 * S] * 4)
    assert used == len(leaves), (used, len(leaves))
    return pr, tags, fails

def lean_tag(t):
    k = t[0]
    if k == 'cut': return f'.cut {t[1]}'
    if k == 'c2': return f'.c2 {"true" if t[1] else "false"}'
    if k == 'c3s': return f'.c3s {t[1]}'
    ys = lambda L: '[' + ', '.join(f'({i}, {l})' for i, l in L) + ']'
    if k == 'c4': return f'.c4 {ys(t[1])}'
    return f'.c5 {"true" if t[1] else "false"} {t[2]} [{", ".join(map(str, t[3]))}] {ys(t[4])}'

def code(ci):
    """The Lean `Code` of a case: a = (|A| = 2), u_k = (k in A2), t_k = (sign of column k in rows 2-3 is +)."""
    rows = S8.CASES[ci]
    a = len(rows[0][0]) == 2
    assert rows[0][0] in [(0,), (0, 1)] and all(x == 1 for x in rows[0][1] + rows[1][1])
    u = [k in rows[2][0] for k in range(4)]
    t = [None] * 4
    for T, sg in rows[2:]:
        for k, x in zip(T, sg): t[k] = x > 0
    return a, u, t

def lean_layout(a, u, t):
    """Python mirror of `sgOf`, `lastOf`, `srcL`, `mkE`, `mkA` (lean/CrossPolytope/D1S8Defs.lean)."""
    inA = lambda k: k == 0 or (a and k == 1)
    bs = lambda b: 1 if b else -1
    sg = [[1 if inA(k) else 0 for k in range(4)], [0 if inA(k) else 1 for k in range(4)],
          [bs(t[k]) if u[k] else 0 for k in range(4)], [0 if u[k] else bs(t[k]) for k in range(4)]]
    last = [max([k for k in range(4) if sg[r][k]] or [0]) for r in range(4)]
    src = [(r, k) for r in range(4) for k in range(4) if sg[r][k] and k != last[r]]
    assert len(src) == 4
    E = []
    for r in range(4):
        row = []
        for k in range(4):
            if sg[r][k] == 0: row.append((0, [0] * 4))
            elif k == last[r]: row.append((sg[r][k] * 2 * S, [-sg[r][k] if src[j][0] == r else 0 for j in range(4)]))
            else: row.append((0, [sg[r][k] if src[j] == (r, k) else 0 for j in range(4)]))
        E.append(row)
    A = [([1 if src[j][0] == r else 0 for j in range(4)], 2 * S) for r in range(4) if any(q[0] == r for q in src)]
    return E, A

def lean_case(ci, pr, tags):
    a, u, t = code(ci)
    E, A = lean_layout(a, u, t)
    assert E == [list(r) for r in pr.E] and A == [tuple(x) for x in pr.A], ci
    assert pr.bnd == 4 * S and pr.th == S ** 4 * 81 // 25
    b = lambda x: 'true' if x else 'false'
    cd = '⟨' + ', '.join(b(x) for x in [a] + u + t) + '⟩'
    Es = '![' + ', '.join('![' + ', '.join(f'({c}, [{", ".join(map(str, v))}])' for c, v in row) + ']'
                          for row in pr.E) + ']'
    As = '[' + ', '.join(f'([{", ".join(map(str, v))}], {w})' for v, w in pr.A) + ']'
    return (f'def p{ci} : Prob :=\n  ⟨{Es},\n   {As},\n   C8, {pr.bnd}, {pr.th},\n'
            f'   [{", ".join(map(str, pr.P))}]⟩\n\n'
            f'def T{ci} : List Tag := [{", ".join(lean_tag(t) for t in tags)}]\n\n'
            f'theorem solved{ci} : Solved8 {cd} :=\n'
            f'  ⟨p{ci}, T{ci}, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩\n\n')

HEAD = """import CrossPolytope.D1S8Defs

/-! # Stratum 8, cases {cs} (generated by scripts/lean_d1s8_data.py; do not edit)

Each theorem `solvedN` is checked by `decide +kernel`: the box problem of case `N` agrees with the
layout of its sign pattern, is well formed, and its bisection tree closes (paper v1n, Lemma D1-comp8).
-/

namespace BoxSearch

"""

def write_files(groups):
    """groups: list of lists of case indices -> lean/CrossPolytope/D1S8Data{i}.lean."""
    tot = 0
    for gi, cs in enumerate(groups):
        out = [HEAD.replace('{cs}', f'{cs[0]}-{cs[-1]}' if cs == list(range(cs[0], cs[-1] + 1)) else str(cs))]
        for ci in cs:
            pr, tags, fails = case_tags(ci)
            assert fails == 0, ci
            tot += len(tags)
            out.append(lean_case(ci, pr, tags))
        out.append('end BoxSearch\n')
        (ROOT / f'lean/CrossPolytope/D1S8Data{gi}.lean').write_text(''.join(out))
        print('file', gi, cs[0], '-', cs[-1], flush=True)
    print('total nodes', tot)

def write_cases(nfiles):
    b = lambda x: 'true' if x else 'false'
    codes = ['⟨' + ', '.join(b(x) for x in [a] + u + t) + '⟩' for a, u, t in map(code, range(112))]
    assert len(set(codes)) == 112
    imp = '\n'.join(f'import CrossPolytope.D1S8Data{i}' for i in range(nfiles))
    (ROOT / 'lean/CrossPolytope/D1S8Cases.lean').write_text(f'''{imp}

/-! # Stratum 8: the list of the 112 cases (generated by scripts/lean_d1s8_data.py; do not edit) -/

namespace BoxSearch

/-- The 112 cases of Lemma D1-cases8, in the order of scripts/mas/strategy_review/frontA/s8.py. -/
def cases8 : List Code := [{", ".join(codes)}]

theorem all_solved : ∀ c ∈ cases8, Solved8 c := by
  simp only [cases8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨{", ".join(f"solved{i}" for i in range(112))}⟩

end BoxSearch
''')

if __name__ == '__main__':
    if sys.argv[1:2] == ['--write']:
        k = int(sys.argv[2]) if len(sys.argv) > 2 else 8
        write_files([list(range(i, min(i + 112 // k + (112 % k > 0), 112))) for i in range(0, 112, 112 // k + (112 % k > 0))])
        write_cases(k)
        sys.exit()
    if sys.argv[1:2] == ['--test']:
        cs = [int(a) for a in sys.argv[2:]]
        out = [HEAD.replace('{cs}', str(cs))] + [lean_case(ci, *case_tags(ci)[:2]) for ci in cs] + ['end BoxSearch\n']
        Path('/tmp/claude-0/s/358094116632/scratchpad/d1/Test.lean').write_text(''.join(out)); sys.exit()
    cs = [int(a) for a in sys.argv[1:]] or range(112)
    tot = 0; bad = 0
    for ci in cs:
        pr, tags, fails = case_tags(ci)
        tot += len(tags); bad += fails
        print(ci, len(tags), 'nodes', fails, 'leaf failures', flush=True)
        lean_case(ci, pr, tags)
    print('total nodes', tot, 'leaf failures', bad)
