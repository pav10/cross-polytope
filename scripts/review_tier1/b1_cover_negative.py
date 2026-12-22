"""Referee test: images of points of closed cells, normalised as in EXACT_B1 §2, must land in a
retained half-open mask (when pair sums are strict), and the class representative's closed cell
must contain an image (EXACT_B1 §4)."""
import pathlib
_ROOT = pathlib.Path(__file__).resolve().parents[2]
import json, random, subprocess, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
import sympy as sp
sys.path.insert(0, str(_ROOT / 'src'))
sys.path.insert(0, str(_ROOT / 'scripts'))
from cp4.faces import AMB, frame_stabilizer, act_frame, _frame_order
from cp4.exact_b1 import reduce_orbits, orbit_key, sign_rows
from cp4.faces import contact_action

ROOT = str(_ROOT)
STRATA = json.load(open(f'{ROOT}/data/strata.json'))
rows = {(r['sid'], r['index']): r for r in map(json.loads, open(f'{ROOT}/results/exact_b1.jsonl'))}
import tempfile
from exact_b1 import build as _build
BIN = str(pathlib.Path(tempfile.mkdtemp()) / 'b1')
_build(BIN)
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def sig(m):
    return [(-1 if m >> j & 1 else 1) for j in range(4)]


def vec(n, Y):
    return [sum(n[k] * Y[k][j] for k in range(4)) for j in range(4)]


def in_closed(C, mask, Y):
    for n, m in zip(C, mask):
        w, s = vec(n, Y), sig(m)
        if sum(a * b for a, b in zip(s, w)) != 1 or any(a * b < 0 for a, b in zip(s, w)):
            return False
    return True


def halfopen_mask(n, Y):
    return sum(1 << j for j, x in enumerate(vec(n, Y)) if x < 0)


def amb(Y, g):
    pm, sg = g  # column action X -> XQ: new column k = sg[k] * old column pm[k]
    return [[sg[k] * Y[i][pm[k]] for k in range(4)] for i in range(4)]


def frame(Y, g):
    pm, sg = g  # X -> PX, (PX)_i = sg_i X_{pm(i)}
    return [[sg[i] * x for x in Y[pm[i]]] for i in range(4)]


def normalise(Y, C):
    # flip columns with negative first-row entry, then sort columns by frame bits (positive first)
    Y = [[(-Y[i][j] if Y[0][j] < 0 else Y[i][j]) for j in range(4)] for i in range(4)]
    key = lambda j: tuple(1 if vec(C[i], Y)[j] < 0 else 0 for i in range(4))
    order = sorted(range(4), key=key, reverse=True)
    return [[Y[i][j] for j in order] for i in range(4)]


def vertices(C, mask, k):
    A_eq, b_eq, A_ub = [], [], []
    for n, m in zip(C, mask):
        s = sig(m)
        A_eq.append([n[a] * s[j] for a in range(4) for j in range(4)]); b_eq.append(1)
        for j in range(4):
            A_ub.append([(-n[a] * s[j] if jj == j else 0) for a in range(4) for jj in range(4)])
    A_eq, A_ub = np.array(A_eq, float), np.array(A_ub, float)
    out = []
    for _ in range(k):
        c = np.random.randn(16)
        r = linprog(c, A_ub=A_ub, b_ub=np.zeros(len(A_ub)), A_eq=A_eq, b_eq=b_eq, bounds=[(-1, 1)] * 16)
        if not r.success:
            continue
        act = [i for i in range(len(A_ub)) if abs(A_ub[i] @ r.x) < 1e-9]
        M = sp.Matrix([list(map(int, row)) for row in A_eq] + [list(map(int, A_ub[i])) for i in act])
        rhs = sp.Matrix(b_eq + [0] * len(act))
        sol, params = M.gauss_jordan_solve(rhs)
        if params.shape[0]:
            continue
        Y = [[Fr(int(sp.fraction(sol[4 * i + j])[0]), int(sp.fraction(sol[4 * i + j])[1])) for j in range(4)] for i in range(4)]
        if in_closed(C, mask, Y):
            out.append(Y)
    return out


def run(sid, idx, npts):
    rec = rows[(sid, idx)]
    S = [tuple(c) for c in rec['S']]
    st = STRATA[sid]
    p = st['p']
    C = [S[i] for i in _frame_order(S, p)]
    pay = f'{len(C)} {p}\n' + ''.join(' '.join(map(str, c)) + '\n' for c in C)
    out = subprocess.run([BIN], input=pay, text=True, capture_output=True, check=True).stdout
    masks = [tuple(map(int, l.split())) for l in out.splitlines()]
    mset = set(masks)
    G = frame_stabilizer(C, st['residues'], p)
    acts = [tuple((i, int(e < 0)) for i, e in contact_action(C, g)) for g in G]
    acts = [a for a in acts if not a[0][1]]
    reps = list(reduce_orbits(C, st, masks))
    repkey = {orbit_key(r, acts): r for r in reps}
    Sset = {c for c in C} | {tuple(-x for x in c) for c in C}
    missing = {tuple(C[i][j] + e * C[k][j] for j in range(4)) for i in range(len(C)) for k in range(i) for e in (1, -1)}
    missing = {v for v in missing if any(v) and v not in Sset}
    stats = dict(points=0, strict=0, in_masks=0, rep_ok=0, ties=0)
    sample = random.sample(masks, min(len(masks), 15))
    for m in sample:
        V = vertices(C, m, npts)
        V += [[[ (a+b)/2 for a,b in zip(r1,r2)] for r1,r2 in zip(V[i],V[j])] for i in range(len(V)) for j in range(i)]
        for Y in V:
            for _ in range(6):
                Yi = amb(frame(Y, random.choice(G)), random.choice(AMB))
                # contacts of the image must be +-C (frame symmetry preserves S)
                Yn = normalise(Yi, C)
                assert all(Yn[0][j] >= 0 for j in range(4))
                hm = tuple(halfopen_mask(n, Yn) for n in C)
                stats['points'] += 1
                stats['ties'] += any(x == 0 for n in C for x in vec(n, Yn))
                strict = all(sum(abs(x) for x in vec(v, Yn)) > 1 for v in missing)
                if strict:
                    stats['strict'] += 1
                    assert hm in mset, ('cover miss', sid, idx, hm)
                    stats['in_masks'] += 1
                    r = repkey[orbit_key(hm, acts)]
                    ok = any(in_closed(C, r, amb(frame(Yn, g), q)) for g in G for q in AMB)
                    assert ok, ('rep miss', sid, idx, hm, r)
                    stats['rep_ok'] += 1
    print(sid, idx, len(masks), len(reps), len(G), stats, flush=True)


if __name__ == '__main__':
    for t in sys.argv[1].split(','):
        sid, idx = map(int, t.split('/'))
        run(sid, idx, 4)
