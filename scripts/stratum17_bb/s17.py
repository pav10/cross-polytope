"""Stratum 17 by the certified box B&B of STRATUM15_BB (engine scripts/stratum15_bb/{bbgen,bbcertgen}.py, unchanged).

Set-up (STRATUM15_BB §5): Gamma_17 = Z^4 + Z(0,1/3,1/3,1/3) + Z(1/2,0,1/2,1/2), p = 6, target |det X| > 486/100
(det Lambda > 81/100).  Rows 2-4 lie on the facet sigma = (1,1,1,1) (unit shell (0,1/3,1/3,1/3)), so after ambient
sign changes they are >= 0 with sum 2; X1 = s (.) u with s in {(++++), (+++-), (++--)} (column permutations and
X1 -> -X1); u sorted inside each sign class; X3(1) <= X4(1) (frame swap c3 <-> c4).  12 parameters: row r uses
v[3r..3r+2] for its first three entries, the fourth is s_4 (2 - sum).  Constraints: the 27 vectors of Gamma_17 of
norm <= 2 that the facet functional does not make automatic.

Sub-box mode splits the pattern's root box [0,2]^12 into 2^K sub-boxes (bisection of the widest side, lowest
index first) and runs one of them to completion: float build with per-leaf certificates, exact check of every
certificate (Fractions), exact cover replay.  [P+C] for that sub-box once all three pass.

usage:
  s17.py vectors                               list the 27 vectors and cross-check against data/strata.json
  s17.py knuth PAT PROBES [SEED]               Knuth tree-size estimate of the pattern
  s17.py sub PAT K I [TLIM] [--save DIR] [--th Q]   run sub-box I of 2^K of pattern PAT (0, 1, 2)
  s17.py plan [K0]                             (re)write results/stratum17_bb/todo.txt: every box "PAT K I" not yet
                                               done; a box that timed out is replaced by its 8 children (K+3)
  s17.py task T NT [TLIM]                      job-array task T of NT: runs todo lines T, T+NT, ... -> run/*.json
  s17.py status                                coverage of the three root boxes by certified sub-boxes
Cluster: scripts/stratum17_bb/slurm_s17.sbatch (plan, submit the array, plan again, resubmit until status = done).
"""
import sys, os, json, itertools, time, pickle
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts/stratum15_bb'))
from bbgen import Problem
from bbcertgen import Cert

TH = Fr(486, 100)
SIG = {0: [1, 1, 1, 1], 1: [1, 1, 1, -1], 2: [1, 1, -1, -1]}


def gamma17():
    st = [s for s in json.loads((ROOT / 'data/strata.json').read_text()) if s['id'] == 17][0]
    return st['p'], {tuple(r) for r in st['residues']}


def vectors(bound=Fr(2)):
    """Non-automatic c in Gamma_17 (frame coordinates as given here), 0 < ||c|| <= bound, up to sign, not +-e_i.
    Automatic: c1 = 0 and |c2 + c3 + c4| >= 1 (facet functional: ||cX|| >= 2|c2 + c3 + c4|)."""
    G = [(Fr(0), Fr(1, 3), Fr(1, 3), Fr(1, 3)), (Fr(1, 2), Fr(0), Fr(1, 2), Fr(1, 2))]
    frac = lambda x: x - (x.numerator // x.denominator)
    res = {tuple(frac(i * a + j * b) for a, b in zip(*G)) for i in range(3) for j in range(2)}
    out = set(); R = int(bound) + 1
    for off in res:
        for z in itertools.product(range(-R, R + 1), repeat=4):
            c = tuple(o + k for o, k in zip(off, z)); n = sum(abs(t) for t in c)
            if 0 < n <= bound and sorted(map(abs, c)) != [0, 0, 0, 1]:
                if c[0] == 0 and abs(sum(c[1:])) >= 1:
                    continue
                out.add(max(c, tuple(-t for t in c)))
    return sorted(out, key=lambda c: (sum(abs(t) for t in c), c)), res


def check_vectors():
    """The group above equals data/strata.json id 17 up to a signed permutation of frame coordinates, and the
    three frame maps used (c1 -> -c1, c3 <-> c4) preserve it."""
    V, res = vectors()
    p, R6 = gamma17()
    mine = {tuple(int(x * 6) % 6 for x in r) for r in res}
    ok = None
    for perm in itertools.permutations(range(4)):
        for sg in itertools.product([1, -1], repeat=4):
            if {tuple((sg[i] * r[perm[i]]) % 6 for i in range(4)) for r in R6} == mine:
                ok = (perm, sg); break
        if ok: break
    assert p == 6 and ok, 'group mismatch'
    for perm, sg in [((0, 1, 2, 3), (-1, 1, 1, 1)), ((0, 1, 3, 2), (1, 1, 1, 1))]:
        assert {tuple((sg[i] * r[perm[i]]) % 6 for i in range(4)) for r in mine} == mine
    assert (Fr(0), Fr(1, 3), Fr(1, 3), Fr(1, 3)) in res          # unit shell: rows 2-4 on one facet
    assert len(V) == 27
    return V, ok


def problem(pat, lo=None, hi=None):
    sig = SIG[pat]; nv = 12
    E = np.zeros((4, 4, nv), dtype=int); e0 = np.zeros((4, 4), dtype=int)
    for r in range(4):
        sc = sig if r == 0 else [1, 1, 1, 1]
        for k in range(3):
            E[r, k, 3 * r + k] = sc[k]
        E[r, 3, 3 * r:3 * r + 3] = -sc[3]; e0[r, 3] = 2 * sc[3]
    A0 = []; b0 = []
    for r in range(4):
        row = [0] * nv; row[3 * r:3 * r + 3] = [1, 1, 1]; A0.append(row); b0.append(2)

    def u(k):                          # u_k = |X1(k)| as (coefficients, constant)
        row = [0] * nv
        if k < 3:
            row[k] = 1; return row, 0
        row[0:3] = [-1, -1, -1]; return row, 2

    def ge(i, j):                      # u_i >= u_j  <=>  u_j - u_i <= c_i - c_j
        ri, ci = u(i); rj, cj = u(j); A0.append([a - b for a, b in zip(rj, ri)]); b0.append(ci - cj)
    if pat == 0: ge(0, 1); ge(1, 2); ge(2, 3)
    if pat == 1: ge(0, 1); ge(1, 2)
    if pat == 2:
        ge(0, 1); ge(2, 3)             # u3 + u4 <= u1 + u2
        r = [a + b - c - d for a, b, c, d in zip(u(2)[0], u(3)[0], u(0)[0], u(1)[0])]
        A0.append(r); b0.append(u(0)[1] + u(1)[1] - u(2)[1] - u(3)[1])
    row = [0] * nv; row[6] = 1; row[9] = -1; A0.append(row); b0.append(0)      # X3(1) <= X4(1)
    V, _ = vectors()
    lo = lo or [Fr(0)] * nv; hi = hi or [Fr(2)] * nv
    P = Problem(E.astype(float), e0.astype(float), [[float(t) for t in c] for c in V], np.array(A0, float),
                np.array(b0, float), np.array([float(x) for x in lo]), np.array([float(x) for x in hi]), float(TH))
    C = Cert(P, E, [[Fr(int(z)) for z in r] for r in e0], V, [[Fr(z) for z in r] for r in A0], [Fr(z) for z in b0],
             list(lo), list(hi), TH)
    return P, C


def subbox(K, I, nv=12):
    """Sub-box I of the 2^K boxes from K bisections of [0,2]^nv (widest side, lowest index first); I in binary,
    most significant bit = first split, 0 = lower half."""
    lo = [Fr(0)] * nv; hi = [Fr(2)] * nv
    for d in range(K):
        w = [h - l for l, h in zip(lo, hi)]; j = w.index(max(w)); mid = (lo[j] + hi[j]) / 2
        if (I >> (K - 1 - d)) & 1: lo[j] = mid
        else: hi[j] = mid
    return lo, hi


RUN = ROOT / 'results/stratum17_bb/run'
TODO = ROOT / 'results/stratum17_bb/todo.txt'


def run_box(pat, K, I, tlim, save=None):
    lo, hi = subbox(K, I); P, C = problem(pat, lo, hi); t0 = time.time()
    L = C.build(tlim); tb = time.time() - t0
    if L is None:                # Cert.build returns None on its time limit or on an unresolved tiny box
        return dict(pat=pat, K=K, I=I, status='timeout' if tb >= tlim - 5 else 'UNRESOLVED', build_s=round(tb))
    kinds = {}
    for _, _, ce in L: kinds[ce[0]] = kinds.get(ce[0], 0) + 1
    t1 = time.time(); bad = sum(1 for l, h, ce in L if not C.check(l, h, ce)); tc = time.time() - t1
    cov = C.cover(L)
    if save:
        os.makedirs(save, exist_ok=True); pickle.dump(L, open(f'{save}/p{pat}_K{K}_I{I}.pkl', 'wb'))
    return dict(pat=pat, K=K, I=I, status='done' if bad == 0 and cov else 'FAILED', leaves=len(L), kinds=kinds,
                failures=bad, cover=cov, build_s=round(tb), check_s=round(tc))


def results():
    out = {}
    for f in RUN.glob('*.json') if RUN.exists() else []:
        r = json.loads(f.read_text()); out[(r['pat'], r['K'], r['I'])] = r
    return out


PRESPLIT = ROOT / 'results/stratum17_bb/knuth_K6.json'


def plan(K0=6, thr=1e6):
    """Boxes whose K0 Knuth mean (PRESPLIT, from knuth_sweep.py) exceeds thr nodes start as their 8 children."""
    R = results(); todo = []; done = []; failed = []
    heavy = set()
    if PRESPLIT.exists():
        heavy = {(r['pat'], r['K'], r['I']) for r in json.loads(PRESPLIT.read_text()) if r['mean'] > thr}

    def visit(pat, K, I):
        r = R.get((pat, K, I))
        if r is None and (pat, K, I) in heavy:
            for j in range(8): visit(pat, K + 3, 8 * I + j)
        elif r is None: todo.append((pat, K, I))
        elif r['status'] == 'done': done.append(r)
        elif r['status'] == 'timeout':
            for j in range(8): visit(pat, K + 3, 8 * I + j)
        else: failed.append(r)
    for pat in (0, 1, 2):
        for I in range(2 ** K0): visit(pat, K0, I)
    TODO.parent.mkdir(parents=True, exist_ok=True)
    TODO.write_text(''.join(f'{a} {b} {c}\n' for a, b, c in todo))
    vol = sum(Fr(1, 2 ** r['K']) for r in done) / 3
    print(f'plan: {len(done)} boxes done (volume fraction {float(vol):.4f}), {len(todo)} to do, {len(failed)} FAILED'
          f' -> {TODO}', flush=True)
    if failed: print('FAILED boxes (exact check or cover):', [(r['pat'], r['K'], r['I']) for r in failed])
    return todo, done, failed


if __name__ == '__main__':
    mode = sys.argv[1]
    if '--th' in sys.argv:                       # negative controls only (e.g. --th 57/10 > 45/8)
        TH = Fr(sys.argv[sys.argv.index('--th') + 1]); print('TH', TH, flush=True)
    if mode == 'vectors':
        V, ok = check_vectors()
        print(len(V), 'vectors; strata.json id 17 matches under frame signed permutation', ok)
        for c in V: print(' ', tuple(str(t) for t in c), sum(abs(t) for t in c))
    elif mode == 'knuth':
        pat, K = int(sys.argv[2]), int(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        P, _ = problem(pat); t0 = time.time()
        print('pattern', pat, 'knuth', P.knuth(K, np.random.default_rng(seed)), f'{time.time() - t0:.0f}s', flush=True)
    elif mode == 'plan':
        plan(int(sys.argv[2]) if len(sys.argv) > 2 else 6)
    elif mode == 'status':
        todo, done, failed = plan()
        print('STATUS', 'done' if not todo and not failed else 'incomplete',
              f'leaves {sum(r["leaves"] for r in done)}, failures {sum(r["failures"] for r in done)}')
    elif mode == 'task':
        T, NT = int(sys.argv[2]), int(sys.argv[3]); tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 40000
        check_vectors(); RUN.mkdir(parents=True, exist_ok=True); t_start = time.time()
        lines = [tuple(map(int, l.split())) for l in TODO.read_text().split('\n') if l.strip()]
        for pat, K, I in lines[T::NT]:
            f = RUN / f'p{pat}_K{K}_I{I}.json'
            if f.exists(): continue
            left = tlim - (time.time() - t_start)
            if left < 600: print('task time budget exhausted', flush=True); break
            print(f'box pattern {pat} K {K} I {I} (budget {left:.0f}s)', flush=True)
            r = run_box(pat, K, I, left - 300)
            if r['status'] == 'timeout' and left < tlim * 0.9:
                print('  timeout on a reduced budget - left for the next submission', flush=True); break
            f.write_text(json.dumps(r)); print(' ', r, flush=True)
    elif mode == 'sub':
        pat, K, I = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        tlim = float(sys.argv[5]) if len(sys.argv) > 5 and not sys.argv[5].startswith('--') else 1e9
        save = sys.argv[sys.argv.index('--save') + 1] if '--save' in sys.argv else None
        check_vectors()
        lo, hi = subbox(K, I); P, C = problem(pat, lo, hi); t0 = time.time()
        print(f'pattern {pat} sub-box {I}/{2 ** K}', flush=True)
        L = C.build(tlim)
        tb = time.time() - t0
        if L is None:
            print(f'RESULT pattern {pat} K {K} I {I} build FAILED after {tb:.0f}s', flush=True); sys.exit(1)
        kinds = {}
        for _, _, ce in L: kinds[ce[0]] = kinds.get(ce[0], 0) + 1
        t1 = time.time(); bad = sum(1 for l, h, ce in L if not C.check(l, h, ce)); tc = time.time() - t1
        cov = C.cover(L)
        if save:
            os.makedirs(save, exist_ok=True)
            pickle.dump(L, open(f'{save}/p{pat}_K{K}_I{I}.pkl', 'wb'))
        print(f'RESULT pattern {pat} K {K} I {I} leaves {len(L)} {kinds} exact failures {bad} cover {cov} '
              f'build {tb:.0f}s check {tc:.0f}s', flush=True)
