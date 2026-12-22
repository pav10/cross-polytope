"""Second implementation of the exact Stage A of EXACT_B1 §1 (no hull solver, no floats).

Written from the text of EXACT_B1 §1, independently of verify/exact_stage_a.cpp. A contact set S
(a subset of the candidate universe) is admissible iff
  (a) S contains every candidate of numerator norm p (they are forced),
  (b) |S| >= 10, and
  (c) every quadruple Q of S passes the tests of §1: d = |det Q| <= p^4; for every candidate x,
      with v_i = |det(Q with row i replaced by x)|, never sum(v) < d (a vector shorter than a
      contact), and sum(v) = d forces x into S; and when d = p^4 the residues of every candidate
      in the frame Q obey the rule of the stratum.
This program enumerates exactly that solution set by include/exclude with forcing; correctness
does not depend on the branching order. For speed, v is computed as |x . n_i| where n_i is the
generalized cross product of the other three rows, and quadruple verdicts are memoised by
frozenset. The output is compared, as a set of index tuples, with the stored Stage-A
representatives expanded by every signed permutation that preserves the residue group (the
group is enumerated here from all 384 signed permutations).

Usage: python3 verify/audit_stage_a.py [--sid 1,2,3,4,5,11] [--jobs 3] [--fault]
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
STRATA = json.loads((ROOT / 'data/strata.json').read_text())
OPEN = [1, 2, 3, 4, 5, 11]


def candidates(sid):
    st = STRATA[sid]
    p, res = st['p'], {tuple(r) for r in st['residues']}
    rows = sorted(x for x in product(range(-p, p + 1), repeat=4)
                  if x > tuple(-a for a in x) and sum(map(abs, x)) >= p
                  and tuple(a % p for a in x) in res)
    return p, rows


def residue_ok(sid, r):
    """Rule of EXACT_B1 §1 for a nonzero vector r of absolute least residues."""
    p = STRATA[sid]['p']
    if p == 2:
        return sum(r) >= {1: 2, 2: 3, 3: 4}[sid]
    if p == 3:
        return sum(r) >= {4: 3, 5: 4}[sid]
    if p == 4:
        assert sid == 11
        return sorted(r) in ([1, 1, 1, 2], [0, 2, 2, 2])
    raise ValueError(sid)


def cross3(a, b, c):
    """n with n . x = det(x, a, b, c) for every x (expansion along the first row)."""
    m = [a, b, c]
    out = []
    for j in range(4):
        cols = [k for k in range(4) if k != j]
        minor = [[m[r][k] for k in cols] for r in range(3)]
        d3 = (minor[0][0] * (minor[1][1] * minor[2][2] - minor[1][2] * minor[2][1])
              - minor[0][1] * (minor[1][0] * minor[2][2] - minor[1][2] * minor[2][0])
              + minor[0][2] * (minor[1][0] * minor[2][1] - minor[1][1] * minor[2][0]))
        out.append(d3 if j % 2 == 0 else -d3)
    return out


class StageA:
    def __init__(self, sid, fault=False):
        self.sid = sid
        self.p, self.rows = candidates(sid)
        self.n = len(self.rows)
        self.X = np.array(self.rows, dtype=np.int64)
        self.forced = [i for i, x in enumerate(self.rows) if sum(map(abs, x)) == self.p]
        self.memo = {}
        self.fault = fault
        self.visits = 0

    def quad(self, q):
        """None if the quadruple alone excludes every set containing it, else the forced bitmask."""
        key = frozenset(q)
        hit = self.memo.get(key)
        if hit is not None or key in self.memo:
            return hit
        p4 = self.p ** 4
        Q = [self.rows[i] for i in q]
        # n_i . x = det(Q with row i replaced by x), up to the sign of a row permutation.
        normals = np.array([cross3(*[Q[j] for j in range(4) if j != i]) for i in range(4)],
                           dtype=np.int64)
        d = abs(int(np.dot(normals[0], Q[0])))
        verdict = 0
        if d > p4:
            verdict = None
        elif d > 0:
            V = np.abs(self.X @ normals.T)          # V[x, i] = v_i for candidate x
            sv = V.sum(axis=1)
            if (sv < d).any():
                verdict = None
            else:
                for x in np.nonzero(sv == d)[0]:
                    verdict |= 1 << int(x)
                if d == p4 and not self.fault:
                    T = self.p * V                    # p v_i / d * d: numerators over d
                    assert (T % d == 0).all()
                    T //= d
                    R = np.minimum(T % self.p, self.p - T % self.p)
                    for r in R:
                        if r.any() and not residue_ok(self.sid, [int(t) for t in r]):
                            verdict = None
                            break
        self.memo[key] = verdict
        return verdict

    def run(self):
        n = self.n
        self.out = []

        def include(S, OUT, i):
            """Add i and everything it forces. Returns the new set or None on contradiction."""
            todo = [i]
            while todo:
                x = todo.pop()
                if S >> x & 1:
                    continue
                if OUT >> x & 1:
                    return None
                members = [k for k in range(n) if S >> k & 1]
                S |= 1 << x
                for trip in combinations(members, 3):
                    v = self.quad((*trip, x))
                    if v is None:
                        return None
                    new = v & ~S
                    if new & OUT:
                        return None
                    k = 0
                    while new:
                        if new & 1:
                            todo.append(k)
                        new >>= 1
                        k += 1
            return S

        S = 0
        for f in self.forced:
            S = include(S, 0, f)
            assert S is not None

        def rec(S, OUT, nxt):
            self.visits += 1
            while nxt < n and (S >> nxt & 1 or OUT >> nxt & 1):
                nxt += 1
            if bin(S).count('1') + (n - nxt) - bin(OUT >> nxt).count('1') < 10:
                return
            if nxt == n:
                self.out.append(tuple(k for k in range(n) if S >> k & 1))
                return
            T = include(S, OUT, nxt)
            if T is not None:
                rec(T, OUT, nxt + 1)
            rec(S, OUT | 1 << nxt, nxt + 1)

        sys.setrecursionlimit(10000)
        rec(S, 0, 0)
        return self.out


def symmetries(sid):
    p, res = STRATA[sid]['p'], {tuple(r) for r in STRATA[sid]['residues']}
    out = []
    for perm in permutations(range(4)):
        for sg in product((1, -1), repeat=4):
            if all(tuple((r[perm[j]] * sg[j]) % p for j in range(4)) in res for r in res):
                out.append((perm, sg))
    return out


def expected(sid, rows):
    ids = {x: i for i, x in enumerate(rows)}

    def canon(v):
        return ids[max(v, tuple(-a for a in v))]

    stored = json.loads((ROOT / f'results/stageA_{sid}.json').read_text())['contact_sets']
    exp = set()
    for perm, sg in symmetries(sid):
        for S in stored:
            exp.add(tuple(sorted(canon(tuple(x[perm[j]] * sg[j] for j in range(4))) for x in S)))
    return exp, len(stored)


def audit(args):
    sid, fault = args
    t0 = time.time()
    A = StageA(sid, fault)
    sets = set(A.run())
    exp, nstored = expected(sid, A.rows)
    return {'sid': sid, 'candidates': A.n, 'visits': A.visits, 'quadruples': len(A.memo),
            'found': len(sets), 'expected': len(exp), 'stored': nstored,
            'extra': len(sets - exp), 'missing': len(exp - sets), 'ok': sets == exp,
            'seconds': round(time.time() - t0, 1)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sid', default=','.join(map(str, OPEN)))
    ap.add_argument('--jobs', type=int, default=3)
    ap.add_argument('--fault', action='store_true', help='drop the residue rule (negative control)')
    ap.add_argument('--out')
    args = ap.parse_args()
    sids = [int(s) for s in args.sid.split(',')]
    rows = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(audit, [(s, args.fault) for s in sids]):
            print(json.dumps(row), flush=True)
            rows.append(row)
    if args.out:
        Path(args.out).write_text(''.join(json.dumps(r) + '\n' for r in rows))
    ok = all(r['ok'] for r in rows)
    print(('STAGE A AUDIT PASS ' if ok else 'STAGE A AUDIT FAIL ') + str(len(rows)))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
