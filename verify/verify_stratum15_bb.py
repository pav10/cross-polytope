"""Gate G9 (fast part of Theorem 15, docs/STRATUM15.md §6 / docs/STRATUM15_BB.md).  ~10 s.

The full certificate (318 275 leaves, two exact checkers, cover replay) is `bash scripts/stratum15_bb/run_cert.sh`
(~25 min on 4 cores).  This gate checks, exactly:
  1. the 9 core vectors (scripts/stratum15_bb/named15.py) lie in Gamma_15 and are those of verify_stratum15;
  2. the 39 axis-case vectors are exactly the non-automatic vectors of norm <= 2 of Gamma_15;
  3. known frames sit in the B&B domains with the right |det X| and satisfy every constraint used:
     544/625 (core, s = -1, t = -2/5), the 8/9 axis frame (X4 axis, pattern ++-),
     the 22/25 X4-axis frame (AXIS_FIBER) and det > 81/100 for all three;
  4. the hand-structured X1-axis proof (AXIS_FIBER Theorem X1) reproduces its bound 89/36 on |det M|.
Prints STRATUM15BB PASS."""
import os, sys, subprocess
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, 'src'), os.path.join(ROOT, 'scripts', 'stratum15_bb')]
import verify_stratum15 as V
from named15 import NAMED
from core15_lib import vectors as cvectors
from cp4.exact import det as edet

def l1(v): return sum(abs(x) for x in v)
def norms_ok(X, vecs):
    return all(l1([sum(c[i] * X[i][k] for i in range(4)) for k in range(4)]) >= 2 for c in vecs)

def main():
    res = V.gamma_residues()
    inG = lambda c: any(all((F(ci) - r).denominator == 1 for ci, r in zip(c, rr)) for rr in res)
    core = [tuple(F(x) for x in c) for c in NAMED.values()]
    assert all(inG(c) for c in core), 'core vector not in Gamma'
    v15 = {max(c, tuple(-x for x in c)) for c in V.vectors(F(5, 3))}
    assert {max(c, tuple(-x for x in c)) for c in core} <= v15
    ax = [c for c in cvectors(F(2)) if not (c[0] == 0 and abs(sum(c[1:])) >= 1)]
    assert len(ax) == 39 and all(inG(c) and l1(c) <= 2 for c in ax)
    allv = {max(c, tuple(-x for x in c)) for c in V.vectors(F(2))}
    autom = {c for c in allv if c[0] == 0 and abs(sum(c[1:])) >= 1}
    assert set(ax) == allv - autom, 'axis list != non-automatic vectors of norm <= 2'
    # 544/625 in the core domain s = -1: x = (2+t, t, 0, 0), t = -2/5 (frame order x, a, b, p of bbcert15)
    t = F(-2, 5)
    Xs = [[2 + t, t, 0, 0], [0, F(1, 5), F(9, 5), 0], [F(3, 5), 1, F(1, 5), F(1, 5)], [0, 0, F(2, 5), F(8, 5)]]
    Xs = [[F(x) for x in r] for r in Xs]
    assert abs(edet(Xs)) == F(3264, 625) and norms_ok(Xs, core)
    # X4-axis domain, pattern (++-): x = (u1, u2, -(2-u1-u2), 0), X4 = 2e4
    def x4(u1, u2, a, b, sg):
        return [[sg[0]*u1, sg[1]*u2, sg[2]*(2 - u1 - u2), 0], list(a), list(b), [0, 0, 0, 2]]
    X89 = [[F(x) for x in r] for r in x4(F(2, 3), F(2, 3), (0, 0, 2, 0), (2, 0, 0, 0), (1, 1, -1))]
    assert abs(edet(X89)) == F(16, 3) and norms_ok(X89, ax)
    X2225 = [[F(-3, 5), F(6, 5), F(1, 5), 0], [F(11, 10), F(3, 5), F(1, 5), F(1, 10)], [F(2, 5), 0, F(8, 5), 0], [0, 0, 0, 2]]
    assert abs(edet(X2225)) == F(132, 25) and norms_ok(X2225, ax)
    for X in (Xs, X89, X2225):
        assert abs(edet(X)) / 6 > F(81, 100)
    out = subprocess.run([sys.executable, os.path.join(ROOT, 'scripts', 'stratum15_bb', 'x1axis_proof.py')],
                         capture_output=True, text=True, timeout=600).stdout
    assert 'worst LB on |det M|: 89/36' in out, out[-500:]
    print('vectors: 9 core + 39 axis in Gamma_15; frames 544/625 and 8/9 in their domains, 22/25 admissible-under-the-list; X1-axis LB 89/36')
    print('STRATUM15BB PASS')

if __name__ == '__main__':
    main()
