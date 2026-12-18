"""Gate G12: reduced B2 by rank-one directions (docs/RANK_ONE.md Theorem 4; cp4.rankone).  ~30 s, needs msolve.

Known answers:
  * zeta's set 200 (results/stageB_11/set_00200.pkl): no leaf has a rank-one direction (r = 0 on all 9 leaves), as
    it must be for a strict local minimum, so the filter cannot touch zeta (soundness control).
  * data/rankone_fixture.pkl: six dim-4..6 leaves of stratum-11 set 832 (supporting-facet B1, eutaxy-surviving):
      - leaves 450 (dim 4, r = 1) and 478 (dim 5, r = 3): the full B2 has window values (3.0725 and the
        positive-dimensional value 3); the reduced ideal is (1) -> 'flat-empty';
      - leaves 0 (dim 6, r = 4) and 110 (dim 5, r = 3): 'flat-empty';
      - leaf 8 (dim 6, r = 3): reduced eliminant (D - 6)(27 D - 98) (a facet-class pencil, sigma.Lambda = 2Z);
      - leaf 30 (dim 5, r = 3): nonempty reduced ideal with no window root.
    Every rank-one generator is checked exactly to lie in the leaf's direction space (inside rank_one_span), and
    every 'flat-empty' verdict is confirmed by an exact sympy grevlex basis [1].
Prints RANKONE PASS."""
import os, sys, pickle
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, 'src'))
import sympy as sp
from cp4.rankone import flats, rank_one_span, reduced_b2

D = sp.Symbol('D')
LO, HI = sp.Rational(8, 3), 4 * 0.80822000090353537


def window_hits(fl):
    out = []
    for fac, _ in fl[1]:
        for sgn in (1, -1):
            P = sp.Poly(fac.subs(D, sgn * D), D)
            if P.degree() < 1:
                continue
            out += [r for r in sp.real_roots(P) if LO <= r and float(r) <= HI + 1e-9]
    return out


def main():
    z = pickle.load(open(os.path.join(ROOT, 'results', 'stageB_11', 'set_00200.pkl'), 'rb'))
    FLz = flats(z['S'], 4)
    rz = [rank_one_span(z['S'], 4, L, FLz)[0] for L in z['leaves'] if L['dim'] > 0]
    assert rz and all(r == 0 for r in rz), rz
    fx = pickle.load(open(os.path.join(ROOT, 'data', 'rankone_fixture.pkl'), 'rb'))
    S, p = fx['S'], fx['p']
    FL = flats(S, p)
    expect = {450: (1, 'empty'), 478: (3, 'empty'), 0: (4, 'empty'), 110: (3, 'empty'), 8: (3, 'eliminant'),
              30: (3, 'eliminant')}
    for k, (r_exp, kind_exp) in expect.items():
        L = fx['leaves'][k]
        r, Rt = rank_one_span(S, p, L, FL)
        assert r == r_exp, (k, r, r_exp)
        kind, R = reduced_b2(L, Rt, timeout=300)
        assert kind == kind_exp, (k, kind)
        if kind == 'eliminant':
            assert not window_hits(R), (k, R)
        if k == 8:
            facs = sorted(str(sp.Poly(f, D).monic().as_expr()) for f, _ in R[1])
            assert facs == sorted([str(D - 6), str(D - sp.Rational(98, 27))]), facs
    print(f'zeta set 200: r = 0 on all {len(rz)} leaves of dim > 0; fixture: 4 flat-empty (exact), leaf 8 -> '
          f'(D-6)(27D-98), leaf 30 no window root')
    print('RANKONE PASS')


if __name__ == '__main__':
    main()
