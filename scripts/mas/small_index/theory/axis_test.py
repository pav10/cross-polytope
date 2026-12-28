"""Are the axis lattices 2*Gamma (Gamma a stratum, frame 2I, max-det index p = [Gamma:Z^n]) local minima?
For each stratum of sN.json: Y = 2 * basis(Gamma) (exact), minimal vectors exact, first-order MILP
(search), and an exact certificate of a det-decreasing admissible deformation when one is found.
Usage: python3 axis_test.py n [pmin]      writes axis_test_n{n}.json
"""
import os, sys, json, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sympy
from sympy.matrices.normalforms import hermite_normal_form
from localmin import first_order_milp, certify_descent, contact_rank_generic
from cp4.exact import det
from cp4.lattice import exact_short_vectors, l1


def gamma_basis(res, p, n):
    gens = [list(r) for r in res] + [[p if i == j else 0 for j in range(n)] for i in range(n)]
    H = hermite_normal_form(sympy.Matrix(gens).T).T     # rows generate the same Z-module
    rows = [list(H.row(i)) for i in range(H.rows) if any(H.row(i))]
    assert len(rows) == n
    try:                                    # LLL-reduce (exact integer, unimodular): keeps the coefficient box small
        from sympy.polys.matrices import DomainMatrix
        from sympy import ZZ
        rows = [[int(x) for x in r] for r in DomainMatrix([[ZZ(int(x)) for x in r] for r in rows], (n, n), ZZ).lll().to_Matrix().tolist()]
    except Exception:
        pass
    B = [[F(int(x), p) for x in r] for r in rows]
    assert abs(det(B)) == F(1, p)
    return B


if __name__ == '__main__':
    n = int(sys.argv[1]); pmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    strata = json.load(open(os.path.join(HERE, f's{n}.json')))['strata']
    fn = os.path.join(HERE, f'axis_test_n{n}.json')
    out = json.load(open(fn)) if os.path.exists(fn) and '--resume' in sys.argv else []
    done = {r['sid'] for r in out}; t0 = time.time()
    tl = float(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3][0] != '-' else 30
    order = sorted(range(len(strata)), key=lambda i: -strata[i]['p'])
    for sid in order:
        s = strata[sid]
        p = s['p']
        if p < pmin or sid in done:
            continue
        B = gamma_basis(s['residues'], p, n)
        Y = [[2 * x for x in r] for r in B]
        sv = exact_short_vectors(Y, 2, 16)
        m = min(nn for _, nn in sv)
        assert m == 2
        S = [list(q) for q, nn in sv if nn == 2]
        fun, H, nz = first_order_milp(Y, S, time_limit=tl)
        rec = {'sid': sid, 'p': p, 'det': str(F(2 ** n, p)), 'pairs': len(S), 'zero_coords': nz,
               'rank_generic': contact_rank_generic(Y, S), 'milp_min_slope': fun}
        if fun is not None and fun < -1e-7:
            cert = certify_descent(Y, H)
            if cert:
                t, dn, Hq = cert
                rec['certified_not_local_min'] = True; rec['t'] = str(t); rec['det_after'] = str(dn)
            else:
                rec['certified_not_local_min'] = False
        out.append(rec)
        print(json.dumps(rec), f't={time.time()-t0:.0f}s', flush=True)
        json.dump(out, open(os.path.join(HERE, f'axis_test_n{n}.json'), 'w'), indent=1)
    json.dump(out, open(os.path.join(HERE, f'axis_test_n{n}.json'), 'w'), indent=1)
