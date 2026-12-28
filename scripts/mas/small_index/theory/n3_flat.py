"""n = 3: the descent end point with det 3/2, p = 3 lies on a 2-parameter flat of the contact family on which
det = 2(u^2+u+1), u = a0 - a2, is minimal (u = -1/2, det = 3/2).  Take a rational point of the flat next to the
float end point, verify exactly (admissible, det 3/2, contacts, p), then look for descent (MILP + second order).
Usage: python3 n3_flat.py"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
exec(open(os.path.join(HERE, 'n3_det32.py')).read().split("# nearest rational point")[0])
Nf = np.array([[float(t) for t in v] for v in N]).T
a = np.linalg.lstsq(Nf, B.ravel() - np.array([float(t) for t in x0]), rcond=None)[0]
for den in (4, 10, 30):
    a2 = F(a[2]).limit_denominator(den); a1 = F(a[1]).limit_denominator(den); a0 = a2 - F(1, 2)
    aq = [a0, a1, a2]
    y = [x0[i] + sum(aq[k] * N[k][i] for k in range(3)) for i in range(9)]
    Y = [y[0:3], y[3:6], y[6:9]]
    sv = exact_short_vectors(Y, 2, 20); m = min(nn for _, nn in sv)
    S = [list(q) for q, nn in sv if nn == 2]
    print('Y =', [[str(t) for t in row] for row in Y], 'det', det(Y), 'lambda_1', m, 'pairs', len(S))
    if m == 2:
        analyse('n3_det3/2_flat', S, 3)
        fun, H, nz = first_order_milp(Y, S)
        print('first-order MILP min slope', fun, 'zero coords', nz)
        print(json.dumps(search(Y, S, tries=6, samples=20000, verbose=False)))
        break
