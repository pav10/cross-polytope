"""Lower bound for the max-det index of a local minimum (Theorem CB of REPORT.md):
    p(Lambda) >= sqrt(n!) (2/n)^n / det(Lambda)                                  [P]
and for a critical lattice, with det = D_n = 2^n/(n! delta_L(C_n)) and Minkowski-Hlawka delta_L >= 2 zeta(n)/2^n:
    p_crit(n) >= f(n) = 2 zeta(n) (n!)^{3/2} / (2n)^n.                           [P + Cite MH]
Prints f(n), the first n with f(n) > 4, > 64, > p_max-type numbers, and the bound for known lattices.
Exact comparisons by mpmath at 50 digits (the thresholds are not near-ties)."""
import mpmath as mp
mp.mp.dps = 50
def f(n, ball=False):
    d = mp.zeta(n) * (2 * (n - 1) if ball else 2) / mp.mpf(2) ** n          # delta lower bound
    return mp.sqrt(mp.factorial(n)) * (mp.mpf(2) / n) ** n * mp.factorial(n) * d / mp.mpf(2) ** n
def g(n): return mp.sqrt(mp.factorial(n)) * (mp.mpf(2) / n) ** n
for n in (3, 4, 5, 6, 10, 20, 40, 60, 80, 100):
    print(n, 'local-min factor sqrt(n!)(2/n)^n =', mp.nstr(g(n), 6), ' f(n) [MH] =', mp.nstr(f(n), 6),
          ' [Ball (u)] =', mp.nstr(f(n, True), 6))
for thr in (1, 4, 64, 10 ** 6):
    for ball in (False, True):
        n = 3
        while f(n, ball) <= thr: n += 1
        print(f'first n with p_crit lower bound > {thr}: {n}  ({"Ball (u)" if ball else "Minkowski-Hlawka"})')
print('zeta  (n=4): bound', mp.nstr(g(4) / mp.mpf('0.80822000090353537'), 6), 'actual p = 4')
print('circ  (n=5): bound', mp.nstr(g(5) / (mp.mpf(781) / 2000), 6), 'actual p = 3')
print('38/27 (n=3): bound', mp.nstr(g(3) / (mp.mpf(38) / 27), 6), 'actual p = 2')
