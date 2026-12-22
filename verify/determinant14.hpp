#pragma once
#include "mass_bounds.hpp"

// An affine lower bound on the oriented determinant, with nonnegative
// multiples of the forced mismatch inequalities. See STRATUM14_SIGNS §5.
struct Determinant14 {
    static bool exclude(const Bounds &l, const Row &signs, const std::vector<Rule> &rules,
                        const Row *active[], int index, int threshold) {
        constexpr I M = 512, D = N / M;
        int x[4][4], h[4][4], eps[4][4], sg[4][4];
        int mx = 0;
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++) {
                int k = 16 * i + (1 << j), lo = l[k] / D, hi = M - l[k ^ 15] / D;
                sg[i][j] = (signs[i] >> j & 1) ? -1 : 1;
                x[i][j] = sg[i][j] * ((lo + hi) / 2);
                eps[i][j] = (hi - lo + 1) / 2;
                mx = max(mx, eps[i][j]);
            }
        if (mx > 100)
            return false;
        // Cofactors of the signed midpoint. Cyclic order on the
        // remaining three indices is an even permutation.
        I det = 0, err = 0;
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++) {
                int a = (i + 1) % 4, b = (i + 2) % 4, c = (i + 3) % 4;
                int p = (j + 1) % 4, q = (j + 2) % 4, r = (j + 3) % 4;
                int cof = x[a][p] * (x[b][q] * x[c][r] - x[b][r] * x[c][q]) +
                          x[a][q] * (x[b][r] * x[c][p] - x[b][p] * x[c][r]) +
                          x[a][r] * (x[b][p] * x[c][q] - x[b][q] * x[c][p]);
                if ((i + j) % 2)
                    cof = -cof;
                if (!i)
                    det += I(cof) * x[i][j];
                h[i][j] = cof * sg[i][j];
            }
        if (det < 0) {
            det = -det;
            for (auto &r : h)
                for (int &v : r)
                    v = -v;
        }
        I target = (M * M * M * M * index * threshold + 1599) / 1600;
        if (det < target * 9 / 10)
            return false;
        // Two error rows times the complementary midpoint minor.
        // Include four-error terms once using the fixed row pair 0,1.
        for (int a = 0; a < 4; a++)
            for (int b = a + 1; b < 4; b++) {
                unsigned t = 15 - (1 << a) - (1 << b);
                int c = __builtin_ctz(t), d = 31 - __builtin_clz(t);
                for (int i = 0; i < 4; i++)
                    for (int j = i + 1; j < 4; j++) {
                        unsigned u = 15 - (1 << i) - (1 << j);
                        int k = __builtin_ctz(u), m = 31 - __builtin_clz(u);
                        I E = eps[a][i] * eps[b][j] + eps[a][j] * eps[b][i];
                        err += E * std::abs(x[c][k] * x[d][m] - x[c][m] * x[d][k]);
                        if (a == 0 && b == 1)
                            err += E * (eps[c][k] * eps[d][m] + eps[c][m] * eps[d][k]);
                    }
            }
        // Three error rows with the single remaining midpoint entry.
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++) {
                int a = (i + 1) % 4, b = (i + 2) % 4, c = (i + 3) % 4;
                for (int p = 0; p < 4; p++)
                    if (p != j) {
                        unsigned t = 15 - (1 << j) - (1 << p);
                        int q = __builtin_ctz(t), r = 31 - __builtin_clz(t);
                        err += I(std::abs(x[i][j])) * eps[a][p] *
                               (eps[b][q] * eps[c][r] + eps[b][r] * eps[c][q]);
                    }
            }
        I g[4][4];
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
                g[i][j] = h[i][j];
        // Euler's identity gives det(x) - grad(det)(x) dot x = -3 det(x).
        I constant = -3 * det - err - target;
        int lambda[14]{};
        for (int step = 0; step < 7; step++) {
            I value = constant * D;
            int y[4][4];
            for (int i = 0; i < 4; i++) {
                int a = 0, b = 1, c = 2, d = 3;
                auto cmp = [&](int &j, int &k) {
                    if (g[i][j] > g[i][k])
                        std::swap(j, k);
                };
                cmp(a, b);
                cmp(c, d);
                cmp(a, c);
                cmp(b, d);
                cmp(b, c);
                // Sum by parts along nested suffixes of the sorted row.
                // y need not itself be feasible.
                int A = l[16 * i + 15 - (1 << a)], B = l[16 * i + (1 << c) + (1 << d)],
                    C = l[16 * i + (1 << d)];
                y[i][a] = N - A;
                y[i][b] = A - B;
                y[i][c] = B - C;
                y[i][d] = C;
                for (int j = 0; j < 4; j++)
                    value += g[i][j] * y[i][j];
            }
            if (value > 0)
                return true;
            // Change nonnegative multipliers heuristically. Each bound
            // above is checked exactly, regardless of convergence.
            bool changed = false;
            for (int r = 0; r < 14; r++)
                if (active[r]) {
                    auto &w = rules[r].weight;
                    int excess = -rules[r].budget;
                    for (int i = 0; i < 4; i++) {
                        int m = (*active[r])[i] & 15;
                        for (int j = 0; j < 4; j++)
                            if (m >> j & 1)
                                excess += w[i] * y[i][j];
                    }
                    int delta =
                        max(-lambda[r], min(int(M * M * M / 4) - lambda[r], int(I(excess) * 2 /
                                                                                (r < 2   ? 1
                                                                                 : r < 6 ? 2
                                                                                         : 4))));
                    if (delta) {
                        changed = true;
                        lambda[r] += delta;
                        constant -= I(delta) * (rules[r].budget / D);
                        for (int i = 0; i < 4; i++) {
                            int m = (*active[r])[i] & 15;
                            for (int j = 0; j < 4; j++)
                                if (m >> j & 1)
                                    g[i][j] += w[i] * delta;
                        }
                    }
                }
            if (!changed)
                return false;
        }
        return false;
    }
};
