// Differential test of the affine exclusion against the Leibniz formula.
// Construct boxes containing a known point, including tight budget constraints.
#include "determinant14.hpp"
#include <random>

int main() {
    std::mt19937 gen(14);
    int above = 0, closed = 0, improved = 0;
    for (int test = 0; test < 10000; ++test) {
        Search<5, 12, Determinant14> s{};
        s.threshold = 81;
        Row x[4];
        Bounds l{};
        for (int i = 0; i < 4; ++i) {
            s.signs[i] = gen() % 16;
            x[i][i] = N;
            for (int j = 0; j < 4; ++j) if (i != j) {
                x[i][j] = N/16 + gen() % (N/16);
                x[i][i] -= x[i][j];
            }
            for (int m = 1; m < 16; ++m) {
                int sum = 0;
                for (int j = 0; j < 4; ++j)
                    if (m >> j & 1) sum += x[i][j];
                l[16*i+m] = m == 15 ? N : max(0, sum - int(gen() % (N/20)));
            }
        }
        // Every selected inequality holds at equality. Round the budget
        // up to a multiple of N/512 as in the actual (exactly divisible) tests.
        const Row *active[14];
        s.rules.resize(14);
        for (int k = 0; k < 14; ++k) {
            Rule &r = s.rules[k];
            r.budget = 0;
            r.count = 1;
            active[k] = r.choices;
            for (int i = 0; i < 4; ++i) {
                int m = gen() % 16;
                r.weight[i] = (k + i) % 4 + 1;
                r.choices[0][i] = 16*i + m;
                for (int j = 0; j < 4; ++j)
                    if (m >> j & 1) r.budget += r.weight[i] * x[i][j];
            }
            constexpr int unit = N/512;
            r.budget = (r.budget + unit-1)/unit*unit;
        }
        Wide det = 0;
        Row p = {0, 1, 2, 3};
        do {
            Wide term = 1;
            for (int i = 0; i < 4; ++i) {
                term *= x[i][p[i]];
                if (s.signs[i] >> p[i] & 1) term = -term;
                for (int j = 0; j < i; ++j) if (p[j] > p[i]) term = -term;
            }
            det += term;
        } while (std::next_permutation(p.begin(), p.end()));
        bool high = max(det, -det)*1600 > Wide(405)*N*N*N*N;
        above += high;
        if (Determinant14::exclude(l, s.signs, s.rules, active, 5, 81)) {
            if (!high) return 1;
            ++closed;
            improved += !s.above_threshold(l);
        }
    }
    if (!improved || above == 10000) return 1;
    std::cout << "10000 boxes, " << above << " points above cutoff, " << closed
              << " affine exclusions, " << improved << " missed by interval alone\n";
}
