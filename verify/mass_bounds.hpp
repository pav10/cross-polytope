#pragma once
// Dyadic bounds for real row magnitudes. See PAIR_BOUNDS §§2-3.
// A row has mass N, and entry (r,A) bounds the mass of subset A from below.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <type_traits>
#include <stdexcept>

using std::min;
using std::max;
using Wide = __int128;
using I = long long;
using Row = std::array<int, 4>;
using Bounds = std::array<int, 64>;
constexpr int N = 1 << 23;
constexpr int all = 15;

struct Rule {
    Row weight;
    int budget;
    int count = 0;
    Row choices[16];
};

template<int Index, int MaxNorm, class Extra = void>
struct Search {
    static_assert(Index >= 1 && Index <= 6 && MaxNorm <= 12);
    Row signs, support;
    std::vector<Rule> rules;
    std::vector<Row> tests;
    I nodes = 0;
    int threshold;

    void add(Row c) {
        tests.push_back(c);
        Rule rule{};
        int sum = 0;
        for (int r = 0; r < 4; ++r) {
            rule.weight[r] = std::abs(c[r]);
            sum += rule.weight[r];
        }
        rule.budget = N * (sum - Index) / 2;
        for (int mask = 0; mask <= all; ++mask) {
            Row indices;
            int forced = 0;
            for (int r = 0; r < 4; ++r) {
                int opposite = (mask ^ signs[r] ^ (c[r] < 0 ? all : 0)) & support[r];
                if (opposite == support[r]) forced += rule.weight[r] * N;
                indices[r] = 16*r + opposite;
            }
            if (forced <= rule.budget) rule.choices[rule.count++] = indices;
        }
        rules.push_back(rule);
    }

    static bool tighten_row(int *l) {
        // Sum of the four singleton upper bounds minus N.
        int slack = 3*N - l[14] - l[13] - l[11] - l[7];
        if (slack < 0) return false;
        for (int i = 1; i <= 8; i *= 2)
            l[i] = max(l[i], N - l[all-i] - slack);
        for (int i = 1; i <= 8; i *= 2) {
            for (int j = 2*i; j <= 8; j *= 2) {
                int pair = i | j;
                l[pair] = max(l[pair], l[i] + l[j]);
                if (l[pair] + l[all-pair] > N) return false;
                l[i] = max(l[i], l[pair] + l[all-j] - N);
                l[j] = max(l[j], l[pair] + l[all-i] - N);
            }
        }
        for (int i = 1; i <= 8; i *= 2) {
            int triple = all-i;
            for (int j = 1; j <= 8; j *= 2)
                if (i != j) l[triple] = max(l[triple], l[j] + l[triple-j]);
            if (l[triple] + l[i] > N) return false;
        }
        return true;
    }

    bool propagate(Bounds &l, const Row **active) const {
        for (int pass = 0; pass <= 5; ++pass) {
            for (int r = 0; r < 4; ++r)
                if (!tighten_row(l.data() + 16*r)) return false;
            if (pass == 5) break;
            bool changed = false;
            for (const Rule &rule : rules) {
                const Row *only = nullptr;
                int left = 0;
                bool multiple = false;
                for (int i = 0; i < rule.count; ++i) {
                    const Row &choice = rule.choices[i];
                    int slack = rule.budget;
                    for (int r = 0; r < 4; ++r) slack -= rule.weight[r] * l[choice[r]];
                    if (slack < 0) continue;
                    if (only) {
                        multiple = true;
                        break;
                    }
                    only = &choice;
                    left = slack;
                }
                if (!only) return false;
                if (multiple) continue;
                // Uniqueness persists under all subsequent tightenings.
                if constexpr (!std::is_void_v<Extra>)
                    active[&rule - rules.data()] = only;
                for (int r = 0; r < 4; ++r) {
                    int w = rule.weight[r];
                    if (!w) continue;
                    int index = (*only)[r];
                    // Round the allowed increase UP, including non-grid points.
                    int bound = N - l[index] - (left + w - 1)/w;
                    if (bound > l[index ^ all]) {
                        l[index ^ all] = bound;
                        changed = true;
                    }
                }
            }
            if (!changed) break;
        }
        return true;
    }

    struct Interval { I lo, hi; };

    Interval minor(const Bounds &l, int r, int s, int i, int j) const {
        auto product = [&](int a, int b) {
            int u = 16*r + (1 << a), v = 16*s + (1 << b);
            I low = I(l[u])*l[v], high = I(N-l[u ^ all])*(N-l[v ^ all]);
            bool negative = ((signs[r] >> a) ^ (signs[s] >> b)) & 1;
            return negative ? Interval{-high,-low} : Interval{low,high};
        };
        auto a = product(i,j), b = product(j,i);
        return {a.lo - b.hi, a.hi - b.lo};
    }

    bool above_threshold(const Bounds &l) const {
        Wide lo = 0, hi = 0;
        // Laplace expansion in the first two rows.
        for (int i = 0; i < 4; ++i) for (int j = i+1; j < 4; ++j) {
            unsigned rest = all - (1 << i) - (1 << j);
            auto a = minor(l, 0, 1, i, j);
            auto b = minor(l, 2, 3, __builtin_ctz(rest), 31-__builtin_clz(rest));
            Wide m = Wide(a.lo)*b.lo, n = Wide(a.hi)*b.hi;
            Wide u = Wide(a.lo)*b.hi, v = Wide(a.hi)*b.lo;
            Wide low = min({m,n,u,v}), high = max({m,n,u,v});
            if ((i+j)%2) {
                lo += low;
                hi += high;
            } else {
                lo -= high;
                hi -= low;
            }
        }
        // D = 16 |det Y| / (Index N^4), threshold is in hundredths.
        return max(lo,-hi)*1600 > Wide(threshold)*Index*N*N*N*N;
    }

    bool visit(Bounds l) {
        ++nodes;
        const Row *active[14]{};
        if constexpr (!std::is_void_v<Extra>) {
            if (rules.size() != 14) throw std::logic_error("expected 14 tests");
        }
        if (!propagate(l, active) || above_threshold(l)) return true;
        if constexpr (!std::is_void_v<Extra>) {
            if (Extra::exclude(l, signs, rules, active, Index, threshold)) return true;
        }
        int widest = 0, index = 0;
        for (int r = 0; r < 4; ++r) for (int bit = 1; bit <= 8; bit *= 2) {
            int i = 16*r + bit;
            int width = N - l[i] - l[i ^ all];
            if (width > widest) {
                widest = width;
                index = i;
            }
        }
        if (widest <= 1) {
            // Variation from the lower corner is at most ||c||_1 per column.
            for (const Row &c : tests) {
                int upper = 0;
                for (int bit = 1; bit <= 8; bit *= 2) {
                    int value = 0;
                    for (int r = 0; r < 4; ++r)
                        value += (signs[r] & bit ? -c[r] : c[r])*l[16*r + bit];
                    upper += std::abs(value) + MaxNorm;
                }
                if (upper < Index*N) return true;
            }
            return false;
        }
        int mid = l[index] + widest/2;
        Bounds other = l;
        l[index] = mid;
        other[index ^ all] = N-mid;
        return visit(l) && visit(other);
    }
};
