#include "mass_bounds.hpp"

int main() {
    int split, a, b, threshold, count;
    if (!(std::cin >> split >> a >> b >> threshold >> count)) return 2;
    if (split < 1 || split > 2 || a < 0 || a > 15 || b < 0 || b > 15 ||
        threshold < 81 || threshold > 100 || count < 1) return 2;
    int part = (1 << split)-1;
    Search<4, 10> search{};
    search.signs = {a,b,0,0};
    search.support = {all,all,part,all-part};
    search.threshold = threshold;
    for (int i = 0; i < count; ++i) {
        Row c;
        int sum = 0;
        for (int &x : c) {
            if (!(std::cin >> x) || x < -10 || x > 10) return 2;
            sum += std::abs(x);
        }
        if (sum <= 4 || sum > 10) return 2;
        search.add(c);
    }
    Bounds l{};
    for (int r = 0; r < 4; ++r) for (int m = 0; m <= all; ++m)
        if ((m & search.support[r]) == search.support[r]) l[16*r + m] = N;
    bool closed = search.visit(l);
    std::cout << (closed ? "closed" : "unresolved") << " " << search.nodes << std::endl;
}
