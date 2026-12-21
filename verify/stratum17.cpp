#include "mass_bounds.hpp"

int main() {
    int mask, labelled, threshold, count;
    if (!(std::cin >> mask >> labelled >> threshold >> count) ||
        mask < 0 || mask > 15 || (labelled != 0 && labelled != 1) ||
        threshold < 81 || threshold > 100 || count < 1) return 2;
    Search<6, 12> search{};
    search.signs = {mask,0,0,0};
    search.support.fill(all);
    search.threshold = threshold;
    for (int i = 0; i < count; ++i) {
        Row c;
        int sum = 0;
        for (int &x : c) {
            if (!(std::cin >> x) || x < -12 || x > 12) return 2;
            sum += std::abs(x);
        }
        if (sum <= 6 || sum > 12) return 2;
        search.add(c);
    }
    Bounds l{};
    for (int r = 0; r < 4; ++r) l[16*r + all] = N;
    if (labelled) {
        // COMMON_FACET §7. Column order t,i,j,k and rows x,P,R,S.
        l[1] = N/2;
        l[16+2] = 3*N/4;
        l[32+4] = l[48+8] = 3*N/8;
    }
    if (threshold == 94) {
        // Negative control only. Follow the box containing the known lattice.
        if (mask != 0) return 2;
        for (int r = 0; r < 4; ++r) {
            int sum = 0;
            for (int bit = 1; bit <= 8; bit *= 2) {
                int n;
                if (!(std::cin >> n) || n < 0 || n > 8) return 2;
                sum += n;
                int index = 16*r + bit;
                l[index] = max(l[index], n*N/8);
            }
            if (sum != 8) return 2;
        }
    }
    bool closed = search.visit(l);
    std::cout << (closed ? "closed" : "unresolved") << " " << search.nodes << std::endl;
}
