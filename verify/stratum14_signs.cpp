#include <string>
#include "determinant14.hpp"
using Engine = Search<5, 12, Determinant14>;

// Require a specified sign functional on a vector with positive budget.
// The row signs are masks of negative entries. All supports are unrestricted.
void require_cut(Engine &s, Row c, int mask) {
    s.add(c);
    Rule &rule = s.rules.back();
    rule.count = 1;
    for (int r = 0; r < 4; ++r)
        rule.choices[0][r] = 16*r + (mask ^ s.signs[r] ^ (c[r] < 0 ? all : 0));
}

int main(int argc, char **argv) {
    const bool control = argc == 2 && std::string(argv[1]) == "--control";
    if (argc != 1 && !control) return 2;
    int count;
    if (!(std::cin >> count) || count != 12) return 2;
    std::vector<Row> tests(count);
    for (Row &c : tests) {
        int norm = 0;
        for (int &x : c) {
            if (!(std::cin >> x) || x < -12 || x > 12) return 2;
            norm += std::abs(x);
        }
        if (norm <= 5 || norm > 12) return 2;
    }
    int split, count_masks;
    if (!(std::cin >> split >> count_masks) || (split != 1 && split != 2) ||
        count_masks <= 0) return 2;
    I nodes = 0;
    for (int i = 0; i < count_masks; ++i) {
        Engine s{};
        for (int &m : s.signs)
            if (!(std::cin >> m) || m < 0 || m > all) return 2;
        s.support.fill(all);
        s.threshold = 81;
        require_cut(s, {1,1,2,2}, 0);
        require_cut(s, {2,2,-1,-1}, split == 1 ? 14 : 12);
        for (auto v : tests) s.add(v);
        Bounds l{};
        for (int r = 0; r < 4; ++r) l[16*r + all] = N;
        if (split == 1) {
            l[1] = 11*N/12;
            l[16+1] = N/4;
            l[16+14] = 2*N/3;
        }
        if (control) {
            // Enclose a supplied rational frame in a box of width one.
            if (split != 2 || count_masks != 1) return 2;
            for (int r = 0; r < 4; ++r) for (int j = 0; j < 4; ++j) {
                int n;
                if (!(std::cin >> n) || n < 0 || n > 400) return 2;
                int k = 16*r + (1 << j);
                l[k] = I(n)*N/400;
                l[k ^ all] = I(400-n)*N/400;
            }
            s.threshold = 86;
            if (!s.visit(l)) return 1;
            s.threshold = 87;
            if (s.visit(l)) return 1;
            std::cout << "CONTROL PASS" << std::endl;
            return 0;
        }
        if (!s.visit(l)) {
            std::cerr << "unresolved";
            for (int m : s.signs) std::cerr << " " << m;
            std::cerr << std::endl;
            return 1;
        }
        nodes += s.nodes;
    }
    std::cout << count_masks << " " << nodes << std::endl;
}
