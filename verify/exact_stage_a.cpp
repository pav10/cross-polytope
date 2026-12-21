// Integer replay of the six open strata. See docs/EXACT_B1.md.
#include <algorithm>
#include <cstdint>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Row = array<int, 4>;
using Mask = unsigned __int128;
constexpr Mask BAD = Mask(1) << 127;
int p, n, sid, lim;
Row C[70];
vector<Mask> cache;
int choose[71][5];
long long visited;

Mask bit(int i) { return Mask(1) << i; }
int first(Mask x) {
  if (uint64_t(x))
    return __builtin_ctzll(uint64_t(x));
  return 64 + __builtin_ctzll(uint64_t(x >> 64));
}
int det(Row a, Row b, Row c, Row d) {
  int v = 0;
  for (int i = 0; i < 4; i++) {
    int j = (i + 1) % 4, k = (i + 2) % 4, l = (i + 3) % 4;
    int m = b[j] * (c[k] * d[l] - c[l] * d[k]) -
            b[k] * (c[j] * d[l] - c[l] * d[j]) +
            b[l] * (c[j] * d[k] - c[k] * d[j]);
    v += (i % 2 ? -1 : 1) * a[i] * m;
  }
  return v;
}
// Every tested row belongs to p*Gamma. Cramer's numerators are
// signed subdeterminants, so none of these tests needs division.
Mask rule(int i, int j, int k, int l) {
  array<int, 4> id{i, j, k, l};
  sort(id.begin(), id.end());
  Mask &out = cache[choose[id[0]][1] + choose[id[1]][2] + choose[id[2]][3] +
                    choose[id[3]][4]];
  if (out)
    return out;
  Row a = C[i], b = C[j], c = C[k], d = C[l];
  int D = abs(det(a, b, c, d));
  if (D > lim)
    return out = BAD;
  out = bit(i) | bit(j) | bit(k) | bit(l);
  if (!D)
    return out;
  for (int m = 0; m < n; m++) {
    Row x = C[m];
    Row v{abs(det(x, b, c, d)), abs(det(a, x, c, d)), abs(det(a, b, x, d)),
          abs(det(a, b, c, x))};
    int sum = v[0] + v[1] + v[2] + v[3];
    if (sum < D)
      return out = BAD;
    if (sum == D)
      out |= bit(m);
    if (D == lim) {
      int weight = 0;
      for (int &t : v) {
        if (t % (D / p))
          throw runtime_error("invalid residue");
        t = t / (D / p) % p;
        t = min(t, p - t);
        weight += t;
      }
      if (!weight)
        continue;
      if (p < 4 && weight < (p == 2 ? sid + 1 : sid - 1))
        return out = BAD;
      if (p == 4) {
        sort(v.begin(), v.end());
        if (v != Row{1, 1, 1, 2} && v != Row{0, 2, 2, 2})
          return out = BAD;
      }
    }
  }
  return out;
}
void visit(Mask chosen, Mask pending, Mask excluded) {
  ++visited;
  while (pending) {
    int i = first(pending);
    for (Mask a = chosen; a; a &= a - 1)
      for (Mask b = a & (a - 1); b; b &= b - 1)
        for (Mask c = b & (b - 1); c; c &= c - 1) {
          Mask add = rule(i, first(a), first(b), first(c));
          if (add & (excluded | BAD))
            return;
          pending |= add;
        }
    chosen |= bit(i);
    pending &= ~chosen;
  }
  Mask open = (bit(n) - 1) & ~(chosen | excluded);
  if (!open) {
    if (__builtin_popcountll(uint64_t(chosen)) +
            __builtin_popcountll(uint64_t(chosen >> 64)) >=
        10) {
      for (Mask a = chosen; a; a &= a - 1)
        cout << first(a) << " ";
      cout << "\n";
    }
    return;
  }
  int i = first(open);
  visit(chosen, bit(i), excluded);
  visit(chosen, 0, excluded | bit(i));
}
int main() {
  if (!(cin >> sid >> p >> n) || n < 4 || n > 70 ||
      !((p == 2 && sid >= 1 && sid <= 3) ||
        (p == 3 && (sid == 4 || sid == 5)) || (p == 4 && sid == 11)))
    return 2;
  Mask forced = 0;
  for (int i = 0; i < n; i++) {
    int sum = 0;
    for (int &t : C[i]) {
      if (!(cin >> t) || t < -p || t > p)
        return 2;
      sum += abs(t);
    }
    if (sum == p)
      forced |= bit(i);
  }
  for (int i = 0; i <= n; i++) {
    choose[i][0] = 1;
    if (i)
      for (int j = 1; j <= 4; j++)
        choose[i][j] = choose[i - 1][j] + choose[i - 1][j - 1];
  }
  cache.resize(choose[n][4]);
  lim = p * p * p * p;
  visit(0, forced, 0);
  cerr << "visited " << visited << endl;
}
