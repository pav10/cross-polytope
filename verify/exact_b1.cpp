// Exact B1 cover. See docs/EXACT_B1.md for the dictionary invariant,
// bounds and the interpretation of a surviving supporting-facet mask.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using I = long long;
using W = __int128;

struct Row {
  int a[17]{}, b = 0;
  I slack(const I *x, I d) const {
    I v = d * b;
    for (int i = 0; i < 17; i++)
      v -= a[i] * x[i];
    return v;
  }
};
int n, p, C[20][4], sig[20];
// Row ids: bounds 0-16, facets 17 + 16 i + mask (i < n <= 20), extra rows from EXTRA on.
const int EXTRA = 1000;
static_assert(17 + 16 * 20 <= EXTRA, "row ids of facets and extra rows overlap");
Row facet[20][16];
I nodes, leaves, pivs, calls;
// Optional trace (env B1_TRACE=path): one line per LP call and per pair-sum
// test, in search order, with a Farkas certificate for every infeasible LP.
// verify/check_b1_trace.py replays the cover from the specification and
// checks every line. Without B1_TRACE the search and its output are unchanged.
FILE *tracef = nullptr;
// x = (a[17] - a[0:17] * basis_slacks) / d, x[16] is the margin.
// Start with the loose upper bounds x_i <= 1 as the entire basis.
struct LP {
  I a[18][17]{}, d = 1, largest = 1;
  int ids[17];
  LP() {
    for (int i = 0; i < 17; i++)
      a[i][i] = a[17][i] = 1, ids[i] = i;
  }
  // Replace basis row k by the violated cut. Bareiss divisions are
  // exact by Cramer: each updated numerator is a signed minor.
  template <class T> void update(I *r, int k) {
    I big = 0;
    for (int i = 0; i < 17; i++) {
      I u = a[i][k];
      T rhs = (T(a[17][i]) * r[k] - T(u) * r[17]) / d;
      if (rhs >= (I(1) << 55) || rhs <= -(I(1) << 55))
        throw runtime_error("overflow");
      a[17][i] = I(rhs);
      big = max(big, abs(a[17][i]));
      for (int j = 0; j < 17; j++) {
        T val = (T(a[i][j]) * r[k] - T(u) * r[j]) / d;
        if (val >= (I(1) << 55) || val <= -(I(1) << 55))
          throw runtime_error("overflow");
        a[i][j] = I(val);
        big = max(big, abs(a[i][j]));
      }
      a[i][k] = u;
      big = max(big, abs(u));
    }
    largest = big;
    d = r[k];
  }
#ifdef B1_AUDIT
  // Reconstruct the active rows without using the pivot update.
  void audit(vector<Row> const &extra) const {
    for (int i = 0; i < 17; ++i) {
      Row b;
      int id = ids[i];
      if (id < 17) {
        b.a[id] = 1;
        b.b = 1;
      } else if (id < EXTRA)
        b = facet[(id - 17) / 16][(id - 17) % 16];
      else
        b = extra.at(id - EXTRA);
      if (b.slack(a[17], d) || a[16][i] < 0)
        throw runtime_error("invalid basic solution or dual");
      for (int j = 0; j < 17; ++j) {
        W x = 0;
        for (int l = 0; l < 17; ++l)
          x += W(b.a[l]) * a[l][j];
        if (x != (i == j ? d : 0))
          throw runtime_error("invalid scaled inverse");
      }
    }
  }
#endif
  bool solve(vector<Row> const &extra) {
    calls++;
    for (int step = 0;; step++) {

      if (a[17][16] <= 0) {
        if (tracef) {
          // y = row t of A >= 0, y B = d e_t, y b = z_t <= 0.
          fputs("I1", tracef);
          for (int j = 0; j < 17; j++)
            fprintf(tracef, " %d", ids[j]);
          for (int j = 0; j < 17; j++)
            fprintf(tracef, " %lld", a[16][j]);
          fputc('\n', tracef);
        }
        return false;
      }
      int ind = -1;
      I worst = 0;
      Row cut;
      auto test = [&](Row const &r, int i) {
        I v = r.slack(a[17], d);
        if (v < worst && (step < 50 || ind < 0 || i < ind))
          worst = v, cut = r, ind = i;
      };
      for (int i = 0; i < 17; i++)
        if (a[17][i] > d) {
          Row rr;
          rr.a[i] = 1;
          rr.b = 1;
          test(rr, i);
        }
      // The most violated ball row per contact suffices for separation.
      for (int i = 0; i < n; i++) {
        I sum = 0;
        int mask = 0;
        for (int j = 0; j < 4; j++) {
          I x = 0;
          for (int k = 0; k < 4; k++)
            x += C[i][k] * a[17][4 * k + j];
          if (x < 0)
            mask |= 1 << j;
          sum += abs(x);
        }
        if (sum > d)
          test(facet[i][mask], 17 + 16 * i + mask);
      }
      for (int i = 0; i < int(extra.size()); i++)
        test(extra[i], EXTRA + i);
      if (ind < 0) {
        if (tracef)
          fputs("F\n", tracef);
        return true;
      }
      if (step > 500)
        throw runtime_error("stall");
      I r[18]{};
      r[17] = -worst;
      for (int i = 0; i < 17; i++)
        if (cut.a[i])
          for (int j = 0; j < 17; j++)
            r[j] += cut.a[i] * a[i][j];
      // Dual ratio test keeps all margin coefficients nonnegative.
      int k = -1;
      for (int j = 0; j < 17; j++)
        if (r[j] > 0) {
          if (k < 0) {
            k = j;
            continue;
          }
          W diff = W(a[16][j]) * r[k] - W(a[16][k]) * r[j];
#if B1_FAULT == 1
          if ((void)diff, false)
#else
          if (diff < 0 || (diff == 0 && ids[j] < ids[k]))
#endif
            k = j;
        }
      if (k < 0) {
        if (tracef) {
          // r = f A <= 0, r B = d f, r b = f z > d g: the cut f x <= g fails.
          fprintf(tracef, "I2 %lld %d", d, ind);
          for (int j = 0; j < 17; j++)
            fprintf(tracef, " %d", ids[j]);
          for (int j = 0; j < 17; j++)
            fprintf(tracef, " %lld", r[j]);
          fputc('\n', tracef);
        }
        return false;
      }
      if (r[k] >= (I(1) << 55))
        throw runtime_error("basis determinant too large");
      ++pivs;
      if (largest < (1 << 26) && d < (1 << 26))
        update<I>(r, k);
      else
        update<W>(r, k);
      ids[k] = ind;
#ifdef B1_AUDIT
      if (pivs % 997 == 0) audit(extra);
#endif
    }
  }
};
vector<Row> extra;
using Vec = array<int, 4>;
vector<Vec> missing;
I raw = 0, limited = 0;
// Lazy disjunction for a missing signed pair sum. Running out of
// budget always retains the leaf. No sampled point justifies rejection.
bool possible(const LP &lp, int &budget) {
  if (--budget < 0) {
    limited++;
    if (tracef)
      fputs("B\n", tracef);
    return true;
  }
  I best = lp.d + 1;
  const Vec *bad = nullptr;
  int mask = 0;
  for (auto &v : missing) {
    I sum = 0;
    int m = 0;
    for (int j = 0; j < 4; j++) {
      I x = 0;
      for (int k = 0; k < 4; k++)
        x += v[k] * lp.a[17][4 * k + j];
      if (x < 0)
        m |= 1 << j;
      sum += abs(x);
    }
    if (sum < best) {
      best = sum;
      bad = &v;
      mask = m;
    }
  }
  if (!bad) {
    if (tracef)
      fputs("Z\n", tracef);
    return true;
  }
  if (tracef)
    fprintf(tracef, "P %d %d %d %d %d\n", (*bad)[0], (*bad)[1], (*bad)[2],
            (*bad)[3], mask);
  for (int h = 0; h < 16; h++) {
    int s = h ^ mask;
    Row r;
    r.b = -1;
    r.a[16] = 1;
    for (int j = 0; j < 16; j++)
      r.a[j] = (*bad)[j / 4] * ((s >> (j % 4) & 1) ? 1 : -1);
    extra.push_back(r);
    LP next = lp;
    bool keep = next.solve(extra) && possible(next, budget);
    extra.pop_back();
    if (keep)
      return true;
  }
  return false;
}
void init_missing() {
  set<Vec> seen;
  auto add = [&](Vec v, bool save) {
    Vec neg;
    for (int j = 0; j < 4; j++)
      neg[j] = -v[j];
    if (v != neg && seen.insert(max(v, neg)).second && save)
      missing.push_back(v);
  };
  for (int i = 0; i < n; i++) {
    Vec v;
    copy(C[i], C[i] + 4, v.begin());
    add(v, false);
  }
  for (int i = 0; i < n; i++)
    for (int k = 0; k < i; k++)
      for (int e : {-1, 1}) {
        Vec v;
        for (int j = 0; j < 4; j++)
          v[j] = C[i][j] + e * C[k][j];
        add(v, true);
      }
}
void rec(int depth, LP const &lp, int tie) {
  ++nodes;
  if (nodes % 10000 == 0)
    cerr << nodes << " " << leaves << " " << pivs << " "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  if (depth == n) {
    raw++;
    int budget = 64;
    if (!possible(lp, budget))
      return;
    ++leaves;
    for (int i = 0; i < n; i++)
      cout << sig[i] << " ";
    cout << "\n";
    return;
  }
  int start = extra.size();
  for (int s = 0; s < (depth ? 16 : 1); s++) {
    // Adjacent columns tied on previous frame rows must stay sorted.
    if (depth < 4 && (tie & s & ~(s >> 1)))
      continue;
    int old = extra.size();
    Row r = facet[depth][s];
    r.b = -1;
    for (int &i : r.a)
      i = -i;
    extra.push_back(r);
    if (depth < 4)
      for (int j = 0; j < 4; j++)
        if (s >> j & 1) {
          Row a;
          a.a[4 * depth + j] = 1;
          a.a[16] = 1;
          extra.push_back(a);
        }
#if B1_FAULT == 2
    // Unsound on purpose: also require this facet strictly below one.
    if (depth >= 4) {
      Row a = facet[depth][s];
      a.a[16] = 1;
      extra.push_back(a);
    }
#endif
    LP next = lp;
    bool ok = next.solve(extra);
    if (ok) {
      sig[depth] = s;
      rec(depth + 1, next, tie & ~(s ^ (s >> 1)));
    }
    extra.resize(old);
    // A later child must have strictly positive slack on this facet.
    if (depth >= 4 && ok) {
      Row a = facet[depth][s];
      a.a[16] = 1;
      extra.push_back(a);
    }

  }
  extra.resize(start);
}
int main() {
  ios::sync_with_stdio(false);
  if (!(cin >> n >> p) || n < 4 || n > 20 || p < 1 || p > 4)
    return 2;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < 4; j++) {
      int &v = C[i][j];
      if (!(cin >> v) || v < -p || v > p || (i < 4 && v != (i == j ? p : 0)))
        return 2;
    }
    for (int s = 0; s < 16; s++) {
      auto &r = facet[i][s];
      r.b = 1;
      for (int j = 0; j < 16; j++)
        r.a[j] = C[i][j / 4] * ((s >> (j % 4) & 1) ? -1 : 1);
    }
  }
  if (const char *path = getenv("B1_TRACE")) {
    tracef = fopen(path, "w");
    if (!tracef)
      return 4;
    setvbuf(tracef, nullptr, _IOFBF, 1 << 20);
  }
  init_missing();
  rec(0, LP{}, 7);
  cerr << "done " << raw << " " << limited << " " << nodes << " " << leaves
       << " " << pivs << " " << calls << " " << double(clock()) / CLOCKS_PER_SEC
       << endl;
  cout.flush();
  if (tracef && (fclose(tracef) != 0))
    return 5;
  return cout ? 0 : 3;
}
