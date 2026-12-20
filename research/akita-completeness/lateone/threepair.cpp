#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Run with assertions enabled
#endif

using Fees = vector<int>;
using Matrix = array<int, 4>;
constexpr int absent = -500, interior = 254, endpoints = 257;
constexpr Matrix blank{absent, absent, absent, absent};
constexpr Matrix held{0, absent, absent, absent};
int count_bits(int mask) { return __builtin_popcount(mask); }

struct Group {
  int local, shared, T, g;
};
constexpr Group groups[] = {{0, 0, 7, 7}, {0, 4, 6, 4}, {0, 6, 5, 2},
                            {2, 0, 6, 6}, {2, 4, 5, 3}, {4, 0, 5, 5},
                            {6, 0, 4, 4}};

struct Pattern {
  int six, local, shared;
};
vector<Pattern> patterns(Group G) {
  vector<Pattern> all;
  for (int i = 1; i <= 7; i++) {
    int six = interior ^ (1 << i);
    for (int l = 0; l <= interior; l += 2) {
      if ((l & six) != l || count_bits(l) != G.local)
        continue;
      for (int h = 0; h <= interior; h += 2)
        if ((h & (six ^ l)) == h && count_bits(h) == G.shared)
          all.push_back({six, l, h});
    }
  }
  return all;
}

struct Edge {
  int width, fee;
};
struct Pair {
  int mask;
  Fees whole, exterior;
  Pair(int start, int band, int i, int j, int limit)
      : mask((1 << i) | (1 << j)) {
    int last = 0;
    for (int stop = 1; stop <= 256; stop++) {
      if (stop < 256 && (start + 256 * i + stop) % 11 &&
          (start + 256 * j + stop) % 11)
        continue;
      int erased = max(0, min(stop, 64 * band + 64) - max(last, 64 * band));
      whole.push_back(stop - last);
      exterior.push_back(stop - last - erased);
      last = stop;
    }
    int delta = 3 * (j - i) % 11, d = min(delta, 11 - delta);
    for (auto *v : {&exterior, &whole}) {
      if (d <= limit) {
        for (size_t k = 1; k + 1 < v->size(); k++)
          if ((*v)[k] == d && (*v)[k + 1] == 11 - d) {
            ++(*v)[k];
            --(*v)[k + 1];
          }
      }
      sort(v->begin(), v->end());
      partial_sum(v->begin(), v->end(), v->begin());
    }
  }
  int rank(int p, int q, int shared) const {
    int outside =
        upper_bound(exterior.begin(), exterior.end(), q) - exterior.begin();
    if ((mask & shared) == mask) {
      int all = upper_bound(whole.begin(), whole.end(), p + 1) - whole.begin();
      outside = min(outside, all);
    }
    return 1 + outside;
  }
};
struct Row {
  array<Edge, 3> cut{};
  Fees fees;
  Matrix capacity(int row, int q, int width, int last) const {
    Matrix result = blank;
    for (int state = 0; state < 8; state++) {
      int slots = width, late = last, price = q;
      for (int k = 0; k < 3; k++)
        if (state >> k & 1) {
          if (!cut[k].width) {
            slots = -1;
            break;
          }
          slots -= cut[k].width;
          price -= cut[k].fee;
          if (!((row == 0 && k == 1) || (row == 8 && k == 0)))
            late -= cut[k].width;
        }
      if (min({slots, late, price}) < 0)
        continue;
      int count =
          min(min(slots, late) / 11,
              int(upper_bound(fees.begin(), fees.end(), price) - fees.begin()));
      result[state & 3] = max(result[state & 3], count + count_bits(state & 6));
    }
    return result;
  }
};
struct Site {
  array<Row, 9> rows;
  vector<Pair> pairs;
  Site(int b, int band, int limit) {
    int start = 256 * (8 * b - 124) - 16768;
    for (int i = 0; i < 9; i++) {
      Row &r = rows[i];
      int base = start + 256 * i;
      for (int x = max(0, -base); x < 256;) {
        int raw = base + x;
        int stop = min(256, x + 11 - raw % 11);
        int erased = max(0, min(stop, 64 * band + 64) - max(x, 64 * band));
        int w = stop - x, f = w - erased;
        if (w == 11)
          r.fees.push_back(f);
        else {
          int k = x == 0 ? 0 : 1;
          if ((k == 0 && i == 0) || (k == 1 && i == 8))
            k = 2;
          r.cut[k] = {w, f};
        }
        x = stop;
      }
      sort(r.fees.begin(), r.fees.end());
      partial_sum(r.fees.begin(), r.fees.end(), r.fees.begin());
      if (i >= 1 && i <= 7)
        for (int j = i + 1; j <= 7; j++)
          pairs.emplace_back(start, band, i, j, limit);
    }
  }
};
struct Trial {
  const Site &site;
  int p, q;
  array<array<Matrix, 3>, 9> choices;
  Trial(const Site &site, int p, int q, int last) : site(site), p(p), q(q) {
    for (int i = 0; i < 9; i++) {
      int end = (i == 0 || i == 8) ? last : 256;
      for (int k = 0; k < 3; k++)
        choices[i][k] =
            site.rows[i].capacity(i, q, Matrix{256, 15, p + 1, 0}[k], end);
    }
  }
  int after(Pattern a, int initial) const {
    int free = 0, bound = absent;
    for (int i = 0; i < 9; i++) {
      int type = (a.local >> i & 1)                              ? 1
                 : ((a.shared & initial) && (a.shared >> i & 1)) ? 2
                                                                 : 0;
      const auto &mat = (initial >> i & 1) ? held : choices[i][type];
      int next = max(free + mat[0], bound + mat[1]);
      bound = max(free + mat[2], bound + mat[3]);
      free = next;
    }
    return free;
  }
  bool fit(Pattern a, bool extra) const {
    for (auto &pair : site.pairs) {
      if ((pair.mask & a.six) != pair.mask)
        continue;
      int r = pair.rank(p, q, a.shared);
      if (r + after(a, pair.mask) < p)
        return false;
      if (extra && r + 5 + after(a, pair.mask | endpoints) < p)
        return false;
    }
    return true;
  }
};
int main() {
  long long total = 0;
  for (auto group : groups) {
    auto masks = patterns(group);
    auto [l, h, T, g] = group;
    array<int, 4> counts{};
    int hits = 0;
    for (int b = 23; b <= 28; b++)
      for (int band = 0; band < 4; band++) {
        Site site(b, band, 4);
        for (int e = 0; e < 4; e++) {
          int floor =
              8 * T - g + Matrix{0, 4, 7, 3}[e] + int(e == 0 && !l && h < 6);
          for (int p = floor + 1; p <= 211; p++) {
            Trial trial(site, p, p - floor, p + Matrix{1, g, g + 1, g + 5}[e]);
            for (auto a : masks) {
              counts[e]++;
              if (trial.fit(a, e == 3))
                hits++;
            }
          }
        }
      }
    total += accumulate(counts.begin(), counts.end(), 0);
    cout << "local " << l << " shared " << h << " tests";
    for (auto n : counts)
      cout << " " << n;
    cout << " hits " << hits << endl;
    assert(hits == 0);
  }
  cout << "total " << total << endl;
  Site cheap(28, 0, 3), full(28, 0, 4);
  Pattern residual{interior ^ (1 << 4), 0, 0};
  assert(Trial(cheap, 58, 8, 59).fit(residual, false));
  assert(!Trial(full, 58, 8, 59).fit(residual, false));
  cout << "Four-slot control passed" << endl;
}
