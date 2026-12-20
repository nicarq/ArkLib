#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int endpoints = 257;
constexpr int middle = 254;
constexpr int whole = 511;
constexpr int impossible = -500;
int number(int m) { return __builtin_popcount(m); }
template <typename F> void bits(int m, F f) {
  for (; m; m &= m - 1)
    f(__builtin_ctz(m));
}
template <typename F> bool allPairs(int mask, F f) {
  for (int a = mask; a; a &= a - 1)
    for (int b = a & (a - 1); b; b &= b - 1) {
      int i = __builtin_ctz(a), j = __builtin_ctz(b);
      if (!f(i, j, (1 << i) | (1 << j)))
        return false;
    }
  return true;
}
struct Entry {
  int len = 0, out = 0;
};
struct Row {
  array<Entry, 3> cut{};
  vector<int> fees;
  struct Choice {
    int width, fee, late, edge, added;
  };
  vector<Choice> choices;
  void initialize(int i) {
    sort(fees.begin(), fees.end());
    int mask = 0;
    for (int j = 0; j < 3; j++)
      if (cut[j].len)
        mask |= 1 << j;
    for (int s = 0; s < 8; s++)
      if (!(s & ~mask)) {
        int width = 0, fee = 0;
        bits(s, [&](int j) {
          width += cut[j].len;
          fee += cut[j].out;
        });
        int late = width - (i == 0 && (s & 2) ? cut[1].len : 0) -
                   (i == 8 && (s & 1) ? cut[0].len : 0);
        int added = number(s & 6);
        choices.push_back({width, fee, late, s & 3, added});
        for (int v : fees) {
          width += 11;
          fee += v;
          late += 11;
          added++;
          choices.push_back({width, fee, late, s & 3, added});
        }
      }
  }
};
struct Pair {
  vector<int> prices;
  array<int, 212> bound{};
  void prepare(int i, int j, int first, const array<int, 256> &exterior,
               bool weighted) {
    vector<Entry> edges;
    for (int t = 0; t < 256; t++) {
      if (t == 0 || (first + i * 256 + t) % 11 == 0 ||
          (first + j * 256 + t) % 11 == 0)
        edges.push_back({});
      edges.back().len++;
      edges.back().out += exterior[t];
    }
    int delta = 3 * (j - i) % 11, d = min(delta, 11 - delta);
    for (auto z : edges)
      prices.push_back(z.out);
    if (weighted && d <= 3)
      for (int t = 1; t + 1 < int(edges.size()); t++) {
        if (edges[t].len == d && edges[t].out == d &&
            edges[t + 1].len == 11 - d && edges[t + 1].out == 11 - d) {
          prices[t]++;
          prices[t + 1]--;
        }
      }
    sort(prices.begin(), prices.end());
    int paid = 0, n = 0;
    for (int q = 0; q <= 211; q++) {
      while (n < int(prices.size()) && paid + prices[n] <= q)
        paid += prices[n++];
      bound[q] = 1 + n;
    }
  }
};
struct Shape {
  Row rows[9];
  Pair pairs[9][9];
  Shape(int b, int band, int mask, bool weighted) {
    int start = (8 * b - 124) * 256;
    array<int, 256> exterior{};
    for (int i = 0; i < 256; i++)
      exterior[i] = i / 64 != band || !(mask >> (i % 64 + 4) / 8 & 1);
    for (int raw = 16768; raw < start + 2304; raw += 11) {
      int u = max(start, raw) - start, v = min(start + 2304, raw + 11) - start;
      if (u >= v)
        continue;
      int i = u / 256, j = (v - 1) / 256;
      for (int r = i; r <= j; r++) {
        Entry part{};
        for (int s = max(u, r * 256); s < min(v, (r + 1) * 256); s++) {
          part.len++;
          part.out += exterior[s % 256];
        }
        if (part.len == 11)
          rows[r].fees.push_back(part.out);
        else
          rows[r].cut[i == j ? 2 : r == i ? 1 : 0] = part;
      }
    }
    for (int i = 0; i < 9; i++)
      rows[i].initialize(i);
    for (int i = 0; i < 9; i++)
      for (int j = i + 1; j < 9; j++)
        pairs[i][j].prepare(i, j, start - 16768, exterior, weighted);
  }
};
