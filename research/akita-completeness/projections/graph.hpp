#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Key = uint64_t;
int countset(int x) { return __builtin_popcount(x); }
int lowidx(int x) { return __builtin_ctz(x); }
int lowbit(int x) { return x & (-x); }
template <typename F> void eachbit(int mask, F f) {
  for (; mask; mask &= mask - 1)
    f(lowidx(mask));
}
template <typename F> void eachsub(int mask, F f) {
  for (int s = mask;; s = (s - 1) & mask) {
    f(s);
    if (!s)
      break;
  }
}
using Nine = array<int, 9>;
constexpr int capmax = 256;
struct Piece {
  int size, cost;
};
struct Graph {
  int mask, inside, ends, n, e, h, k, block, band, m;
  Piece border[9][3]{};
  vector<int> full[9];
  struct Mat {
    int a, b, c, d;
  };
  Mat transfer[9][4][capmax + 1];
  int outside, H;
  vector<int> bases[8];
  Graph(int mask, int block, int band) : mask(mask), block(block), band(band) {
    inside = mask & 254;
    ends = mask & 257;
    n = countset(mask);
    e = countset(ends);
    h = n - e;
    k = 4 * (2 * h + e);
    m = e < 2 ? 10 : 17;
    eachsub(inside, [&](int s) { bases[countset(s)].push_back(s); });
    int start = (block * 8 - 124) * 256;
    for (int l = 16768; l < start + 9 * 256; l += 11) {
      if (l + 11 <= start)
        continue;
      int u = max(start, l) - start, v = min(start + 9 * 256, l + 11) - start;
      int i = u / 256, j = (v - 1) / 256;
      if (!((mask >> i) & (mask >> j) & 1))
        continue;
      for (int r = i; r <= j; r++) {
        int first = max(r * 256, u), stop = min(r * 256 + 256, v);
        int length = stop - first;
        int cost = 0;
        for (int a = first; a < stop; a++) {
          int slot = (a % 64 + 4) / 8;
          cost += (a % 256 / 64 != band || !(mask >> slot & 1));
        }
        if (length == 11)
          full[r].push_back(cost);
        else {
          const int id = i == j ? 1 : r == i ? 2 : 0;
          assert(!border[r][id].size);
          border[r][id] = {length, cost};
        }
      }
    }
    for (auto &v : full)
      sort(v.begin(), v.end());
  }
  void prepare(int o) {
    outside = o;
    H = k + o;
    int range = min(capmax, H + 24);
    for (int i = 0; i < 9; i++) {
      for (int sign = 0; sign < 4; sign++)
        fill(transfer[i][sign], transfer[i][sign] + range + 1,
             Mat{-500, -500, -500, -500});
      int options = 0;
      for (int j = 0; j < 3; j++)
        if (border[i][j].size)
          options |= 1 << j;
      eachsub(options, [&](int selected) {
        Piece left = selected & 1 ? border[i][0] : Piece{},
              right = selected & 4 ? border[i][2] : Piece{},
              edge = selected & 2 ? border[i][1] : Piece{};
        int fee = left.cost + right.cost + edge.cost;
        if (fee > o)
          return;
        int best = 0;
        for (int value : full[i]) {
          fee += value;
          if (fee > o)
            break;
          best++;
        }
        for (int sign = 0; sign < 4; sign++) {
          int width = edge.size + ((sign & 1) ? 0 : left.size) +
                      ((sign & 2) ? 0 : right.size);
          for (int c = width; c <= range; c++) {
            Mat &w = transfer[i][sign][c];
            int &ref =
                left.size ? (right.size ? w.d : w.c) : (right.size ? w.b : w.a);
            ref = max(ref, min(best, (c - width) / 11) + (edge.size > 0) +
                               (right.size > 0));
          }
        }
      });
    }
  }
  int tally(const Nine &caps, const Nine &phase) const {
    int none = 0, some = -500;
    for (int i = 0; i < 9; i++) {
      int side = (i && phase[i] > phase[i - 1]) +
                 2 * (i < 8 && phase[i] > phase[i + 1]);
      Mat x = transfer[i][side][min({caps[i], capmax, H + 24})];
      int l = max(none + x.a, some + x.c), r = max(none + x.b, some + x.d);
      none = l;
      some = r;
    }
    return none;
  }
  int top() const {
    Nine cap{}, phase{};
    cap.fill(H);
    return min((n * H + m) / 11, tally(cap, phase));
  }
};
