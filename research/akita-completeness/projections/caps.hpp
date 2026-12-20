#pragma once
#include "graph.hpp"

int omitted(const Graph &g, int held, int row) {
  int total = 0;
  for (int part = 0; part < 3; part++) {
    int length = g.border[row][part].size;
    if (!length)
      continue;
    if (part == 1 || !(held & (1 << (row + part - 1))))
      total += 11 - length;
  }
  return total;
}

int touching(const Graph &g, int selected, const Nine &whole) {
  int clear = 0, crossed = -500;
  for (int i = 0; i < 9; i++) {
    bool include = selected & (1 << i);
    bool after = i && (selected & (1 << (i - 1)));
    auto cell = g.transfer[i][0][min({whole[i], g.H, capmax})];
    auto value = [&](int x) { return include || x < 0 ? x : 0; };
    int left = crossed + (include && !after);
    int next = max(clear + value(cell.a), left + value(cell.c));
    crossed = max(clear + value(cell.b), left + value(cell.d));
    clear = next;
  }
  return clear;
}

struct Limits {
  Nine first{}, whole{}, stage{};
  explicit Limits(int cap) {
    first.fill(cap);
    whole.fill(cap);
  }
  int upper(const Graph &g) const {
    int clear = 0, crossed = -500;
    for (int i = 0; i < 9; i++) {
      int side = (i && stage[i] > stage[i - 1]) +
                 2 * (i < 8 && stage[i] > stage[i + 1]);
      auto x = g.transfer[i][side][min({first[i], g.H, capmax})];
      auto y = g.transfer[i][0][min({whole[i], g.H, capmax})];
      int next = max(clear + min(x.a, y.a), crossed + min(x.c, y.c));
      crossed = max(clear + min(x.b, y.b), crossed + min(x.d, y.d));
      clear = next;
    }
    return clear;
  }
};
