#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

constexpr int I = 254, E = 257, All = I + E;
int bit(int j) { return 1 << j; }
int n(int x) { return __builtin_popcount(x); }
int low(int x) { return __builtin_ctz(x); }
int on(int x, int r) { return (x >> r) & 1; }
struct Piece {
  int w = 0, f = 0, at = -1;
};
struct Row {
  Piece left, right, edge;
  vector<int> fees;
  vector<Piece> positions;
  int price[212]{};
  void init() {
    sort(fees.begin(), fees.end());
    int s = 0, k = 0;
    for (int g = 0; g <= 211; g++) {
      while (k < (int)fees.size() && s + fees[k] <= g)
        s += fees[k++];
      price[g] = k;
    }
  }
};
struct Shape {
  Row row[9];
  int b, t;
  Shape(int b, int t) : b(b), t(t) {
    int first = 256 * (8 * b - 124);
    for (int label = 16768; label < first + 2304; label += 11) {
      int l = max(first, label) - first,
          r = min(label + 11, first + 2304) - first;
      if (l >= r)
        continue;
      for (int i = l / 256; i <= (r - 1) / 256; i++) {
        Piece p;
        for (int j = max(l, 256 * i); j < min(r, 256 * (i + 1)); j++) {
          p.w++;
          p.f += (j % 256 / 64 != t);
        }

        if (p.f) {
          int start = max(l - 256 * i, 0);
          p.at = start == 0           ? 0
                 : start + p.w == 256 ? 3
                 : start < t * 64     ? 1
                                      : 2;
        }
        if (p.w == 11) {
          row[i].fees.push_back(p.f);
          row[i].positions.push_back(p);
        } else if (l / 256 == (r - 1) / 256)
          row[i].edge = p;
        else if (i == l / 256)
          row[i].right = p;
        else
          row[i].left = p;
      }
    }
    for (auto &r : row)
      r.init();
  }
};

using V = std::array<int, 9>;

struct Geometry {
  V cap, allow;
  int full[9][11]{};
  bool dominates(const Geometry &other) const {
    for (int r = 0; r < 9; r++) {
      if ((allow[r] & other.allow[r]) != other.allow[r])
        return false;
      for (int f = 0; f <= 10; f++)
        if (full[r][f] < other.full[r][f])
          return false;
    }
    return true;
  }
};
using Geoms = vector<Geometry>;
Geoms shapes(const Shape &s, int q, int i, int rows = All) {
  assert(q >= 0 && q <= 10);
  int mask[4] = {1, 1, 1, 1};
  V slots[4]{};
  for (int r = 0; r < 9; r++)
    if (r != i && on(rows, r)) {
      auto add = [&](const Piece &p) {
        if (!p.f || p.f > q)
          return;
        assert(p.at >= 0 && p.at < 4);
        assert(!slots[p.at][r]);
        slots[p.at][r] = p.f;
        mask[p.at] |= 1 << p.f;
      };
      const auto &a = s.row[r];
      if (i != r - 1)
        add(a.left);
      if (i != r + 1)
        add(a.right);
      add(a.edge);
      for (auto p : a.positions)
        add(p);
    }
  Geoms result;
  for (int j0 = mask[0]; j0; j0 &= j0 - 1)
    for (int j1 = mask[1]; j1; j1 &= j1 - 1)
      for (int j2 = mask[2]; j2; j2 &= j2 - 1)
        for (int j3 = mask[3]; j3; j3 &= j3 - 1) {
          int maxlen[4] = {low(j0), low(j1), low(j2), low(j3)};
          int enabled[9][4]{};
          for (int r = 0; r < 9; r++)
            for (int k = 0; k < 4; k++)
              if (slots[k][r] <= maxlen[k])
                enabled[r][k] = slots[k][r];
          Geometry g;
          auto possible = [&](const Piece &p, int r) {
            return !p.f || r == i || !on(rows, r) || enabled[r][p.at] == p.f;
          };
          bool changed = true;
          while (changed) {
            changed = false;
            for (int r = 0; r < 8; r++)
              if (r != i && r + 1 != i && on(rows, r) && on(rows, r + 1)) {
                auto a = s.row[r].right, b = s.row[r + 1].left;
                if (a.f && b.f && possible(a, r) != possible(b, r + 1)) {
                  enabled[r][a.at] = enabled[r + 1][b.at] = 0;
                  changed = true;
                }
              }
            for (int r = 0; r < 9; r++) {
              g.cap[r] = q;
              for (int k = 0; k < 4; k++)
                g.cap[r] = min(g.cap[r], q - maxlen[k] + enabled[r][k]);
              for (int k = 0; k < 4; k++)
                if (enabled[r][k] > g.cap[r]) {
                  enabled[r][k] = 0;
                  changed = true;
                }
            }
          }
          bool ok = true;
          for (int k = 0; k < 4; k++) {
            int x = 0;
            for (int r = 0; r < 9; r++)
              x = max(x, enabled[r][k]);
            if (x != maxlen[k])
              ok = false;
          }
          if (!ok)
            continue;
          for (int r = 0; r < 9; r++) {
            const auto &a = s.row[r];
            g.allow[r] = (i == r - 1 || possible(a.left, r)) +
                         2 * (i == r + 1 || possible(a.right, r)) +
                         4 * possible(a.edge, r);
            vector<int> fees;
            for (auto p : a.positions)
              if (possible(p, r))
                fees.push_back(p.f);
            sort(fees.begin(), fees.end());
            for (int f = 0; f <= 10; f++) {
              int z = 0, x = 0;
              while (z < (int)fees.size() && x + fees[z] <= g.cap[r] - f)
                x += fees[z++];
              g.full[r][f] = g.cap[r] < f ? -999 : z;
            }
          }
          for (auto &e : result)
            if (e.dominates(g)) {
              ok = false;
              break;
            }
          if (!ok)
            continue;
          result.erase(
              remove_if(result.begin(), result.end(),
                        [&](const Geometry &e) { return g.dominates(e); }),
              result.end());
          result.push_back(g);
        }
  return result;
}
const Geoms &possibleShapes(const Shape &s, int q, int i, int rows = All) {
  static map<int, Geoms> bank;
  int key = (((s.b * 4 + s.t) * 11 + q) * 20 + i) * 512 + rows;
  auto it = bank.find(key);
  if (it == bank.end())
    it = bank.emplace(key, shapes(s, q, i, rows)).first;
  return it->second;
}

constexpr int unanchored = 15;
struct Model {
  const Shape &s;
  const Geometry *geom = nullptr, *station = nullptr;
  int p, a, m, f, g, mode, qx, qy, u, c, J;
  Model(const Shape &s, int p, int a, int m, int f, int g, int mode)
      : s(s), p(p), a(a), m(m), f(f), g(g), mode(mode) {
    u = mode == 2 || mode == 3;
    c = mode >= 3 ? 2 : mode != 0;
    qx = p + f + u - 8 * m - 4 * c;
    qy = p + g + u - 8 * m - 4 * c;
    J = (mode == 0 && m <= a + 2) ? p + 1 : p + min(f, g) + (mode == 2 ? 5 : u);
  }
  int missing(int j, int T) const {
    const auto &x = s.row[j];
    int w = 0;
    if (x.edge.w && x.edge.f <= max(qx, qy))
      w += 11 - x.edge.w;
    if (x.left.w && x.left.f <= max(qx, qy) && !on(T, j - 1))
      w += 11 - x.left.w;
    if (x.right.w && x.right.f <= max(qx, qy) && !on(T, j + 1))
      w += 11 - x.right.w;
    return w;
  }
  int bound(int h, int j, int T) const { return h + (h + missing(j, T)) / 10; }
  int count(int i, const V &stage, const V &first, const V &whole,
            int part = All, int outside = 0) const {
    int score[2] = {0, -999};
    for (int r = 0; r < 9; r++) {
      const auto &x = s.row[r];
      int next[2] = {-999, -999};
      for (int l = 0; l <= (x.left.w > 0); l++) {
        if (score[l] < 0)
          continue;
        for (int y = 0; y <= (x.right.w > 0); y++) {
          if (!on(part, r) &&
              ((l && !on(part, r - 1)) || (y && !on(part, r + 1))))
            continue;
          for (int e = 0; e <= (x.edge.w > 0 && on(part, r)); e++) {
            int ext = (r == i ? qx - 1 : qy) - l * (i != r - 1) * x.left.f -
                      y * (i != r + 1) * x.right.f - e * x.edge.f;
            if (on(outside, r))
              ext = min(ext,
                        qx - 1 - l * x.left.f - y * x.right.f - e * x.edge.f);
            int width =
                first[r] - l * (l && stage[r] <= stage[r - 1]) * x.left.w -
                y * (y && stage[r] <= stage[r + 1]) * x.right.w - e * x.edge.w;
            int raw = whole[r] - l * x.left.w - y * x.right.w - e * x.edge.w;
            if (min({ext, width, raw}) < 0)
              continue;
            assert(ext <= 211);
            int cap = x.price[ext];
            if (geom && i != r) {
              if ((l + 2 * y + 4 * e) & ~geom->allow[r])
                continue;
              int f = l * (i != r - 1) * x.left.f +
                      y * (i != r + 1) * x.right.f + e * x.edge.f;
              assert(f <= 10);
              cap = min(cap, geom->full[r][f]);
              if (cap < 0)
                continue;
            }
            if (station && on(outside, r)) {
              if ((l + 2 * y + 4 * e) & ~station->allow[r])
                continue;
              int f = l * x.left.f + y * x.right.f + e * x.edge.f;
              assert(f <= 10);
              cap = min(cap, station->full[r][f]);
              if (cap < 0)
                continue;
            }
            int num = !on(part, r) ? 0 : min({cap, width / 11, raw / 11});
            next[y] = max(next[y], score[l] + y + e + num);
          }
        }
      }
      score[0] = next[0];
      score[1] = next[1];
    }
    return score[0];
  }

  bool test(int i, int A, int T, int rankSide, int outside = 0,
            int inactive = 0, int ordinary = 0, int strips = 0,
            int singleton = 0, int smallrank = 256, bool dup = false) const {
    V stage{}, first{}, whole{};
    first.fill(256);
    whole.fill(256);
    for (int j = 0; j < 9; j++) {
      if (on(inactive, j))
        whole[j] = p;
      if (on(ordinary, j))
        whole[j] = min(whole[j], p + 1);
      if (on(strips, j))
        whole[j] = min(whole[j], 15);
      if (on(singleton, j))
        whole[j] = min(whole[j], smallrank);
      if (on(A, j))
        continue;
      stage[j] = 1;
      first[j] = p + rankSide + (on(E, j) ? mode == 2 ? 5 : u : 0);
    }
    if (count(i, stage, first, whole, All, outside) < p)
      return false;
    for (int j : {0, 8}) {
      stage[j] = 3;
      first[j] = J;
    }
    if (mode == 2 || dup) {
      if (count(i, stage, first, whole, I, outside) + 5 < p)
        return false;
      stage[0] = 4;
      first[0] = 15;
    }
    if (count(i, stage, first, whole, All, outside) < p)
      return false;
    int rank = min(p, count(i, stage, first, whole, T, outside));
    int h = n(T);
    bool small = h == a;
    bool first_mode = mode == 0 && h == m && m <= a + 2;
    for (int j = 1; j <= 7; j++)
      if (!on(T, j)) {
        stage[j] = 2;
        int w = rank + h;
        if (small)
          whole[j] = min(whole[j], max(15, p));
        if (h <= a + 1)
          first[j] = min(first[j], p + 1);
        if (f == g && h <= a + 1)
          w = rank + h - a + 1;
        if (first_mode && h <= a + 1)
          w = rank + h - min(a - 1, min(f, g));
        first[j] = min(first[j], bound(w, j, T));
      }
    if (first_mode)
      for (int j : {0, 8}) {
        stage[j] = 2;
        first[j] = min(first[j], bound(rank + h - a + 1, j, T));
      }
    if (count(i, stage, first, whole, All, outside) < p)
      return false;
    if (dup)
      return true;
    if (mode == 1 && h == m && m == a + 1) {
      bool sing = false, pair = true;
      for (int j : {0, 8}) {
        int k = 8 - j;
        V order = stage, fees = first;
        order[k] = order[j] = 2;
        fees[k] = p + a;
        fees[j] = min(p + 1, bound(rank + h - a + 1, j, T));
        if (count(i, order, fees, whole, All, outside) >= p)
          sing = true;
        order[j] = 3;
        int u_rank =
            min(p, count(i, order, fees, whole, T | (1 << k), outside));
        fees[j] = min(p + 1, bound(u_rank + h - a + 2, j, T | (1 << k)));
        if (count(i, order, fees, whole, All, outside) < p)
          pair = false;
      }
      if (!sing && !pair)
        return false;
    }
    if (!first_mode && mode != 2) {
      for (int j : {0, 8}) {
        stage[j] = 2;
        first[j] = min(J, p + rankSide + u);
        if (mode == 0)
          first[j] = p + rankSide;
      }
      if (count(i, stage, first, whole, All, outside) < p)
        return false;
    }
    return true;
  }
  int prefixCap(int i, int outside, int A, int inactive, int strips) const {
    V stage{}, first{}, whole{};
    whole.fill(256);
    first.fill(256);
    for (int j = 0; j < 9; j++) {
      if (on(inactive, j))
        whole[j] = p;
      if (on(strips, j))
        whole[j] = 15;
    }
    A |= 1 << i;
    int r = min(p, count(i, stage, first, whole, A, outside));
    return min(p, r + (r + 20) / 10);
  }
  bool caps(int i, int outside, int ordinary, int fixed, int strip = 0) const {
    V stage{}, first{}, whole{};
    whole.fill(256);
    first.fill(256);
    for (int j = 0; j < 9; j++) {
      if (on(ordinary, j))
        whole[j] = p + 1;
      if (on(fixed, j))
        whole[j] = p;
      if (on(strip, j))
        whole[j] = 15;
    }
    for (int j : {0, 8}) {
      stage[j] = 3;
      first[j] = J;
    }
    if (mode == 2 && count(i, stage, first, whole, I, outside) + 5 < p)
      return false;
    return count(i, stage, first, whole, All, outside) >= p;
  }
};
