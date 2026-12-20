#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

constexpr int interiors = 254;
constexpr int endpoints = 257;
constexpr int impossible = -500;
int sizeOf(int m) { return __builtin_popcount(m); }
template <typename F> void bits(int m, F f) {
  for (; m; m &= m - 1)
    f(__builtin_ctz(m));
}
template <typename F> void subsets(int m, F f) {
  for (int s = m;; s = (s - 1) & m) {
    f(s);
    if (!s)
      break;
  }
}

struct Piece {
  int len = 0, ext = 0;
};
struct Choice {
  Piece left, right, outer;
  int full = 0, external = 0;
  int width() const { return left.len + right.len + outer.len + 11 * full; }
  int cost() const { return left.ext + right.ext + outer.ext + external; }
  int count() const { return full + (outer.len > 0) + (right.len > 0); }
  int core(bool previous) const {
    return full + (left.len > 2 && (!previous || left.len >= 9)) +
           (right.len > 2);
  }
};
struct Geometry {
  int mask, block, band, I, h, k;
  vector<Choice> row[9];
  Geometry(int m, int b, int t)
      : mask(m), block(b), band(t), I(m & interiors), h(sizeOf(I)),
        k(8 * h + 4 * sizeOf(m & endpoints)) {

    int start = (8 * b - 124) * 256;
    array<Piece, 3> cuts[9]{};
    vector<int> full[9];
    for (int raw = 16768; raw < start + 2304; raw += 11) {
      int u = max(start, raw) - start, v = min(start + 2304, raw + 11) - start;
      if (u >= v)
        continue;
      int i = u / 256, j = (v - 1) / 256;
      if (!(m >> i & 1) || !(m >> j & 1))
        continue;
      for (int r = i; r <= j; r++) {
        Piece piece{};
        for (int x = max(u, 256 * r); x < min(v, 256 * r + 256); x++) {
          piece.len++;
          piece.ext += x % 256 / 64 != band || !(m >> (x % 64 + 4) / 8 & 1);
        }
        if (piece.len == 11)
          full[r].push_back(piece.ext);
        else {
          int side = i == j ? 2 : r == i ? 1 : 0;
          assert(!cuts[r][side].len);
          cuts[r][side] = piece;
        }
      }
    }
    for (int i = 0; i < 9; i++) {
      sort(full[i].begin(), full[i].end());
      int possible = 0;
      for (int j = 0; j < 3; j++)
        if (cuts[i][j].len)
          possible |= 1 << j;
      subsets(possible, [&](int S) {
        Choice z{};
        if (S & 1)
          z.left = cuts[i][0];
        if (S & 2)
          z.right = cuts[i][1];
        if (S & 4)
          z.outer = cuts[i][2];
        row[i].push_back(z);
        for (int fee : full[i]) {
          z.full++;
          z.external += fee;
          row[i].push_back(z);
        }
      });
    }
  }
};
struct Costs {
  const Geometry &G;
  int Q, H;
  enum Row { Lo, Other, Coloop, Marked, Duplicate, Terminal };
  struct Table {
    int value[2][2][4];
  };
  Table maps[9][6][4][2];
  Costs(const Geometry &g, int a, int p, int gain = 0)
      : G(g), Q(p - 7 * a - 4 + gain), H(g.k + Q) {
    assert(a >= 2 && Q >= 1);
    for (int i = 0; i < 9; i++)
      for (int kind = 0; kind < 6; kind++)
        for (int key = 0; key < 4; key++)
          for (int prev = 0; prev < 2; prev++) {
            auto &tab = maps[i][kind][key][prev].value;
            for (auto &x : tab)
              for (auto &y : x)
                fill(y, y + 4, impossible);
            if ((i == 0 || i == 8) != (kind == Terminal))
              continue;
            for (const auto &z : G.row[i]) {
              if (kind == Lo && z.width() > p + 1)
                continue;
              if ((kind == Other || kind == Coloop) &&
                  (z.width() > p + (kind == Coloop) || z.cost() >= Q))
                continue;
              if (kind == Terminal &&
                  z.width() - (i == 0 ? z.right.len : z.left.len) >
                      p + a + 5 * gain)
                continue;
              if (kind == Duplicate && z.width() > 15)
                continue;
              if (key != 3) {
                Piece free = key == 1 ? z.left : key == 2 ? z.right : Piece{};
                if (z.width() - free.len > H || z.cost() - free.ext > Q)
                  continue;
              }
              int core = kind == Duplicate ? z.core(prev) : 0;
              for (int b = core; b < 4; b++) {
                int &v = tab[!!z.left.len][!!z.right.len][b];
                v = max(v, z.count());
              }
            }
          }
  }
  int upper(int A, int E, int D = 0, int C = 0, int b = 0, bool rough = true,
            bool singlePair = false) const {
    int prev[2][4]{};
    fill(prev[1], prev[1] + 4, impossible);
    assert(b <= 3);
    for (int i = 0; i < 9; i++) {
      int f = 1 << i;
      auto kind = i == 0 || i == 8 ? Terminal
                  : E & f          ? Marked
                  : rough          ? Lo
                  : D & f          ? Duplicate
                  : singlePair     ? Lo
                  : C & f          ? Coloop
                                   : Other;
      int key = i == A ? 3 : i == A + 1 ? 1 : i == A - 1 ? 2 : 0;
      auto &tab = maps[i][kind][key][!!(D & (f >> 1))].value;
      int next[2][4];
      for (int r = 0; r < 2; r++)
        for (int j = 0; j <= b; j++) {
          int m = impossible;
          for (int l = 0; l < 2; l++)
            for (int k = 0; k <= j; k++)
              m = max(m, prev[l][j - k] + tab[l][r][k]);
          next[r][j] = m;
        }
      for (int l = 0; l < 2; l++)
        copy(next[l], next[l] + b + 1, prev[l]);
    }
    return prev[0][b];
  }
};
struct Stats {
  uint64_t first = 0, rough = 0, detail = 0, tail = 0;
};
void scan(int gain) {
  map<array<int, 4>, uint64_t> tail;
  int limit = 2 - gain;
  map<array<int, 2>, Stats> total;
  for (int M = 1; M <= 511; M++) {
    if (sizeOf(M & endpoints) < 1 + gain || sizeOf(M & interiors) < 3)
      continue;
    for (int B = 23; B <= 28; B++)
      for (int Y = 0; Y < 4; Y++) {
        Geometry g(M, B, Y);
        for (int a = 2; a <= g.h; a++)
          for (int p = 7 * a + 5 - gain; p <= 211; p++) {
            int H = g.k + p - 7 * a - 4 + gain;
            if (11 * p > (g.h - limit) * (p + 1) + limit * H + 20 +
                             2 * (p + a + 5 * gain) + 20 + 17)
              break;
            auto &s = total[{g.h, a}];
            s.first++;
            Costs costs(g, a, p, gain);
            int I = g.I;
            const int needed = (M & endpoints) == endpoints ? 2 : 3;
            for (int mark = 0; mark <= 254; mark += 2) {
              if (sizeOf(mark) > limit)
                continue;
              int E = mark;
              if (E & ~I)
                continue;
              int roots = 0;
              bits(I, [&](int i) {
                if (costs.upper(i, E) >= p)
                  roots |= 1 << i;
              });
              if (sizeOf(roots) < 3)
                continue;
              s.rough++;
              subsets(I ^ E, [&](int D) {
                int d = sizeOf(D);
                if (d == 1)
                  return;
                subsets(I ^ D ^ E, [&](int R) {
                  int C = R | E, N = I ^ D ^ C, z = sizeOf(C);
                  if (d + z < needed)
                    return;
                  for (int b = d ? 1 : 0; b <= d / 2; b++) {
                    int l = a - z - b;
                    if (l < 0 || l > sizeOf(N))
                      continue;
                    int chosen = D | E | (l ? N : 0), opposite = D | C;
                    int possibles = roots & (chosen | opposite);
                    if (sizeOf(possibles) < 3)
                      continue;
                    s.detail++;
                    int allowed = 0;
                    bits(possibles, [&](int i) {
                      if (costs.upper(i, E, D, C, b, false) >= p)
                        allowed |= 1 << i;
                    });
                    if (sizeOf(allowed) < 3 ||
                        sizeOf(allowed & chosen) < needed ||
                        sizeOf(allowed & opposite) < needed)
                      continue;
                    assert(M == 511);
                    if (gain && d) {
                      assert(B == 28 && Y == 0 && a == 2 && p == 22 && d == 2 &&
                             E == C && z == 1 && b == 1 && !l);
                      assert(11 * p > 4 * 8 + 2 * 15 + H + 10 +
                                          2 * (p + a + 5) + 20 + 17);
                    } else if (gain) {
                      assert(a == 3 && sizeOf(E) == 1 && z == 2 && l == 1);
                    } else {
                      assert(!d && sizeOf(E) == 2 && z >= 2 && z <= 4 &&
                             a <= 4);
                    }
                    s.tail++;
                    tail[{a, z, d, l}]++;
                  }
                });
              });
            }
          }
      }
  }
  for (const auto &[k, s] : total)
    cout << "count " << gain << " " << k[0] << " " << k[1] << " " << s.first
         << " " << s.rough << " " << s.detail << " " << s.tail << endl;
  for (const auto &[k, n] : tail)
    cout << "tail " << gain << " " << k[0] << " " << k[1] << " " << k[2] << " "
         << k[3] << " " << n << endl;
}
int main() {
  scan(0);
  scan(1);
  uint64_t trials = 0;
  for (int B = 23; B <= 28; B++)
    for (int Y = 0; Y < 4; Y++) {
      Geometry g(511, B, Y);
      for (int a = 4; a <= 6; a++)
        for (int p = 7 * a + 5; p <= 211; p++) {
          int H = 64 + p - 7 * a - 4;
          if (11 * p > 4 * H + 3 * (p + 1) + 2 * (p + a) + 57)
            break;
          Costs costs(g, a, p);
          subsets(interiors, [&](int E) {
            if (sizeOf(E) < 3 || sizeOf(E) > 4 || sizeOf(E) >= a)
              return;
            subsets(interiors ^ E, [&](int D) {
              if (sizeOf(D) != 2)
                return;
              bits(D, [&](int i) {
                trials++;
                assert(costs.upper(i, E, D, E, 1, false, true) < p);
              });
            });
          });
        }
    }
  cout << "quiet " << trials << endl;
}
