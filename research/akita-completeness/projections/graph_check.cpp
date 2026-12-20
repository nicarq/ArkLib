#include "caps.hpp"
struct DirectRow {
  vector<int> price{0};
  array<Piece, 3> edge{};
  void insert(int neighbor, int length, int cost) {
    if (length == 11) {
      price.push_back(10000);
      for (int a = int(price.size()) - 1; a > 0; --a)
        price[a] = min(price[a], price[a - 1] + cost);
    } else {
      assert(!edge[neighbor + 1].size);
      edge[neighbor + 1] = {length, cost};
    }
  }
  struct Bound {
    int width[8], extra[8], score[8];
    int best(int c, int b) const {
      return c < width[b] ? -500
                          : score[b] + min(extra[b], (c - width[b]) / 11);
    }
  };
  Bound prepare(int o, int held) const {
    Bound answer{};
    for (int b = 0; b < 8; b++) {
      int width = 0, charge = 0;
      for (int j = 0; j < 3; j++)
        if (b >> j & 1) {
          Piece v = edge[j];
          if (v.size == 0)
            charge = 1000;
          charge += v.cost;
          if (j == 1 || (j == 0 && !(held & 1)) || (j == 2 && !(held & 2)))
            width += v.size;
        }
      int n = -1;
      for (int r = 0; r < int(price.size()); r++)
        if (price[r] + charge <= o)
          n = r;
      answer.width[b] = n < 0 ? 1000 : width;
      answer.extra[b] = n;
      answer.score[b] = bool(b & 2) + bool(b & 1);
    }
    return answer;
  }
};
using DirectGrid = array<DirectRow, 9>;
DirectGrid make_grid(int block, int band, int mask) {
  bool target[256] = {};
  for (int i = 0; i < 9; i++)
    if (mask >> i & 1)
      for (int a = -4; a <= 3; a++) {
        int j = 8 * i + a;
        if (0 <= j && j < 64)
          target[band * 64 + j] = true;
      }
  DirectGrid rows;
  int origin = (8 * block - 124) * 256;
  for (int label = 0; label < 1024; label++) {
    map<int, Piece> pieces;
    for (int j = 0; j < 11; j++) {
      int offset = 6 * 2560 + 1024 * 256 * 11 / 2048 + 11 * label + j - origin;
      if (offset >= 0 && offset < 2304) {
        Piece &v = pieces[offset / 256];
        v.size++;
        v.cost += !target[offset % 256];
      }
    }
    bool skip = false;
    for (auto &entry : pieces)
      if (!(mask >> entry.first & 1))
        skip = true;
    if (skip)
      continue;
    for (auto &[i, piece] : pieces) {
      int d = pieces.begin()->first + pieces.rbegin()->first - 2 * i;
      rows[i].insert(d, piece.size, piece.cost);
    }
  }
  return rows;
}
void check_limits(const Graph &g, DirectRow::Bound (&bound)[9][4],
                  const Nine &caps, const Nine &priority, int set, int round) {
  Limits limits(g.H);
  limits.stage = priority;
  limits.first = caps;
  for (int i = 0; i < 9; i++)
    limits.whole[i] = (caps[8 - i] * 103 + i * 47 + round * 17) % 325;
  int touch[2] = {0, -500}, upper[2] = {0, -500};
  for (int i = 8; i >= 0; i--) {
    int held = (i > 0 && priority[i] > priority[i - 1]) +
               2 * (i < 8 && priority[i] > priority[i + 1]);
    int nextTouch[2] = {-500, -500}, nextUpper[2] = {-500, -500};
    for (int before = 0; before <= 1; before++)
      for (int after = 0; after <= 1; after++) {
        int index = before + 4 * after;
        auto best = [&](int h, int cap) {
          auto &b = bound[i][h];
          cap = min({cap, g.H, 256});
          return max(b.best(cap, index), b.best(cap, index + 2));
        };
        int full = best(0, limits.whole[i]),
            first = best(held, limits.first[i]);
        if (full < 0)
          continue;
        int selected = set >> i & 1;
        int occupied = selected ? full : (i && before && (set >> (i - 1) & 1));
        nextTouch[before] = max(nextTouch[before], touch[after] + occupied);
        if (first >= 0)
          nextUpper[before] =
              max(nextUpper[before], upper[after] + min(full, first));
      }
    for (int x = 0; x < 2; x++) {
      touch[x] = nextTouch[x];
      upper[x] = nextUpper[x];
    }
  }
  assert(touch[0] == touching(g, set, limits.whole));
  assert(upper[0] == limits.upper(g));
}
int main() {
  uint64_t entries = 0, reversals = 0, layouts = 0;
  for (int mask = 1; mask < 512; mask++)
    if (countset(mask) >= 8) {
      for (int block = 23; block <= 28; block++)
        for (int band = 0; band < 4; band++) {
          Graph g(mask, block, band);
          auto grid = make_grid(block, band, mask);
          ++layouts;
          for (int o = 0; o <= 258; o++) {
            g.prepare(o);
            DirectRow::Bound bound[9][4];
            for (int i = 0; i < 9; i++)
              for (int held = 0; held < 4; held++) {
                auto v = bound[i][held] = grid[i].prepare(o, held);
                for (int c = 0; c <= min(256, g.H + 24); c++) {
                  auto p = g.transfer[i][held][c];
                  int ref[4] = {p.a, p.b, p.c, p.d};
                  for (int left = 0; left < 2; left++)
                    for (int right = 0; right < 2; right++) {
                      int b = left + 4 * right;
                      int expected = max(v.best(c, b), v.best(c, b + 2));
                      if (expected >= 0)
                        expected += right - left;
                      assert(ref[2 * left + right] == expected);
                      ++entries;
                    }
                }
              }
            for (int round = 0; round < 23; round++) {
              Nine caps{}, priority{};
              for (int i = 0; i < 9; i++) {
                caps[i] = (round * 97 + i * 19 + mask * 7) % min(257, g.H + 25);
                priority[i] =
                    (round * (i + 1) + (mask >> i) + block + band * i) % 5;
              }
              int suffix[2] = {0, -500};
              for (int i = 8; i >= 0; i--) {
                int held = (i > 0 && priority[i - 1] < priority[i]) +
                           2 * (i < 8 && priority[i + 1] < priority[i]);
                int next[2] = {-500, -500};
                for (int b = 0; b < 8; b++) {
                  auto value = bound[i][held].best(caps[i], b);
                  if (value >= 0)
                    next[b & 1] = max(next[b & 1], value + suffix[b >> 2]);
                }
                suffix[0] = next[0];
                suffix[1] = next[1];
              }
              assert(g.tally(caps, priority) == suffix[0]);
              check_limits(
                  g, bound, caps, priority,
                  (round * 89 + block * 397 + o * 31 + band * 61 + mask) % 512,
                  round);
              ++reversals;
            }
          }
        }
    }
  cout << "physical layouts " << layouts << ", transfer entries " << entries
       << ", reverse tallies per test " << reversals << '\n';
}
