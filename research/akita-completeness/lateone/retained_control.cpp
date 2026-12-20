#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

#ifdef NDEBUG
#error Enable assertions for the independent scan
#endif
constexpr int M = 254, E = 257, U = 511, infinite = 500;
int bits(int x) { return __builtin_popcount(x); }
int weight(int x) { return bits(x) + bits(x & M); }
using Routes = array<int, 4>;
using Marks = array<int, 9>;
struct Pattern {
  Marks row;
  int active;
  vector<pair<int, int>> explore;
};
vector<Pattern> policies;
void assignments(int i, int largest, Marks row) {
  if (i != 9) {
    for (int k = 0; k <= largest + 1; k++) {
      row[i] = k;
      assignments(i + 1, max(k, largest), row);
    }
    return;
  }
  if (largest < 2)
    return;
  int active = 0, seen = 0;
  array<int, 10> by{};
  for (int j = 0; j < 9; j++)
    if (row[j]) {
      by[row[j]] |= 1 << j;
      if (j >= 1 && j <= 7)
        seen |= 1 << row[j];
      active |= 1 << j;
    }
  if (bits(seen) < 2)
    return;
  for (int k = 1; k <= largest; k++) {
    int set = by[k], n = bits(set);
    if (weight(active - set) < 6)
      return;
    if (largest < 7 && n == 1)
      return;
    if (largest == 3 && n == 2 && (set & E))
      return;
  }
  vector<int> pairs, triples;
  for (int a = 0; a < 9; a++)
    if (row[a])
      for (int b = 0; b < a; b++)
        if (row[b]) {
          int ab = (1 << a) + (1 << b);
          if (row[a] == row[b])
            pairs.push_back(ab);
          else
            for (int c = 0; c < b; c++)
              if (row[c] && row[c] != row[a] && row[c] != row[b])
                triples.push_back(ab + (1 << c));
        }
  Pattern pattern{row, active, {}};
  for (int x : triples)
    pattern.explore.emplace_back(x, 0);
  for (int x : pairs)
    for (int y : pairs)
      if (x < y && row[__builtin_ctz(x)] != row[__builtin_ctz(y)])
        pattern.explore.emplace_back(x, y);
  pattern.explore.emplace_back(0, 0);
  for (int x : pairs)
    pattern.explore.emplace_back(x, 0);
  policies.push_back(pattern);
}

struct Block {
  struct Slice {
    int width, beyond, targetfree;
  };
  struct Fragment {
    int from, length, cost;
  };
  struct Choice {
    int left, right, slots, cost, labels;
  };
  vector<Choice> terrain[9];
  int local[512]{};
  using Curve = array<int, 214>;
  Curve budgets[512][3];
  Marks peaks{};
  Block(int b, int k) {
    map<int, vector<pair<int, int>>> labels;
    int identity[9][256]{};
    int outside[256]{}, plain[256]{};
    for (int j = 0; j < 9; j++)
      for (int x = 0; x < 256; x++) {
        int raw = 256 * (8 * b - 124 + j) + x - 16768;
        int id = (raw + 11000) / 11 - 1000;
        identity[j][x] = id;
        outside[x] = x / 64 == k ? 0 : 1;
        plain[x] = outside[x] || (x % 64 >= 4 && x % 64 <= 59);
        if (id >= 0)
          labels[id].emplace_back(j, x);
      }
    vector<Fragment> edges[9];
    vector<int> items[9];
    for (auto &entry : labels) {
      Marks len{}, fee{};
      for (auto [j, x] : entry.second) {
        len[j]++;
        fee[j] += outside[x];
      }
      for (int j = 0; j <= 8; j++)
        if (len[j]) {
          if (len[j] == 11)
            items[j].push_back(fee[j]);
          else {
            int sign = j > 0 && len[j - 1] ? -1 : j < 8 && len[j + 1] ? 1 : 0;
            edges[j].push_back({sign, len[j], fee[j]});
          }
        }
    }
    for (int j = 0; j < 9; j++) {
      sort(items[j].begin(), items[j].end());
      for (int keep = 0; keep < (1 << edges[j].size()); keep++) {
        Choice opt{};
        for (int r = 0; r < int(edges[j].size()); r++)
          if ((keep >> r) & 1) {
            auto a = edges[j][r];
            opt.left += a.from == -1;
            opt.right += a.from == 1;
            opt.labels += a.from != 1;
            opt.slots += a.length;
            opt.cost += a.cost;
          }
        terrain[j].push_back(opt);
        for (int f : items[j]) {
          ++opt.labels;
          opt.cost += f;
          opt.slots += 11;
          terrain[j].push_back(opt);
        }
      }
    }
    for (int set = 1; set <= 511; set++) {
      vector<Slice> parts;
      for (int x = 0; x < 256; x++) {
        bool cut = !x;
        if (x)
          for (int j = 0; j < 9; j++)
            if ((set >> j & 1) && (identity[j][x] != identity[j][x - 1]))
              cut = true;
        if (cut)
          parts.push_back({});
        ++parts.back().width;
        parts.back().beyond += outside[x];
        parts.back().targetfree += plain[x];
      }
      int t = bits(set) - 1;
      for (int area = -1; area < 3; area++) {
        if (area >= 0 && (t == 0 || t > 2))
          continue;
        int limit = area < 0 ? 2 * t : 213;
        Curve can{}, cannot{};
        auto cost = [&](int j) {
          const auto &a = parts[j];
          return area == 1 ? a.targetfree : area == 2 ? a.beyond : a.width;
        };
        for (int j = int(parts.size()) - 1; j >= 0; j--) {
          bool penalize = j > 0 && j + 1 < int(parts.size()) &&
                          cost(j) == parts[j].width &&
                          cost(j + 1) == parts[j + 1].width && cost(j) <= 4 &&
                          (cost(j) != 3 || cost(j + 1) >= 2);
          int fee = cost(j) - int(area < 0);
          for (int budget = limit; budget >= 0; budget--) {
            int use = -infinite;
            if (budget >= fee) {
              use = can[budget - fee];
              if (budget >= fee + penalize)
                use = max(use, cannot[budget - fee - penalize]);
              ++use;
            }
            cannot[budget] = max(can[budget], cannot[budget]);
            can[budget] = use;
          }
        }
        for (int budget = 0; budget <= limit; budget++) {
          int cap = t + max(can[budget], cannot[budget]);
          if (area == -1)
            local[set] = cap;
          else
            budgets[set][area][budget] = cap;
        }
      }
      peaks[t] = max(peaks[t], local[set]);
    }
  }
};
struct Tables {
  int c, p;
  Routes value[9][7];
  int bound[512]{};
  Tables(const Block &block, int p, int c, int f) : c(c), p(p) {
    int exterior = p + 2 + (c ? 1 : 0) - 4 * f;
    for (int i = 0; i < 9; i++)
      for (int opt = 0; opt < 7; opt++) {
        auto &arr = value[i][opt];
        arr.fill(-infinite);
        int delta = opt % 4, allowance = p + delta + (opt >= 4 ? 9 - 4 * c : 0);
        for (auto st : block.terrain[i]) {
          if (opt != 3 &&
              (st.slots > allowance || st.cost > exterior + delta - 2))
            continue;
          int id = 2 * st.right + st.left;
          arr[id] = max(arr[id], st.labels);
        }
      }
    for (int q = 1; q <= 511; q++)
      if (bits(q) == 2 || bits(q) == 3) {
        auto &prices = block.budgets[q];
        int f0 = bits(q) - 1, rem = c && (q & E);
        bound[q] = min(prices[rem][p + f0 - rem * (4 * c - 1)],
                       prices[2][exterior + f0 - 2]);
      }
  }
  int rest(const Pattern &r, int m, int absent) const {
    int contains = 0, core = 0;
    for (int j = 8; j >= 0; j--)
      if ((m >> j & 1) && r.row[j]) {
        contains |= 1 << r.row[j];
        if (j > 0 && j < 8)
          core |= 1 << r.row[j];
      }
    int a = 0, b = -infinite;
    for (int j = 8; j >= 0; j--) {
      if ((m | absent) >> j & 1) {
        b = -infinite;
        continue;
      }
      int target = 1 << r.row[j];
      int mode = !r.row[j]             ? 0
                 : (contains & target) ? 1
                 : bits(contains) >= 2 ? 2
                                       : 3;
      if (c && mode < 3 &&
          (!j || j == 8 || ((core & target) == 0 && mode == 1) ||
           (bits(core) < 2 && mode == 2)))
        mode += 4;
      auto &mt = value[j][mode];
      int old = a;
      a = max(a + mt[0], b + mt[2]);
      b = max(old + mt[1], b + mt[3]);
    }
    return a;
  }
  bool viable(const Pattern &r, int gone, int S, int allowance) const {
    for (auto [x, y] : r.explore) {
      int demand = p - bound[x] - bound[y] - allowance;
      int held = x | y | S;
      if (rest(r, held, gone) < demand)
        return false;
      if (c == 1 && rest(r, held | E, gone) + 5 < demand)
        return false;
    }
    return true;
  }
  bool survivor(const Pattern &r, const Block &site, int gone, int f) const {
    int allowed = ((c ? M : U) & ~gone);
    array<int8_t, 512> memo{};
    for (int T = allowed; T; T = (T - 1) & allowed) {
      if (weight(T) + c <= f)
        continue;
      bool forced = true;
      for (int S = T; S; S = (S - 1) & T) {
        if (!memo[S])
          memo[S] = viable(r, gone, S, site.local[S]) ? 1 : -1;
        if (memo[S] == 1) {
          forced = false;
          break;
        }
      }
      if (forced)
        return false;
    }
    return true;
  }
};
int main() {
  assignments(0, 0, {});
  assert(policies.size() == 8552);
  array<int, 3> first{}, masks{}, levels{}, hits{};
  Marks high{};
  for (int b = 28; b >= 23; b--)
    for (int k = 3; k >= 0; k--) {
      Block block(b, k);
      for (int j = 0; j < 9; j++)
        high[j] = max(high[j], block.peaks[j]);
      for (int c = 0; c <= 2; c++)
        for (int p = 211; p >= 4 * (6 + c) - int(c > 0); p--) {
          vector<Tables> tab;
          tab.reserve(17);
          int f0 = 6 + c;
          for (int f = f0; f <= 16 && 4 * f <= p + int(c > 0); f++)
            tab.emplace_back(block, p, c, f);
          for (const auto &r : policies) {
            if (!tab[0].viable(r, 0, 0, 0))
              continue;
            ++first[c];
            for (int m = 0; m <= 511; m++)
              if (!(m & r.active) && (!c || !(m & E))) {
                ++masks[c];
                for (int f = f0; f < f0 + int(tab.size()); f++) {
                  auto &data = tab[f - f0];
                  if (!data.viable(r, m, 0, 0))
                    break;
                  levels[c]++;
                  if (data.survivor(r, block, m, f))
                    hits[c]++;
                }
              }
          }
        }
    }
  cout << "maximum local rank bounds";
  for (int x : high)
    cout << " " << x;
  cout << endl;
  for (int c = 0; c <= 2; c++)
    cout << "mode " << c << " first " << first[c] << " masks " << masks[c]
         << " tested levels " << levels[c] << " survived " << hits[c] << endl;
  assert((first == array<int, 3>{31293, 1418, 22361}));
  assert((masks == array<int, 3>{130980, 2547, 50769}));
  assert((hits == array<int, 3>{0, 0, 0}));
}
