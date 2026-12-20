#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

#ifdef NDEBUG
#error Run the arithmetic with assertions enabled
#endif

using Row = array<int, 9>;
constexpr int interior = 254, endpoints = 257, all = 511;
int size_of(int set) { return __builtin_popcount(set); }
int first(int set) { return __builtin_ctz(set); }

struct Cut {
  int rows = 0, outside = 0;
  Row width{}, fee{};
};
struct Pair {
  int rows, d, loss = 0, runs;
  vector<int> whole, exterior;
  Pair(int start, int band, int i, int j)
      : rows((1 << i) | (1 << j)),
        d(min((3 * (j - i)) % 11, (3 * (i - j + 11)) % 11)),
        runs((band == 0 || band == 3) ? 1 : 2) {
    int last = 0;
    for (int x = 1; x <= 256; x++) {
      if (x < 256 && (start + 256 * i + x) % 11 && (start + 256 * j + x) % 11)
        continue;
      int w = x - last,
          removed = max(0, min(x, 64 * (band + 1)) - max(last, 64 * band));
      whole.push_back(w);
      exterior.push_back(w - removed);
      if (w > removed)
        loss += max(0, d - w + removed);
      last = x;
    }
    for (auto *v : {&whole, &exterior}) {
      for (size_t t = 1; t + 1 < v->size(); t++) {
        if (d <= 3 && (*v)[t] == d && (*v)[t + 1] == 11 - d) {
          ++(*v)[t];
          --(*v)[t + 1];
        }
      }
      sort(v->begin(), v->end());
    }
  }
  int bound(int budget, bool off) const {
    int r = 1;
    for (int width : off ? exterior : whole) {
      budget -= width;
      if (budget < 0)
        break;
      r++;
    }
    return r;
  }
};
struct Site {
  vector<Cut> cuts;
  vector<Pair> pairs;
  array<vector<int>, 9> prices;
  Row inside{};
  Site(int block, int band) {
    int start = 256 * (8 * block - 124) - 16768;
    map<int, Cut> slots;
    for (int i = 0; i < 9; i++) {
      for (int j = 0; j < i; j++)
        pairs.emplace_back(start, band, j, i);
      for (int x = 0; x < 256; x++) {
        int absolute = start + 256 * i + x;
        if (absolute < 0)
          continue;
        auto &item = slots[absolute / 11];
        item.rows |= 1 << i;
        item.width[i]++;
        if (x / 64 != band) {
          item.outside |= 1 << i;
          item.fee[i]++;
        }
      }
    }
    for (auto &entry : slots) {
      auto &item = entry.second;
      int i = first(item.rows);
      if (item.width[i] == 11)
        prices[i].push_back(item.fee[i]);
      else
        cuts.push_back(item);
    }
    assert(cuts.size() <= 10);
    for (int i = 0; i < 9; i++) {
      auto &fees = prices[i];
      sort(fees.begin(), fees.end());
      inside[i] = count(fees.begin(), fees.end(), 0);
    }
  }
};
struct Limit {
  int rows, cap;
  bool exterior;
};
struct Model {
  const Site &site;
  int p, active, q, stationary;
  Row caps{};
  vector<Limit> limits;
  Model(const Site &site, int p, int D, int v, int full, int m)
      : site(site), p(p), active(D), q(p + 1 + v - 8 * m - 4 * (v + full)),
        stationary((v ? interior : all) ^ D) {
    assert(q >= 1);
    for (int i = 0; i < 9; i++) {
      caps[i] = stationary >> i & 1         ? p
                : v && (endpoints >> i & 1) ? p + (full ? 2 : 6)
                                            : p + 1;
    }
    if (v && !full)
      limits.push_back({endpoints, 5, false});
    int post = D | ((v && size_of(D) == 2) ? endpoints : 0);
    for (auto &pair : site.pairs) {
      int T = pair.rows;
      if ((T & D) == T)
        limits.push_back({T, pair.bound(p + 1, false), false});
      if ((T & post) == T) {
        limits.push_back({T, pair.bound(q, true), false});
        if (pair.d > 1)
          limits.push_back({T, pair.runs + (q + pair.loss) / pair.d, true});
      }
    }
  }
  bool coarse() const {
    for (auto limit : limits) {
      if (limit.exterior || !(limit.rows & active))
        continue;
      int room = 17;
      for (int i = 0; i < 9; i++)
        if (!(limit.rows >> i & 1))
          room += caps[i];
      if (11 * (p - limit.cap) > room)
        return false;
    }
    return true;
  }
  int upper(int state, Row available, int total) const {
    while (true) {
      bool changed = false;
      int allowance = total;
      for (auto limit : limits) {
        int used = 0, can_trim = 0;
        for (int mask = limit.rows; mask; mask &= mask - 1) {
          int i = first(mask);
          int n = limit.exterior ? max(0, available[i] - site.inside[i])
                                 : available[i];
          if (n) {
            used += n;
            can_trim |= 1 << i;
          }
        }
        if (used + size_of(state) <= limit.cap)
          continue;
        for (int mask = state; mask; mask &= mask - 1) {
          auto &cut = site.cuts[first(mask)];
          if ((limit.exterior ? cut.outside : cut.rows) & limit.rows)
            used++;
        }
        int loss = used - limit.cap;
        if (loss <= 0)
          continue;
        if (!can_trim)
          return -1;
        if (size_of(can_trim) > 1) {
          allowance = min(allowance, total - loss);
          continue;
        }
        int i = first(can_trim);
        if (available[i] < loss)
          return -1;
        available[i] -= loss;
        total -= loss;
        changed = true;
        break;
      }
      if (!changed)
        return allowance;
    }
  }
  int maximum(int anchor, int selected = all, int prefix = all,
              int x = 256) const {
    int best = 0;
    Row fresh{};
    fresh.fill(256);
    if (prefix != all) {
      Row missing{};
      for (auto &cut : site.cuts)
        if (!(cut.rows & prefix)) {
          for (int i = 1; i <= 7; i++)
            if (cut.width[i])
              missing[i] += 11 - cut.width[i];
        }
      for (int i = 1; i <= 7; i++)
        if (!(prefix >> i & 1))
          fresh[i] = x + (x + missing[i]) / 10;
    }
    for (int state = 0; state < (1 << site.cuts.size()); state++) {
      Row left = caps, outer{}, local = fresh, available{};
      outer.fill(q);
      for (int i = 0; i < 9; i++)
        if (stationary >> i & 1)
          outer[i]--;
      outer[anchor] = left[anchor] = 256;
      bool ok = true;
      for (int bits = state; bits; bits &= bits - 1) {
        auto &cut = site.cuts[first(bits)];
        if (!(cut.rows & selected)) {
          ok = false;
          break;
        }
        for (int rows = cut.rows; rows; rows &= rows - 1) {
          int i = first(rows);
          if (!(cut.rows & prefix))
            local[i] -= cut.width[i];
          if ((stationary >> i & 1) || !(cut.rows >> anchor & 1)) {
            left[i] -= cut.width[i];
            outer[i] -= cut.fee[i];
          }
          if (min({left[i], outer[i], local[i]}) < 0) {
            ok = false;
            break;
          }
        }
        if (!ok)
          break;
      }
      if (!ok)
        continue;
      int total = size_of(state);
      for (int rows = selected; rows; rows &= rows - 1) {
        int i = first(rows), space = min(left[i], local[i]);
        for (int fee : site.prices[i]) {
          if ((outer[i] -= fee) < 0 || (space -= 11) < 0)
            break;
          available[i]++;
        }
        total += available[i];
      }
      if (total <= best)
        continue;
      best = max(best, upper(state, available, total));
      if (best >= p)
        return p;
    }
    return best;
  }
  bool anchors() const {
    for (int bits = active; bits; bits &= bits - 1)
      if (maximum(first(bits)) < p)
        return false;
    return true;
  }
  bool three() const {
    for (int T = interior; T; T = (T - 1) & interior) {
      if (size_of(T) != 3 || !(T & active))
        continue;
      int i = first(T & active);
      int rank = maximum(i, T);
      if (maximum(i, all, T, rank + 3) >= p)
        return true;
    }
    return false;
  }
};
void scan(int v, int full) {
  int tested = 0, first_pass = 0, anchored = 0, three = 0, four = 0;
  for (int b = 23; b <= 28; b++)
    for (int band = 0; band < 4; band++) {
      Site site(b, band);
      int pool = v ? interior : all;
      for (int p = 24 + 3 * v + 4 * full; p <= 103; p++) {
        for (int D = pool; D; D = (D - 1) & pool) {
          if (size_of(D & interior) < 2 ||
              (!v && 2 * size_of(D & interior) + size_of(D & endpoints) < 6))
            continue;
          tested++;
          Model model(site, p, D, v, full, 3);
          if (!model.coarse())
            continue;
          first_pass++;
          if (!model.anchors())
            continue;
          anchored++;
          if (model.three())
            three++;
          if (model.q >= 9 && Model(site, p, D, v, full, 4).anchors())
            four++;
        }
      }
    }
  cout << "gain " << v << " full " << full << " tested " << tested << " first "
       << first_pass << " anchors " << anchored << " three " << three
       << " four or more " << four << endl;
  assert(!three && !four);
}
void pairs() {
  for (int c = 0; c <= 2; c++) {
    int tested = 0, first_pass = 0, anchored = 0, tails = 0;
    for (int b = 23; b <= 28; b++)
      for (int band = 0; band < 4; band++) {
        Site site(b, band);
        for (int p = 16 + 4 * c - (c > 0); p <= 103; p++)
          for (int D = all; D; D = (D - 1) & all) {
            if ((c && (D & endpoints)) || size_of(D & interior) < 2 ||
                (!c && 2 * size_of(D & interior) + size_of(D & endpoints) < 6))
              continue;
            tested++;
            Model model(site, p, D, c > 0, c == 2, 2);
            if (!model.coarse())
              continue;
            first_pass++;
            if (!model.anchors())
              continue;
            anchored++;
            for (int T = interior; T; T = (T - 1) & interior) {
              if (size_of(T) != 2 || !(T & D))
                continue;
              int i = first(T & D);
              int rank = model.maximum(i, T);
              if (model.maximum(i, all, T, rank + 2) < p)
                continue;
              tails++;
              cout << "tail " << c << " " << b << " " << band << " " << p << " "
                   << D << " " << T << " " << rank << endl;
            }
          }
      }
    cout << "mode " << c << " tested " << tested << " first " << first_pass
         << " anchors " << anchored << " tails " << tails << endl;
  }
}

int main() {
  scan(0, 0);
  scan(1, 0);
  scan(1, 1);
  pairs();
}
