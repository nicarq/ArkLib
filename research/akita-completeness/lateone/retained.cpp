#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Run with assertions enabled
#endif

constexpr int all = 511, inside = 254, endpoints = 257, impossible = -500;
int count_bits(int s) { return __builtin_popcount(s); }
int first(int s) { return __builtin_ctz(s); }
int mass(int s) { return count_bits(s) + count_bits(s & inside); }
template <class F> void members(int s, F visit) {
  for (; s; s &= s - 1)
    visit(first(s));
}
using Four = array<int, 4>;
constexpr Four removed{0, impossible, impossible, impossible};
struct Fragment {
  int width, fee;
};
struct Row {
  array<Fragment, 3> cuts{};
  vector<int> fees;
  Four table(int cap, int q) const {
    Four best{impossible, impossible, impossible, impossible};
    for (int choice = 0; choice < 8; choice++) {
      int w = cap, x = q;
      members(choice, [&](int t) {
        if (!cuts[t].width)
          w = -1;
        w -= cuts[t].width;
        x -= cuts[t].fee;
      });
      if (w < 0 || x < 0)
        continue;
      int n = min(w / 11,
                  int(upper_bound(fees.begin(), fees.end(), x) - fees.begin()));
      best[choice & 3] = max(best[choice & 3], n + count_bits(choice & 6));
    }
    return best;
  }
};
struct Prices {
  vector<int> costs;
  Prices() = default;
  Prices(int start, int mask, int band, int cut) {
    vector<Fragment> strips;
    int last = 0;
    for (int stop = 1; stop <= 256; stop++) {
      bool boundary = stop == 256;
      members(mask, [&](int i) {
        if (!((start + 256 * i + stop) % 11))
          boundary = true;
      });
      if (!boundary)
        continue;
      int w = stop - last, fee = w;
      for (int x = last; x < stop; x++)
        if (x / 64 == band &&
            (cut == 2 || (cut == 1 && (x % 64 < 4 || x % 64 >= 60))))
          --fee;
      strips.push_back({w, fee});
      last = stop;
    }
    vector<int> zero{0}, one{999};
    for (size_t j = 0; j < strips.size(); j++) {
      bool extra = false;
      if (j > 1) {
        auto [w, fee] = strips[j - 1];
        auto [next, cost] = strips[j];
        extra = w == fee && next == cost && w <= 4 && (w != 3 || next >= 2);
      }
      vector<int> nz(j + 2, 999), no(j + 2, 999);
      for (size_t k = 0; k <= j; k++) {
        nz[k] = min(zero[k], one[k] + int(extra));
        no[k + 1] = min(zero[k], one[k]) + strips[j].fee;
      }
      zero.swap(nz);
      one.swap(no);
    }
    for (size_t k = 0; k < zero.size(); k++)
      costs.push_back(min(zero[k], one[k]));
  }
  int rank(int free, int budget, bool local = false) const {
    for (int k = int(costs.size()) - 1; k >= 0; k--)
      if (costs[k] - (local ? k : 0) <= budget)
        return k + free;
    return -1;
  }
};
struct Site {
  array<Row, 9> rows;
  array<array<Prices, 3>, 512> curves;
  array<int, 512> limit{};
  Site(int b, int band) {
    int start = 256 * (8 * b - 124) - 16768;
    for (int i = 0; i <= 8; i++) {
      int base = start + 256 * i;
      auto &r = rows[i];
      for (int x = max(0, -base); x < 256;) {
        int end = min(256, x + 11 - (base + x) % 11);
        int w = end - x;
        int fee = w - max(0, min(64 * band + 64, end) - max(x, 64 * band));
        if (w == 11)
          r.fees.push_back(fee);
        else {
          int cut = x == 0 ? 0 : 1;
          if (i + cut == 0 || i + cut == 9)
            cut = 2;
          r.cuts[cut] = {w, fee};
        }
        x = end;
      }
      sort(r.fees.begin(), r.fees.end());
      partial_sum(r.fees.begin(), r.fees.end(), r.fees.begin());
    }
    for (int m = 1; m <= all; m++) {
      int t = count_bits(m) - 1;
      Prices full(start, m, band, 0);
      limit[m] = full.rank(t, 2 * t, true);
      if (t == 1 || t == 2) {
        curves[m][0] = std::move(full);
        for (int kind : {1, 2})
          curves[m][kind] = Prices(start, m, band, kind);
      }
    }
  }
};
struct Prefix {
  int x, y;
};
struct Profile {
  int active = 0;
  vector<int> classes;
  array<int, 9> line{};
  vector<Prefix> starts;
  Profile(vector<int> list) : classes(std::move(list)) {
    vector<int> pairs;
    for (int c : classes) {
      active |= c;
      members(c, [&](int j) { line[j] = c; });
      for (int s = c; s; s = (s - 1) & c)
        if (count_bits(s) == 2) {
          for (int h : pairs)
            if (!(h & c))
              starts.push_back({s, h});
          pairs.push_back(s);
        }
    }
    for (int s = active; s; s = (s - 1) & active)
      if (count_bits(s) == 3) {
        int n = 0;
        for (int c : classes)
          n += bool(c & s);
        if (n == 3)
          starts.push_back({s, 0});
      }
    for (int s : pairs)
      starts.push_back({s, 0});
    starts.push_back({0, 0});
  }
};
vector<Profile> catalog;
void generate(int available, vector<int> &classes) {
  if (available) {
    int low = available & -available;
    for (int s = available; s; s = (s - 1) & available)
      if (s & low) {
        classes.push_back(s);
        generate(available ^ s, classes);
        classes.pop_back();
      }
    return;
  }
  int active = 0, k = classes.size(), r = 0;
  for (int s : classes) {
    active |= s;
    r += bool(s & inside);
  }
  if (r < 2)
    return;
  for (int s : classes) {
    if (k <= 6 && count_bits(s) == 1)
      return;
    if (k == 3 && count_bits(s) == 2 && (s & endpoints))
      return;
    if (mass(active ^ s) < 6)
      return;
  }
  catalog.emplace_back(classes);
}
struct Trial {
  int p, c, q;
  Four tab[9][7];
  int bound[512]{};
  Trial(const Site &site, int p, int c, int f)
      : p(p), c(c), q(p + 2 + int(c > 0) - 4 * f) {
    assert(q >= 2);
    for (int i = 0; i < 9; i++)
      for (int j = 0; j < 7; j++) {
        int t = j % 4;
        int width = t == 3 ? 256 : p + t + (j >= 4 ? 9 - 4 * c : 0);
        tab[i][j] = site.rows[i].table(width, t == 3 ? 256 : q - 2 + t);
      }
    for (int m = 1; m <= all; m++) {
      int t = count_bits(m) - 1;
      if (t == 1 || t == 2) {
        bool edge = c && (m & endpoints);
        auto &curves = site.curves[m];
        bound[m] = min(curves[edge].rank(t, p + t - (edge ? 4 * c - 1 : 0)),
                       curves[2].rank(t, q + t - 2));
      }
    }
  }
  int after(const Profile &P, int held, int gone) const {
    int n = 0, h = 0;
    for (int group : P.classes)
      if (group & held) {
        ++n;
        h += bool(group & held & inside);
      }
    int a = 0, b = impossible;
    for (int i = 0; i < 9; i++) {
      int line = P.line[i], x = !(line)         ? 0
                                : (line & held) ? 1
                                : n >= 2        ? 2
                                                : 3;
      if (c && x != 3 &&
          ((endpoints >> i & 1) || (x == 1 && !(line & held & inside)) ||
           (x == 2 && h < 2)))
        x += 4;
      const Four &mat = ((held | gone) >> i & 1) ? removed : tab[i][x];
      int next = max(a + mat[0], b + mat[1]);
      b = max(a + mat[2], b + mat[3]);
      a = next;
    }
    return a;
  }
  bool coarse(const Profile &P) const {
    for (auto [x, y] : P.starts) {
      int r = bound[x] + bound[y];
      if (r + after(P, x | y, 0) < p)
        return false;
      if (c == 1 && r + 5 + after(P, x | y | endpoints, 0) < p)
        return false;
    }
    return true;
  }
};
struct Proof {
  const Site &site;
  const Profile &P;
  const Trial &trial;
  int gone;
  array<int, 512> cache;
  int after(int held) {
    if (cache[held] < 0)
      cache[held] = trial.after(P, held, gone);
    return cache[held];
  }
  bool impossible_support(int s, int upper) {
    for (auto [x, y] : P.starts) {
      int want = trial.p - upper - trial.bound[x] - trial.bound[y];
      if (want > after(x | y | s))
        return true;
      if (trial.c == 1 && want > 5 + after(x | y | s | endpoints))
        return true;
    }
    return false;
  }
  int forced() {
    cache.fill(-1);
    if (impossible_support(0, 0))
      return 100;
    int live = (trial.c ? inside : all) & ~gone;
    bool ok[512]{};
    ok[0] = true;
    int result = 0;
    for (int s = 1; s <= live; s++)
      if ((s & live) == s) {
        bool enough = true;
        for (int x = s; x; x &= x - 1)
          if (!ok[s ^ (x & -x)]) {
            enough = false;
            break;
          }
        if (enough && impossible_support(s, site.limit[s])) {
          ok[s] = true;
          result = max(result, mass(s));
        }
      }
    return result + trial.c;
  }
};
int main() {
  vector<int> empty;
  for (int s = all; s; s--)
    generate(s, empty);
  assert(catalog.size() == 8552);
  cout << "class patterns " << catalog.size() << endl;
  for (int c = 0; c <= 2; c++) {
    uint64_t trials = 0, first_pass = 0, masks = 0, rounds = 0, hits = 0;
    Four depths{};
    for (int b = 23; b <= 28; b++)
      for (int band = 0; band <= 3; band++) {
        Site site(b, band);
        int minimum = 6 + c;
        for (int p = 4 * minimum - int(c > 0); p <= 211; p++) {
          vector<Trial> tests;
          tests.reserve(17);
          for (int f = minimum; f <= 16 && p + int(c > 0) >= 4 * f; f++)
            tests.emplace_back(site, p, c, f);
          for (const Profile &P : catalog) {
            ++trials;
            if (!tests[0].coarse(P))
              continue;
            ++first_pass;
            int possible = (c ? inside : all) & ~P.active;
            for (int gone = possible;; gone = (gone - 1) & possible) {
              ++masks;
              size_t index = 0;
              int depth = 0;
              while (index < tests.size()) {
                int next = Proof{site, P, tests[index], gone, {}}.forced();
                rounds++;
                depth++;
                if (next <= int(index) + minimum) {
                  hits++;
                  if (hits <= 10)
                    cout << "survivor " << c << " " << b << " " << band << " "
                         << p << " " << gone << " " << next << " " << P.active
                         << endl;
                  break;
                }
                index = next - minimum;
              }
              ++depths[min(3, depth)];
              if (!gone)
                break;
            }
          }
        }
      }
    cout << "mode " << c << " tested " << trials << " first " << first_pass
         << " masks " << masks << " rounds " << rounds << " depth " << depths[1]
         << " " << depths[2] << " " << depths[3] << " survived " << hits
         << endl;
    assert(!hits);
  }
}
