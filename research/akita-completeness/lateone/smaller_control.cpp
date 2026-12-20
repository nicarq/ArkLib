#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
constexpr int N = 9, everything = 511, ins = 254;
using Numbers = array<int, N>;
int bits(int x) { return __builtin_popcount(x); }
bool has(int x, int i) { return (x & (1 << i)) != 0; }
struct Fragment {
  int touched = 0, exterior = 0;
  Numbers lanes{}, outside{};
};
struct Grid {
  vector<Fragment> boundary;
  array<vector<int>, N> cost;
  Numbers central{};
  int singles[9][9][107]{}, partial[9][9][107]{}, restricted[9][9][107]{};
  Grid(int b, int k) {
    int start = (8 * b - 124) * 256;
    for (int label = 0; label < 1024; label++) {
      Fragment frag;
      for (int j = 0; j < 11; j++) {
        int x = 16768 + 11 * label + j - start;
        if (x < 0 || x >= 9 * 256)
          continue;
        int i = x / 256;
        frag.lanes[i]++;
        frag.touched |= 1 << i;
        if ((x % 256) / 64 != k) {
          frag.outside[i]++;
          frag.exterior |= 1 << i;
        }
      }
      if (!frag.touched)
        continue;
      auto full = find(frag.lanes.begin(), frag.lanes.end(), 11);
      if (full == frag.lanes.end())
        boundary.push_back(frag);
      else {
        int i = full - frag.lanes.begin();
        cost[i].push_back(frag.outside[i]);
        central[i] += frag.outside[i] == 0;
      }
    }
    for (auto &row : cost)
      sort(row.begin(), row.end());
    auto id = [&](int i, int x) {
      return (start + 256 * i + x - 16768 + 11000) / 11;
    };
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++) {
        map<pair<int, int>, pair<int, int>> cells;
        for (int x = 0; x < 256; x++) {
          auto &w = cells[{id(i, x), id(j, x)}];
          w.first++;
          if (x / 64 != k)
            w.second++;
        }
        vector<int> total, out;
        for (auto &kv : cells) {
          total.push_back(kv.second.first);
          out.push_back(kv.second.second);
        }
        int sep = *min_element(total.begin() + 1, total.end() - 1);
        int slack = 0;
        for (int n : out)
          if (n > 0)
            slack += max(0, sep - n);
        auto path = [&](bool outside, int *table) {
          auto raw = outside ? out : total;
          auto weight = raw;
          for (size_t a = 1; a + 1 < total.size(); a++) {
            if (sep > 3 || total[a] != sep || total[a + 1] != 11 - sep)
              continue;
            if (raw[a] != total[a] || raw[a + 1] != total[a + 1])
              continue;
            weight[a]++;
            weight[a + 1]--;
          }
          sort(weight.begin(), weight.end());
          int sum = 0, n = 0;
          for (int r = 0; r <= 106; r++) {
            while (n < (int)weight.size() && sum + weight[n] <= r)
              sum += weight[n++];
            table[r] = n + 1;
          }
        };
        path(false, singles[i][j]);
        path(true, partial[i][j]);
        for (int q = 1; q <= 106; q++)
          restricted[i][j][q] =
              sep == 1 ? 300 : (k == 0 || k == 3 ? 1 : 2) + (q + slack) / sep;
      }
  }
};
struct PairRule {
  int i, j, both, exterior;
};
struct Case {
  const Grid &g;
  int p, D, q, inactive;
  Numbers cap{};
  vector<PairRule> edges;
  Case(const Grid &g, int p, int D, int v, int c, int m)
      : g(g), p(p), D(D), q(p + 1 + v - 4 * c - 8 * m),
        inactive((v ? ins : everything) - D) {
    for (int i = 0; i < N; i++) {
      cap[i] = p + has(D, i);
      if (v && (i == 0 || i == 8))
        cap[i] = p + 10 - 4 * c;
    }
    int active = D;
    if (v && bits(D) == 2)
      active |= 257;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++) {
        if (!has(active, i) || !has(active, j))
          continue;
        int bound = g.partial[i][j][q];
        if (has(D, i) && has(D, j))
          bound = min(bound, g.singles[i][j][p + 1]);
        edges.push_back({i, j, bound, g.restricted[i][j][q]});
      }
    if (v && c == 1)
      edges.push_back({0, 8, 5, 300});
  }
  bool coarse() const {
    int room = 17;
    for (int n : cap)
      room += n;
    for (auto r : edges)
      if ((has(D, r.i) || has(D, r.j)) &&
          11 * (p - r.both) > room - cap[r.i] - cap[r.j])
        return false;
    return true;
  }
  bool possible(int anchor, int need, int touched = everything,
                int prefix = everything, int prefixRank = 0) const {
    Numbers local{};
    for (int i = 0; i < N; i++) {
      int cut = 0;
      for (auto &f : g.boundary)
        if (f.lanes[i] && !(f.touched & prefix))
          cut += 11 - f.lanes[i];
      int value = prefixRank + bits(prefix);
      local[i] =
          has(prefix, i) || !has(ins, i) ? 256 : value + (value + cut) / 10;
    }
    for (int state = (1 << g.boundary.size()) - 1; state >= 0; state--) {
      Numbers room = cap, budget{}, upper{}, quota = local;
      for (int i = 0; i < N; i++)
        budget[i] = q - has(inactive, i);
      room[anchor] = budget[anchor] = 256;
      bool ok = true;
      for (int b = state; b && ok; b &= b - 1) {
        auto &frag = g.boundary[__builtin_ctz(b)];
        if (!(frag.touched & touched)) {
          ok = false;
          break;
        }
        for (int m = frag.touched; m; m &= m - 1) {
          int i = __builtin_ctz(m);
          if (!(frag.touched & prefix))
            quota[i] -= frag.lanes[i];
          if (has(inactive, i) || !has(frag.touched, anchor)) {
            room[i] -= frag.lanes[i];
            budget[i] -= frag.outside[i];
          }
          ok &= quota[i] >= 0 && room[i] >= 0 && budget[i] >= 0;
        }
      }
      if (!ok)
        continue;
      int total = bits(state);
      for (int i = 0; i < N; i++)
        if (has(touched, i)) {
          int h = min(quota[i], room[i]) / 11;
          int cost = 0;
          for (int fee : g.cost[i])
            if (upper[i] < h && (cost += fee) <= budget[i])
              upper[i]++;
          total += upper[i];
        }
      if (total < need)
        continue;
      vector<PairRule> rules;
      for (auto r : edges) {
        int unionmask = (1 << r.i) | (1 << r.j);
        for (int b = state; b; b &= b - 1) {
          auto &f = g.boundary[__builtin_ctz(b)];
          if (f.touched & unionmask)
            r.both--;
          if (f.exterior & unionmask)
            r.exterior--;
        }
        if (min(r.both, r.exterior) < 0) {
          ok = false;
          break;
        }
        if (upper[r.i] + upper[r.j] > min(r.both, r.exterior))
          rules.push_back(r);
      }
      if (!ok)
        continue;
      auto search = [&](auto &self, int total) -> bool {
        for (auto &r : rules) {
          int i = r.i, j = r.j;
          int shortfall = upper[i] + upper[j] - r.both;
          bool outside = false;
          if (shortfall <= 0) {
            shortfall = max(0, upper[i] - g.central[i]) +
                        max(0, upper[j] - g.central[j]) - r.exterior;
            outside = true;
          }
          if (shortfall <= 0)
            continue;
          if (total - shortfall < need)
            return false;
          int a = outside ? max(0, upper[i] - g.central[i]) : upper[i];
          int b = outside ? max(0, upper[j] - g.central[j]) : upper[j];
          for (int cut = max(0, shortfall - b); cut <= min(a, shortfall);
               cut++) {
            upper[i] -= cut;
            upper[j] -= shortfall - cut;
            if (self(self, total - shortfall))
              return true;
            upper[i] += cut;
            upper[j] += shortfall - cut;
          }
          return false;
        }
        return true;
      };
      if (search(search, total))
        return true;
    }
    return false;
  }
  bool pass() const {
    for (int i = 8; i >= 0; i--)
      if (has(D, i) && !possible(i, p))
        return false;
    return true;
  }
  bool last() const {
    for (int i = 1; i <= 5; i++)
      for (int j = i + 1; j <= 6; j++)
        for (int k = j + 1; k <= 7; k++) {
          int T = (1 << i) | (1 << j) | (1 << k);
          if (!(D & T))
            continue;
          int a = __builtin_ctz(D & T);
          int r = p;
          while (r && !possible(a, r, T))
            r--;
          if (possible(a, p, everything, T, r))
            return true;
        }
    return false;
  }
};
void pairs() {
  for (int c = 0; c <= 2; c++) {
    int tested = 0, first_pass = 0, anchored = 0, tails = 0;
    for (int b = 28; b >= 23; b--)
      for (int band = 3; band >= 0; band--) {
        Grid g(b, band);
        for (int D = 0; D < 512; D++) {
          if ((c && (D & 257)) || bits(D & ins) < 2 ||
              (!c && 2 * bits(D) - bits(D & 257) < 6))
            continue;
          for (int p = 103; p >= 16 + 4 * c - (c > 0); p--) {
            tested++;
            Case model(g, p, D, c > 0, c, 2);
            if (!model.coarse())
              continue;
            first_pass++;
            if (!model.pass())
              continue;
            anchored++;
            for (int i = 1; i <= 6; i++)
              for (int j = i + 1; j <= 7; j++) {
                int T = (1 << i) | (1 << j);
                if (!(D & T))
                  continue;
                int a = __builtin_ctz(D & T), r = p;
                while (r && !model.possible(a, r, T))
                  r--;
                if (!model.possible(a, p, everything, T, r))
                  continue;
                tails++;
                cout << "tail " << c << " " << b << " " << band << " " << p
                     << " " << D << " " << T << " " << r << endl;
              }
          }
        }
      }
    cout << "mode " << c << " tested " << tested << " first " << first_pass
         << " anchors " << anchored << " tails " << tails << endl;
  }
}

int main() {
  for (int c = 0; c <= 2; c++) {
    int v = c != 0, coarse = 0, anchors = 0;
    for (int b = 28; b >= 23; b--)
      for (int k = 3; k >= 0; k--) {
        Grid g(b, k);
        for (int D = 0; D < 512; D++) {
          if (v && (D & 257))
            continue;
          if (bits(D & 254) < 2 || (!v && 2 * bits(D) - bits(D & 257) < 6))
            continue;
          for (int p = 103; p >= 24 + 4 * c - v; p--) {
            Case C(g, p, D, v, c, 3);
            if (!C.coarse())
              continue;
            coarse++;
            if (!C.pass())
              continue;
            anchors++;
            assert(!C.last());
            if (C.q >= 9)
              assert(!Case(g, p, D, v, c, 4).pass());
          }
        }
      }
    cout << "mode " << c << " first " << coarse << " exact anchors " << anchors
         << " no survivor" << endl;
  }
  pairs();
}
