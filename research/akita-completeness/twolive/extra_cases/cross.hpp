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

  int partial[9][9][212]{};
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
        auto path = [&](int *table) {
          auto raw = out;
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
          for (int r = 0; r <= 211; r++) {
            while (n < (int)weight.size() && sum + weight[n] <= r)
              sum += weight[n++];
            table[r] = n + 1;
          }
        };
        path(partial[i][j]);
      }
  }
};
