#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

using namespace std;

struct Run {
  int start;
  int end;
  int finished;
  int live;
};

vector<Run> partitions() {
  array<int, 64> starts{};
  array<int, 9> stops{};
  for (int &a : starts)
    cin >> a;
  for (int &b : stops)
    cin >> b;
  vector<Run> runs;
  for (int end = 0; end <= 64; ++end) {
    int live = 0, finished = 0;
    for (int start = end; start >= 0; --start) {
      if (start == 0) {
        for (int i = 0; i < 9; ++i) {
          if (!(starts[0] & (1 << i)))
            continue;
          if (stops[i] < end)
            ++finished;
          else
            live |= 1 << i;
        }
      } else if (start < 64) {
        if (end == 64 || start + 10 < end)
          finished += __builtin_popcount(starts[start]);
        else
          live |= starts[start];
      }
      runs.push_back({start, end, finished, live});
    }
  }
  return runs;
}

int gain(int live, int basis, bool endpoints) {
  int n = __builtin_popcount(live & basis);
  if ((live && !(live & ~basis)) || (endpoints && (live & 257) == 1))
    --n;
  return n;
}

using Prices = array<int, 65>;

Prices solve(const vector<Run> &runs, int basis, bool endpoints, bool both) {
  array<Prices, 66> dp;
  for (auto &row : dp)
    row.fill(-1000);
  dp[0][0] = 0;
  for (auto [start, end, finished, live] : runs) {
    if (both && end < 64 && (end < 4 || end >= 60))
      continue;
    int value = finished + gain(live, basis, endpoints);
    for (int marks = 0; marks <= start; ++marks) {
      int &v = dp[end + 1][marks + end - start];
      v = max(v, dp[start][marks] + value);
    }
  }
  return dp[65];
}

int main() {
  int scans;
  if (!(cin >> scans) || scans != 40)
    return 1;
  for (int scan = 0; scan < scans; ++scan) {
    auto runs = partitions();
    if (!cin)
      return 1;
    for (int mode = 0; mode < 3; ++mode) {
      array<Prices, 10> maximum{};
      for (int basis = 0; basis < 512; ++basis) {
        if (mode == 1 && (basis & 257) != 1)
          continue;
        auto result = solve(runs, basis, mode == 1, mode == 2);
        auto &best = maximum[__builtin_popcount(basis)];
        for (int d = 0; d <= 64; ++d)
          best[d] = max(best[d], result[d]);
      }
      for (auto &row : maximum) {
        for (int x : row)
          cout << x << ' ';
        cout << '\n';
      }
    }
  }
}
