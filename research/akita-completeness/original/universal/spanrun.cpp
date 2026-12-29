#include <algorithm>
#include <array>
#include <iostream>
using namespace std;

int main() {
  int scans, lastMark;
  if (!(cin >> scans >> lastMark) || scans < 1 || lastMark < 0 || lastMark > 64)
    return 1;
  for (int scan = 0; scan < scans; ++scan) {
    array<int, 64> starts{};
    for (int &x : starts)
      if (!(cin >> x) || x < 0 || x >= 512)
        return 1;
    array<int, 9> stops{};
    for (int &x : stops)
      if (!(cin >> x) || x < 0 || x > 10)
        return 1;
    for (int type = 0; type < 4; ++type) {
      array<array<int, 65>, 10> bound{};
      for (int A = 0; A < 512; ++A) {
        if (type == 2 && (A & 257) != 1)
          continue;
        if (type == 3 && (!A || (A & 257)))
          continue;
        int rank = __builtin_popcount(A);
        array<array<int, 65>, 66> dp{};
        for (auto &v : dp)
          v.fill(-1000);
        dp[0][0] = 0;
        for (int c = 0; c <= 64; c++) {
          int open = 0, finished = 0;
          for (int j = c; j >= 0; j--) {
            if (j < 64) {
              if (j == 0) {
                for (int i = 0; i < 9; i++)
                  if (starts[0] & (1 << i)) {
                    if (stops[i] < c)
                      finished++;
                    else
                      open |= 1 << i;
                  }
              } else if (c == 64 || j <= c - 11)
                finished += __builtin_popcount(starts[j]);
              else {
                if (open & starts[j])
                  return 1;
                open |= starts[j];
              }
            }
            int gain = __builtin_popcount(A & open);
            if (type >= 1 && open && open == (A & open))
              --gain;
            if (type == 2 && (open & 257) == 1)
              gain = min(gain, __builtin_popcount(A & open) - 1);
            if (type == 3)
              gain = min(max(0, __builtin_popcount(open & (A | 257)) - 1),
                         int((open & 257) == 257) + int((open & A) == A));
            for (int d = 0; d <= j; d++)
              dp[c + 1][d + c - j] =
                  max(dp[c + 1][d + c - j], dp[j][d] + finished + gain);
          }
        }
        if (type == 3) {
          int m = *max_element(dp[65].begin(), dp[65].begin() + lastMark + 1);
          cout << m << " ";
          continue;
        }
        for (int d = 0; d <= 64; d++)
          bound[rank][d] = max(bound[rank][d], dp[65][d]);
      }
      if (type == 3) {
        cout << "\n";
        continue;
      }
      for (auto &v : bound) {
        for (int x : v)
          cout << x << " ";
        cout << "\n";
      }
    }
  }
}
