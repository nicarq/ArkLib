#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
using namespace std;
constexpr int N = 129, M = 13;
using Row = array<double, M + 1>;
using Matrix = array<Row, N + 1>;
Matrix data_[3];
int main() {
  ios::sync_with_stdio(false);
  for (auto &mat : data_)
    for (int i = 0; i < N; i++)
      for (int j = 0; j < M; j++)
        cin >> mat[i][j];
  int k;
  while (cin >> k) {
    auto a = data_[k];
    int base[N], var[M];
    for (int i = 0; i < N; i++) {
      cin >> a[i][M];
      base[i] = M + i;
    }
    for (int j = 0; j < M; j++)
      var[j] = j;
    a[N][0] = -1;
    for (int step = 0; step < 160; step++) {
      int enter = min_element(a[N].begin(), a[N].begin() + M) - a[N].begin();
      if (a[N][enter] > -1e-9)
        break;
      int leave = -1;
      for (int i = 0; i < N; i++)
        if (a[i][enter] > 1e-9 &&
            (leave == -1 ||
             a[i][M] * a[leave][enter] < a[leave][M] * a[i][enter]))
          leave = i;
      if (leave < 0)
        break;
      swap(base[leave], var[enter]);
      double v = a[leave][enter];
      a[leave][enter] = 1;
      for (auto &x : a[leave])
        x /= v;
      for (int i = 0; i <= N; i++) {
        if (i == leave)
          continue;
        double z = a[i][enter];
        a[i][enter] = 0;
        for (int j = 0; j <= M; j++)
          a[i][j] -= z * a[leave][j];
      }
    }
    Row plan{};
    for (int i = 0; i < N; i++)
      if (base[i] < M)
        plan[base[i]] = a[i][M];
    for (int j = 1; j < M; j++) {
      double f = plan[j];
      cout << (f > 0 && f < 1e16 ? llround(f) : 0) << " ";
    }
    cout << "\n";
  }
}
