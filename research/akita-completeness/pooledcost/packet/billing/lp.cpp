#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>
extern "C" int solve(int n, int m, double *X, double *S) {
  std::vector<int> J(m), I(n);
  for (int i = 0; i < n; i++)
    I[i] = m + i;
  for (int j = 0; j < m; j++)
    J[j] = j;
  auto row = [=](int k) { return X + k * (m + 1); };
  for (int t = 0; t < 3000; t++) {
    auto c = row(n);
    int p = std::min_element(c, c + m) - c;
    if (c[p] > -1e-10) {
      std::fill_n(S, m, 0.);
      for (int i = 0; i < n; i++)
        if (I[i] < m)
          S[I[i]] = row(i)[m];
      return t;
    }
    int r = -1;
    double best = 1e300;
    for (int i = 0; i < n; i++) {
      double a = row(i)[p];
      if (a < 1e-10)
        continue;
      double b = row(i)[m] / a;
      if (b < best) {
        best = b;
        r = i;
      }
    }
    if (r < 0)
      return -1;
    std::swap(I[r], J[p]);
    auto u = row(r);
    double D = 1. / u[p];
    u[p] = 1;
    for (int j = 0; j < m + 1; j++)
      u[j] *= D;
    for (int i = 0; i <= n; i++)
      if (i != r) {
        double *v = row(i), a = v[p];
        if (a == 0)
          continue;
        v[p] = 0;
        for (int j = 0; j < m + 1; j++)
          v[j] -= u[j] * a;
      }
  }
  return -2;
}
