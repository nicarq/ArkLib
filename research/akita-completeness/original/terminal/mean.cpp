#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
int main(int ac, char **av) {
  assert(ac == 3);
  int n = 372;
  vector<int8_t> x(12 * 512 * 128);
  auto h = fopen(av[1], "rb");
  assert(fread(x.data(), 1, 755712, h) == 755712);
  fclose(h);
  h = fopen(av[2], "rb");
  vector<int> shifts;
  for (int i = 0; i < 12; i++) {
    int count;
    assert(fread(&count, 4, 1, h) == 1 && count == 31);
    for (int j = 0; j < count; j++) {
      int t[2];
      assert(fread(t, 4, 2, h) == 2);
      shifts.push_back(128 * i + t[0]);
    }
  }
  vector<double> A(n * 65536), G(n * n), W(20 * n), eig(n);
  for (int i = 0; i < n; i++) {
    int s = shifts[i];
    for (int j = 0; j < 65536; j++) {
      int p = (s / 128) * 65536 + (j / 128) * 128 + (j + 128 - s % 128) % 128;
      A[i * 65536 + j] =
          (p >= 3312 * 128 && p < 5712 * 128
               ? ((p % 128 < 16 || (p % 128 >= 64 && p % 128 < 80))
                      ? -.5
                      : (p % 128 < 64 ? -1. : 0.))
               : x[p]) *
          (j % 128 >= s % 128 ? 1 : -1) * sqrt(j % 4 ? 2. : 1.);
    }
  }
  cblas_dsyrk(CblasColMajor, CblasUpper, CblasTrans, n, 65536, 1., A.data(),
              65536, 0., G.data(), n);
  double a = 0, b = 0;
  for (int i = 0; i < n; i++) {
    a += G[i * n + i];
    G[i * n + i] = 0;
    for (int j = 0; j < i; j++)
      b += 2 * pow(G[i * n + j], 2);
  }
  int L = 20 * n, info;
  char U = 'U', N = 'V';
  dsyev_(&N, &U, &n, G.data(), &n, eig.data(), W.data(), &L, &info);
  double dmax = 0;
  for (int i = 0; i < n; i++)
    dmax = fmax(dmax, pow(G[(n - 1) * n + i], 2) * eig[n - 1] +
                          pow(G[(n - 2) * n + i], 2) * eig[n - 2]);
  double qq[7] = {1, 1, 1, 1, 1, 1, 1};
  for (int k = 0; k < 2048; ++k) {
    double values[372];
    for (int i = 0; i < n; i++)
      values[i] = pow(cos(M_PI * k / 2048) * G[(n - 1) * n + i] +
                          sin(M_PI * k / 2048) * G[(n - 2) * n + i],
                      2);
    sort(values, values + n);
    for (int z = 1; z < 8; z++) {
      double tot = 0;
      for (int i = n - n * z / 8; i < n; i++)
        tot += values[i];
      qq[z - 1] = fmin(qq[z - 1], tot);
    }
  }
  printf("%.6f %.6f %.6f %.6f %.6f %.6f", a, eig[n - 1],
         eig[n - 1] + eig[n - 2], eig[n - 3], dmax,
         sqrt(b - pow(eig[n - 1], 2) - pow(eig[n - 2], 2)));
  for (int j = 0; j < 7; j++)
    printf(" %.8f", qq[j] - M_PI / 4096);
  puts("");
}
