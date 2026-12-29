#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <vector>
using namespace std;
int main(int ac, char **av) {
  assert(ac == 3);
  int source = atoi(av[2]);
  assert(source == 3312 || source == 5904);
  int n = 1536;
  vector<int8_t> x(12 * 512 * 128);
  auto h = fopen(av[1], "rb");
  assert(h);
  size_t bytes = size_t(source) * 128;
  if (fread(x.data(), 1, bytes, h) != bytes)
    return 1;
  fclose(h);
  vector<double> A(n * 65536), G(n * n), W(20 * n), eig(n);
  for (int i = 0; i < n; i++) {
    int s = i;
    for (int j = 0; j < 65536; j++) {
      int p = (s / 128) * 65536 + (j / 128) * 128 + (j + 128 - s % 128) % 128;
      A[i * 65536 + j] =
          (p >= 3312 * 128 && p < (source == 3312 ? 5904 : 5712) * 128
               ? ((p % 128 < 16 || (p % 128 >= 64 && p % 128 < 80))
                      ? -.5
                      : (p % 128 < 64 ? -1. : 0.))
               : x[p]) *
          (j % 128 >= s % 128 ? 1 : -1) * sqrt(j % 4 ? 2. : 1.);
    }
  }
  cblas_dsyrk(CblasColMajor, CblasUpper, CblasTrans, n, 65536, 1., A.data(),
              65536, 0., G.data(), n);
  double a = 0;
  for (int i = 0; i < n; i++) {
    A[i] = G[i * n + i];
    a += G[i * n + i];
    G[i * n + i] = 0;
  }
  vector<double> original = G;
  int L = 20 * n, info;
  char U = 'U', N = 'V';
  dsyev_(&N, &U, &n, G.data(), &n, eig.data(), W.data(), &L, &info);
  assert(info == 0);
  double dmax = 0;
  for (int i = 0; i < n; i++)
    dmax = fmax(dmax, pow(G[(n - 1) * n + i], 2) * eig[n - 1] +
                          pow(G[(n - 2) * n + i], 2) * eig[n - 2]);
  double mu = eig[n - 1];
  assert(mu > 0 && mu <= 24000000);
  assert(fabs(eig[n - 2] - mu) < 1.e-4);
  FILE *out = fopen("dirs2", "w");
  double t = .97e-7;
  double Fro = 0;
  for (int i = 0; i < n; i++) {
    double r = 0;
    for (int row = 0; row < 12; row++) {
      double e[128];
      for (int k = 0; k < 128; k++) {
        int j = 128 * row + k;
        double y = original[max(i, j) * n + min(i, j)] -
                   mu * (G[(n - 1) * n + i] * G[(n - 1) * n + j] +
                         G[(n - 2) * n + i] * G[(n - 2) * n + j]);
        e[k] = i == j ? 0 : y * y;
      }
      nth_element(e, e + 31, e + 128, greater<double>());
      for (int k = 0; k < 31; k++)
        r += e[k];
    }
    A[n + i] = r;
  }
  for (int j = 0; j < 12; j++) {
    double v = 0;
    for (int k = 0; k < 128; k++)
      v = fmax(v, A[n + 128 * j + k]);
    Fro += 31 * v;
  }
  fprintf(out, "%.8f %.8f %.8f %.8f %.8f\n", mu, a * 31 / 128, dmax, sqrt(Fro),
          eig[n - 3] + dmax);
  for (int i = 0; i < n; i++) {
    double r = 0;
    for (int j = 0; j < n - 2; j++) {
      double x = eig[j] + dmax;
      r += fmax(0, x / (1 - 2 * t * x)) * pow(G[n * j + i], 2);
    }
    r += dmax / (1 - 2 * t * dmax) *
         (pow(G[n * (n - 1) + i], 2) + pow(G[n * (n - 2) + i], 2));
    fprintf(out, "%.12f %.12f %.6f %.6f %.6f\n", G[n * (n - 1) + i],
            G[n * (n - 2) + i], A[i], r, A[n + i]);
  }
  fclose(out);
}
