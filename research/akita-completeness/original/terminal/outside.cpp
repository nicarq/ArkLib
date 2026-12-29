#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <string>
using namespace std;
using C = complex<double>;
static C x[12][128][512];
static int8_t data3[5904][128];
int main(int argc, char **argv) {
  double h[12] = {.625, .625, .625, .625, .625, .625, 1.05, 1, 1, 1, 1, .53};
  C pw[128][128], mu[128] = {};
  for (int a = 0; a < 128; a++)
    for (int i = 0; i < 128; i++) {
      pw[a][i] = polar(1., M_PI * (2 * a + 1) * i / 128);
      mu[a] += pw[a][i] * ((i % 64) < 16 ? -.5 : i < 64 ? -1. : 0.);
    }
  for (int s = 1; s < argc; s++) {
    string name = argv[s];
    auto f = fopen((name + "/L3_n0_input.i8").c_str(), "rb");
    if (!f)
      continue;
    assert(fread(data3, 128, 5904, f) == 5904);
    fclose(f);
    double energy = 0;
    for (int r = 0; r < 12; r++)
      for (int j = 0; j < 512; j++) {
        int p = 512 * r + j;
        if (j >= 80 && j < 272) {
          if (p >= 3312)
            energy += 56;
          else
            for (int i = 0; i < 128; i++)
              energy += data3[p][i] * data3[p][i];
        }
        for (int a = 0; a < 128; a++) {
          C y = 0.;
          if (p < 3312)
            for (int i = 0; i < 128; i++)
              y += double(data3[p][i]) * pw[a][i];
          else if (p < 5904)
            y = mu[a];
          x[r][a][j] = y;
        }
      }
    double cross[10] = {}, L = 0;
    for (int a = 0; a < 128; a++) {
      double op = 0;
      for (int r = 0; r < 12; r++)
        for (auto y : x[r][a])
          op += norm(y);
      L = max(L, 2 * op / 1e6);
      for (int b = a % 32; b < 128; b += 32)
        for (int i = 0; i < 12; i++)
          for (int k = i; k < 12; k++) {
            C z = 0.;
            for (int j = 0; j < 512; j++)
              z += conj(x[i][a][j]) * x[k][b][j];
            z *= ((a == b ? 1.75 : -.25) / 1e6);
            if (i == k && a == b)
              z -= (i < 6 ? 2.9 : i == 6 ? 1.4 : 0.);
            if ((a == 0 || a == 127) && a == b)
              z -= 23 * h[i] * h[k] / 7.72715;
            int kind = k < 6    ? 0
                       : k == 6 ? (i < 6 ? 1 : 2)
                       : k < 11 ? (i < 6    ? 3
                                   : i == 6 ? 4
                                            : 5)
                       : i < 6  ? 6
                       : i == 6 ? 7
                       : i < 11 ? 8
                                : 9;
            cross[kind] += (i == k ? 1 : (i < 7 && k >= 7 ? 4 : 2)) * norm(z);
          }
    }
    double A = 0, D = 0;
    for (int i = 1; i <= 5; i++)
      A += cross[i];
    for (int i = 6; i <= 9; i++)
      D += cross[i];
    double t = 4 * 56 * 3.25 * 128 * energy / 1e12, v = .000448 * L,
           m = D + t + 2 * sqrt(v * (t + 2 * D) * 105) + 2 * v * 105;
    printf("%s", argv[s]);
    for (double c : cross)
      printf(" %.6f", c);
    printf(" %.6f %.6f %.6f %.6f %.6f\n", L, t, A, D,
           A + pow(sqrt(m) + .39, 2));
  }
}
