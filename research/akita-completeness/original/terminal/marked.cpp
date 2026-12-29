#include <Accelerate/Accelerate.h>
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
static int8_t cells[5904][128];
int main(int argc, char **argv) {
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
    assert(fread(cells, 128, 5904, f) == 5904);
    fclose(f);
    for (int m = 1; m <= 2; m++) {
      double e[12] = {}, di[4] = {};
      for (int r = 0; r < 12; r++)
        for (int j = 0; j < 512; j++) {
          int p = 512 * r + j;
          bool mean = r >= 7 && r < 7 + m;
          for (int i = 0; i < 128; i++) {
            double y = mean       ? ((i % 64) < 16 ? -.5
                                     : i < 64      ? -1.
                                                   : 0.)
                       : p < 5904 ? cells[p][i]
                                  : 0.;
            e[r] += y * y;
            for (int h = 0; h < 4; h++)
              di[h] += y * y * ((i + h) % 4 == 0 ? 1 : 2);
          }
          for (int a = 0; a < 128; a++) {
            C y = 0.;
            if (mean)
              y = mu[a];
            else if (p < 5904)
              for (int i = 0; i < 128; i++)
                y += double(cells[p][i]) * pw[a][i];
            x[r][a][j] = y;
          }
        }
      printf("%s %d", argv[s], m);
      for (auto d : di)
        printf(" %.6f", d / 1e6);
      for (auto q : e)
        printf(" %.6f", q / 1e6);
      for (int shift = 0; shift < 4; shift++) {
        double eig[768], diag = 0;
        double lmax = -1, en = 0, hi = 0;
        double diagH[48] = {}, top[48] = {};
        for (int t = 0; t < 16; t++) {
          C G[48 * 48] = {}, w[4000];
          double rw[200];
          for (int i = 0; i < 48; i++)
            for (int k = i; k < 48; k++) {
              int a = t + 32 * (i % 4), b = t + 32 * (k % 4);
              C g = 0.;
              for (int j = 0; j < 512; j++)
                g += conj(x[i / 4][a][j]) * x[k / 4][b][j];
              g *= ((a == b ? 1.75 : -.25) / 1e6);
              double cut = (shift == 0   ? 0
                            : shift == 1 ? (i / 4 < 6 ? 1.5 : 0.)
                            : shift == 2 ? 1.75 * e[i / 4] / 1e6
                                         : .7 * 1.75 * e[i / 4] / 1e6);
              if (i == k) {
                g -= cut;
                diag += 31. * cut / 64;
              }
              G[i + 48 * k] = g;
            }
          int n = 48, info, nw = 4000;
          char mode = 'V', u = 'U';
          zheev_(&mode, &u, &n, (__CLPK_doublecomplex *)G, &n, eig + 48 * t,
                 (__CLPK_doublecomplex *)w, &nw, rw, &info);
          assert(info == 0);
          for (int q = 0; q < 48; q++)
            if (eig[48 * t + q] > 0)
              for (int i = 0; i < 12; i++)
                for (int h = 0; h < 4; h++) {
                  C y = 0.;
                  for (int a = 0; a < 4; a++)
                    y += G[q * 48 + 4 * i + a] * polar(1., M_PI * h * a / 2);
                  diagH[4 * i + h] += eig[48 * t + q] * norm(y) / 64;
                }
          if (eig[48 * t + 47] > lmax) {
            lmax = eig[48 * t + 47];
            en = hi = 0;
            for (int i = 0; i < 12; i++)
              for (int h = 0; h < 4; h++) {
                C y = 0.;
                for (int a = 0; a < 4; a++)
                  y += G[47 * 48 + 4 * i + a] * polar(1., M_PI * h * a / 2);
                double v = norm(y) / 64;
                en += v * v * 32 * .375;
                hi = max(hi, v);
                top[4 * i + h] = v;
              }
          }
        }
        sort(eig, eig + 768, greater<double>());
        double tr = 0, sq = 0;
        for (int i = 1; i < 768; i++) {
          tr += 2 * max(0., eig[i]);
          sq += 2 * pow(max(0., eig[i]), 2);
        }
        double d = 0, V = 0, J = 0, J0 = 0, hm = 0, dm = 0, rmin = 1, rmax = 0;
        for (int i = 0; i < 48; i++) {
          if (i % 4 >= 2)
            J += top[i];
          if (i % 4 == 3)
            J0 += top[i];
          double y = diagH[i] - top[i] * eig[0];
          d = max(d, y);
          V += 32 * y * y;
          if (i / 4 == 7) {
            hm += 32 * y;
            dm = max(dm, y);
            rmin = min(rmin, top[i]);
            rmax = max(rmax, top[i]);
          }
        }
        printf(" %.5f %.5f %.5f %.5f %.5f %.9f %.9f %.5f %.5f %.7f %.7f %.7f "
               "%.7f %.7f %.7f",
               diag, eig[0], eig[1], tr, sq, en, hi, d, V, J, J0, hm, dm, rmin,
               rmax);
      }
      puts("");
    }
  }
}
