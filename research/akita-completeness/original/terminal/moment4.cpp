#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
using namespace std;
const int n = 1536;
double p[n], w[n], m[n], b[n], A[n], B[n], diag[n], rop[n], rnorm[n], L, V, D,
    Fo, op;
double dp[129][32], back[129][32];
double lattice(double t, double h = 1, double delta = 2.0, double beta = .235) {
  double tot = 0;

  double gr = Fo * Fo * (-log1p(-2 * t * op) - 2 * t * op) / (2 * op * op);
  if ((h + 4. / 3) * t * op >= 1) {
    printf(" inf");
    return 1e9;
  }
  for (int i = -28; i <= 28; i++)
    for (int j = 0; j <= 28; j++) {
      double x = (i * i + j * j) * delta * delta / 2;
      if (x > 1700)
        continue;
      beta = .246 / sqrt(1 + x / 750);
      double ee = 0;
      for (int k = 0; k < n; k++) {
        b[k] = sqrt(2 * t * L) * (A[k] * i + B[k] * j) * delta;
        m[k] = tanh(b[k]);
        ee = fmax(ee, m[k] * m[k]);
        w[k] = pow(cosh(b[k]) * exp(t * (diag[k] - V / 372 -
                                         L * (A[k] * A[k] + B[k] * B[k]) -
                                         (-L * 2 / 1536))),
                   h);
      }
      double sum = -x + gr;
      for (int row = 0; row < 12; row++) {
        int s = row * 128;
        double whole = 0;
        for (int r = 0; r < 2; r++) {
          int count = r == 0 ? 126 : 123, u = 31 - r;
          dp[0][0] = 1;
          for (int k = 0; k < count; k++)
            for (int e = 0; e <= u; e++)
              dp[k + 1][e] = dp[k][e] + (e ? dp[k][e - 1] * w[k + s] : 0);
          for (auto &v : back)
            for (auto &z : v)
              z = 0;
          back[count][u] = 1;
          for (int k = s; k < s + 128; k++)
            p[k] = 0;
          for (int k = count; k > 0; k--)
            for (int e = 0; e <= u; e++) {
              back[k - 1][e] += back[k][e];
              if (e) {
                back[k - 1][e - 1] += back[k][e] * w[s + k - 1];
                p[s + k - 1] += dp[k - 1][e - 1] * back[k][e] * w[s + k - 1];
              }
            }
          for (int k = s; k < s + count; k++)
            p[k] /= back[0][0];
          if (r)
            p[s + 126] = 1;
          double mm = 0, er = 0, tr = 0;
          for (int k = s; k < s + 128; k++) {
            double u = m[k] * p[k];
            mm += u * u;
            er += pow(u - beta * b[k], 2);
            if (k < s + count)
              tr += m[k] * m[k] * rop[k];
          }
          double a = 1 + (h / 2 - 1. / 3) * ee;
          double o = h * t * op / (1 - 2 * t * a * op),
                 qo = h * t * D / (1 - 2 * t * a * D);
          double sd = h * t * op * ee / (1 - 2 * t * op * (1 - ee / 3));
          double prec = qo * mm + (o - qo) * er;
          double fee = .5 * h * t * tr * (sd > 0 ? -log1p(-sd) / sd : 1);
          whole += dp[count][u] * (r ? w[s + 126] : 1) * exp(prec + fee);
        }
        sum += (log(whole) - 98 * log(2)) / h;
      }
      double w = exp(sum) * (j ? 2 : 1) * delta * delta / (2 * M_PI);
      tot += w;
    }
  printf(" %.4f", log(tot) + .031 + t * (V - 2 * 31 * L / 128 - 603e6));
  fflush(stdout);
  return log(tot);
}
int main() {
  FILE *f = fopen("dirs2", "r");
  fscanf(f, "%lf%lf%lf%lf%lf", &L, &V, &D, &Fo, &op);
  for (int i = 0; i < n; i++)
    fscanf(f, "%lf%lf%lf%lf%lf", &A[i], &B[i], &diag[i], &rop[i], &rnorm[i]);
  printf("%.3f %.3f %.3f %.3f %.3f", L / 1e6, V / 1e6, D / 1e6, Fo / 1e6,
         op / 1e6);
  lattice(.97e-7, 1);
  lattice(.94e-7, 1.4);
  lattice(.90e-7, 1.65);
  lattice(.84e-7, 1.85);
  puts("");
}
