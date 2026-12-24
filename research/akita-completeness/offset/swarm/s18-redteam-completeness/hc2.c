// Hill-climbing adversary for S_2 that sees the proof's own formula for the L3 top rows (hr.md Lemma 3.4).
// Search space: one logical cell (128 digits in [-8, 7]) used at all 30 rows and 1024 positions.
// Objective: the Gaussian-linearised top-row factor  J = det(I - 2 g W^(1/2) Sigma W^(1/2))^(-1/2),
// Sigma = 30 sum_j pi_j (X^j s)(X^j s)^T the covariance of one z_2 element under the colex law with fair
// signs, s = Pack(cell), W = diag(w), g = lambda * 2 * (31/128) / 65536 with lambda = h^2/2, h = 0.046.
// A heuristic guide for the simulator only.
// Build: cc -O3 -march=native -o hc2 hc2.c -lm      Usage: hc2 START SEED SWEEPS OUT.bin   (START: m8 | rand | tone:F)
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define D 128
#define W 31
typedef unsigned __int128 u128;
static double PI_[D];
static void init_pi(void) {
  static u128 CB[D + 1][W + 2];
  for (int n = 0; n <= D; n++) for (int k = 0; k <= W + 1; k++) CB[n][k] = k == 0 ? 1 : (n == 0 ? 0 : CB[n - 1][k - 1] + CB[n - 1][k]);
  long double pi[D] = {0}; u128 rem = (u128)1 << 98; int top = D, fixed[W], nf = 0;
  long double tot = (long double)((u128)1 << 98);
  for (int kk = W; kk >= 1; kk--) {
    int a = -1; for (int x = kk; x < top; x++) if (CB[x][kk] <= rem) a = x;
    if (a < 0) continue;
    long double w = (long double)CB[a][kk] / tot;
    for (int i = 0; i < nf; i++) pi[fixed[i]] += w;
    for (int t = 0; t < a; t++) pi[t] += w * kk / a;
    rem -= CB[a][kk]; fixed[nf++] = a; top = a;
    if (rem == 0) break;
  }
  for (int k = 0; k < D; k++) PI_[k] = (double)pi[k];
}
static void pack(const int8_t *lg, double *ph) {
  memset(ph, 0, D * sizeof(double));
  for (int idx = 0; idx < 32; idx++) {
    const int8_t *c = lg + 4 * idx;
    if (idx < 16) { int s = idx; ph[s] += c[0]; for (int j = 1; j < 4; j++) { ph[s + 16 * j] += c[j]; ph[s + D - 16 * j] -= c[j]; } }
    else { int s = idx - 16 + 64; ph[s] += c[0]; for (int j = 1; j < 4; j++) { ph[s + 16 * j] += c[j]; ph[s - 16 * j] += c[j]; } }
  }
}
static double G;
static double objective(const int8_t *cell, double *top_frac, double *energy) {
  static double S[D][D], v[D], ph[D];
  pack(cell, ph);
  memset(S, 0, sizeof S);
  double e = 0; for (int i = 0; i < D; i++) e += ph[i] * ph[i];
  for (int j = 0; j < D; j++) {
    if (PI_[j] == 0) continue;
    for (int i = 0; i < D; i++) v[i] = i >= j ? ph[i - j] : -ph[i - j + D];
    double c = 30 * PI_[j];
    for (int a = 0; a < D; a++) { double va = c * v[a]; if (va == 0) continue; for (int b = 0; b <= a; b++) S[a][b] += va * v[b]; }
  }
  double tr = 0;
  for (int a = 0; a < D; a++) { double wa = sqrt(a % 4 ? 2.0 : 1.0); for (int b = 0; b <= a; b++) { double wb = sqrt(b % 4 ? 2.0 : 1.0); S[a][b] = (a == b ? 1.0 : 0.0) - 2 * G * wa * wb * S[a][b]; } tr += 1 - S[a][a]; }
  double logdet = 0;
  for (int a = 0; a < D; a++) {
    for (int b = 0; b <= a; b++) {
      double s = S[a][b];
      for (int k = 0; k < b; k++) s -= S[a][k] * S[b][k];
      if (a == b) { if (s <= 0) return 1e300; S[a][a] = sqrt(s); logdet += 2 * log(S[a][a]); }
      else S[a][b] = s / S[b][b];
    }
  }
  if (top_frac) *top_frac = tr;
  if (energy) *energy = e;
  return -0.5 * logdet;
}
int main(int argc, char **argv) {
  if (argc < 5) return 1;
  init_pi();
  double h = 0.046, lam = h * h / 2;
  G = lam * 2 * (31.0 / 128.0) / 65536.0;
  int8_t cell[D];
  srand48(atol(argv[2]));
  if (!strcmp(argv[1], "m8")) memset(cell, -8, D);
  else if (!strcmp(argv[1], "rand")) for (int i = 0; i < D; i++) cell[i] = (int8_t)((int)(drand48() * 16) - 8);
  else if (!strcmp(argv[1], "pm")) for (int i = 0; i < D; i++) cell[i] = drand48() < 0.5 ? -8 : 7;
  else return 1;
  double tr, e, best = objective(cell, &tr, &e);
  printf("start %s seed %s: log J %.6f (J %.5f) 2g*trace %.5f packed energy %.0f\n", argv[1], argv[2], best, exp(best), tr, e);
  int sweeps = atoi(argv[3]);
  for (int sw = 0; sw < sweeps; sw++) {
    int changed = 0;
    for (int i = 0; i < D; i++) {
      int8_t keep = cell[i], arg = keep;
      for (int v = -8; v <= 7; v++) {
        if (v == keep) continue;
        cell[i] = (int8_t)v;
        double o = objective(cell, 0, 0);
        if (o > best + 1e-12 && o < 1e299) { best = o; arg = (int8_t)v; }
      }
      cell[i] = arg; changed += arg != keep;
    }
    objective(cell, &tr, &e);
    printf("sweep %d: changed %d log J %.6f (J %.5f) 2g*trace %.5f packed energy %.0f\n", sw, changed, best, exp(best), tr, e);
    if (!changed) break;
  }
  printf("cell:"); for (int i = 0; i < D; i++) printf(" %d", cell[i]); printf("\n");
  FILE *f = fopen(argv[4], "wb"); fwrite(cell, 1, D, f); fclose(f);
  return 0;
}
