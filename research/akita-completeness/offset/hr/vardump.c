// Sampled check of the variance identity of Lemma 5.2 on dumped S_4 witnesses (illustration only; nothing
// here supports a proved bound). For one S_4 (8 rows x 256 positions of packed cells) it prints
//   E(S_4), the exact shell variance of ||z_4||^2 from the spectral formula, the I-law bound V_I,
//   a Monte Carlo mean and variance of ||z_4||^2 under shell masks, and V_I / (cap - 31 E)^2.
// Build: cc -O2 -o vardump vardump.c -lm      Usage: vardump c252416.i8 NSAMPLES SEED
#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define D 128
#define R 8
#define P 256

static int8_t cell[R][P][D];

static uint64_t rng_state;
static uint64_t rnd(void) { rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17; return rng_state; }

int main(int argc, char **argv) {
  if (argc < 4) return 1;
  FILE *f = fopen(argv[1], "rb");
  if (!f) { perror(argv[1]); return 1; }
  size_t n = fread(cell, 1, sizeof cell, f);
  fclose(f);
  if (n != 1972 * D) { fprintf(stderr, "read %zu\n", n); return 1; }
  int ns = atoi(argv[2]);
  rng_state = strtoull(argv[3], 0, 10) | 1;
  static double complex sh[R][P][D];
  double energy = 0;
  for (int r = 0; r < R; r++) for (int p = 0; p < P; p++) for (int j = 0; j < D; j++) {
    double complex s = 0;
    for (int x = 0; x < D; x++) s += cell[r][p][x] * cexp(I * M_PI * (2 * j + 1) * x / D);
    sh[r][p][j] = s;
  }
  for (int r = 0; r < R; r++) for (int p = 0; p < P; p++) for (int x = 0; x < D; x++) energy += cell[r][p][x] * cell[r][p][x];
  double diag = 0, cross = 0;
  for (int r = 0; r < R; r++) {
    double lam[D], mean = 0;
    for (int j = 0; j < D; j++) { lam[j] = 0; for (int p = 0; p < P; p++) lam[j] += creal(sh[r][p][j] * conj(sh[r][p][j])); mean += lam[j] / D; }
    for (int j = 0; j < D; j++) diag += (lam[j] - mean) * (lam[j] - mean);
    for (int q = r + 1; q < R; q++) for (int j = 0; j < D; j++) {
      double complex mu = 0;
      for (int p = 0; p < P; p++) mu += conj(sh[r][p][j]) * sh[q][p][j];
      cross += creal(mu * conj(mu));
    }
  }
  double pp = 1860.0 / 16256.0, c2 = 4 * (31.0 / 128) * (31.0 / 128);
  double v_shell = pp * diag + c2 * cross, v_i = 25.0 / 12 * pp * diag + c2 * cross;
  double s1 = 0, s2 = 0;
  for (int it = 0; it < ns; it++) {
    int sup[R][31], sg[R][31];
    for (int r = 0; r < R; r++) {
      int used[D] = {0};
      for (int t = 0; t < 31; t++) { int j; do j = rnd() % D; while (used[j]); used[j] = 1; sup[r][t] = j; sg[r][t] = rnd() & 1 ? 1 : -1; }
    }
    double tot = 0;
    for (int p = 0; p < P; p++) {
      long z[D] = {0};
      for (int r = 0; r < R; r++) for (int t = 0; t < 31; t++) {
        int j = sup[r][t], s = sg[r][t];
        for (int x = 0; x < D; x++) { int k = x + j, sgn = s; if (k >= D) { k -= D; sgn = -s; } z[k] += sgn * cell[r][p][x]; }
      }
      for (int k = 0; k < D; k++) tot += (double)z[k] * z[k];
    }
    s1 += tot; s2 += tot * tot;
  }
  double m = s1 / ns, var = s2 / ns - m * m, cap = 791546721;
  printf("E(S_4) %.0f  31E %.0f  shell var formula %.4e (sd %.0f)  V_I bound %.4e (sd %.0f)\n", energy, 31 * energy, v_shell, sqrt(v_shell), v_i, sqrt(v_i));
  printf("Monte Carlo (%d shell draws): mean %.0f  var %.4e (sd %.0f)\n", ns, m, var, sqrt(var));
  printf("Cantelli at this input: V_I/(V_I + (cap-31E)^2) = %.3e\n", v_i / (v_i + (cap - 31 * energy) * (cap - 31 * energy)));
  return 0;
}
