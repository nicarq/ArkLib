// Exact expected number of out-of-range coordinates of y_2 = z_2 + o at L2 for a position-constant S_2
// (one logical cell at every row and position), under the colex law with fair signs and o uniform on
// [-136, 119]. The row-law recursion and the cylinder parameters are those of offset/range/exact.c
// (elementary symmetric recursion on Laurent polynomials, colex cylinders 0..7 exactly, later
// cylinders charged 30 * weight once). Upward rounding throughout, so the printed value is an upper
// bound on the exact expectation for this input.
// Build: cc -O2 -ffp-model=strict -o l2exact l2exact.c -lm
// Usage: l2exact PARAMS_L3 CELL.bin      (CELL.bin: 128 int8 logical digits)
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#pragma STDC FENV_ACCESS ON
#define D 128
#define W 31
#define NCYL_EXACT 8
static int ncyl, cyl_a[40], cyl_k[40], cyl_nf[40], cyl_f[40][32];
static double cyl_w[40], cyl_ic[40];
static void load_params(const char *path) {
  FILE *f = fopen(path, "r"); if (!f) { perror(path); exit(1); }
  char line[1 << 16]; int c_i = 0;
  while (fgets(line, sizeof line, f)) {
    char wb[64], cb[64];
    if (!strncmp(line, "c ", 2)) {
      char *q = line + 2; int n;
      if (sscanf(q, "%d %d %63s %63s %d%n", &cyl_a[c_i], &cyl_k[c_i], wb, cb, &cyl_nf[c_i], &n) != 5) exit(2);
      q += n; cyl_w[c_i] = strtod(wb, 0); cyl_ic[c_i] = strtod(cb, 0);
      for (int t = 0; t < cyl_nf[c_i]; t++) cyl_f[c_i][t] = (int)strtol(q, &q, 10);
      c_i++;
    }
  }
  ncyl = c_i; fclose(f);
}
typedef struct { double *v; int off, span; } lp;
static lp lp_new(int off) { lp a = {calloc(2 * off + 1, sizeof(double)), off, 0}; return a; }
static void lp_zero(lp *a) { memset(a->v, 0, sizeof(double) * (2 * a->off + 1)); a->span = 0; }
static void add_shift(lp *dst, const lp *src, int s) {
  double *d = dst->v + dst->off, *q = src->v + src->off;
  if (s == 0) { for (int y = -src->span; y <= src->span; y++) d[y] += q[y]; }
  else for (int y = -src->span; y <= src->span; y++) { double h = q[y] * 0.5; d[y + s] += h; d[y - s] += h; }
  if (src->span + s > dst->span) dst->span = src->span + s;
}
static void convolve(lp *out, const lp *a, const lp *b) {
  lp_zero(out);
  double *o = out->v + out->off, *x = a->v + a->off, *y = b->v + b->off;
  for (int i = -a->span; i <= a->span; i++) { double xi = x[i]; if (xi == 0) continue; for (int j = -b->span; j <= b->span; j++) o[i + j] += xi * y[j]; }
  out->span = a->span + b->span;
}
static void row_law(const int *s, lp *e, lp *rec, lp *tmp, lp *law) {
  for (int j = 0; j <= W; j++) lp_zero(&e[j]);
  e[0].v[e[0].off] = 1;
  int c_next = NCYL_EXACT - 1;
  for (int i = 0; i < 126; i++) {
    int top = i + 1 < W ? i + 1 : W;
    for (int j = top; j >= 1; j--) add_shift(&e[j], &e[j - 1], s[i]);
    while (c_next >= 0 && cyl_a[c_next] == i + 1) {
      lp *r = &rec[c_next], *src = &e[cyl_k[c_next]];
      memcpy(r->v, src->v, sizeof(double) * (2 * r->off + 1)); r->span = src->span; c_next--;
    }
  }
  lp_zero(law);
  for (int c = 0; c < NCYL_EXACT; c++) {
    lp *cur = &rec[c];
    for (int q = 0; q < cyl_nf[c]; q++) {
      lp_zero(tmp); add_shift(tmp, cur, s[cyl_f[c][q]]);
      memcpy(cur->v, tmp->v, sizeof(double) * (2 * cur->off + 1)); cur->span = tmp->span;
    }
    double m = cyl_w[c] * cyl_ic[c], *l = law->v + law->off, *q = cur->v + cur->off;
    for (int y = -cur->span; y <= cur->span; y++) l[y] += q[y] * m;
    if (cur->span > law->span) law->span = cur->span;
  }
}
static void pack(const int8_t *lg, int *ph) {
  memset(ph, 0, D * sizeof(int));
  for (int idx = 0; idx < 32; idx++) {
    const int8_t *c = lg + 4 * idx;
    if (idx < 16) { int s = idx; ph[s] += c[0]; for (int j = 1; j < 4; j++) { ph[s + 16 * j] += c[j]; ph[s + D - 16 * j] -= c[j]; } }
    else { int s = idx - 16 + 64; ph[s] += c[0]; for (int j = 1; j < 4; j++) { ph[s + 16 * j] += c[j]; ph[s - 16 * j] += c[j]; } }
  }
}
int main(int argc, char **argv) {
  if (argc < 3) return 1;
  load_params(argv[1]);
  int8_t cell[D]; FILE *f = fopen(argv[2], "rb"); if (!f || fread(cell, 1, D, f) != D) return 1; fclose(f);
  int ph[D]; pack(cell, ph);
  fesetround(FE_UPWARD);
  int L = W * 16, L15 = 15 * L;
  lp e[W + 1], rec[NCYL_EXACT], tmp = lp_new(L), law = lp_new(L);
  for (int j = 0; j <= W; j++) e[j] = lp_new(L);
  for (int c = 0; c < NCYL_EXACT; c++) rec[c] = lp_new(L);
  lp p2 = lp_new(L15), p4 = lp_new(L15), p8 = lp_new(L15), t1 = lp_new(L15), t2 = lp_new(L15), A = lp_new(L15), l1 = lp_new(L15);
  double *TB = malloc(sizeof(double) * (2 * L15 + 2));
  double rest = 0; for (int c = NCYL_EXACT; c < ncyl; c++) rest += cyl_w[c]; rest *= 30;
  double tot = 0, mx = 0, var_max = 0; int kmax = 0;
  for (int k = 0; k < D; k++) {
    int s[D];
    for (int i = 0; i < D; i++) s[i] = abs(ph[((k - i) % D + D) % D]);
    row_law(s, e, rec, &tmp, &law);
    lp_zero(&l1); memcpy(l1.v + l1.off - law.off, law.v, sizeof(double) * (2 * law.off + 1)); l1.span = law.span;
    convolve(&p2, &l1, &l1); convolve(&p4, &p2, &p2); convolve(&p8, &p4, &p4);
    convolve(&t1, &p8, &p4); convolve(&t2, &t1, &p2); convolve(&A, &t2, &l1);  // 15 rows
    int sb = A.span; double acc = 0, *a = A.v + A.off;
    for (int y = sb; y >= -sb; y--) { acc += a[y]; TB[y + sb] = acc; }
    double var = 0; for (int y = -law.span; y <= law.span; y++) var += law.v[law.off + y] * y * y;
    if (30 * var > var_max) var_max = 30 * var;
    double up = 0, dn = 0;
    for (int x = 1793; x <= 2304; x++) {
      double t = 0;
      for (int i = -sb; i <= sb; i++) { if (a[i] == 0) continue; int c = x - i; double tb = c <= -sb ? TB[0] : (c > sb ? 0 : TB[c + sb]); t += a[i] * tb; }
      if (x <= 2048) up += t; else dn += t;
    }
    double pk = (up + dn) / 256;
    tot += pk; if (pk > mx) { mx = pk; kmax = k; }
  }
  printf("L2 exact law, position-constant S_2 from %s: per-position sum %.6e, max coordinate %.6e at k=%d, max E z^2 %.1f\n", argv[2], tot, mx, kmax, var_max);
  printf("expected out-of-range coordinates over 1024 positions %.6e (+ later-cylinder charge %.2e) ; rho_2 (proved) 8.561429e-03 ; ratio %.4f\n", tot * 1024, rest, (tot * 1024 + rest) / 0.008561429385);
  return 0;
}
