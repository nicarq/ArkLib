// Exact per-input coefficient laws for the Akita L3 and L5 responses, evaluated with upward rounding.
//
// Build: cc -O2 -ffp-model=strict -o exact exact.c -lpthread
// Usage:
//   exact l3 PARAMS_L3 S3.bin            expected exceedances of the L3 response, colex challenge law
//   exact l5 PARAMS_L5 S5.bin ANUM ADEN   same at L5 under the full shell, times alpha^-(nonzero rows)
//
// Given the cells, one response coefficient is z = sum_r Y_r with independent rows. The law of Y_r
// is a mixture over the support law of sums of +-cell with independent fair signs (stream.rs:10).
// For a uniform kk-subset of a positions it is e_kk(h_0..h_{a-1}) / C(a, kk) with h_i the law
// (delta_{s_i} + delta_{-s_i})/2, computed by the elementary symmetric recursion on Laurent
// polynomials. Every operation adds or multiplies nonnegative numbers under FE_UPWARD, so each
// printed value is an upper bound on the exact rational it approximates.
// L3: colex cylinders 0..7 exactly; the event that some row draws a later cylinder has probability
// at most 12 * (sum of their weights) and is charged once, since it is shared by all coefficients.
#include <fenv.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

#define D 128
#define W 31
#define NTH 30
#define NCYL_EXACT 8

static int ncyl, cyl_a[40], cyl_k[40], cyl_nf[40], cyl_f[40][32];
static double cyl_w[40], cyl_ic[40], invC128;
static int8_t *cells;
static int rows, positions;

static void load_params(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(1); }
  char line[1 << 16];
  int c_i = 0;
  while (fgets(line, sizeof line, f)) {
    char wb[64], cb[64];
    if (!strncmp(line, "c ", 2)) {
      char *q = line + 2;
      int n;
      if (sscanf(q, "%d %d %63s %63s %d%n", &cyl_a[c_i], &cyl_k[c_i], wb, cb, &cyl_nf[c_i], &n) != 5) exit(2);
      q += n;
      cyl_w[c_i] = strtod(wb, 0); cyl_ic[c_i] = strtod(cb, 0);
      for (int t = 0; t < cyl_nf[c_i]; t++) { cyl_f[c_i][t] = (int)strtol(q, &q, 10); }
      c_i++;
    } else if (!strncmp(line, "invC ", 5)) {
      invC128 = strtod(line + 5, 0);
    }
  }
  ncyl = c_i;
  fclose(f);
}

static void load_cells(const char *path, int r, int p) {
  rows = r; positions = p;
  size_t n = (size_t)r * p * D;
  cells = malloc(n);
  FILE *f = fopen(path, "rb");
  if (!f || fread(cells, 1, n, f) != n) { fprintf(stderr, "cannot read %s\n", path); exit(1); }
  fclose(f);
}

static inline int cellabs(int r, int p, int i) { int v = cells[((size_t)r * positions + p) * D + i]; return v < 0 ? -v : v; }

// Laurent polynomial with offset: coefficient of t^y at v[y + off], |y| <= span.
typedef struct { double *v; int off, span; } lp;

static void lp_zero(lp *a) { memset(a->v, 0, sizeof(double) * (2 * a->off + 1)); a->span = 0; }

// dst += src * (t^s + t^-s)/2, scaled by 1 (exact halving).
static void add_shift(lp *dst, const lp *src, int s) {
  double *d = dst->v + dst->off, *q = src->v + src->off;
  if (s == 0) { for (int y = -src->span; y <= src->span; y++) d[y] += q[y]; }
  else for (int y = -src->span; y <= src->span; y++) { double h = q[y] * 0.5; d[y + s] += h; d[y - s] += h; }
  if (src->span + s > dst->span) dst->span = src->span + s;
}

static void convolve(lp *out, const lp *a, const lp *b) {
  lp_zero(out);
  double *o = out->v + out->off, *x = a->v + a->off, *y = b->v + b->off;
  for (int i = -a->span; i <= a->span; i++) {
    double xi = x[i];
    if (xi == 0) continue;
    for (int j = -b->span; j <= b->span; j++) o[i + j] += xi * y[j];
  }
  out->span = a->span + b->span;
}

static lp lp_new(int off) { lp a = {calloc(2 * off + 1, sizeof(double)), off, 0}; return a; }

// Row law into law (unnormalized: total mass <= 1). s[i] = |cell| met by support index i.
// shell != 0: uniform 31-subset of all 128 indices; else colex cylinders 0..NCYL_EXACT-1.
static void row_law(const int *s, int shell, lp *e, lp *rec, lp *tmp, lp *law) {
  for (int j = 0; j <= W; j++) lp_zero(&e[j]);
  e[0].v[e[0].off] = 1;
  int n = shell ? D : 126, c_next = NCYL_EXACT - 1;
  for (int i = 0; i < n; i++) {
    int top = i + 1 < W ? i + 1 : W;
    for (int j = top; j >= 1; j--) add_shift(&e[j], &e[j - 1], s[i]);
    if (!shell) while (c_next >= 0 && cyl_a[c_next] == i + 1) {
      lp *r = &rec[c_next], *src = &e[cyl_k[c_next]];
      memcpy(r->v, src->v, sizeof(double) * (2 * r->off + 1)); r->span = src->span; c_next--;
    }
  }
  lp_zero(law);
  if (shell) {
    double *l = law->v + law->off, *q = e[W].v + e[W].off;
    for (int y = -e[W].span; y <= e[W].span; y++) l[y] = q[y] * invC128;
    law->span = e[W].span;
    return;
  }
  for (int c = 0; c < NCYL_EXACT; c++) {
    lp *cur = &rec[c];
    for (int q = 0; q < cyl_nf[c]; q++) {
      lp_zero(tmp);
      add_shift(tmp, cur, s[cyl_f[c][q]]);
      memcpy(cur->v, tmp->v, sizeof(double) * (2 * cur->off + 1)); cur->span = tmp->span;
    }
    double m = cyl_w[c] * cyl_ic[c], *l = law->v + law->off, *q = cur->v + cur->off;
    for (int y = -cur->span; y <= cur->span; y++) l[y] += q[y] * m;
    if (cur->span > law->span) law->span = cur->span;
  }
}

typedef struct { int p0, p1, l5; double off, shr, non; double alpha_inv; } job;

// tail of a+b at x: sum_i A[i] * TB(x - i), TB(c) = sum_{y >= c} B[y].
static double tail(const lp *A, const double *TB, int spanB, int x) {
  double s = 0, *a = A->v + A->off;
  for (int i = -A->span; i <= A->span; i++) {
    if (a[i] == 0) continue;
    int c = x - i;
    double tb = c <= -spanB ? TB[0] : (c > spanB ? 0 : TB[c + spanB]);
    s += a[i] * tb;
  }
  return s;
}

static void *worker(void *arg) {
  job *J = arg;
  fesetround(FE_UPWARD);
  int maxs = J->l5 ? 64 : 16, L = W * maxs, LA = 7 * L;
  lp e[W + 1], rec[NCYL_EXACT], tmp = lp_new(L), law[12], A = lp_new(LA), B = lp_new(LA), t1 = lp_new(LA);
  for (int j = 0; j <= W; j++) e[j] = lp_new(L);
  for (int c = 0; c < NCYL_EXACT; c++) rec[c] = lp_new(L);
  for (int r = 0; r < rows; r++) law[r] = lp_new(L);
  double *TB = malloc(sizeof(double) * (2 * LA + 2));
  J->off = J->shr = J->non = 0;
  int split = J->l5 ? 4 : 6, nk = J->l5 ? 1 : D;
  for (int p = J->p0; p < J->p1; p++) {
    int nz = 0;
    for (int r = 0; r < rows; r++) { int any = 0; for (int i = 0; i < D; i++) any |= cellabs(r, p, i); nz += any != 0; }
    for (int k = 0; k < nk; k++) {
      for (int r = 0; r < rows; r++) {
        int s[D];
        for (int i = 0; i < D; i++) s[i] = cellabs(r, p, ((k - i) % D + D) % D);
        row_law(s, J->l5, e, rec, &tmp, &law[r]);
      }
      lp *half[2] = {&A, &B};
      for (int h = 0; h < 2; h++) {
        int r0 = h ? split : 0, r1 = h ? rows : split;
        lp_zero(half[h]);
        memcpy(half[h]->v + half[h]->off - law[r0].off, law[r0].v, sizeof(double) * (2 * law[r0].off + 1));
        half[h]->span = law[r0].span;
        for (int r = r0 + 1; r < r1; r++) {
          convolve(&t1, half[h], &law[r]);
          memcpy(half[h]->v, t1.v, sizeof(double) * (2 * LA + 1)); half[h]->span = t1.span;
        }
      }
      int sb = B.span;
      double acc = 0, *b = B.v + B.off;
      for (int y = sb; y >= -sb; y--) { acc += b[y]; TB[y + sb] = acc; }
      double up = 0, dn = 0;
      int lo_u = J->l5 ? 1985 : 481, hi_u = J->l5 ? 2048 : 512, lo_d = J->l5 ? 2049 : 513, hi_d = J->l5 ? 2112 : 544;
      for (int x = lo_u; x <= hi_u; x++) up += tail(&A, TB, sb, x);
      for (int x = lo_d; x <= hi_d; x++) dn += tail(&A, TB, sb, x);
      double inv = J->l5 ? 1.0 / 64 : 1.0 / 32, tr = 1, mult = J->l5 ? D : 1;
      for (int q = 0; J->l5 && q < nz; q++) tr *= J->alpha_inv;
      J->off += (up + dn) * inv * tr * mult;
      J->shr += (tail(&A, TB, sb, lo_u) + tail(&A, TB, sb, lo_d)) * tr * mult;
      J->non += (tail(&A, TB, sb, J->l5 ? 2016 : 496) + tail(&A, TB, sb, J->l5 ? 2081 : 529)) * tr * mult;
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: see header\n"); return 1; }
  int l5 = !strcmp(argv[1], "l5");
  load_params(argv[2]);
  load_cells(argv[3], l5 ? 7 : 12, l5 ? 128 : 512);
  fesetround(FE_UPWARD);
  double ainv = l5 ? (double)atol(argv[5]) / (double)atol(argv[4]) : 1;
  double rest = 0;
  if (!l5) { for (int c = NCYL_EXACT; c < ncyl; c++) rest += cyl_w[c]; rest *= rows; }
  pthread_t th[NTH];
  job J[NTH];
  int per = (positions + NTH - 1) / NTH;
  for (int t = 0; t < NTH; t++) {
    J[t].p0 = t * per < positions ? t * per : positions;
    J[t].p1 = (t + 1) * per < positions ? (t + 1) * per : positions;
    J[t].l5 = l5; J[t].alpha_inv = ainv;
    pthread_create(&th[t], 0, worker, &J[t]);
  }
  double off = rest, shr = rest, non = rest;
  for (int t = 0; t < NTH; t++) { pthread_join(th[t], 0); off += J[t].off; shr += J[t].shr; non += J[t].non; }
  if (!l5)
    printf("L3 exact law: offset-averaged %.6e  shrink %.6e  no-offset %.6e  (includes later-cylinder charge %.2e)\n", off, shr, non, rest);
  else
    printf("L5 exact shell law, alpha >= %s/%s: offset-averaged %.6e  shrink %.6e  no-offset %.6e\n", argv[4], argv[5], off, shr, non);
  return 0;
}
