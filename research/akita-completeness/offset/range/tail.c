// Per-input coefficient-range bounds for the Akita L3 and L5 responses, and Monte Carlo counts.
//
// Build: cc -O2 -ffp-model=strict -o tail tail.c -lpthread -lm
// Usage:
//   tail l3bound PARAMS_L3 S3.bin            rigorous upper bounds (FE_UPWARD) on expected exceedances
//   tail l5bound PARAMS_L5 S5.bin ANUM ADEN   same at L5, filter acceptance alpha >= ANUM/ADEN
//   tail l3mc PARAMS_L3 S3.bin ATTEMPTS SEED  measured exceedance counts under the colex law
//   tail l5mc S5.bin ATTEMPTS SEED            measured counts under the filtered and the unfiltered shell
//
// Bounds: every quantity is a nonnegative sum of products of upper bounds, evaluated with the
// rounding mode set upward in every thread, so each computed value is >= the exact value.
// Pr[z >= x] <= cstar * K(x, lam) * E_supp[exp(lam V)] per coefficient (params.py), with
// E_supp[exp(lam V)] = prod over rows of the exact colex (L3) or full-shell (L5) symmetric mean.
#include <fenv.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

#define D 128
#define W 31
#define MAXL 16
#define MAXX 160
#define NTH 30

static double cstar, ytab[MAXL][65], Ktab[MAXX][MAXL], invC128;
static int nlam, amax, nx, x0;
static int ncyl, cyl_a[40], cyl_k[40], cyl_nf[40], cyl_f[40][32];
static double cyl_w[40], cyl_ic[40];
static int8_t *cells;
static int rows, positions;

static void load_params(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(1); }
  char key[32];
  int lam_i = 0, x_i = 0, c_i = 0;
  while (fscanf(f, "%31s", key) == 1) {
    char buf[64];
    if (!strcmp(key, "cstar")) { if (fscanf(f, "%63s", buf) != 1) exit(2); cstar = strtod(buf, 0); }
    else if (!strcmp(key, "nlam")) { if (fscanf(f, "%d", &nlam) != 1) exit(2); }
    else if (!strcmp(key, "amax")) { if (fscanf(f, "%d", &amax) != 1) exit(2); }
    else if (!strcmp(key, "nx")) { if (fscanf(f, "%d x0 %d", &nx, &x0) != 2) exit(2); }
    else if (!strcmp(key, "lam")) { for (int a = 0; a <= amax; a++) { if (fscanf(f, "%63s", buf) != 1) exit(2); ytab[lam_i][a] = strtod(buf, 0); } lam_i++; }
    else if (!strcmp(key, "K")) { for (int l = 0; l < nlam; l++) { if (fscanf(f, "%63s", buf) != 1) exit(2); Ktab[x_i][l] = strtod(buf, 0); } x_i++; }
    else if (!strcmp(key, "cyl")) { if (fscanf(f, "%d", &ncyl) != 1) exit(2); }
    else if (!strcmp(key, "c")) {
      char wb[64], cb[64];
      if (fscanf(f, "%d %d %63s %63s %d", &cyl_a[c_i], &cyl_k[c_i], wb, cb, &cyl_nf[c_i]) != 5) exit(2);
      cyl_w[c_i] = strtod(wb, 0); cyl_ic[c_i] = strtod(cb, 0);
      for (int t = 0; t < cyl_nf[c_i]; t++) if (fscanf(f, "%d", &cyl_f[c_i][t]) != 1) exit(2);
      c_i++;
    }
    else if (!strcmp(key, "invC")) { if (fscanf(f, "%63s", buf) != 1) exit(2); invC128 = strtod(buf, 0); }
    else { fprintf(stderr, "bad key %s\n", key); exit(2); }
  }
  fclose(f);
  if (lam_i != nlam || x_i != nx) { fprintf(stderr, "param count mismatch\n"); exit(2); }
}

static void load_cells(const char *path, int r, int p) {
  rows = r; positions = p;
  size_t n = (size_t)r * p * D;
  cells = malloc(n);
  FILE *f = fopen(path, "rb");
  if (!f || fread(cells, 1, n, f) != n) { fprintf(stderr, "cannot read %s\n", path); exit(1); }
  fclose(f);
}

static inline int8_t cell(int r, int p, int i) { return cells[((size_t)r * positions + p) * D + i]; }

// ---------- L3: colex law, exact cylinder DP per output coefficient ----------

typedef struct { int p0, p1; double off, shr, non, cheap_off, maxpos, maxpos_cheap; int argmax; } l3job;

static double bound_from_M(const double *M, int x) {
  double best = INFINITY;
  for (int l = 0; l < nlam; l++) {
    double v = cstar * Ktab[x - x0][l] * M[l];
    if (v < best) best = v;
  }
  return best;
}

static void l3_sums(const double *M, double *off, double *shr, double *non) {
  double up = 0, dn = 0;
  for (int x = 481; x <= 512; x++) up += bound_from_M(M, x);
  for (int x = 513; x <= 544; x++) dn += bound_from_M(M, x);
  *off = (up + dn) * (1.0 / 32);
  *shr = bound_from_M(M, 481) + bound_from_M(M, 513);
  *non = bound_from_M(M, 496) + bound_from_M(M, 529);
}

static void *l3_worker(void *arg) {
  l3job *J = arg;
  fesetround(FE_UPWARD);
  J->off = J->shr = J->non = J->cheap_off = J->maxpos = J->maxpos_cheap = 0;
  for (int p = J->p0; p < J->p1; p++) {
    double pos_off = 0, Mc[MAXL];
    for (int l = 0; l < nlam; l++) Mc[l] = 1;
    for (int r = 0; r < rows; r++) {
      for (int l = 0; l < nlam; l++) {
        double S = 0, ymax = 1;
        for (int i = 0; i < D; i++) { double y = ytab[l][abs(cell(r, p, i))]; S += y; if (y > ymax) ymax = y; }
        double R = 0;
        for (int c = 0; c < ncyl; c++) {
          double m = (S - (double)(D - cyl_a[c])) / cyl_a[c], t = cyl_w[c];
          for (int q = 0; q < cyl_k[c]; q++) t *= m;
          for (int q = 0; q < cyl_nf[c]; q++) t *= ymax;
          R += t;
        }
        Mc[l] *= R;
      }
    }
    double co, cs, cn;
    l3_sums(Mc, &co, &cs, &cn);
    J->cheap_off += D * co;
    if (D * co > J->maxpos_cheap) J->maxpos_cheap = D * co;
    for (int k = 0; k < D; k++) {
      double M[MAXL];
      for (int l = 0; l < nlam; l++) M[l] = 1;
      for (int r = 0; r < rows; r++) {
        int s[D];
        for (int i = 0; i < D; i++) s[i] = abs(cell(r, p, ((k - i) % D + D) % D));
        for (int l = 0; l < nlam; l++) {
          double e[W + 1] = {1};
          double rec[40];
          int c_next = ncyl - 1;  // cylinders are listed with decreasing a
          for (int i = 0; i < 126; i++) {
            double y = ytab[l][s[i]];
            int top = i + 1 < W ? i + 1 : W;
            for (int j = top; j >= 1; j--) e[j] += y * e[j - 1];
            while (c_next >= 0 && cyl_a[c_next] == i + 1) { rec[c_next] = e[cyl_k[c_next]]; c_next--; }
          }
          double R = 0;
          for (int c = 0; c < ncyl; c++) {
            double t = cyl_w[c] * rec[c] * cyl_ic[c];
            for (int q = 0; q < cyl_nf[c]; q++) t *= ytab[l][s[cyl_f[c][q]]];
            R += t;
          }
          M[l] *= R;
        }
      }
      double o, sh, n;
      l3_sums(M, &o, &sh, &n);
      J->off += o; J->shr += sh; J->non += n; pos_off += o;
    }
    if (pos_off > J->maxpos) { J->maxpos = pos_off; J->argmax = p; }
  }
  return 0;
}

static void l3bound(void) {
  for (int c = 1; c < ncyl; c++) if (cyl_a[c] > cyl_a[c - 1]) { fprintf(stderr, "cylinder order\n"); exit(2); }
  pthread_t th[NTH];
  l3job J[NTH];
  int per = (positions + NTH - 1) / NTH;
  for (int t = 0; t < NTH; t++) {
    J[t].p0 = t * per; J[t].p1 = (t + 1) * per < positions ? (t + 1) * per : positions;
    pthread_create(&th[t], 0, l3_worker, &J[t]);
  }
  fesetround(FE_UPWARD);
  double off = 0, shr = 0, non = 0, cheap = 0, mx = 0, mxc = 0;
  int am = -1;
  for (int t = 0; t < NTH; t++) {
    pthread_join(th[t], 0);
    off += J[t].off; shr += J[t].shr; non += J[t].non; cheap += J[t].cheap_off;
    if (J[t].maxpos > mx) { mx = J[t].maxpos; am = J[t].argmax; }
    if (J[t].maxpos_cheap > mxc) mxc = J[t].maxpos_cheap;
  }
  printf("L3 bound: offset-averaged %.6f  shrink %.6f  no-offset %.6f  | cheap k-independent offset-averaged %.6f"
         "  | largest position %.3e (p=%d), cheap %.3e\n", off, shr, non, cheap, mx, am, mxc);
}

// ---------- L5: full shell symmetric mean, alpha transfer per nonzero row ----------

static double alpha_inv;

typedef struct { int p0, p1; double off, shr, non, off_shell; } l5job;

static void *l5_worker(void *arg) {
  l5job *J = arg;
  fesetround(FE_UPWARD);
  J->off = J->shr = J->non = J->off_shell = 0;
  for (int p = J->p0; p < J->p1; p++) {
    double M[MAXL];
    int nz = 0;
    for (int l = 0; l < nlam; l++) M[l] = 1;
    for (int r = 0; r < rows; r++) {
      int any = 0;
      for (int i = 0; i < D; i++) any |= cell(r, p, i) != 0;
      nz += any;
      for (int l = 0; l < nlam; l++) {
        double e[W + 1] = {1};
        for (int i = 0; i < D; i++) {
          double y = ytab[l][abs(cell(r, p, i))];
          int top = i + 1 < W ? i + 1 : W;
          for (int j = top; j >= 1; j--) e[j] += y * e[j - 1];
        }
        M[l] *= e[W] * invC128;
      }
    }
    double tr = 1;
    for (int q = 0; q < nz; q++) tr *= alpha_inv;
    double up = 0, dn = 0;
    for (int x = 1985; x <= 2048; x++) up += bound_from_M(M, x);
    for (int x = 2049; x <= 2112; x++) dn += bound_from_M(M, x);
    double o = (up + dn) * (1.0 / 64);
    J->off_shell += D * o;
    J->off += D * o * tr;
    J->shr += D * (bound_from_M(M, 1985) + bound_from_M(M, 2049)) * tr;
    J->non += D * (bound_from_M(M, 2016) + bound_from_M(M, 2081)) * tr;
  }
  return 0;
}

static void l5bound(long an, long ad) {
  fesetround(FE_UPWARD);
  alpha_inv = (double)ad / (double)an;
  pthread_t th[NTH];
  l5job J[NTH];
  int per = (positions + NTH - 1) / NTH;
  for (int t = 0; t < NTH; t++) {
    J[t].p0 = t * per; J[t].p1 = (t + 1) * per < positions ? (t + 1) * per : positions;
    if (J[t].p0 > positions) J[t].p0 = positions;
    pthread_create(&th[t], 0, l5_worker, &J[t]);
  }
  double off = 0, shr = 0, non = 0, sh = 0;
  for (int t = 0; t < NTH; t++) { pthread_join(th[t], 0); off += J[t].off; shr += J[t].shr; non += J[t].non; sh += J[t].off_shell; }
  printf("L5 bound at alpha >= %ld/%ld: offset-averaged %.6f  shrink %.6f  no-offset %.6f  | unfiltered shell offset-averaged %.3e\n",
         an, ad, off, shr, non, sh);
}

// ---------- Monte Carlo ----------

static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
typedef struct { uint64_t s[4]; } rng_t;
static uint64_t next(rng_t *r) {
  uint64_t *s = r->s, res = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
  return res;
}
static void seed(rng_t *r, uint64_t x) {
  for (int i = 0; i < 4; i++) { x += 0x9E3779B97F4A7C15ull; uint64_t z = x; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull; z = (z ^ (z >> 27)) * 0x94D049BB133111EBull; r->s[i] = z ^ (z >> 31); }
}
static double unif(rng_t *r) { return (next(r) >> 11) * 0x1.0p-53; }
static int below(rng_t *r, int n) { return (int)((next(r) >> 32) * (uint64_t)n >> 32); }

static void shell_mask(rng_t *g, int a, int kk, int *supp, int *sgn) {
  int pool[D];
  for (int i = 0; i < a; i++) pool[i] = i;
  for (int i = 0; i < kk; i++) { int j = i + below(g, a - i); int t = pool[i]; pool[i] = pool[j]; pool[j] = t; supp[i] = pool[i]; }
  for (int i = 0; i < W; i++) sgn[i] = (next(g) >> 63) ? 1 : -1;
}

static void colex_mask(rng_t *g, int *supp, int *sgn) {
  double u = unif(g), acc = 0;
  int c = 0;
  for (; c < ncyl - 1; c++) { acc += cyl_w[c]; if (u < acc) break; }
  shell_mask(g, cyl_a[c], cyl_k[c], supp, sgn);
  for (int q = 0; q < cyl_nf[c]; q++) supp[cyl_k[c] + q] = cyl_f[c][q];
}

static void product(int r, int p, const int *supp, const int *sgn, int *z) {
  for (int t = 0; t < W; t++) {
    int i = supp[t], e = sgn[t];
    for (int k = 0; k < D; k++) { int idx = k - i; z[k] += idx >= 0 ? e * cell(r, p, idx) : -e * cell(r, p, idx + D); }
  }
}

typedef struct { long n; uint64_t sd; double cnt[3], none[3]; } mcjob;

static void *l3mc_worker(void *arg) {
  mcjob *J = arg;
  rng_t g; seed(&g, J->sd);
  int supp[12][W], sgn[12][W];
  for (int t = 0; t < 3; t++) J->cnt[t] = J->none[t] = 0;
  for (long a = 0; a < J->n; a++) {
    for (int r = 0; r < rows; r++) colex_mask(&g, supp[r], sgn[r]);
    double c_off = 0, logp = 0; long c_shr = 0, c_non = 0;
    for (int p = 0; p < positions; p++) {
      int z[D] = {0};
      for (int r = 0; r < rows; r++) product(r, p, supp[r], sgn[r], z);
      for (int k = 0; k < D; k++) {
        int v = z[k], bad = 0;
        for (int u = -16; u <= 15; u++) bad += (v + u >= 496) || (v + u <= -529);
        c_off += bad / 32.0;
        if (bad) logp += log1p(-bad / 32.0);
        c_shr += v >= 481 || v <= -513;
        c_non += v >= 496 || v <= -529;
      }
    }
    J->cnt[0] += c_off; J->cnt[1] += c_shr; J->cnt[2] += c_non;
    J->none[0] += exp(logp); J->none[1] += c_shr == 0; J->none[2] += c_non == 0;
  }
  return 0;
}

static int accept13(const int *supp, const int *sgn) {
  for (int m = 0; m < 64; m++) {
    double re = 0, im = 0, w = M_PI * (2 * m + 1) / D;
    for (int t = 0; t < W; t++) { re += sgn[t] * cos(w * supp[t]); im += sgn[t] * sin(w * supp[t]); }
    if (re * re + im * im > 169.0) return 0;
  }
  return 1;
}

static void *l5mc_worker(void *arg) {
  mcjob *J = arg;
  rng_t g; seed(&g, J->sd);
  int supp[7][W], sgn[7][W];
  for (int t = 0; t < 3; t++) J->cnt[t] = J->none[t] = 0;
  long tried = 0, kept = 0;
  for (long a = 0; a < J->n; a++) {
    for (int pass = 0; pass < 2; pass++) {
      for (int r = 0; r < rows; r++) {
        do { shell_mask(&g, D, W, supp[r], sgn[r]); tried += pass == 0; } while (pass == 0 && !accept13(supp[r], sgn[r]));
        kept += pass == 0;
      }
      double c_off = 0;
      for (int p = 0; p < positions; p++) {
        int z[D] = {0};
        for (int r = 0; r < rows; r++) product(r, p, supp[r], sgn[r], z);
        for (int k = 0; k < D; k++) {
          int v = z[k], bad = 0;
          for (int u = -32; u <= 31; u++) bad += (v + u >= 2016) || (v + u <= -2081);
          c_off += bad / 64.0;
        }
      }
      J->cnt[pass] += c_off;
    }
  }
  J->none[0] = (double)kept / tried;
  return 0;
}

static void mc(int l5, long attempts, uint64_t sd) {
  pthread_t th[NTH];
  mcjob J[NTH];
  for (int t = 0; t < NTH; t++) { J[t].n = attempts / NTH; J[t].sd = sd * 1000003 + t; pthread_create(&th[t], 0, l5 ? l5mc_worker : l3mc_worker, &J[t]); }
  double cnt[3] = {0}, none[3] = {0};
  long n = 0;
  for (int t = 0; t < NTH; t++) { pthread_join(th[t], 0); n += J[t].n; for (int q = 0; q < 3; q++) { cnt[q] += J[t].cnt[q]; none[q] += J[t].none[q]; } }
  if (!l5)
    printf("L3 measured over %ld attempts: mean exceedances offset-averaged %.5f shrink %.5f no-offset %.5f;"
           " Pr[no exceedance] %.4f %.4f %.4f\n", n, cnt[0] / n, cnt[1] / n, cnt[2] / n, none[0] / n, none[1] / n, none[2] / n);
  else
    printf("L5 measured over %ld attempts: mean exceedances (offset-averaged) filtered %.3e, unfiltered shell %.3e;"
           " filter kept fraction %.4f\n", n, cnt[0] / n, cnt[1] / n, none[0] / NTH);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: see header\n"); return 1; }
  if (!strcmp(argv[1], "l3bound")) { load_params(argv[2]); load_cells(argv[3], 12, 512); l3bound(); }
  else if (!strcmp(argv[1], "l5bound")) { load_params(argv[2]); load_cells(argv[3], 7, 128); l5bound(atol(argv[4]), atol(argv[5])); }
  else if (!strcmp(argv[1], "l3mc")) { load_params(argv[2]); load_cells(argv[3], 12, 512); mc(0, atol(argv[4]), atoll(argv[5])); }
  else if (!strcmp(argv[1], "l5mc")) { load_cells(argv[2], 7, 128); mc(1, atol(argv[3]), atoll(argv[4])); }
  else { fprintf(stderr, "unknown mode\n"); return 1; }
  return 0;
}
