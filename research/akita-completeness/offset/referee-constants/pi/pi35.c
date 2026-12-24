// Independent recomputation of pi_3 (hr.md Theorem 3.6) and of the L5 even bound and odd K(h) table (hr.md 4.1, 4.2).
//
// Method differs from hr/annealed.c. The law of one offset row is obtained from its characteristic function:
// for each frequency a dynamic program over the 80 packing units multiplies the real characteristic factors of the
// four unit outcomes (single hit Re phi, first pair coordinate alone Re phi^2, second alone |phi|^2, both
// Re phi(2w)), tracking the number of ground-set indices hit. An inverse cosine transform gives the row law.
// Laws of X + U are then direct convolutions in long double. Double precision, no directed rounding:
// this is a check, not a proof. Hazard suprema are scanned only where the tail exceeds TAIL_FLOOR, so FFT-free
// round-off in the far tail cannot dominate (see report).
//
// Build: cc -O2 -o pi35 pi35.c -lm -lpthread       Run: ./pi35 inputs.txt
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define D 128
#define NTH 30
#define TAIL_FLOOR 1e-13

static int ncyl, cyl_a[40], cyl_k[40], cyl_nf[40], cyl_f[40][32];
static double cyl_w[40], cyl_ic[40];
static char lname[32][16];
static int llo[32], lhi[32], nl;
static double *lv[32];
static int nh3, nh5;
static double h3[64], psi3[64], bin3[64][D], h5[128];

static double rd(FILE *f) { double x; if (fscanf(f, "%lf", &x) != 1) exit(3); return x; }

static void load(const char *p) {
  FILE *f = fopen(p, "r");
  if (!f) { perror(p); exit(1); }
  char key[32];
  while (fscanf(f, "%31s", key) == 1) {
    if (!strcmp(key, "cyl")) {
      if (fscanf(f, "%d", &ncyl) != 1) exit(2);
      for (int c = 0; c < ncyl; c++) {
        if (fscanf(f, "%d %d", &cyl_a[c], &cyl_k[c]) != 2) exit(2);
        cyl_w[c] = rd(f); cyl_ic[c] = rd(f);
        if (fscanf(f, "%d", &cyl_nf[c]) != 1) exit(2);
        for (int t = 0; t < cyl_nf[c]; t++) if (fscanf(f, "%d", &cyl_f[c][t]) != 1) exit(2);
      }
    } else if (!strcmp(key, "law")) {
      if (fscanf(f, "%15s %d %d", lname[nl], &llo[nl], &lhi[nl]) != 3) exit(2);
      lv[nl] = malloc(sizeof(double) * (lhi[nl] - llo[nl] + 1));
      for (int v = llo[nl]; v <= lhi[nl]; v++) lv[nl][v - llo[nl]] = rd(f);
      nl++;
    } else if (!strcmp(key, "h3")) {
      if (fscanf(f, "%d", &nh3) != 1) exit(2);
      for (int i = 0; i < nh3; i++) { h3[i] = rd(f); psi3[i] = rd(f); for (int k = 0; k < D; k++) bin3[i][k] = rd(f); }
    } else if (!strcmp(key, "h5")) {
      if (fscanf(f, "%d", &nh5) != 1) exit(2);
      for (int i = 0; i < nh5; i++) h5[i] = rd(f);
    } else { fprintf(stderr, "bad key %s\n", key); exit(2); }
  }
  fclose(f);
}

static int lawid(const char *n) { for (int i = 0; i < nl; i++) if (!strcmp(lname[i], n)) return i; fprintf(stderr, "no law %s\n", n); exit(2); }

// unit u: first coordinate x1, second x2 (-1 for a single)
static int nu, ux1[D], ux2[D];
static void units(void) {
  for (int x = 0; x < D; x++) if (x < 16 || (x >= 64 && x < 80)) { ux1[nu] = x; ux2[nu++] = -1; }
  for (int x = 16; x < 64; x++) { ux1[nu] = x; ux2[nu++] = x < 32 ? x + 96 : (x < 48 ? x + 64 : x + 32); }
}

// status of support index i in cylinder c: 2 fixed, 1 ground, 0 absent; c = -1 is the full shell
static int st(int c, int i) {
  if (c < 0) return 1;
  for (int t = 0; t < cyl_nf[c]; t++) if (cyl_f[c][t] == i) return 2;
  return i < cyl_a[c] ? 1 : 0;
}

typedef struct { int n; int lo; long double *p; } dist;

// weight per support: w_c / C(a_c, k_c) for a cylinder, 1 / C(128, 31) for the shell
static double cyl_w_shell(int shell, int c) {
  if (!shell) return cyl_w[c] * cyl_ic[c];
  double r = 1;
  for (int i = 0; i < 31; i++) r *= (double)(31 - i) / (double)(D - i);
  return r;
}  // p[v - lo]

// Row law at coefficient k for logical digit law L, mixing cylinders [c0, c1) (or shell if shell != 0).
// N frequencies, N > 2 * max |row value|.
static dist row_law(int L, int k, int ncy, int shell, int N) {
  double *cf = calloc(N, sizeof(double));
  double poly[40];
  for (int j = 0; j < N; j++) {
    double w = 2 * M_PI * j / N;
    double re = 0, im = 0, re2 = 0;
    for (int v = llo[L]; v <= lhi[L]; v++) { double p = lv[L][v - llo[L]]; re += p * cos(w * v); im += p * sin(w * v); re2 += p * cos(2 * w * v); }
    double fS = re, fA = re * re - im * im, fB = re * re + im * im, fT = re2;
    double acc = 0;
    int nc = shell ? 1 : ncy;
    for (int cc = 0; cc < nc; cc++) {
      int c = shell ? -1 : cc;
      int kk = shell ? 31 : cyl_k[c];
      double wt = cyl_w_shell(shell, c);
      for (int y = 0; y <= kk; y++) poly[y] = 0;
      poly[0] = 1;
      for (int u = 0; u < nu; u++) {
        int s1 = st(c, ((k - ux1[u]) % D + D) % D);
        int s2 = ux2[u] < 0 ? -1 : st(c, ((k - ux2[u]) % D + D) % D);
        double nxt[40] = {0};
        for (int y = 0; y <= kk; y++) {
          if (poly[y] == 0) continue;
          for (int h1 = 0; h1 <= 1; h1++) for (int h2 = 0; h2 <= (s2 < 0 ? 0 : 1); h2++) {
            if ((s1 == 2 && !h1) || (s1 == 0 && h1)) continue;
            if (s2 >= 0 && ((s2 == 2 && !h2) || (s2 == 0 && h2))) continue;
            int g = (s1 == 1 && h1) + (s2 == 1 && h2);
            if (y + g > kk) continue;
            double fac;
            if (s2 < 0) fac = h1 ? fS : 1;
            else fac = h1 && h2 ? fT : (h1 ? fA : (h2 ? fB : 1));
            nxt[y + g] += poly[y] * fac;
          }
        }
        memcpy(poly, nxt, sizeof(double) * (kk + 1));
      }
      acc += wt * poly[kk];
    }
    cf[j] = acc;
  }
  dist r; r.n = N; r.lo = -N / 2; r.p = calloc(N, sizeof(long double));
  for (int v = -N / 2; v < N / 2; v++) {
    long double s = 0;
    for (int j = 0; j < N; j++) s += (long double)cf[j] * cosl(2 * M_PI * (long double)j * v / N);
    r.p[v + N / 2] = s / N;
  }
  free(cf);
  return r;
}

static dist conv(dist a, dist b) {
  dist o; o.n = a.n + b.n - 1; o.lo = a.lo + b.lo; o.p = calloc(o.n, sizeof(long double));
  for (int i = 0; i < a.n; i++) { long double x = a.p[i]; if (x == 0) continue; for (int j = 0; j < b.n; j++) o.p[i + j] += x * b.p[j]; }
  return o;
}
static dist fromlaw(int L) { dist d; d.n = lhi[L] - llo[L] + 1; d.lo = llo[L]; d.p = calloc(d.n, sizeof(long double)); for (int i = 0; i < d.n; i++) d.p[i] = lv[L][i]; return d; }

// P(X >= t) and P(X <= t)
static long double pge(dist x, int t) { long double s = 0; for (int i = 0; i < x.n; i++) if (x.lo + i >= t) s += x.p[i]; return s; }
static long double ple(dist x, int t) { long double s = 0; for (int i = 0; i < x.n; i++) if (x.lo + i <= t) s += x.p[i]; return s; }

// sup_y P(X >= up - y) e^{-h y} + sup_y P(X <= -dn + y) e^{-h y}, y integer, restricted to tails above TAIL_FLOOR
static double hazard(dist x, int up, int dn, double h) {
  long double *ge = malloc(sizeof(long double) * x.n), *le = malloc(sizeof(long double) * x.n);
  long double s = 0;
  for (int i = x.n - 1; i >= 0; i--) { s += x.p[i]; ge[i] = s; }
  s = 0;
  for (int i = 0; i < x.n; i++) { s += x.p[i]; le[i] = s; }
  double cp = 0, cm = 0;
  for (int i = 0; i < x.n; i++) {
    int t = x.lo + i;  // t = up - y
    if (ge[i] < TAIL_FLOOR) continue;
    double v = (double)ge[i] * exp(-h * (up - t));
    if (v > cp) cp = v;
  }
  for (int i = 0; i < x.n; i++) {
    int t = x.lo + i;  // t = -dn + y
    if (le[i] < TAIL_FLOOR) continue;
    double v = (double)le[i] * exp(-h * (t + dn));
    if (v > cm) cm = v;
  }
  free(ge); free(le);
  return cp + cm;
}

static dist R3[9][D];  // 0: U16, 1..8: F16_0..7
static int jobs_next;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void *rowjob(void *arg) {
  (void)arg;
  for (;;) {
    pthread_mutex_lock(&mu); int j = jobs_next++; pthread_mutex_unlock(&mu);
    if (j >= 9 * D) return 0;
    int q = j / D, k = j % D;
    char nm[16];
    if (q == 0) strcpy(nm, "U16"); else sprintf(nm, "F16_%d", q - 1);
    R3[q][k] = row_law(lawid(nm), k, 8, 0, 1024);
  }
}

static double res[D][8][3], ref[D][8][3];
static int besth[D][8][3];
static void *xjob(void *arg) {
  (void)arg;
  int U3 = lawid("U3");
  for (;;) {
    pthread_mutex_lock(&mu); int j = jobs_next++; pthread_mutex_unlock(&mu);
    if (j >= D * 8) return 0;
    int k = j / 8, d = j % 8;
    dist a2 = conv(R3[0][k], R3[0][k]), a4 = conv(a2, a2), u = fromlaw(U3);
    dist f = R3[1 + d][k], x = conv(a4, u);
    for (int r = 0; r < 5; r++) { dist t = conv(x, f); free(x.p); x = t; }
    dist x6 = conv(x, f);
    for (int cls = 0; cls < 3; cls++) {
      dist T = cls == 0 ? x6 : x;
      double best = 1e300; int bi = -1;
      for (int i = 0; i < nh3; i++) {
        double v = hazard(T, 496, 529, h3[i]) * psi3[i] * (cls == 1 ? bin3[i][k] : 1.0);
        if (v < best) { best = v; bi = i; }
      }
      res[k][d][cls] = best; besth[k][d][cls] = bi;
      ref[k][d][cls] = (double)(pge(T, 496) + ple(T, -529));
    }
    free(a2.p); free(a4.p); free(u.p); free(x.p); free(x6.p);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) return 1;
  load(argv[1]);
  units();
  if (nu != 80) return 1;
  pthread_t th[NTH];
  // ---------------- L3
  jobs_next = 0;
  for (int t = 0; t < NTH; t++) pthread_create(&th[t], 0, rowjob, 0);
  for (int t = 0; t < NTH; t++) pthread_join(th[t], 0);
  double mmin = 9, mmax = 0, m2 = 0, neg = 0;
  for (int q = 0; q < 9; q++) for (int k = 0; k < D; k++) {
    long double s = 0, s2 = 0;
    for (int i = 0; i < R3[q][k].n; i++) { long double p = R3[q][k].p[i]; int v = R3[q][k].lo + i; s += p; s2 += p * v * v; if (p < neg) neg = p; if (abs(v) > 496 && fabsl(p) > 1e-15) { fprintf(stderr, "mass beyond 496\n"); } }
    if (s < mmin) mmin = s; if (s > mmax) mmax = s; if (s2 > m2) m2 = s2;
  }
  double rest = 0; for (int c = 8; c < ncyl; c++) rest += cyl_w[c];
  printf("L3 row laws: mass in [%.12f, %.12f], max second moment %.4f, most negative entry %.2e (round-off)\n", mmin, mmax, m2, neg);
  jobs_next = 0;
  for (int t = 0; t < NTH; t++) pthread_create(&th[t], 0, xjob, 0);
  for (int t = 0; t < NTH; t++) pthread_join(th[t], 0);
  static const int npos[3] = {10, 24, 30};
  double tot = 0, rtot = 0, ct[3] = {0, 0, 0};
  int hist[64] = {0};
  for (int k = 0; k < D; k++) for (int d = 0; d < 8; d++) for (int c = 0; c < 3; c++) {
    tot += npos[c] * res[k][d][c]; ct[c] += npos[c] * res[k][d][c]; rtot += npos[c] * ref[k][d][c]; hist[besth[k][d][c]]++;
  }
  printf("L3 class sums: six field rows %.6f, five + binary %.6f, five %.6f\n", ct[0], ct[1], ct[2]);
  printf("L3 chosen h:"); for (int i = 0; i < nh3; i++) if (hist[i]) printf(" %.3f x%d", h3[i], hist[i]); printf("\n");
  printf("L3 reference (top and binary rows 0): %.6f\n", rtot);
  printf("L3 later-cylinder charge 12 x %.4e = %.4e\n", rest, 12 * rest);
  printf("RECOMPUTED pi_3 = %.6f\n", tot + 12 * rest);
  // ---------------- L5 (shell)
  int U64 = lawid("U64");
  dist r5[7];
  const char *nm[7] = {"U64", "F64_0", "F64_1", "F64_2", "F64_3", "F64_4", "F64_5"};
  for (int i = 0; i < 7; i++) r5[i] = row_law(lawid(nm[i]), 0, 0, 1, 4096);
  for (int i = 0; i < 7; i++) {
    long double s = 0, s2 = 0;
    for (int j = 0; j < r5[i].n; j++) { s += r5[i].p[j]; s2 += r5[i].p[j] * (long double)(r5[i].lo + j) * (r5[i].lo + j); }
    printf("L5 shell row law %-6s mass %.12f second moment %.4f\n", nm[i], (double)s, (double)s2);
  }
  dist u = fromlaw(U64), a2 = conv(r5[0], r5[0]), a4 = conv(a2, a2), e1 = conv(a4, r5[1]), e2 = conv(e1, r5[3]), e3 = conv(e2, r5[5]), eu = conv(e3, u);
  double pe = (double)(pge(eu, 2016) + ple(eu, -2081));
  double dens7 = pow(25.0 / 12.0, 7);
  printf("L5 even: one coefficient outside [-2080,2015] w.p. %.6e; x dens7 x 64 x 128 = %.6e\n", pe, pe * dens7 * 64 * 128);
  dist o1 = conv(r5[2], r5[4]), o2 = conv(o1, r5[6]), ou = conv(o2, u);
  printf("L5 odd reference (top rows 0): %.6e\n", (double)(pge(ou, 2016) + ple(ou, -2081)));
  for (int i = 0; i < nh5; i++) printf("K %.4f %.10e\n", h5[i], hazard(ou, 2016, 2081, h5[i]));
  return 0;
}
