// L5 even bound and odd K(h) table (hr.md Lemmas 4.1, 4.2) by a closed-form count law and nonnegative convolutions.
//
// Under the uniform weight-31 shell with fair signs, a support hits nS of the 32 single units and, among the 48 pair
// units, nA first-only, nB second-only and n2 both-coordinates. The number of supports with that tuple is
// C(32, nS) * 48! / (nA! nB! n2! (48 - nA - nB - n2)!) with nS + nA + nB + 2 n2 = 31, out of C(128, 31).
// The row law is the mixture of Sym(d)^nS * Sym(a+b)^nA * Sym(b-a)^nB * Sym(2d)^n2. Every operation adds or multiplies
// nonnegative doubles (no directed rounding; a check, not a proof).
// Build: cc -O2 -o pi5shell pi5shell.c -lm -lpthread     Run: ./pi5shell inputs.txt
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int n, lo; double *p; } dist;
static char lname[32][16];
static int llo[32], lhi[32], nl, nh5;
static double *lv[32], h5[128];

static void load(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(1); }
  char tok[64];
  while (fscanf(f, "%63s", tok) == 1) {
    if (!strcmp(tok, "law")) {
      if (fscanf(f, "%15s %d %d", lname[nl], &llo[nl], &lhi[nl]) != 3) exit(2);
      lv[nl] = malloc(sizeof(double) * (lhi[nl] - llo[nl] + 1));
      for (int v = llo[nl]; v <= lhi[nl]; v++) if (fscanf(f, "%lf", &lv[nl][v - llo[nl]]) != 1) exit(2);
      nl++;
    } else if (!strcmp(tok, "h5")) {
      if (fscanf(f, "%d", &nh5) != 1) exit(2);
      for (int i = 0; i < nh5; i++) if (fscanf(f, "%lf", &h5[i]) != 1) exit(2);
    }
  }
  fclose(f);
}
static int lawid(const char *n) { for (int i = 0; i < nl; i++) if (!strcmp(lname[i], n)) return i; exit(2); }

static dist mk(int lo, int hi) { dist d = {hi - lo + 1, lo, calloc(hi - lo + 1, sizeof(double))}; return d; }
static dist conv(dist a, dist b) {
  dist o = mk(a.lo + b.lo, a.lo + a.n - 1 + b.lo + b.n - 1);
  for (int i = 0; i < a.n; i++) { double x = a.p[i]; if (x == 0) continue; for (int j = 0; j < b.n; j++) o.p[i + j] += x * b.p[j]; }
  return o;
}
static void axpy(dist *acc, dist b, double c) { for (int i = 0; i < b.n; i++) acc->p[b.lo + i - acc->lo] += c * b.p[i]; }
static dist sym(dist a) {
  int m = 0; for (int i = 0; i < a.n; i++) { int v = abs(a.lo + i); if (v > m) m = v; }
  dist o = mk(-m, m);
  for (int i = 0; i < a.n; i++) { o.p[a.lo + i + m] += a.p[i] / 2; o.p[-(a.lo + i) + m] += a.p[i] / 2; }
  return o;
}

static double lfact(int n) { return lgamma(n + 1.0); }

static dist row(int L) {
  dist d = mk(llo[L], lhi[L]); memcpy(d.p, lv[L], sizeof(double) * d.n);
  dist nd = mk(-lhi[L], -llo[L]); for (int i = 0; i < d.n; i++) nd.p[d.n - 1 - i] = d.p[i];
  dist dd = mk(2 * llo[L], 2 * lhi[L]); for (int i = 0; i < d.n; i++) dd.p[2 * i] = d.p[i];
  dist ker[4] = {sym(d), sym(conv(d, d)), sym(conv(d, nd)), sym(dd)};  // single, a+b, b-a, both
  dist pw[4][32];
  for (int q = 0; q < 4; q++) { pw[q][0] = mk(0, 0); pw[q][0].p[0] = 1; for (int j = 1; j < 32; j++) pw[q][j] = conv(pw[q][j - 1], ker[q]); }
  dist out = mk(-31 * 64, 31 * 64);
  double lc = lfact(128) - lfact(31) - lfact(97);
  for (int t = 0; 2 * t <= 31; t++) for (int b = 0; b + 2 * t <= 31; b++) for (int a = 0; a + b + 2 * t <= 31; a++) {
    int s = 31 - a - b - 2 * t;
    if (s > 32 || a + b + t > 48) continue;
    double lw = lfact(32) - lfact(s) - lfact(32 - s) + lfact(48) - lfact(a) - lfact(b) - lfact(t) - lfact(48 - a - b - t) - lc;
    dist x1 = conv(pw[3][t], pw[2][b]), x2 = conv(x1, pw[1][a]), x3 = conv(x2, pw[0][s]);
    axpy(&out, x3, exp(lw));
    free(x1.p); free(x2.p); free(x3.p);
  }
  return out;
}

static double ge(dist x, int t) { double s = 0; for (int i = 0; i < x.n; i++) if (x.lo + i >= t) s += x.p[i]; return s; }
static double le(dist x, int t) { double s = 0; for (int i = 0; i < x.n; i++) if (x.lo + i <= t) s += x.p[i]; return s; }
static double hazard(dist x, int up, int dn, double h) {
  double cp = 0, cm = 0, s = 0;
  for (int i = x.n - 1; i >= 0; i--) { s += x.p[i]; double v = s * exp(-h * (up - (x.lo + i))); if (v > cp) cp = v; }
  s = 0;
  for (int i = 0; i < x.n; i++) { s += x.p[i]; double v = s * exp(-h * (x.lo + i + dn)); if (v > cm) cm = v; }
  return cp + cm;
}

static const char *nm[7] = {"U64", "F64_0", "F64_1", "F64_2", "F64_3", "F64_4", "F64_5"};
static dist R[7];
static void *job(void *arg) { int i = *(int *)arg; R[i] = row(lawid(nm[i])); return 0; }

int main(int argc, char **argv) {
  if (argc < 2) return 1;
  load(argv[1]);
  pthread_t th[7]; int id[7];
  for (int i = 0; i < 7; i++) { id[i] = i; pthread_create(&th[i], 0, job, &id[i]); }
  for (int i = 0; i < 7; i++) pthread_join(th[i], 0);
  for (int i = 0; i < 7; i++) {
    double s = 0, s2 = 0; for (int j = 0; j < R[i].n; j++) { s += R[i].p[j]; s2 += R[i].p[j] * (double)(R[i].lo + j) * (R[i].lo + j); }
    printf("shell row law %-6s mass %.12f second moment %.4f\n", nm[i], s, s2);
  }
  dist u = mk(-32, 31); memcpy(u.p, lv[lawid("U64")], sizeof(double) * 64);
  dist a2 = conv(R[0], R[0]), a4 = conv(a2, a2), e1 = conv(a4, R[1]), e2 = conv(e1, R[3]), e3 = conv(e2, R[5]), eu = conv(e3, u);
  double pe = ge(eu, 2016) + le(eu, -2081), dens7 = pow(25.0 / 12.0, 7);
  printf("even: one coefficient outside [-2080,2015] w.p. %.9e; x dens7 x 64 x 128 = %.9e\n", pe, pe * dens7 * 64 * 128);
  dist o1 = conv(R[2], R[4]), o2 = conv(o1, R[6]), ou = conv(o2, u);
  printf("odd reference (top rows 0): %.6e\n", ge(ou, 2016) + le(ou, -2081));
  for (int i = 0; i < nh5; i++) printf("K %.4f %.10e\n", h5[i], hazard(ou, 2016, 2081, h5[i]));
  return 0;
}
