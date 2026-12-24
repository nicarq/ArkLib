// offset/hr/annealed.c with upward rounding done in software, in the default round-to-nearest mode.
//
// Build: cc -O2 -ffp-contract=off -o cert_upward cert_upward.c -lpthread -lm
// Usage: cert_upward l3|l5 params.txt
//
// The floating-point environment is never touched. Every sum, product and quotient goes through
// uadd, umul or udiv, each of which returns a double that is at least the exact real result:
//   uadd  TwoSum (Knuth; Moller) gives the exact rounding error of a + b in round to nearest.
//   umul  fma(a, b, -p) is the exact error of p = fl(a b) when a b >= 2^-960 (no underflow).
//         Below that the result is raised by one unit, which covers the error of rounding to nearest.
//   udiv  fma(q, b, -a) is the exact residual q b - a of q = fl(a / b) (no underflow at these sizes).
// A positive error means the rounded result is below the exact one; nextafter then steps up.
// In the normal range these are the IEEE upward-rounded results, so the output should equal the
// FE_UPWARD run of annealed.c bit for bit; certify.py tests that.
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define D 128
#define W 31
#define NEX 8
#define NTH 32
#define IDX(y, s, a, t) ((((size_t)(y) * 32 + (s)) * 32 + (a)) * 16 + (t))
#define NST ((size_t)32 * 32 * 32 * 16)

static inline double uadd(double a, double b) {
  double s = a + b, bb = s - a, err = (a - (s - bb)) + (b - bb);
  return err > 0 ? nextafter(s, INFINITY) : s;
}
static inline double umul(double a, double b) {
  if (a == 0 || b == 0) return 0;
  double p = a * b;
  if (p < 0x1p-960) return nextafter(p, INFINITY);
  return fma(a, b, -p) > 0 ? nextafter(p, INFINITY) : p;
}
static inline double udiv(double a, double b) {
  double q = a / b;
  if (q < 0x1p-960) { fprintf(stderr, "udiv underflow\n"); exit(5); }
  return fma(q, b, -a) < 0 ? nextafter(q, INFINITY) : q;
}

typedef struct { double *v; int lo, hi; } law;

static law lnew(int lo, int hi) { law a = {calloc((size_t)(hi - lo + 1), sizeof(double)), lo, hi}; return a; }
static void lfree(law *a) { free(a->v); a->v = 0; }
static law lunit(void) { law a = lnew(0, 0); a.v[0] = 1; return a; }
static law lconv(const law *a, const law *b) {
  law o = lnew(a->lo + b->lo, a->hi + b->hi);
  int nb = b->hi - b->lo + 1;
  for (int i = 0; i <= a->hi - a->lo; i++) {
    double x = a->v[i];
    if (x == 0) continue;
    double *p = o.v + i;
    for (int j = 0; j < nb; j++) p[j] = uadd(p[j], umul(x, b->v[j]));
  }
  return o;
}
static law lsym(const law *a) {
  int m = -a->lo > a->hi ? -a->lo : a->hi;
  law o = lnew(-m, m);
  for (int y = a->lo; y <= a->hi; y++) {
    double h = umul(a->v[y - a->lo], 0.5);
    o.v[y + m] = uadd(o.v[y + m], h);
    o.v[-y + m] = uadd(o.v[-y + m], h);
  }
  return o;
}
static law lneg(const law *a) {
  law o = lnew(-a->hi, a->lo * -1);
  for (int y = a->lo; y <= a->hi; y++) o.v[-y - o.lo] = a->v[y - a->lo];
  return o;
}
static law ldouble(const law *a) {
  law o = lnew(2 * a->lo, 2 * a->hi);
  for (int y = a->lo; y <= a->hi; y++) o.v[2 * y - o.lo] = a->v[y - a->lo];
  return o;
}
static void laxpy(law *acc, const law *b, double c) {
  for (int y = b->lo; y <= b->hi; y++) acc->v[y - acc->lo] = uadd(acc->v[y - acc->lo], umul(c, b->v[y - b->lo]));
}
static double lmass(const law *a) { double s = 0; for (int i = 0; i <= a->hi - a->lo; i++) s = uadd(s, a->v[i]); return s; }

static int ncyl, cyl_a[40], cyl_k[40], cyl_nf[40], cyl_f[40][32];
static double cyl_w[40], cyl_ic[40], dens7;
static char law_name[32][16];
static law laws[32];
static int nlaws;
static int nh3, nh5;
static double h3[64], h3em[64], h3ep[64], psi3[64], bin3[64][D], h5[128], h5em[128], h5ep[128];

static double rd(FILE *f) {
  char b[64];
  if (fscanf(f, "%63s", b) != 1) exit(3);
  if (strncmp(b, "0x", 2)) { fprintf(stderr, "not a hex float: %s\n", b); exit(3); }
  return strtod(b, 0);
}

static void load(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(1); }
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
      int lo, hi;
      if (fscanf(f, "%15s %d %d", law_name[nlaws], &lo, &hi) != 3) exit(2);
      laws[nlaws] = lnew(lo, hi);
      for (int y = lo; y <= hi; y++) laws[nlaws].v[y - lo] = rd(f);
      nlaws++;
    } else if (!strcmp(key, "dens7")) {
      dens7 = rd(f);
    } else if (!strcmp(key, "h3")) {
      if (fscanf(f, "%d", &nh3) != 1) exit(2);
      for (int i = 0; i < nh3; i++) {
        h3[i] = rd(f); h3em[i] = rd(f); h3ep[i] = rd(f); psi3[i] = rd(f);
        for (int k = 0; k < D; k++) bin3[i][k] = rd(f);
      }
    } else if (!strcmp(key, "h5")) {
      if (fscanf(f, "%d", &nh5) != 1) exit(2);
      for (int i = 0; i < nh5; i++) { h5[i] = rd(f); h5em[i] = rd(f); h5ep[i] = rd(f); }
    } else { fprintf(stderr, "bad key %s\n", key); exit(2); }
  }
  fclose(f);
}

static const law *getlaw(const char *name) {
  for (int i = 0; i < nlaws; i++) if (!strcmp(law_name[i], name)) return &laws[i];
  fprintf(stderr, "no law %s\n", name); exit(2);
}

static int nunits, unit_x1[D], unit_x2[D];

static void build_units(void) {
  nunits = 0;
  for (int x = 0; x < D; x++) if (x < 16 || (x >= 64 && x < 80)) { unit_x1[nunits] = x; unit_x2[nunits++] = -1; }
  for (int x = 16; x < 64; x++) {
    int p = x < 32 ? x + 96 : (x < 48 ? x + 64 : x + 32);
    unit_x1[nunits] = x; unit_x2[nunits++] = p;
  }
}

static int status(int c, int i) {
  if (c < 0) return 1;
  for (int t = 0; t < cyl_nf[c]; t++) if (cyl_f[c][t] == i) return 2;
  return i < cyl_a[c] ? 1 : 0;
}

static void count_dp(int k, int c, double w, double *cur, double *nxt, double *P) {
  int kk = c < 0 ? W : cyl_k[c];
  memset(cur, 0, NST * sizeof(double));
  cur[IDX(0, 0, 0, 0)] = 1;
  int my = 0, ms = 0, ma = 0, mt = 0;
  for (int u = 0; u < nunits; u++) {
    int x1 = unit_x1[u], x2 = unit_x2[u];
    int s1 = status(c, ((k - x1) % D + D) % D), s2 = x2 < 0 ? 0 : status(c, ((k - x2) % D + D) % D);
    if (s1 == 0 && s2 == 0) continue;
    int nopt = 0, ody[4], ods[4], oda[4], odt[4];
    for (int h1 = 0; h1 <= 1; h1++) for (int h2 = 0; h2 <= (x2 < 0 ? 0 : 1); h2++) {
      if ((s1 == 2 && !h1) || (s1 == 0 && h1)) continue;
      if (x2 >= 0 && ((s2 == 2 && !h2) || (s2 == 0 && h2))) continue;
      ody[nopt] = (s1 == 1 && h1) + (s2 == 1 && h2);
      ods[nopt] = x2 < 0 && h1;
      oda[nopt] = x2 >= 0 && h1 && !h2;
      odt[nopt] = x2 >= 0 && h1 && h2;
      nopt++;
    }
    memset(nxt, 0, NST * sizeof(double));
    for (int y = 0; y <= my; y++) for (int s = 0; s <= ms; s++) for (int a = 0; a <= ma; a++) for (int t = 0; t <= mt; t++) {
      double v = cur[IDX(y, s, a, t)];
      if (v == 0) continue;
      for (int o = 0; o < nopt; o++) {
        int y2 = y + ody[o];
        if (y2 > kk) continue;
        size_t at = IDX(y2, s + ods[o], a + oda[o], t + odt[o]);
        nxt[at] = uadd(nxt[at], v);
      }
    }
    int dy = 0, ds = 0, da = 0, dt = 0;
    for (int o = 0; o < nopt; o++) {
      if (ody[o] > dy) dy = ody[o];
      if (ods[o] > ds) ds = ods[o];
      if (oda[o] > da) da = oda[o];
      if (odt[o] > dt) dt = odt[o];
    }
    my = my + dy > kk ? kk : my + dy;
    ms = ms + ds > 31 ? 31 : ms + ds; ma = ma + da > 31 ? 31 : ma + da; mt = mt + dt > 15 ? 15 : mt + dt;
    double *tmp = cur; cur = nxt; nxt = tmp;
  }
  for (int s = 0; s <= 31; s++) for (int a = 0; a <= 31; a++) for (int t = 0; t <= 15; t++) {
    double v = cur[IDX(kk, s, a, t)];
    if (v == 0) continue;
    if (31 - s - a - 2 * t < 0) { fprintf(stderr, "count identity broken\n"); exit(4); }
    size_t at = ((size_t)s * 32 + a) * 16 + t;
    P[at] = uadd(P[at], umul(v, w));
  }
}

static int ntup, tup_s[4096], tup_a[4096], tup_b[4096], tup_t[4096];
static void build_tuples(void) {
  ntup = 0;
  for (int t = 0; t <= 15; t++) for (int b = 0; b + 2 * t <= 31; b++) for (int a = 0; a + b + 2 * t <= 31; a++) {
    tup_t[ntup] = t; tup_b[ntup] = b; tup_a[ntup] = a; tup_s[ntup] = 31 - a - b - 2 * t; ntup++;
  }
}

static void row_laws(const law *d, double **P, int nk, law *out) {
  law ab = lconv(d, d), nd = lneg(d), ba = lconv(d, &nd), dd = ldouble(d);
  law ker[4] = {lsym(d), lsym(&ab), lsym(&ba), lsym(&dd)};
  law pw[4][32];
  for (int q = 0; q < 4; q++) {
    pw[q][0] = lunit();
    for (int j = 1; j < 32; j++) pw[q][j] = lconv(&pw[q][j - 1], &ker[q]);
  }
  int span = 31 * (ker[1].hi > ker[3].hi ? ker[1].hi : ker[3].hi);
  for (int k = 0; k < nk; k++) out[k] = lnew(-span, span);
  for (int i = 0; i < ntup; i++) {
    int s = tup_s[i], a = tup_a[i], b = tup_b[i], t = tup_t[i];
    size_t pi = ((size_t)s * 32 + a) * 16 + t;
    int any = 0;
    for (int k = 0; k < nk; k++) any |= P[k][pi] != 0;
    if (!any) continue;
    law x1 = lconv(&pw[3][t], &pw[2][b]), x2 = lconv(&x1, &pw[1][a]), K = lconv(&x2, &pw[0][s]);
    for (int k = 0; k < nk; k++) if (P[k][pi] != 0) laxpy(&out[k], &K, P[k][pi]);
    lfree(&x1); lfree(&x2); lfree(&K);
  }
  for (int q = 0; q < 4; q++) { lfree(&ker[q]); for (int j = 0; j < 32; j++) lfree(&pw[q][j]); }
  lfree(&ab); lfree(&nd); lfree(&ba); lfree(&dd);
}

typedef struct { double *up, *dn; int lo, hi; double tot; } tails;
static tails mktails(const law *x) {
  int n = x->hi - x->lo + 1;
  tails T = {malloc(n * sizeof(double)), malloc(n * sizeof(double)), x->lo, x->hi, 0};
  double acc = 0;
  for (int i = n - 1; i >= 0; i--) { acc = uadd(acc, x->v[i]); T.up[i] = acc; }
  T.tot = acc;
  acc = 0;
  for (int i = 0; i < n; i++) { acc = uadd(acc, x->v[i]); T.dn[i] = acc; }
  if (acc > T.tot) T.tot = acc;
  return T;
}
static double tup(const tails *T, int z) { return z > T->hi ? 0 : (z <= T->lo ? T->tot : T->up[z - T->lo]); }
static double tdn(const tails *T, int z) { return z < T->lo ? 0 : (z >= T->hi ? T->tot : T->dn[z - T->lo]); }

static void hazard(const tails *T, int x, int xl, double em, double ep, double *cp, double *cm) {
  double best = 0, e = 1;
  int y0 = x - T->hi, y1 = x - T->lo;
  if (y0 >= 0) for (int y = 0; y < y0; y++) e = umul(e, em); else for (int y = 0; y > y0; y--) e = umul(e, ep);
  for (int y = y0; y <= y1; y++) { double v = umul(tup(T, x - y), e); if (v > best) best = v; e = umul(e, em); }
  *cp = best;
  best = 0;
  y0 = T->lo + xl; y1 = T->hi + xl;
  e = 1;
  if (y0 >= 0) for (int y = 0; y < y0; y++) e = umul(e, em); else for (int y = 0; y > y0; y--) e = umul(e, ep);
  for (int y = y0; y <= y1; y++) { double v = umul(tdn(T, -xl + y), e); if (v > best) best = v; e = umul(e, em); }
  *cm = best;
}

static double *P3[D];
static law row3[9][D];
static const char *names3[9] = {"U16", "F16_0", "F16_1", "F16_2", "F16_3", "F16_4", "F16_5", "F16_6", "F16_7"};

typedef struct { int k0, k1; } span_job;
static void *dp_worker(void *arg) {
  span_job *J = arg;
  double *cur = malloc(NST * sizeof(double)), *nxt = malloc(NST * sizeof(double));
  for (int k = J->k0; k < J->k1; k++) {
    P3[k] = calloc((size_t)32 * 32 * 16, sizeof(double));
    for (int c = 0; c < NEX; c++) count_dp(k, c, umul(cyl_w[c], cyl_ic[c]), cur, nxt, P3[k]);
  }
  free(cur); free(nxt);
  return 0;
}
static void *law_worker(void *arg) {
  int q = *(int *)arg;
  row_laws(getlaw(names3[q]), P3, D, row3[q]);
  return 0;
}

static double res3[D][8][3], ref3[D][8][3];
static int besth3[D][8][3];
static void *x_worker(void *arg) {
  span_job *J = arg;
  const law *u3 = getlaw("U3");
  for (int k = J->k0; k < J->k1; k++) {
    law a2 = lconv(&row3[0][k], &row3[0][k]), a4 = lconv(&a2, &a2);
    for (int d = 0; d < 8; d++) {
      law *f = &row3[1 + d][k];
      law f2 = lconv(f, f), f4 = lconv(&f2, &f2), f5 = lconv(&f4, f), f6 = lconv(&f5, f);
      law x5 = lconv(&a4, &f5), x6 = lconv(&a4, &f6), xu5 = lconv(&x5, u3), xu6 = lconv(&x6, u3);
      tails t5 = mktails(&xu5), t6 = mktails(&xu6);
      for (int cls = 0; cls < 3; cls++) {
        tails *T = cls == 0 ? &t6 : &t5;
        double best = 1e300;
        int bi = -1;
        for (int i = 0; i < nh3; i++) {
          double cp, cm;
          hazard(T, 496, 529, h3em[i], h3ep[i], &cp, &cm);
          double v = umul(umul(uadd(cp, cm), psi3[i]), cls == 1 ? bin3[i][k] : 1.0);
          if (v < best) { best = v; bi = i; }
        }
        res3[k][d][cls] = best;
        besth3[k][d][cls] = bi;
        ref3[k][d][cls] = uadd(tup(T, 496), tdn(T, -529));
      }
      free(t5.up); free(t5.dn); free(t6.up); free(t6.dn);
      lfree(&f2); lfree(&f4); lfree(&f5); lfree(&f6); lfree(&x5); lfree(&x6); lfree(&xu5); lfree(&xu6);
    }
    lfree(&a2); lfree(&a4);
  }
  return 0;
}

static void run_l3(void) {
  pthread_t th[NTH];
  span_job J[NTH];
  int per = (D + NTH - 1) / NTH;
  for (int t = 0; t < NTH; t++) { J[t].k0 = t * per < D ? t * per : D; J[t].k1 = (t + 1) * per < D ? (t + 1) * per : D; pthread_create(&th[t], 0, dp_worker, &J[t]); }
  for (int t = 0; t < NTH; t++) pthread_join(th[t], 0);
  double rest = 0;
  for (int c = NEX; c < ncyl; c++) rest = uadd(rest, cyl_w[c]);
  int q[9];
  for (int i = 0; i < 9; i++) { q[i] = i; pthread_create(&th[i], 0, law_worker, &q[i]); }
  for (int i = 0; i < 9; i++) pthread_join(th[i], 0);
  for (int i = 0; i < 9; i++) {
    double lo = 1e9, hi = 0;
    for (int k = 0; k < D; k++) {
      double m = lmass(&row3[i][k]);
      if (m < lo) lo = m;
      if (m > hi) hi = m;
    }
    printf("row law %-6s mass in [%a, %a]\n", names3[i], lo, hi);
  }
  for (int t = 0; t < NTH; t++) pthread_create(&th[t], 0, x_worker, &J[t]);
  for (int t = 0; t < NTH; t++) pthread_join(th[t], 0);
  static const int npos[3] = {10, 24, 30};
  double tot = 0, ref = 0, cls_tot[3] = {0, 0, 0};
  int hist[64] = {0};
  for (int k = 0; k < D; k++) for (int d = 0; d < 8; d++) for (int c = 0; c < 3; c++) {
    tot = uadd(tot, umul(npos[c], res3[k][d][c])); cls_tot[c] = uadd(cls_tot[c], umul(npos[c], res3[k][d][c]));
    ref = uadd(ref, umul(npos[c], ref3[k][d][c])); hist[besth3[k][d][c]]++;
  }
  double charge = umul(12, rest);
  printf("CLASS %a %a %a\n", cls_tot[0], cls_tot[1], cls_tot[2]);
  printf("CHARGE %a\n", charge);
  printf("chosen h (grid index, exact value x count):");
  for (int i = 0; i < nh3; i++) if (hist[i]) printf(" [%d] %a x%d", i, h3[i], hist[i]);
  printf("\n");
  printf("REF %a\n", ref);
  printf("PI3 %a\n", uadd(tot, charge));
}

static void run_l5(void) {
  double *P = calloc((size_t)32 * 32 * 16, sizeof(double)), *cur = malloc(NST * sizeof(double)), *nxt = malloc(NST * sizeof(double));
  count_dp(0, -1, 1.0, cur, nxt, P);
  double C = 1;
  for (int i = 0; i < W; i++) C = udiv(umul(C, (double)(W - i)), (double)(D - i));
  for (size_t i = 0; i < (size_t)32 * 32 * 16; i++) P[i] = umul(P[i], C);
  double s = 0;
  for (size_t i = 0; i < (size_t)32 * 32 * 16; i++) s = uadd(s, P[i]);
  printf("shell count law: total mass %a\n", s);
  const char *nm[7] = {"U64", "F64_0", "F64_1", "F64_2", "F64_3", "F64_4", "F64_5"};
  law r[7];
  for (int i = 0; i < 7; i++) {
    row_laws(getlaw(nm[i]), &P, 1, &r[i]);
    printf("row law %-6s mass %a\n", nm[i], lmass(&r[i]));
  }
  const law *u5 = getlaw("U64");
  law a2 = lconv(&r[0], &r[0]), a4 = lconv(&a2, &a2), e1 = lconv(&a4, &r[1]), e2 = lconv(&e1, &r[3]), e3 = lconv(&e2, &r[5]), eu = lconv(&e3, u5);
  tails te = mktails(&eu);
  double pe = uadd(tup(&te, 2016), tdn(&te, -2081));
  printf("PE %a\n", pe);
  law o1 = lconv(&r[2], &r[4]), o2 = lconv(&o1, &r[6]), ou = lconv(&o2, u5);
  tails to = mktails(&ou);
  printf("ODDREF %a\n", uadd(tup(&to, 2016), tdn(&to, -2081)));
  for (int i = 0; i < nh5; i++) {
    double cp, cm;
    hazard(&to, 2016, 2081, h5em[i], h5ep[i], &cp, &cm);
    printf("K %a %a\n", h5[i], uadd(cp, cm));
  }
  printf("EVEN %a\n", umul(umul(umul(pe, dens7), 64), 128));
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: cert_upward l3|l5 params.txt\n"); return 1; }
  load(argv[2]);
  build_units();
  build_tuples();
  if (nunits != 80) { fprintf(stderr, "units %d\n", nunits); return 1; }
  if (!strcmp(argv[1], "l3")) run_l3(); else run_l5();
  return 0;
}
