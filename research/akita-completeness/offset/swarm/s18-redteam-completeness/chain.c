// Red-team simulator of one root phase of F' at C1, stages L2..T at full size.
// Sampled values only; never a proof step. Written from completeness-final.md Sections 2.3-2.5 and
// premise L (L1, L2, L4, L5, L7-L11), independent of referee-v2-b/sim.py's chain logic.
//
// Build: cc -O3 -march=native -o chain chain.c -lpthread -lm
// Modes:
//   chain  INPUT NCHAINS SEED THREADS [STOP3] full chain from S_2 (one attempt at L2, L3; up to 4096 at L4, L5, T)
//   s4     KIND  NATT    SEED THREADS         L4 attempts on a fixed adversarial legal S_4
//   sT     KIND  NATT    SEED THREADS         T attempts on a fixed adversarial legal S_T
//   q3     S3PHYS.bin NATT SEED THREADS       L3 attempts on a fixed S_3 (packed cells, exact.c format)
//   dump3  INPUT SEED OUT.bin                 one sampled S_3 (packed cells) for range/exact.c
//   pi                                        colex inclusion probabilities, exact and sampled
// One sample of `chain` is one candidate chain from a fixed S_2: fresh L2 masks and offsets, fresh
// field and binary cells, fresh masks and offsets at every later attempt.
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define D 128
#define W 31
#define QMOD 4294967197u
#define CAP4 776026197LL
#define CAP5 1603011704LL
#define CAPT 1135350370LL
#define E4STAR 24558997.5
#define E5STAR 45049062.5
#define XT 36098785.0
#define NST 2

typedef unsigned __int128 u128;
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rnext(rng_t *r) {
  uint64_t *s = r->s, res = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
  return res;
}
static void rseed(rng_t *r, uint64_t seed) {
  for (int i = 0; i < 4; i++) {
    uint64_t z = (seed += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    r->s[i] = z ^ (z >> 31);
  }
}
static inline uint32_t rbelow(rng_t *r, uint32_t n) {
  uint64_t m = (uint64_t)(uint32_t)(rnext(r) >> 32) * n;
  uint32_t l = (uint32_t)m;
  if (l < n) { uint32_t t = (0u - n) % n; while (l < t) { m = (uint64_t)(uint32_t)(rnext(r) >> 32) * n; l = (uint32_t)m; } }
  return (uint32_t)(m >> 32);
}

typedef struct { uint8_t idx[W]; int8_t sgn[W]; } mask_t;
static u128 CB[D + 1][W + 2];
static double CS[256], SN[256];

static void init_tables(void) {
  for (int n = 0; n <= D; n++) for (int k = 0; k <= W + 1; k++)
    CB[n][k] = k == 0 ? 1 : (n == 0 ? 0 : CB[n - 1][k - 1] + CB[n - 1][k]);
  for (int i = 0; i < 256; i++) { CS[i] = cos(M_PI * i / 128.0); SN[i] = sin(M_PI * i / 128.0); }
}

// Colex law of the first 2^98 ranks of the 31-subsets of [0,128), fair independent signs (L11).
static void colex_mask(rng_t *r, mask_t *m) {
  u128 rank = ((u128)(rnext(r) >> 30) << 64) | rnext(r);  // 34 + 64 = 98 uniform bits
  int top = D;
  for (int k = W; k >= 1; k--) {
    int lo = k - 1, hi = top - 1;
    while (lo < hi) { int mid = (lo + hi + 1) / 2; if (CB[mid][k] <= rank) lo = mid; else hi = mid - 1; }
    rank -= CB[lo][k];
    m->idx[k - 1] = (uint8_t)lo;
    top = lo;
  }
  uint64_t bits = rnext(r);
  for (int t = 0; t < W; t++) m->sgn[t] = (bits >> t) & 1 ? 1 : -1;
}

// Uniform signed 31-subset accepted iff max over the odd 256th roots of |c_hat| <= 13 (L11, L4..T).
typedef struct { uint64_t drawn, acc; uint8_t perm[D]; } filt_t;
static void filt_init(filt_t *f) { f->drawn = f->acc = 0; for (int i = 0; i < D; i++) f->perm[i] = (uint8_t)i; }
static void filt_mask(rng_t *r, filt_t *f, mask_t *m) {
  for (;;) {
    for (int t = 0; t < W; t++) {
      int j = t + (int)rbelow(r, D - t);
      uint8_t tmp = f->perm[t]; f->perm[t] = f->perm[j]; f->perm[j] = tmp;
      m->idx[t] = f->perm[t];
    }
    uint64_t bits = rnext(r);
    for (int t = 0; t < W; t++) m->sgn[t] = (bits >> t) & 1 ? 1 : -1;
    f->drawn++;
    int ok = 1;
    for (int k = 0; k < 64 && ok; k++) {
      double re = 0, im = 0;
      int mm = 2 * k + 1;
      for (int t = 0; t < W; t++) { int a = (mm * m->idx[t]) & 255; re += m->sgn[t] * CS[a]; im += m->sgn[t] * SN[a]; }
      if (re * re + im * im > 169.0) ok = 0;
    }
    if (ok) { f->acc++; return; }
  }
}

// L2: pack_tensor_base_lift_i8_digits, width 4.
static void pack(const int8_t *lg, int16_t *ph) {
  memset(ph, 0, D * sizeof(int16_t));
  for (int idx = 0; idx < 32; idx++) {
    const int8_t *c = lg + 4 * idx;
    if (idx < 16) {
      int s = idx;
      ph[s] += c[0];
      for (int j = 1; j < 4; j++) { ph[s + 16 * j] += c[j]; ph[s + D - 16 * j] -= c[j]; }
    } else {
      int s = idx - 16 + 64;
      ph[s] += c[0];
      for (int j = 1; j < 4; j++) { ph[s + 16 * j] += c[j]; ph[s - 16 * j] += c[j]; }
    }
  }
}
static double energy16(const int16_t *ph, size_t n) { double e = 0; for (size_t i = 0; i < n; i++) e += (double)ph[i] * ph[i]; return e; }

// L1: z[p] = sum_r c_r * S[r*P + p] in Z[X]/(X^128 + 1).
static void fold(const int16_t *phys, int rows, int P, const mask_t *m, int32_t *z) {
  memset(z, 0, (size_t)P * D * sizeof(int32_t));
  for (int r = 0; r < rows; r++)
    for (int p = 0; p < P; p++) {
      const int16_t *src = phys + ((size_t)r * P + p) * D;
      int32_t *dst = z + (size_t)p * D;
      for (int t = 0; t < W; t++) {
        int j = m[r].idx[t];
        if (m[r].sgn[t] > 0) {
          for (int i = j; i < D; i++) dst[i] += src[i - j];
          for (int i = 0; i < j; i++) dst[i] -= src[i - j + D];
        } else {
          for (int i = j; i < D; i++) dst[i] -= src[i - j];
          for (int i = 0; i < j; i++) dst[i] += src[i - j + D];
        }
      }
    }
}

static void field_range(int b, int depth, int64_t *lo, int64_t *hi) {
  int64_t pw = 1; for (int i = 0; i < depth; i++) pw *= b;
  int64_t reach = (b / 2 - 1) * (pw - 1) / (b - 1), halfq = (QMOD - 1) / 2;
  *lo = -halfq; *hi = halfq;
  if (*hi > reach) { *hi = reach; *lo = reach - (int64_t)QMOD + 1; }
}
// nel field ring elements, depth balanced base-b digits each; digit d of element f at cells[f*depth + d] (L5, L6).
static void field_cells(rng_t *r, int nel, int b, int depth, int8_t *cells) {
  int64_t lo, hi; field_range(b, depth, &lo, &hi);
  int h = b / 2;
  for (int f = 0; f < nel; f++)
    for (int k = 0; k < D; k++) {
      uint32_t u; do u = (uint32_t)(rnext(r) >> 32); while (u >= QMOD);
      int64_t x = lo + u;
      for (int d = 0; d < depth - 1; d++) {
        int64_t dg = ((x + h) % b + b) % b - h;
        cells[((size_t)(f * depth + d)) * D + k] = (int8_t)dg;
        x = (x - dg) / b;
      }
      cells[((size_t)(f * depth + depth - 1)) * D + k] = (int8_t)x;
    }
}
static void binary_cells(rng_t *r, int ncell, int8_t *cells) {
  for (int c = 0; c < ncell; c++) for (int k = 0; k < D; k += 64) {
    uint64_t bits = rnext(r);
    for (int i = 0; i < 64; i++) cells[(size_t)c * D + k + i] = (int8_t)(-(int)((bits >> i) & 1));
  }
}
static inline int clamp8(int v) { return v < -128 ? -128 : (v > 127 ? 127 : v); }

// ---------------------------------------------------------------- inputs
static int8_t *S2;      // logical cells, [ncell2][128]
static int16_t *PH2;    // packed
static int posconst;    // 1: all 1024 positions of a row hold the same cell; S2 has 30 cells
static void make_input(const char *spec, uint64_t seed) {
  rng_t r; rseed(&r, seed ^ 0xabcdef12345ULL);
  size_t n = 30 * 1024;
  posconst = 0;
  int8_t *full = calloc(n * D, 1);
  int8_t cell[30][D]; memset(cell, 0, sizeof cell);
  int have_cell = 0;
  if (!strncmp(spec, "const:", 6)) { int v = atoi(spec + 6); memset(cell, v, sizeof cell); have_cell = 1; }
  else if (!strcmp(spec, "zero")) { have_cell = 1; }
  else if (!strcmp(spec, "alt")) { for (int q = 0; q < 30; q++) for (int i = 0; i < D; i++) cell[q][i] = i % 2 ? 7 : -8; have_cell = 1; }
  else if (!strcmp(spec, "w1only")) { for (int q = 0; q < 30; q++) for (int i = 0; i < D; i++) cell[q][i] = i % 4 ? 0 : -8; have_cell = 1; }
  else if (!strcmp(spec, "w2only")) { for (int q = 0; q < 30; q++) for (int i = 0; i < D; i++) cell[q][i] = i % 4 ? -8 : 0; have_cell = 1; }
  else if (!strcmp(spec, "posrand")) { for (int q = 0; q < 30; q++) for (int i = 0; i < D; i++) cell[q][i] = rnext(&r) >> 63 ? 7 : -8; have_cell = 1; }
  else if (!strncmp(spec, "rows:", 5)) { int k = atoi(spec + 5); for (int q = 0; q < k; q++) memset(cell[q], -8, D); have_cell = 1; }
  else if (!strncmp(spec, "cell:", 5)) {  // 128 int8 (one cell for all rows) or 30*128 int8
    FILE *f = fopen(spec + 5, "rb"); if (!f) { perror(spec); exit(1); }
    size_t got = fread(cell, 1, sizeof cell, f); fclose(f);
    if (got == D) for (int q = 1; q < 30; q++) memcpy(cell[q], cell[0], D);
    else if (got != sizeof cell) { fprintf(stderr, "bad cell file\n"); exit(1); }
    have_cell = 1;
  }
  else if (!strcmp(spec, "uniform")) { for (size_t i = 0; i < n * D; i++) full[i] = (int8_t)((int)rbelow(&r, 16) - 8); }
  else if (!strcmp(spec, "pm")) { for (size_t i = 0; i < n * D; i++) full[i] = rnext(&r) >> 63 ? 7 : -8; }
  else if (!strcmp(spec, "mult_half")) { for (size_t i = 0; i < n * D; i++) full[i] = rnext(&r) >> 63 ? 0 : -8; }
  else if (!strcmp(spec, "sparse")) { memset(full, -8, D); }
  else if (!strcmp(spec, "lat16")) {  // packed values in 16Z: singles 0, each pair both -8 or both 0
    for (size_t c = 0; c < n; c++) for (int idx = 0; idx < 16; idx++) for (int j = 1; j < 4; j++) {
      int v = rnext(&r) >> 63 ? -8 : 0;
      // partner of (idx, j) is (idx' = 16 + s', j') with s' + 64 - 16 j' = idx + 16 j
      full[c * D + 4 * idx + j] = (int8_t)v;
      int jp = 4 - j;  // idx + 16j = (idxp-16+64) - 16*jp  ->  idxp - 16 = idx, jp = 4 - j... checked by pack below
      full[c * D + 4 * (16 + idx) + jp] = (int8_t)v;
    }
  }
  else if (!strcmp(spec, "posvar8")) {  // every digit -8 except a random 1/16 set to 7: near-maximal energy, positions differ
    for (size_t i = 0; i < n * D; i++) full[i] = (rnext(&r) >> 60) == 0 ? 7 : -8;
  }
  else if (!strncmp(spec, "dump:", 5)) {
    FILE *f = fopen(spec + 5, "rb"); if (!f) { perror(spec); exit(1); }
    size_t got = fread(full, 1, n * D, f); fclose(f);
    fprintf(stderr, "dump: %zu bytes (%zu cells)\n", got, got / D);
  }
  else { fprintf(stderr, "unknown input %s\n", spec); exit(1); }
  if (have_cell) {
    posconst = 1;
    S2 = malloc(30 * D); memcpy(S2, cell, 30 * D); free(full);
    PH2 = malloc(30 * D * sizeof(int16_t));
    for (int q = 0; q < 30; q++) pack(S2 + q * D, PH2 + q * D);
  } else {
    S2 = full;
    PH2 = malloc(n * D * sizeof(int16_t));
    for (size_t c = 0; c < n; c++) pack(S2 + c * D, PH2 + c * D);
  }
  size_t tot = (posconst ? 30 : n) * D;
  for (size_t i = 0; i < tot; i++) if (S2[i] < -8 || S2[i] > 7) { fprintf(stderr, "illegal S_2 digit\n"); exit(1); }
  double e = energy16(PH2, tot) * (posconst ? 1024 : 1);
  int mx = 0; for (size_t i = 0; i < tot; i++) { int a = abs(PH2[i]); if (a > mx) mx = a; }
  printf("input %s posconst %d E(S_2) %.0f max|packed| %d\n", spec, posconst, e, mx);
}

// ---------------------------------------------------------------- statistics
typedef struct {
  uint64_t n, fail2, fail3, ex4, ex5, exT, done;
  double c2sum, c3sum, c3sq; uint64_t c3max;
  uint64_t n4; double e4s, e4q, e4max; uint64_t e4gt;
  uint64_t a4n, a4cap, a4rng, a4adm, a4e5gt; double a4ratio; uint64_t used4max;
  uint64_t n5; double e5s, e5q, e5max; uint64_t e5gt;
  uint64_t a5n, a5cap, a5even, a5odd, a5adm; uint64_t used5max;
  uint64_t nT; double eTs, eTq, eTmax; uint64_t eTgt;
  uint64_t aTn, aTacc; uint64_t paymax; uint64_t usedTmax;
  double z2sq; uint64_t z2n; double h4s;
  uint64_t fdrawn, facc;
} stats_t;

typedef struct {
  rng_t r; filt_t f; stats_t st; uint64_t nchains; int stop3;
  int32_t *z2, *z3, *z4, *z5, *zT;
  int8_t *s3, *s4, *s5, *sT; int16_t *p3, *p4, *p5, *pT;
  const char *arg; uint64_t natt; int mode;
} ctx_t;

static void ctx_alloc(ctx_t *c) {
  c->z2 = malloc(1024 * D * 4); c->z3 = malloc(512 * D * 4); c->z4 = malloc(256 * D * 4); c->z5 = malloc(128 * D * 4); c->zT = malloc(128 * D * 4);
  c->s3 = calloc(6144 * D, 1); c->s4 = calloc(2048 * D, 1); c->s5 = calloc(896 * D, 1); c->sT = calloc(640 * D, 1);
  c->p3 = calloc(6144 * D, 2); c->p4 = calloc(2048 * D, 2); c->p5 = calloc(896 * D, 2); c->pT = calloc(640 * D, 2);
}

// L2 attempt; fills S_3 (logical and packed). Returns the number of out-of-range coordinates of y_2.
static int do_l2(ctx_t *c) {
  rng_t *r = &c->r;
  mask_t m[30];
  for (int q = 0; q < 30; q++) colex_mask(r, &m[q]);
  int P = posconst ? 1 : 1024;
  fold(PH2, 30, P, m, c->z2);
  int bad = 0; double zs = 0;
  for (int n = 0; n < 1024; n++) {
    const int32_t *z = c->z2 + (size_t)(posconst ? 0 : n) * D;
    int8_t *c0 = c->s3 + (size_t)(3 * n) * D, *c1 = c0 + D, *c2 = c1 + D;
    for (int k = 0; k < D; k += 8) {
      uint64_t bits = rnext(r);
      for (int i = 0; i < 8; i++) {
        int o = (int)((bits >> (8 * i)) & 255) - 136;
        int y = z[k + i] + o;
        if (y < -2184 || y > 1911) bad++;
        int l = ((y + 136 + (1 << 20)) & 255) - 136;
        int d0 = ((l + 8 + 256) & 15) - 8, d1 = (l - d0) / 16, t = (y - l) / 256;
        c0[k + i] = (int8_t)d0; c1[k + i] = (int8_t)d1; c2[k + i] = (int8_t)clamp8(t);
        zs += (double)z[k + i] * z[k + i];
      }
    }
  }
  c->st.z2sq += zs; c->st.z2n += 1024 * D;
  field_cells(r, 330, 16, 8, c->s3 + (size_t)3072 * D);
  binary_cells(r, 192, c->s3 + (size_t)5712 * D);
  for (int n = 0; n < 5904; n++) pack(c->s3 + (size_t)n * D, c->p3 + (size_t)n * D);
  return bad;
}

// L3 attempt on c->p3; fills the response cells of S_4. Returns the number of out-of-range coordinates.
static int do_l3(ctx_t *c, int fill) {
  rng_t *r = &c->r;
  mask_t m[12];
  for (int q = 0; q < 12; q++) colex_mask(r, &m[q]);
  fold(c->p3, 12, 512, m, c->z3);
  int bad = 0;
  for (int n = 0; n < 512; n++) {
    const int32_t *z = c->z3 + (size_t)n * D;
    int8_t *c0 = c->s4 + (size_t)(2 * n) * D, *c1 = c0 + D;
    for (int k = 0; k < D; k += 8) {
      uint64_t bits = rnext(r);
      for (int i = 0; i < 8; i++) {
        int o = (int)((bits >> (5 * i)) & 31) - 16;
        int y = z[k + i] + o;
        if (y < -528 || y > 495) bad++;
        if (fill) { int l = ((y + 16 + (1 << 20)) & 31) - 16; c0[k + i] = (int8_t)l; c1[k + i] = (int8_t)clamp8((y - l) / 32); }
      }
    }
  }
  return bad;
}

// One response attempt at base 64 (L4 or L5) from z (P positions): range count, digits into out cells 2n, 2n+1.
static void resp64(rng_t *r, const int32_t *zz, int P, int8_t *out, int *bad_even, int *bad_odd, double *nz) {
  int be = 0, bo = 0; double s = 0;
  for (int n = 0; n < P; n++) {
    const int32_t *z = zz + (size_t)n * D;
    int8_t *c0 = out + (size_t)(2 * n) * D, *c1 = c0 + D;
    int b = 0;
    for (int k = 0; k < D; k += 8) {
      uint64_t bits = rnext(r);
      for (int i = 0; i < 8; i++) {
        int o = (int)((bits >> (6 * i)) & 63) - 32;
        int y = z[k + i] + o;
        if (y < -2080 || y > 2015) b++;
        int l = ((y + 32 + (1 << 20)) & 63) - 32;
        c0[k + i] = (int8_t)l; c1[k + i] = (int8_t)clamp8((y - l) / 64);
        s += (double)z[k + i] * z[k + i];
      }
    }
    if (n & 1) bo += b; else be += b;
  }
  *bad_even = be; *bad_odd = bo; *nz = s;
}

static void one_chain(ctx_t *c) {
  rng_t *r = &c->r; stats_t *s = &c->st;
  s->n++;
  int bad2 = do_l2(c);
  s->c2sum += bad2;
  if (bad2) { s->fail2++; return; }
  int bad3 = do_l3(c, 1);
  s->c3sum += bad3; s->c3sq += (double)bad3 * bad3; if ((uint64_t)bad3 > s->c3max) s->c3max = bad3;
  if (bad3) { s->fail3++; return; }
  if (c->stop3) return;
  // S_4: response [0,1024) filled by do_l3; field [1024,1780); binary [1780,1972)
  field_cells(r, 108, 32, 7, c->s4 + (size_t)1024 * D);
  binary_cells(r, 192, c->s4 + (size_t)1780 * D);
  for (int n = 0; n < 1972; n++) pack(c->s4 + (size_t)n * D, c->p4 + (size_t)n * D);
  double e4 = energy16(c->p4, (size_t)1972 * D);
  double h4 = 0; for (int n = 1; n < 1024; n += 2) h4 += energy16(c->p4 + (size_t)n * D, D);
  s->h4s += h4;
  s->n4++; s->e4s += e4; s->e4q += e4 * e4; if (e4 > s->e4max) s->e4max = e4; if (e4 > E4STAR) s->e4gt++;
  // field cells of S_5 are fixed before the L4 attempts (Lemma 5.3')
  field_cells(r, 64, 64, 6, c->s5 + (size_t)512 * D);
  for (int n = 512; n < 896; n++) pack(c->s5 + (size_t)n * D, c->p5 + (size_t)n * D);
  double ef5 = energy16(c->p5 + (size_t)512 * D, (size_t)384 * D);
  int8_t *tmp = malloc(512 * D); int16_t *tp = malloc(512 * D * 2);
  int got = 0; double e5 = 0;
  mask_t m[8];
  for (int a = 0; a < 4096 && (!got || a < NST); a++) {
    for (int q = 0; q < 8; q++) filt_mask(r, &c->f, &m[q]);
    fold(c->p4, 8, 256, m, c->z4);
    int be, bo; double nz;
    resp64(r, c->z4, 256, tmp, &be, &bo, &nz);
    int cap_ok = nz <= (double)CAP4, rng_ok = be + bo == 0;
    double ea = 0;
    if (a < NST || (!got && cap_ok && rng_ok)) {
      for (int n = 0; n < 512; n++) pack(tmp + (size_t)n * D, tp + (size_t)n * D);
      ea = energy16(tp, (size_t)512 * D) + ef5;
    }
    if (a < NST) {
      s->a4n++; s->a4cap += !cap_ok; s->a4rng += !rng_ok; s->a4adm += cap_ok && rng_ok; s->a4ratio += nz / (31.0 * e4);
      s->a4e5gt += ea > E5STAR;
    }
    if (!got && cap_ok && rng_ok) {
      got = 1; e5 = ea;
      memcpy(c->s5, tmp, 512 * D); memcpy(c->p5, tp, 512 * D * 2);
      if ((uint64_t)(a + 1) > s->used4max) s->used4max = a + 1;
    }
  }
  free(tmp); free(tp);
  if (!got) { s->ex4++; return; }
  s->n5++; s->e5s += e5; s->e5q += e5 * e5; if (e5 > s->e5max) s->e5max = e5; if (e5 > E5STAR) s->e5gt++;
  // field cells of S_T fixed before the L5 attempts
  field_cells(r, 63, 64, 6, c->sT + (size_t)256 * D);
  for (int n = 256; n < 634; n++) pack(c->sT + (size_t)n * D, c->pT + (size_t)n * D);
  double efT = energy16(c->pT + (size_t)256 * D, (size_t)378 * D);
  int8_t tmp5[256 * D]; int16_t tp5[256 * D];
  got = 0; double eT = 0;
  for (int a = 0; a < 4096 && (!got || a < NST); a++) {
    for (int q = 0; q < 7; q++) filt_mask(r, &c->f, &m[q]);
    fold(c->p5, 7, 128, m, c->z5);
    int be, bo; double nz;
    resp64(r, c->z5, 128, tmp5, &be, &bo, &nz);
    int cap_ok = nz <= (double)CAP5, rng_ok = be + bo == 0;
    if (a < NST) { s->a5n++; s->a5cap += !cap_ok; s->a5even += be > 0; s->a5odd += bo > 0; s->a5adm += cap_ok && rng_ok; }
    if (!got && cap_ok && rng_ok) {
      got = 1;
      memcpy(c->sT, tmp5, 256 * D);
      for (int n = 0; n < 256; n++) pack(c->sT + (size_t)n * D, c->pT + (size_t)n * D);
      eT = energy16(c->pT, (size_t)256 * D) + efT;
      if ((uint64_t)(a + 1) > s->used5max) s->used5max = a + 1;
    }
  }
  if (!got) { s->ex5++; return; }
  s->nT++; s->eTs += eT; s->eTq += eT * eT; if (eT > s->eTmax) s->eTmax = eT; if (eT > XT) s->eTgt++;
  got = 0;
  for (int a = 0; a < 4096 && (!got || a < NST); a++) {
    for (int q = 0; q < 5; q++) filt_mask(r, &c->f, &m[q]);
    fold(c->pT, 5, 128, m, c->zT);
    double nz = 0; int fit = 1; uint64_t pay = 0;
    for (int i = 0; i < 128 * D; i++) {
      int v = c->zT[i], av = v < 0 ? -v : v;
      nz += (double)v * v; if (av >= 32768) fit = 0; pay += 9 + ((2 * (uint64_t)av) >> 8);
    }
    int acc = nz <= (double)CAPT && fit && pay <= 196608;
    if (a < NST) { s->aTn++; s->aTacc += acc; if (pay > s->paymax) s->paymax = pay; }
    if (!got && acc) { got = 1; if ((uint64_t)(a + 1) > s->usedTmax) s->usedTmax = a + 1; }
  }
  if (!got) { s->exT++; return; }
  s->done++;
}

// ---------------------------------------------------------------- adversarial fixed states
// Legal magnitudes: response and low field digits in [-b/2, b/2 - 1]; top field digit within the
// lift window (L6); binary cells in {-1, 0}; padding 0.
static int top_field_min(int b, int depth) { int64_t lo, hi; field_range(b, depth, &lo, &hi); int64_t pw = 1; for (int i = 1; i < depth; i++) pw *= b; return (int)-(((-lo) + pw / 2) / pw); }

// A legalized real tone at frequency index f (root exp(i pi (2f+1)/128)) in the packed domain, amplitude amp.
static void tone_cell(int f, double amp, double phase, int lim, int8_t *lg) {
  double ph[D];
  for (int k = 0; k < D; k++) ph[k] = amp * cos(M_PI * (2 * f + 1) * k / 128.0 + phase);
  // invert the packing: singles directly; pair (x, x') holds (a + b, b - a)
  int16_t test[D];
  for (int idx = 0; idx < 16; idx++) {
    int s = idx, sp = idx + 64;
    double v0 = ph[s], v1 = ph[sp];
    lg[4 * idx] = (int8_t)fmax(-lim, fmin(lim - 1, rint(v0)));
    lg[4 * (16 + idx)] = (int8_t)fmax(-lim, fmin(lim - 1, rint(v1)));
    for (int j = 1; j < 4; j++) {
      // (idx, j): +1 at s+16j, -1 at s+128-16j ; partner (16+idx, 4-j): +1 at sp+16(4-j) = s+128-16j, +1 at sp-16(4-j) = s+16j
      double sum = ph[s + 16 * j], dif = ph[s + D - 16 * j];
      double a = (sum - dif) / 2, b = (sum + dif) / 2;
      lg[4 * idx + j] = (int8_t)fmax(-lim, fmin(lim - 1, rint(a)));
      lg[4 * (16 + idx) + (4 - j)] = (int8_t)fmax(-lim, fmin(lim - 1, rint(b)));
    }
  }
  pack(lg, test);
}

// kind: "tone:F" every free cell one tone scaled to E*_4;  "pos:K" K positions with every free cell at -16;
//       "posd:K" same with pairs (-16, 15) (difference-heavy);  "flat" all free cells equal, scaled to E*_4.
static double build_s4(const char *kind, int8_t *s4, int16_t *p4, double target) {
  memset(s4, 0, (size_t)2048 * D);
  int tmin = top_field_min(32, 7);
  int K = 256, mode = 0, f = 0;
  if (!strncmp(kind, "pos:", 4)) { K = atoi(kind + 4); mode = 1; }
  else if (!strncmp(kind, "posd:", 5)) { K = atoi(kind + 5); mode = 2; }
  else if (!strncmp(kind, "tone:", 5)) { f = atoi(kind + 5); mode = 3; }
  else if (!strcmp(kind, "flat")) mode = 4;
  else { fprintf(stderr, "unknown S_4 kind\n"); exit(1); }
  double amp = 16;
  for (int iter = 0; iter < 60; iter++) {
    int8_t proto[D];
    if (mode == 1) memset(proto, -16, D);
    else if (mode == 2) for (int i = 0; i < D; i++) proto[i] = (i / 4 < 16) ? -16 : 15;
    else if (mode == 3) tone_cell(f, amp, 0.3, 16, proto);
    else memset(proto, (int)-rint(amp), D);
    memset(s4, 0, (size_t)2048 * D);
    for (int n = 0; n < 2048; n++) {
      int p = n % 256;
      if (p >= K) continue;
      int8_t *cl = s4 + (size_t)n * D;
      if (n < 1024) memcpy(cl, proto, D);
      else if (n < 1780) {
        if ((n - 1024) % 7 == 6) { for (int i = 0; i < D; i++) cl[i] = (int8_t)(proto[i] < tmin ? tmin : (proto[i] > -tmin ? -tmin : proto[i])); }
        else memcpy(cl, proto, D);
      } else if (n < 1972) { for (int i = 0; i < D; i++) cl[i] = proto[i] < 0 ? -1 : 0; }
    }
    for (int n = 0; n < 2048; n++) pack(s4 + (size_t)n * D, p4 + (size_t)n * D);
    double e = energy16(p4, (size_t)2048 * D);
    if (mode < 3 || e <= target) { if (mode >= 3 && iter == 0) { /* already below */ } return e; }
    amp *= sqrt(target / e) * 0.999;
  }
  return energy16(p4, (size_t)2048 * D);
}

static void *run(void *arg) {
  ctx_t *c = arg; stats_t *s = &c->st;
  if (c->mode == 0) { for (uint64_t i = 0; i < c->nchains; i++) one_chain(c); }
  else if (c->mode == 1) {  // L4 attempts on fixed S_4 in c->p4
    double e4 = energy16(c->p4, (size_t)2048 * D);
    int8_t *tmp = malloc(512 * D); mask_t m[8];
    for (uint64_t i = 0; i < c->natt; i++) {
      for (int q = 0; q < 8; q++) filt_mask(&c->r, &c->f, &m[q]);
      fold(c->p4, 8, 256, m, c->z4);
      int be, bo; double nz;
      resp64(&c->r, c->z4, 256, tmp, &be, &bo, &nz);
      int cap_ok = nz <= (double)CAP4, rng_ok = be + bo == 0;
      s->a4n++; s->a4cap += !cap_ok; s->a4rng += !rng_ok; s->a4adm += cap_ok && rng_ok; s->a4ratio += nz / (31.0 * e4);
      s->c3sum += be + bo;
    }
  } else if (c->mode == 2) {  // T attempts on fixed S_T in c->pT
    mask_t m[5];
    for (uint64_t i = 0; i < c->natt; i++) {
      for (int q = 0; q < 5; q++) filt_mask(&c->r, &c->f, &m[q]);
      fold(c->pT, 5, 128, m, c->zT);
      double nz = 0; int fit = 1; uint64_t pay = 0;
      for (int k = 0; k < 128 * D; k++) { int v = c->zT[k], av = v < 0 ? -v : v; nz += (double)v * v; if (av >= 32768) fit = 0; pay += 9 + ((2 * (uint64_t)av) >> 8); }
      s->aTn++; s->aTacc += nz <= (double)CAPT && fit && pay <= 196608; if (pay > s->paymax) s->paymax = pay;
      s->eTs += nz;
    }
  } else if (c->mode == 3) {  // L3 attempts on a fixed S_3
    for (uint64_t i = 0; i < c->natt; i++) { int b = do_l3(c, 0); s->n++; s->c3sum += b; s->c3sq += (double)b * b; s->fail3 += b > 0; }
  }
  s->fdrawn = c->f.drawn; s->facc = c->f.acc;
  return 0;
}

static void merge(stats_t *a, const stats_t *b) {
#define ADD(x) a->x += b->x
#define MAX(x) if (b->x > a->x) a->x = b->x
  ADD(n); ADD(fail2); ADD(fail3); ADD(ex4); ADD(ex5); ADD(exT); ADD(done); ADD(c2sum); ADD(c3sum); ADD(c3sq); MAX(c3max);
  ADD(n4); ADD(e4s); ADD(e4q); MAX(e4max); ADD(e4gt); ADD(a4n); ADD(a4cap); ADD(a4rng); ADD(a4adm); ADD(a4e5gt); ADD(a4ratio); MAX(used4max);
  ADD(n5); ADD(e5s); ADD(e5q); MAX(e5max); ADD(e5gt); ADD(a5n); ADD(a5cap); ADD(a5even); ADD(a5odd); ADD(a5adm); MAX(used5max);
  ADD(nT); ADD(eTs); ADD(eTq); MAX(eTmax); ADD(eTgt); ADD(aTn); ADD(aTacc); MAX(paymax); MAX(usedTmax); ADD(z2sq); ADD(z2n); ADD(h4s);
  ADD(fdrawn); ADD(facc);
}
static double sd(double s, double q, uint64_t n) { if (n < 2) return 0; double m = s / n; return sqrt(fmax(0, q / n - m * m)); }

int main(int argc, char **argv) {
  init_tables();
  if (argc >= 2 && !strcmp(argv[1], "pi")) {
    // exact colex inclusion probabilities by the cylinder recursion, against 4e6 sampled masks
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
    rng_t r; rseed(&r, 7); mask_t m; double cnt[D] = {0}; int N = 4000000;
    for (int i = 0; i < N; i++) { colex_mask(&r, &m); for (int t = 0; t < W; t++) cnt[m.idx[t]]++; }
    double maxz = 0, sum = 0;
    for (int k = 0; k < D; k++) { double p = (double)pi[k]; sum += p; double z = p > 0 && p < 1 ? fabs(cnt[k] / N - p) / sqrt(p * (1 - p) / N) : fabs(cnt[k] / N - p) * 1e9; if (z > maxz) maxz = z; }
    printf("colex pi: sum %.12f pi[0] %.9f pi[122] %.9f pi[126] %.9f pi[127] %.9f; max |z| sampled vs exact over 128 indices %.2f (n=%d)\n", sum, (double)pi[0], (double)pi[122], (double)pi[126], (double)pi[127], maxz, N);
    // packing algebra
    int ok = 1; double A[D];
    static int16_t col[D][D];
    for (int j = 0; j < D; j++) { int8_t e[D] = {0}; e[j] = 1; pack(e, col[j]); }
    for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) { int dot = 0; for (int k = 0; k < D; k++) dot += col[i][k] * col[j][k]; int want = i == j ? (i % 4 == 0 ? 1 : 2) : 0; if (dot != want) ok = 0; }
    int om[D]; for (int x = 0; x < D; x++) { om[x] = 0; for (int j = 0; j < D; j++) om[x] += col[j][x] * col[j][x]; }
    int amin = 1 << 30, amax = 0;
    for (int j = 0; j < D; j++) { A[j] = 0; for (int k = 0; k < D; k++) A[j] += (k % 4 == 0 ? 1 : 2) * om[((k - j) % D + D) % D]; if (A[j] < amin) amin = (int)A[j]; if (A[j] > amax) amax = (int)A[j]; }
    printf("packing: P^T P = diag(w) %s; A_j in [%d, %d]\n", ok ? "ok" : "FAIL", amin, amax);
    return 0;
  }
  if (argc < 6) { fprintf(stderr, "usage: see header\n"); return 1; }
  const char *mode = argv[1], *spec = argv[2];
  uint64_t n = strtoull(argv[3], 0, 10), seed = strtoull(argv[4], 0, 10);
  int nth = atoi(argv[5]);
  if (!strcmp(mode, "dump3")) {
    make_input(spec, 1);
    ctx_t c; memset(&c, 0, sizeof c); ctx_alloc(&c); rseed(&c.r, n * 1000003ULL + 99); filt_init(&c.f);
    do_l2(&c);
    FILE *f = fopen(argv[4], "wb");
    for (size_t i = 0; i < (size_t)6144 * D; i++) { int8_t v = (int8_t)c.p3[i]; fwrite(&v, 1, 1, f); }
    fclose(f);
    printf("dump3 seed %llu -> %s E(S_3) %.0f\n", (unsigned long long)n, argv[4], energy16(c.p3, (size_t)6144 * D));
    return 0;
  }
  if (!strcmp(mode, "dump4")) {  // rows 0..6, positions 0..127 of an adversarial S_4, packed, in range/exact.c's l5 format
    int8_t *s4 = calloc((size_t)2048 * D, 1); int16_t *p4 = calloc((size_t)2048 * D, 2);
    double e = build_s4(spec, s4, p4, E4STAR);
    FILE *f = fopen(argv[4], "wb");
    for (int r = 0; r < 7; r++) for (int p = 0; p < 128; p++) for (int i = 0; i < D; i++) { int8_t v = (int8_t)p4[((size_t)r * 256 + p) * D + i]; fwrite(&v, 1, 1, f); }
    fclose(f);
    printf("dump4 %s E(S_4) %.0f -> %s\n", spec, e, argv[4]);
    return 0;
  }
  int md = !strcmp(mode, "chain") ? 0 : !strcmp(mode, "s4") ? 1 : !strcmp(mode, "sT") ? 2 : !strcmp(mode, "q3") ? 3 : -1;
  if (md < 0) { fprintf(stderr, "unknown mode\n"); return 1; }
  ctx_t *cs = calloc(nth, sizeof(ctx_t)); pthread_t *th = calloc(nth, sizeof(pthread_t));
  if (md == 0) make_input(spec, 1);
  for (int t = 0; t < nth; t++) {
    ctx_alloc(&cs[t]); rseed(&cs[t].r, seed * 1000003ULL + t); filt_init(&cs[t].f);
    cs[t].mode = md; cs[t].nchains = n / nth + (t < (int)(n % nth)); cs[t].natt = cs[t].nchains; cs[t].stop3 = argc > 6 && atoi(argv[6]);
  }
  double e_state = 0;
  if (md == 1) { e_state = build_s4(spec, cs[0].s4, cs[0].p4, E4STAR); for (int t = 1; t < nth; t++) memcpy(cs[t].p4, cs[0].p4, (size_t)2048 * D * 2); }
  if (md == 2) {
    // S_T kinds: "tone:F" all 634 live cells one tone; "one:F" a single row; "flat"; scaled to x_T
    int8_t *sT = cs[0].sT; int16_t *pT = cs[0].pT;
    int tmin = top_field_min(64, 6); double amp = 32; int f = 0, one = 0, flat = 0;
    if (!strncmp(spec, "tone:", 5)) f = atoi(spec + 5); else if (!strncmp(spec, "one:", 4)) { f = atoi(spec + 4); one = 1; } else if (!strcmp(spec, "flat")) flat = 1; else return 1;
    for (int iter = 0; iter < 80; iter++) {
      int8_t proto[D];
      if (flat) memset(proto, (int)-rint(amp), D); else tone_cell(f, amp, 0.3, 32, proto);
      memset(sT, 0, (size_t)640 * D);
      for (int c = 0; c < 634; c++) {
        if (one && c / 128 != 0) continue;
        int8_t *cl = sT + (size_t)c * D;
        if (c >= 256 && (c - 256) % 6 == 5) { for (int i = 0; i < D; i++) cl[i] = (int8_t)(proto[i] < tmin ? tmin : (proto[i] > -tmin ? -tmin : proto[i])); }
        else memcpy(cl, proto, D);
      }
      for (int c = 0; c < 640; c++) pack(sT + (size_t)c * D, pT + (size_t)c * D);
      e_state = energy16(pT, (size_t)640 * D);
      if (e_state <= XT) break;
      amp *= sqrt(XT / e_state) * 0.999;
    }
    for (int t = 1; t < nth; t++) memcpy(cs[t].pT, pT, (size_t)640 * D * 2);
  }
  if (md == 3) {
    FILE *f = fopen(spec, "rb"); if (!f) { perror(spec); return 1; }
    int8_t *raw = malloc((size_t)6144 * D);
    if (fread(raw, 1, (size_t)6144 * D, f) != (size_t)6144 * D) return 1;
    fclose(f);
    for (int t = 0; t < nth; t++) for (size_t i = 0; i < (size_t)6144 * D; i++) cs[t].p3[i] = raw[i];
  }
  for (int t = 0; t < nth; t++) pthread_create(&th[t], 0, run, &cs[t]);
  stats_t S; memset(&S, 0, sizeof S);
  for (int t = 0; t < nth; t++) { pthread_join(th[t], 0); merge(&S, &cs[t].st); }
  printf("mode %s spec %s n %llu seed %llu threads %d filter_rate %.4f\n", mode, spec, (unsigned long long)n, (unsigned long long)seed, nth, S.fdrawn ? (double)S.facc / S.fdrawn : 0);
  if (md == 0) {
    printf("chains %llu fail_L2 %llu fail_L3 %llu exh_L4 %llu exh_L5 %llu exh_T %llu completed %llu\n", (unsigned long long)S.n, (unsigned long long)S.fail2, (unsigned long long)S.fail3, (unsigned long long)S.ex4, (unsigned long long)S.ex5, (unsigned long long)S.exT, (unsigned long long)S.done);
    uint64_t n3 = S.n - S.fail2;
    printf("L2 mean_bad_coords %.3e mean_z2sq %.1f\n", S.c2sum / S.n, S.z2sq / S.z2n);
    printf("L3 reached %llu mean_bad_coords %.6f sd %.4f max %llu any %.6f\n", (unsigned long long)n3, S.c3sum / n3, sd(S.c3sum, S.c3sq, n3), (unsigned long long)S.c3max, (double)S.fail3 / n3);
    if (S.n4) {
      printf("S4 n %llu mean %.0f sd %.0f max %.0f gt_E4star %llu meanH %.0f\n", (unsigned long long)S.n4, S.e4s / S.n4, sd(S.e4s, S.e4q, S.n4), S.e4max, (unsigned long long)S.e4gt, S.h4s / S.n4);
      printf("L4 attempts %llu cap_fail %llu range_fail %llu admitted %llu e5_gt_E5star %llu mean_ratio %.5f max_used %llu\n", (unsigned long long)S.a4n, (unsigned long long)S.a4cap, (unsigned long long)S.a4rng, (unsigned long long)S.a4adm, (unsigned long long)S.a4e5gt, S.a4ratio / S.a4n, (unsigned long long)S.used4max);
    }
    if (S.n5) {
      printf("S5 n %llu mean %.0f sd %.0f max %.0f gt_E5star %llu\n", (unsigned long long)S.n5, S.e5s / S.n5, sd(S.e5s, S.e5q, S.n5), S.e5max, (unsigned long long)S.e5gt);
      printf("L5 attempts %llu cap_fail %llu even_fail %llu odd_fail %llu admitted %llu max_used %llu\n", (unsigned long long)S.a5n, (unsigned long long)S.a5cap, (unsigned long long)S.a5even, (unsigned long long)S.a5odd, (unsigned long long)S.a5adm, (unsigned long long)S.used5max);
    }
    if (S.nT) {
      printf("ST n %llu mean %.0f sd %.0f max %.0f gt_xT %llu\n", (unsigned long long)S.nT, S.eTs / S.nT, sd(S.eTs, S.eTq, S.nT), S.eTmax, (unsigned long long)S.eTgt);
      printf("T attempts %llu accepted %llu max_payload_bits %llu max_used %llu\n", (unsigned long long)S.aTn, (unsigned long long)S.aTacc, (unsigned long long)S.paymax, (unsigned long long)S.usedTmax);
    }
  } else if (md == 1) {
    printf("S4 E %.0f (E*_4 %.1f) attempts %llu cap_fail %llu range_fail %llu admitted %llu mean_bad_coords %.4e mean ||z||^2/(31E) %.5f\n", e_state, E4STAR, (unsigned long long)S.a4n, (unsigned long long)S.a4cap, (unsigned long long)S.a4rng, (unsigned long long)S.a4adm, S.c3sum / S.a4n, S.a4ratio / S.a4n);
  } else if (md == 2) {
    printf("ST E %.0f (x_T %.0f) attempts %llu accepted %llu max_payload_bits %llu mean ||z||^2/(31E) %.5f\n", e_state, XT, (unsigned long long)S.aTn, (unsigned long long)S.aTacc, (unsigned long long)S.paymax, S.eTs / S.aTn / (31.0 * e_state));
  } else {
    printf("q3 attempts %llu mean_bad_coords %.6f sd %.4f any %.6f\n", (unsigned long long)S.n, S.c3sum / S.n, sd(S.c3sum, S.c3sq, S.n), (double)S.fail3 / S.n);
  }
  return 0;
}
