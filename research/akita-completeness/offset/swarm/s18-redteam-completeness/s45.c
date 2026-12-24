// Stage-by-stage adversary at L4 -> L5: a fixed adversarial legal S_4 with E(S_4) <= E*_4, the first
// admitted L4 attempt of 4096, fresh S_5 field cells, then one L5 attempt. Tests the claims that
// completeness-v2.md 7.4 makes for every such S_4: E pi^even <= rbar_4 * even, E pi^odd <= odd(cap_L4),
// Pr[E(S_5) > E*_5] <= rbar_4 * tail_5.
// Kinds: pos:K (positions p < K full), pos4:Q (positions p with p mod 64 < Q full, so that all four top
// cells under S_5's odd position 2q+1 are heavy), tone:F, flat.
// Build: cc -O3 -march=native -o s45 s45.c -lpthread -lm     Usage: s45 KIND N SEED THREADS
#define main chain_main
#include "chain.c"
#undef main

typedef struct { ctx_t c; uint64_t n, exh, capf, ev, od, e5gt, att; double e5s; } job_t;
static int Q4 = -1;

static void *work(void *arg) {
  job_t *j = arg; ctx_t *c = &j->c; rng_t *r = &c->r;
  int8_t *tmp = malloc(512 * D), *tmp5 = malloc(256 * D); mask_t m[8];
  for (uint64_t i = 0; i < j->n; i++) {
    int got = 0;
    for (int a = 0; a < 4096 && !got; a++) {
      for (int q = 0; q < 8; q++) filt_mask(r, &c->f, &m[q]);
      fold(c->p4, 8, 256, m, c->z4);
      int be, bo; double nz;
      resp64(r, c->z4, 256, tmp, &be, &bo, &nz);
      j->att++;
      got = nz <= (double)CAP4 && be + bo == 0;
    }
    if (!got) { j->exh++; continue; }
    memcpy(c->s5, tmp, 512 * D);
    field_cells(r, 64, 64, 6, c->s5 + (size_t)512 * D);
    for (int n = 0; n < 896; n++) pack(c->s5 + (size_t)n * D, c->p5 + (size_t)n * D);
    double e5 = energy16(c->p5, (size_t)896 * D);
    j->e5s += e5; j->e5gt += e5 > E5STAR;
    for (int q = 0; q < 7; q++) filt_mask(r, &c->f, &m[q]);
    fold(c->p5, 7, 128, m, c->z5);
    int be, bo; double nz;
    resp64(r, c->z5, 128, tmp5, &be, &bo, &nz);
    j->capf += nz > (double)CAP5; j->ev += be > 0; j->od += bo > 0;
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 5) return 1;
  init_tables();
  const char *kind = argv[1]; uint64_t n = strtoull(argv[2], 0, 10), seed = strtoull(argv[3], 0, 10); int nth = atoi(argv[4]);
  job_t *js = calloc(nth, sizeof(job_t)); pthread_t *th = calloc(nth, sizeof(pthread_t));
  ctx_alloc(&js[0].c);
  double e4;
  if (!strncmp(kind, "pos4:", 5)) {
    Q4 = atoi(kind + 5);
    int8_t *s4 = js[0].c.s4; int16_t *p4 = js[0].c.p4;
    build_s4("pos:256", s4, p4, E4STAR);
    for (int c = 0; c < 2048; c++) if ((c % 256) % 64 >= Q4) memset(p4 + (size_t)c * D, 0, D * 2);
    e4 = energy16(p4, (size_t)2048 * D);
  } else e4 = build_s4(kind, js[0].c.s4, js[0].c.p4, E4STAR);
  if (e4 > E4STAR) { fprintf(stderr, "E(S_4) %.0f above E*_4\n", e4); return 1; }
  for (int t = 0; t < nth; t++) {
    if (t) { ctx_alloc(&js[t].c); memcpy(js[t].c.p4, js[0].c.p4, (size_t)2048 * D * 2); }
    rseed(&js[t].c.r, seed * 1000003ULL + t); filt_init(&js[t].c.f);
    js[t].n = n / nth + (t < (int)(n % nth));
    pthread_create(&th[t], 0, work, &js[t]);
  }
  job_t S; memset(&S, 0, sizeof S);
  for (int t = 0; t < nth; t++) { pthread_join(th[t], 0); S.n += js[t].n; S.exh += js[t].exh; S.capf += js[t].capf; S.ev += js[t].ev; S.od += js[t].od; S.e5gt += js[t].e5gt; S.att += js[t].att; S.e5s += js[t].e5s; }
  uint64_t ok = S.n - S.exh;
  printf("s45 kind %s seed %llu threads %d E(S_4) %.0f samples %llu L4_exhausted %llu L4_attempts %llu selected %llu mean_E(S_5) %.0f E5_gt_E5star %llu L5_cap_fail %llu L5_even_fail %llu L5_odd_fail %llu\n",
         kind, (unsigned long long)seed, nth, e4, (unsigned long long)S.n, (unsigned long long)S.exh, (unsigned long long)S.att, (unsigned long long)ok, S.e5s / ok, (unsigned long long)S.e5gt, (unsigned long long)S.capf, (unsigned long long)S.ev, (unsigned long long)S.od);
  return 0;
}
