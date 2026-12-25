/* Three-list meet in the middle for witness_search.py.  Reads 63 pair values D_1..D_63 and the
   window [LO, HI] from stdin, enumerates five signed pairs from each of the index groups 1..21,
   22..42, 43..63 (combinations in lexicographic order, sign pattern s: bit t set means -1 on the
   t-th chosen index, t = 0 the most significant of five), and prints every triple of list
   indices whose sum lies in the window.  argv: part, parts (the first list is split). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define NC 20349
#define N (NC * 32)
typedef struct { int64_t v; int32_t i; } ent;
static int cmp(const void *a, const void *b) {
  int64_t x = ((const ent *)a)->v, y = ((const ent *)b)->v;
  return x < y ? -1 : x > y;
}
static void build(const int64_t *d, ent *out) {
  int n = 0, c[5];
  for (c[0] = 0; c[0] < 21; c[0]++) for (c[1] = c[0] + 1; c[1] < 21; c[1]++)
  for (c[2] = c[1] + 1; c[2] < 21; c[2]++) for (c[3] = c[2] + 1; c[3] < 21; c[3]++)
  for (c[4] = c[3] + 1; c[4] < 21; c[4]++)
    for (int s = 0; s < 32; s++) {
      int64_t v = 0;
      for (int t = 0; t < 5; t++) v += ((s >> (4 - t)) & 1) ? -d[c[t]] : d[c[t]];
      out[n].v = v; out[n].i = n; n++;
    }
  if (n != N) abort();
}
int main(int argc, char **argv) {
  int part = atoi(argv[1]), parts = atoi(argv[2]);
  int64_t d[63], lo, hi;
  for (int j = 0; j < 63; j++) if (scanf("%lld", (long long *)&d[j]) != 1) return 1;
  if (scanf("%lld %lld", (long long *)&lo, (long long *)&hi) != 2) return 1;
  ent *a = malloc(sizeof(ent) * N), *b = malloc(sizeof(ent) * N), *c = malloc(sizeof(ent) * N);
  build(d, a); build(d + 21, b); build(d + 42, c);
  qsort(b, N, sizeof(ent), cmp); qsort(c, N, sizeof(ent), cmp);
  for (int i = part; i < N; i += parts) {
    int64_t l = lo - a[i].v, h = hi - a[i].v;
    int p = N - 1, q = N - 1; /* over c descending as b ascends */
    for (int j = 0; j < N; j++) {
      while (p >= 0 && b[j].v + c[p].v > h) p--;
      if (q > p) q = p;
      while (q >= 0 && b[j].v + c[q].v >= l) q--;
      for (int k = q + 1; k <= p; k++) printf("%d %d %d\n", a[i].i, b[j].i, c[k].i);
    }
  }
  fprintf(stderr, "part %d done\n", part);
  return 0;
}
