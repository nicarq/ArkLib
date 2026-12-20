/* Independent recomputation of S_j(lam) = sum_{y in F_q} d_j(y)^2 d_j(lam*y mod q)^2.
   Digits by signed centred division of the canonical representative (no nibble trick). */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define Q 4294967197LL
#define NT 10
static int64_t M7;
static uint64_t lam;
static unsigned __int128 dummy;
static uint64_t out[NT][8];
static inline void digs(int64_t r, int *d) {
    int64_t x = r > M7 ? r - Q : r;
    for (int j = 0; j < 8; j++) {
        int64_t a = ((x + 8) % 16 + 16) % 16 - 8;
        d[j] = (int)a;
        x = (x - a) / 16;
    }
    if (x != 0) { fprintf(stderr, "digit overflow\n"); exit(1); }
}
static void *run(void *arg) {
    long t = (long)arg;
    int64_t lo = Q / NT * t, hi = t == NT - 1 ? Q : Q / NT * (t + 1);
    uint64_t acc[8] = {0};
    int a[8], b[8];
    for (int64_t y = lo; y < hi; y++) {
        int64_t w = (int64_t)(((unsigned __int128)lam * (uint64_t)y) % (uint64_t)Q);
        digs(y, a); digs(w, b);
        for (int j = 0; j < 8; j++) acc[j] += (uint64_t)(a[j] * a[j]) * (uint64_t)(b[j] * b[j]);
    }
    for (int j = 0; j < 8; j++) out[t][j] = acc[j];
    return NULL;
}
int main(int argc, char **argv) {
    M7 = 7 * ((((int64_t)1 << 32) - 1) / 15);
    for (int k = 1; k < argc; k++) {
        lam = strtoull(argv[k], NULL, 10);
        pthread_t th[NT];
        for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, run, (void *)t);
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        printf("%llu", (unsigned long long)lam);
        for (int j = 0; j < 8; j++) { uint64_t s = 0; for (int t = 0; t < NT; t++) s += out[t][j]; printf("\t%llu", (unsigned long long)s); }
        printf("\n"); fflush(stdout);
    }
    return 0;
}
