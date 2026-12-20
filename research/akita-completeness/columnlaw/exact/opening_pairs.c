/* Exact sums S_j(lam) = sum over y in F_q of d_j(y)^2 d_j(lam y)^2, q = 2^32-99, all 8 digit planes.

   cc -O2 -o opening_pairs opening_pairs.c -lpthread && ./opening_pairs LAM...
   LAM is a residue mod q. Output: one line per LAM with the eight sums (exact integers).
   d_j is the balanced digit of the canonical representative z in [-8m+99, 7m], m = (2^32-1)/15,
   read as nibble j of v = z + 8m, minus 8 (excess/argument.md, "The digit spectrum"). */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define Q 4294967197ULL
#define M7 2004318071ULL
#define SHIFT 2290649224ULL
#define THREADS 14

static uint64_t lam;
static uint64_t sums[THREADS][8];
static const uint64_t SQ[16] = {64, 49, 36, 25, 16, 9, 4, 1, 0, 1, 4, 9, 16, 25, 36, 49};

static inline uint64_t nibbles(uint64_t y) { return y <= M7 ? y + SHIFT : y - (Q - SHIFT); }

static void *run(void *arg) {
    long t = (long)arg;
    uint64_t start = Q * t / THREADS, end = Q * (t + 1) / THREADS;
    uint64_t w = (lam * start) % Q, acc[8] = {0};
    for (uint64_t y = start; y < end; y++) {
        uint64_t a = nibbles(y), b = nibbles(w);
        for (int j = 0; j < 8; j++)
            acc[j] += SQ[(a >> (4 * j)) & 15] * SQ[(b >> (4 * j)) & 15];
        w += lam;
        if (w >= Q) w -= Q;
    }
    for (int j = 0; j < 8; j++) sums[t][j] = acc[j];
    return NULL;
}

int main(int argc, char **argv) {
    for (int k = 1; k < argc; k++) {
        lam = strtoull(argv[k], NULL, 10) % Q;
        pthread_t th[THREADS];
        for (long t = 0; t < THREADS; t++) pthread_create(&th[t], NULL, run, (void *)t);
        for (int t = 0; t < THREADS; t++) pthread_join(th[t], NULL);
        printf("%llu", (unsigned long long)lam);
        for (int j = 0; j < 8; j++) {
            uint64_t s = 0;
            for (int t = 0; t < THREADS; t++) s += sums[t][j];
            printf("\t%llu", (unsigned long long)s);
        }
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
