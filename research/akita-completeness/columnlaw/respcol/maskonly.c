// Numerical experiment, not a certificate. The setup and the S1 witness are
// fixed once; only the 110 L2 masks vary. It reports the digit-plane energy of
// two images <s, U_a> of response block 0 against the reference cell law
// (mean 4816, deviation 396.7).
//
// Model, not the physical layout: S1 is 110 rows by 22 positions of 2048
// base-8 digits. Variant G draws them at random. Variant D fills rows 66-109
// with the eleven-slot digit images of the 64 big entries of setup row a
// itself, so row a is a function of what the block observes.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define Q 4294967197ULL
#define ROWS 110
#define POS 22
#define N 2048
typedef unsigned __int128 u128;

static uint64_t state;
static uint64_t next(void) {
    uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint64_t word(void) { uint64_t x; do x = next() >> 32; while (x >= Q); return x; }

static int8_t s1[ROWS][POS][N];
static uint32_t setup[2][1024][128];
static u128 binom[129][32];

static void base8(uint64_t x, int8_t out[11]) {
    int64_t v = x > Q / 2 ? (int64_t)x - (int64_t)Q : (int64_t)x;
    for (int d = 0; d < 11; d++) {
        int64_t t = ((v + 4) & 7) - 4;
        out[d] = (int8_t)t;
        v = (v - t) / 8;
    }
}

static void fill(int determined) {
    for (int r = 0; r < ROWS; r++) for (int p = 0; p < POS; p++) for (int c = 0; c < N; c++)
        s1[r][p][c] = (int8_t)((int)(next() >> 61) - 4);
    if (!determined) return;
    for (int i = 0; i < 88; i++) {
        static int8_t planes[88][256];
        for (int w = 0; w < N; w++) {
            uint64_t x = i < 64 ? setup[0][16 * i + w / 128][w % 128] : word();
            int8_t dg[11];
            base8(x, dg);
            for (int d = 0; d < 11; d++) planes[11 * (w / 256) + d][w % 256] = dg[d];
        }
        for (int l = 0; l < 11; l++) {
            int slot = 11 * i + l;
            memcpy(s1[66 + slot / POS][slot % POS], planes[8 * l], N);
        }
    }
}

static void mask(int pos[31], int sign[31]) {
    u128 rank = (((u128)next() << 64) | next()) >> 30;
    for (int t = 31; t >= 1; t--) {
        int c = t - 1;
        while (c + 1 <= 128 && binom[c + 1][t] <= rank) c++;
        pos[t - 1] = c;
        rank -= binom[c][t];
        sign[t - 1] = (next() >> 63) ? -1 : 1;
    }
}

static const int weight[4] = {1, 2, 2, 2};

static void pack(const int *x, int *y) {
    for (int k = 0; k < 16; k++) {
        y[k] = x[4 * k];
        y[k + 64] = x[4 * k + 64];
        for (int j = 1; j <= 3; j++) {
            int a = x[4 * k + j], b = x[4 * k + 64 + 4 - j];
            y[k + 16 * j] = a + b;
            y[k + 64 + 16 * (4 - j)] = b - a;
        }
    }
}

int main(int argc, char **argv) {
    int samples = argc > 1 ? atoi(argv[1]) : 300;
    for (int c = 0; c <= 128; c++) for (int t = 0; t <= 31; t++)
        binom[c][t] = t == 0 ? 1 : c == 0 ? 0 : binom[c - 1][t] + binom[c - 1][t - 1];
    for (int variant = 0; variant < 2; variant++) {
        state = 20261219;
        for (int a = 0; a < 2; a++) for (int j = 0; j < 1024; j++) for (int c = 0; c < 128; c++)
            setup[a][j][c] = (uint32_t)word();
        fill(variant);
        double sum[2][8] = {{0}}, sq[2][8] = {{0}}, cross[8] = {0}, col = 0, col2 = 0;
        int rejected = 0, done = 0;
        uint64_t first[2] = {0, 0}, distinct = 0;
        static int32_t z[POS][N];
        static int src[1024][128];
        while (done < samples) {
            memset(z, 0, sizeof z);
            for (int r = 0; r < ROWS; r++) {
                int pos[31], sign[31];
                mask(pos, sign);
                for (int e = 0; e < 31; e++) for (int p = 0; p < POS; p++) {
                    int sh = 16 * pos[e];
                    const int8_t *x = s1[r][p];
                    for (int c = 0; c < N - sh; c++) z[p][c + sh] += sign[e] * x[c];
                    for (int c = N - sh; c < N; c++) z[p][c + sh - N] -= sign[e] * x[c];
                }
            }
            int bad = 0;
            for (int plane = 0; plane < 64 && !bad; plane++) {
                int p = plane / 3, d = plane % 3, digit[N];
                for (int c = 0; c < N; c++) {
                    int v = z[p][c];
                    if (v < -2048 || v > 2047) { bad = 1; break; }
                    int t = 0;
                    for (int k = 0; k <= d; k++) { t = ((v + 8) & 15) - 8; v = (v - t) / 16; }
                    digit[c] = t;
                }
                for (int e = 0; e < 16 && !bad; e++) pack(digit + 128 * e, src[16 * plane + e]);
            }
            if (bad) { rejected++; continue; }
            double cell[2][8];
            for (int a = 0; a < 2; a++) {
                int64_t acc[128] = {0};
                for (int j = 0; j < 1024; j++) for (int c = 0; c < 128; c++) {
                    int64_t x = src[j][c];
                    if (!x) continue;
                    const uint32_t *u = setup[a][j];
                    for (int k = 0; k < 128 - c; k++) acc[c + k] += x * u[k];
                    for (int k = 128 - c; k < 128; k++) acc[c + k - 128] -= x * u[k];
                }
                for (int d = 0; d < 8; d++) cell[a][d] = 0;
                for (int c = 0; c < 128; c++) {
                    int64_t m = acc[c] % (int64_t)Q;
                    if (m < 0) m += Q;
                    if (c == 0 && done == 0) first[a] = (uint64_t)m;
                    if (c == 0 && a == 0 && done && (uint64_t)m != first[0]) distinct++;
                    int64_t v = (uint64_t)m > Q / 2 ? m - (int64_t)Q : m;
                    if (v > 7 * (((int64_t)1 << 32) - 1) / 15) v -= Q;
                    for (int d = 0; d < 8; d++) {
                        int64_t t = ((v + 8) & 15) - 8;
                        cell[a][d] += weight[c & 3] * (double)(t * t);
                        v = (v - t) / 16;
                    }
                }
            }
            double total = 0;
            for (int d = 0; d < 8; d++) {
                for (int a = 0; a < 2; a++) { sum[a][d] += cell[a][d]; sq[a][d] += cell[a][d] * cell[a][d]; }
                cross[d] += cell[0][d] * cell[1][d];
            }
            total = cell[0][0] + cell[1][0] + cell[0][4] + cell[1][4] + cell[0][7];
            col += total; col2 += total * total;
            done++;
        }
        printf("variant %s samples %d rejected %d images of row a that differ from the first %llu\n",
               variant ? "D (row a observed by the block)" : "G (random S1 digits)", samples, rejected,
               (unsigned long long)distinct);
        double mm = 0, ss = 0, cc = 0;
        for (int a = 0; a < 2; a++) for (int d = 0; d < 8; d++) {
            double m = sum[a][d] / samples, s = sqrt(sq[a][d] / samples - m * m);
            printf(" image %d plane %d mean %.1f sd %.1f\n", a, d, m, s);
            mm += m / 16; ss += s / 16;
        }
        for (int d = 0; d < 8; d++) {
            double m0 = sum[0][d] / samples, m1 = sum[1][d] / samples;
            double s0 = sqrt(sq[0][d] / samples - m0 * m0), s1v = sqrt(sq[1][d] / samples - m1 * m1);
            cc += (cross[d] / samples - m0 * m1) / (s0 * s1v) / 8;
        }
        double cm = col / samples;
        printf(" pooled mean %.1f (reference 4816) pooled sd %.1f (reference 396.7) mean correlation of the two images %.4f\n", mm, ss, cc);
        printf(" five-cell sum mean %.1f (24080) sd %.1f (887)\n", cm, sqrt(col2 / samples - cm * cm));
    }
    return 0;
}
