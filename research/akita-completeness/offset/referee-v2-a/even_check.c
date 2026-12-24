/* Independent check of the even-position constant of hr.md Lemma 4.1 (used by completeness-v2.md 7.4).
 *
 * Build: cc -O2 -o even_check even_check.c -lm     Run: ./even_check > even_check.log
 *
 * One coefficient of z_5 at an even position of S_5 is a sum over 7 rows of (c_r * Pack(cell_r))_k,
 * c_r uniform on the signed shell (31 of 128 positions, fair signs). Under premise L every cell at an
 * even position is a plane of 128 digits that are uniform on [-32,31] (low digits of y_4, or field
 * digits 0, 2, 4, uniform up to a relative 1.5e-6 which is ignored here: this is a floating-point
 * cross-check, not a proof). Pack has 32 single coordinates (d) and 48 pairs (a+b, b-a).
 * Row law: coefficient of t^31 in  (1 + t Sym(d))^32 (1 + t (Sym(a+b) + Sym(b-a)) + t^2 L2)^48,
 * divided by C(128,31), where L2 is the law of e1(a+b) + e2(b-a) = +-2a or +-2b.
 * Then the 7-fold convolution, plus u_5 uniform on [-32,31], and the mass outside [-2080, 2015].
 * All sums are of nonnegative doubles (no FFT).
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DEG 31
#define STEP 64                 /* a coefficient of t^m lives on [-64 m, 64 m] */
#define W(m) (2 * STEP * (m) + 1)

static double *poly[DEG + 1];

static void mul_unit(const double *k1, int h1, const double *k2, int h2) {
    /* poly <- poly * (1 + t k1 + t^2 k2); k1 on [-h1,h1], k2 on [-h2,h2] (k2 may be NULL) */
    for (int m = DEG; m >= 1; m--) {
        double *dst = poly[m];
        int cm = STEP * m;
        const double *s1 = poly[m - 1];
        int c1 = STEP * (m - 1);
        for (int i = -c1; i <= c1; i++) {
            double v = s1[i + c1];
            if (v == 0.0) continue;
            for (int j = -h1; j <= h1; j++) dst[i + j + cm] += v * k1[j + h1];
        }
        if (k2 && m >= 2) {
            const double *s2 = poly[m - 2];
            int c2 = STEP * (m - 2);
            for (int i = -c2; i <= c2; i++) {
                double v = s2[i + c2];
                if (v == 0.0) continue;
                for (int j = -h2; j <= h2; j++) dst[i + j + cm] += v * k2[j + h2];
            }
        }
    }
}

int main(void) {
    for (int m = 0; m <= DEG; m++) poly[m] = calloc(W(m), sizeof(double));
    poly[0][0] = 1.0;

    double ld[2 * 32 + 1] = {0}, lsum[2 * 64 + 1] = {0}, ldiff[2 * 64 + 1] = {0}, l1[2 * 64 + 1] = {0}, l2[2 * 64 + 1] = {0};
    for (int d = -32; d <= 31; d++) {
        ld[d + 32] += 0.5 / 64;
        ld[-d + 32] += 0.5 / 64;
        l2[2 * d + 64] += 0.5 / 64;       /* +-2a or +-2b: a symmetric law of 2d */
        l2[-2 * d + 64] += 0.5 / 64;
    }
    for (int a = -32; a <= 31; a++)
        for (int b = -32; b <= 31; b++) {
            double p = 1.0 / 4096;
            lsum[a + b + 64] += 0.5 * p;
            lsum[-(a + b) + 64] += 0.5 * p;
            ldiff[b - a + 64] += 0.5 * p;
            ldiff[-(b - a) + 64] += 0.5 * p;
        }
    for (int i = 0; i < 129; i++) l1[i] = lsum[i] + ldiff[i];   /* two ways to hit one coordinate of a pair */

    for (int u = 0; u < 32; u++) mul_unit(ld, 32, NULL, 0);
    for (int u = 0; u < 48; u++) mul_unit(l1, 64, l2, 64);

    /* normalise by C(128,31) */
    double lc = lgamma(129.0) - lgamma(32.0) - lgamma(98.0);
    int n1 = W(DEG), c1 = STEP * DEG;
    double *row = malloc(n1 * sizeof(double)), mass = 0, var = 0;
    for (int i = 0; i < n1; i++) {
        row[i] = poly[DEG][i] * exp(-lc);
        mass += row[i];
        var += row[i] * (double)(i - c1) * (i - c1);
    }
    printf("row law: total mass %.12f (should be 1), variance %.3f (31/128 * 224 * 341.5 = %.3f plus the mean terms)\n",
           mass, var, 31.0 / 128 * 224 * 341.5);

    /* 7-fold convolution */
    int n = n1, c = c1;
    double *acc = malloc(n * sizeof(double));
    memcpy(acc, row, n * sizeof(double));
    for (int r = 1; r < 7; r++) {
        int nn = n + n1 - 1;
        double *nx = calloc(nn, sizeof(double));
        for (int i = 0; i < n; i++) {
            double v = acc[i];
            if (v < 1e-300) continue;
            for (int j = 0; j < n1; j++) nx[i + j] += v * row[j];
        }
        free(acc);
        acc = nx;
        n = nn;
        c += c1;
    }
    double up = 0, dn = 0, tot = 0, v7 = 0;
    for (int i = 0; i < n; i++) {
        int z = i - c;
        tot += acc[i];
        v7 += acc[i] * (double)z * z;
        for (int u = -32; u <= 31; u++) {
            int y = z + u;
            if (y > 2015) up += acc[i] / 64;
            if (y < -2080) dn += acc[i] / 64;
        }
    }
    double p = up + dn, dens = pow(25.0 / 12.0, 7);
    printf("7 rows: total mass %.12f, variance %.1f (sd %.2f)\n", tot, v7, sqrt(v7));
    printf("one coefficient of y_5 = z_5 + u_5 leaves [-2080, 2015] under the shell: upper %.6e, lower %.6e, total %.6e\n", up, dn, p);
    printf("hr/l5.log: <= 1.283717e-08; ratio mine/hr = %.6f\n", p / 1.283717e-08);
    printf("even = 64*128 * (25/12)^7 * p = %.9f (document: 0.017913084); (25/12)^7 = %.3f\n", 8192 * dens * p, dens);
    return 0;
}
