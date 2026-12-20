// Sample raw L3 proposals at a saved L3 witness and measure the L4 input
// energy they produce. Numerical experiment, not a certificate.
//
// Usage: measure NAME.bin NAME.energies SAMPLES
// The two files are written by historymass/cases.cpp. See l4.md for staging.
//
// Exact per sample: the integer response of twelve masks, its two balanced
// base-32 digit planes and their packed energies (weight 1 on coefficients
// divisible by four, 2 elsewhere). The 96 image energies are read from the
// staged file. Not computed: the twelve partial openings of the selected
// draw, which need the L3 sum-check endpoint. Two stand-ins are printed,
// the deterministic cap and the mean under independent uniform digits.
//
// Mask law: weight-31 signed masks of length 128, support uniform on the
// first 2^98 colex ranks, independent across the twelve rows, as in
// columnlaw/roots/sim.py.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef unsigned __int128 U;
typedef long long Z;

const int N = 128, ROWS = 12, POS = 512, WEIGHT = 31;
const Z CAP = 776026197, E_STAR = 25033103, E_170 = 24314375;
const Z SUFFIX = 49152, PARTIAL_CAP = 12 * 7 * 57344;
// 128 uniform digits in [-16,15] have mean square 171/2; packed weights sum to 224.
// The seventh digit has magnitude at most 2; charge it mean square 2.
const Z PARTIAL_MODEL = 12 * (6 * 224 * 171 / 2 + 224 * 2);

struct Stat {
    vector<double> x;
    void add(double v) { x.push_back(v); }
    double mean() const { return accumulate(x.begin(), x.end(), 0.0) / x.size(); }
    double sd() const {
        double m = mean(), s = 0;
        for (double v : x) s += (v - m) * (v - m);
        return sqrt(s / (x.size() - 1));
    }
    double lo() const { return *min_element(x.begin(), x.end()); }
    double hi() const { return *max_element(x.begin(), x.end()); }
};

int main(int argc, char** argv) {
    assert(argc == 4);
    ifstream f(argv[1], ios::binary);
    vector<int8_t> s(ROWS * POS * N);
    f.read(reinterpret_cast<char*>(s.data()), s.size());
    assert(f && f.peek() == EOF);
    ifstream g(argv[2]);
    Z images = 0, e;
    int count = 0;
    while (g >> e) { images += e; ++count; }
    assert(count == 12);
    int samples = atoi(argv[3]);
    Z e3 = 0;
    for (int8_t v : s) e3 += Z(v) * v;

    vector<vector<U>> binom(N, vector<U>(WEIGHT + 1, 0));
    for (int c = 0; c < N; ++c) {
        binom[c][0] = 1;
        for (int i = 1; i <= min(c, WEIGHT); ++i)
            binom[c][i] = binom[c - 1][i - 1] + (i <= c - 1 ? binom[c - 1][i] : 0);
    }
    const U limit = U(1) << 98;
    mt19937_64 rng(20261219);
    vector<int> order(N);
    vector<int> z(POS * N);
    Stat W, Lo, Hi, Sum;
    vector<double> lows, highs;
    int pass = 0, zmin = 0, zmax = 0;
    long rejected = 0;
    for (int t = 0; t < samples; ++t) {
        fill(z.begin(), z.end(), 0);
        for (int r = 0; r < ROWS; ++r) {
            vector<int> pos(WEIGHT);
            while (true) {
                iota(order.begin(), order.end(), 0);
                for (int i = 0; i < WEIGHT; ++i) {
                    int j = i + int(rng() % U(N - i));
                    swap(order[i], order[j]);
                    pos[i] = order[i];
                }
                sort(pos.begin(), pos.end());
                U rank = 0;
                for (int i = 0; i < WEIGHT; ++i) rank += binom[pos[i]][i + 1];
                if (rank < limit) break;
                ++rejected;
            }
            for (int k : pos) {
                int sign = (rng() & 1) ? 1 : -1;
                const int8_t* row = &s[size_t(r) * POS * N];
                for (int p = 0; p < POS; ++p) {
                    const int8_t* x = row + p * N;
                    int* y = &z[p * N];
                    for (int l = 0; l < N - k; ++l) y[l + k] += sign * x[l];
                    for (int l = N - k; l < N; ++l) y[l + k - N] -= sign * x[l];
                }
            }
        }
        bool ok = true;
        Z w = 0, lo = 0, hi = 0;
        for (int i = 0; i < POS * N; ++i) {
            int v = z[i];
            zmin = min(zmin, v);
            zmax = max(zmax, v);
            if (v < -528 || v > 495) ok = false;
            int a = ((v + 16) % 32 + 32) % 32 - 16;
            int b = (v - a) / 32;
            assert(v == 32 * b + a);
            int weight = i % 4 == 0 ? 1 : 2;
            w += Z(weight) * v * v;
            lo += Z(weight) * a * a;
            hi += Z(weight) * b * b;
        }
        if (!ok) continue;
        ++pass;
        W.add(w); Lo.add(lo); Hi.add(hi); Sum.add(lo + hi);
        lows.push_back(lo); highs.push_back(hi);
    }
    assert(pass > 1);
    double ml = Lo.mean(), mh = Hi.mean(), cov = 0;
    for (int i = 0; i < pass; ++i) cov += (lows[i] - ml) * (highs[i] - mh);
    cov /= pass - 1;
    printf("%s E3 %lld images %lld samples %d pass %d colex redraws %ld\n",
           argv[1], e3, images, samples, pass, rejected);
    printf("  raw response range over all samples %d %d\n", zmin, zmax);
    printf("  W weighted raw: mean %.0f sd %.0f min %.0f max %.0f\n", W.mean(), W.sd(), W.lo(), W.hi());
    printf("  U low plane:    mean %.0f sd %.0f min %.0f max %.0f\n", Lo.mean(), Lo.sd(), Lo.lo(), Lo.hi());
    printf("  H high plane:   mean %.0f sd %.0f min %.0f max %.0f\n", Hi.mean(), Hi.sd(), Hi.lo(), Hi.hi());
    printf("  U+H:            mean %.0f sd %.0f max %.0f corr(U,H) %.3f\n",
           Sum.mean(), Sum.sd(), Sum.hi(), cov / (Lo.sd() * Hi.sd()));
    Z fixed = images + SUFFIX;
    const char* label[2] = {"partials at cap", "partials uniform-digit mean"};
    Z partial[2] = {PARTIAL_CAP, PARTIAL_MODEL};
    for (int c = 0; c < 2; ++c) {
        int over = 0, over170 = 0;
        for (double v : Sum.x) {
            over += fixed + partial[c] + v > E_STAR;
            over170 += fixed + partial[c] + v > E_170;
        }
        double mean = fixed + partial[c] + Sum.mean();
        printf("  %s %lld: E4 mean %.0f max %.0f above %lld: %d above %lld: %d "
               "mean 31E/S %.4f gap to %lld in sd of U+H %.1f\n",
               label[c], partial[c], mean, fixed + partial[c] + Sum.hi(), E_STAR, over,
               E_170, over170, 31 * mean / CAP, E_STAR, (E_STAR - mean) / Sum.sd());
    }
    printf("  room for the twelve partials below %lld: min %.0f mean %.0f\n",
           E_STAR, E_STAR - fixed - Sum.hi(), E_STAR - fixed - Sum.mean());
}
