// Certificate and sampler for the two digit planes of the L3 response.
// See planes.md. Usage: planes NAME.bin OUT SAMPLES [PAIRS]
//
// Writes OUT.cert (key value lines), OUT.gram (1536 x 1536 int64, the
// weighted Gram matrix of the signed-shift columns) and OUT.samples
// (seven int64 per raw proposal: pass, W, U, H, parity sum, X, max |z|).
//
// Exact in integers: the Gram matrix and every sample. Double precision
// with the margins stated in planes.md: one-coordinate characters, the
// diagonal variance and the pair sum. PAIRS = 0 skips the pair sum.
//
// Mask law: weight-31 signed masks of length 128, support uniform on the
// first 2^98 colex ranks, independent across the twelve rows, as in
// l4scope/measure.cpp. The certificate uses the decomposition of that
// initial segment into families (fixed top elements, free lower part).
// The sampler uses rejection on the rank and shares no code with it.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned __int128 U128;
typedef long long Z;

const int N = 128, ROWS = 12, POS = 512, WEIGHT = 31, COLS = ROWS * N;
const int STREAMS = 16;
const double PI = 3.14159265358979323846;

struct Family {
    int free, bound;
    vector<int> tops;
    U128 count;
};

static vector<vector<U128>> binomials() {
    vector<vector<U128>> b(N + 1, vector<U128>(WEIGHT + 1, 0));
    for (int n = 0; n <= N; ++n) {
        b[n][0] = 1;
        for (int t = 1; t <= min(n, WEIGHT); ++t) b[n][t] = b[n - 1][t - 1] + b[n - 1][t];
    }
    return b;
}

static vector<Family> families(const vector<vector<U128>>& b) {
    vector<Family> out;
    U128 rest = U128(1) << 98;
    vector<int> tops;
    int last = N + 1;
    for (int t = WEIGHT; t >= 1 && rest > 0; --t) {
        int n = t - 1;
        while (n + 1 < last && b[n + 1][t] <= rest) ++n;
        assert(n < last);
        if (b[n][t] > 0) out.push_back({t, n, tops, b[n][t]});
        rest -= b[n][t];
        tops.push_back(n);
        last = n;
    }
    assert(rest == 0);
    return out;
}

static int weightOf(int i) { return i % 4 == 0 ? 1 : 2; }
static int balanced(int v) { return ((v + 16) % 32 + 32) % 32 - 16; }

int main(int argc, char** argv) {
    assert(argc >= 4);
    string out = argv[2];
    int samples = atoi(argv[3]);
    bool pairs = argc < 5 || atoi(argv[4]) != 0;
    unsigned threads = max(1u, thread::hardware_concurrency());

    ifstream f(argv[1], ios::binary);
    vector<int8_t> s(size_t(ROWS) * POS * N);
    f.read(reinterpret_cast<char*>(s.data()), s.size());
    assert(f && f.peek() == EOF);
    // ext[r][p][n], n mod 256: the antiperiodic extension of the cell.
    vector<int8_t> ext(size_t(ROWS) * POS * 256);
    vector<char> zero(ROWS * POS, 1);
    Z e3 = 0;
    for (int r = 0; r < ROWS; ++r)
        for (int p = 0; p < POS; ++p)
            for (int l = 0; l < N; ++l) {
                int v = s[(size_t(r) * POS + p) * N + l];
                assert(-16 <= v && v <= 15);
                e3 += v * v;
                if (v) zero[r * POS + p] = 0;
                ext[(size_t(r) * POS + p) * 256 + l] = v;
                ext[(size_t(r) * POS + p) * 256 + l + N] = -v;
            }
    auto cell = [&](int r, int p) { return &ext[(size_t(r) * POS + p) * 256]; };

    auto b = binomials();
    auto fam = families(b);
    const double two98 = ldexp(1.0, 98);
    const double kappa = double(b[N][WEIGHT]) / two98 * (1 + 1e-12);
    vector<double> incl(N, 0);
    for (auto& g : fam) {
        double mass = double(g.count) / two98;
        for (int m : g.tops) incl[m] += mass;
        for (int m = 0; m < g.bound; ++m) incl[m] += mass * g.free / g.bound;
    }

    // Fourier data on Z/32: square and value of the balanced digit.
    double hhat[32], beta[32];
    for (int k = 0; k < 32; ++k) {
        double a = 0, c = 0;
        for (int x = -16; x < 16; ++x) {
            a += x * x * cos(2 * PI * k * x / 32);
            c += x * sin(2 * PI * k * x / 32);
        }
        hhat[k] = a / 32;
        beta[k] = c / 32;
    }
    static double ct[17][33], dt[17][33];
    for (int k = 1; k <= 16; ++k)
        for (int x = -16; x <= 16; ++x) {
            ct[k][x + 16] = cos(2 * PI * k * x / 32);
            dt[k][x + 16] = -x * sin(2 * PI * k * x / 32);
        }

    // Part A. Exact one-coordinate characters phi_j(k) = E cos(2 pi k z_j / 32)
    // and their derivatives in the angle.
    const int NJ = POS * N;
    vector<double> phi(size_t(NJ) * 17, 1.0), mean2(NJ, 0), meanX(NJ, 0);
    {
        atomic<int> next(0);
        vector<thread> pool;
        for (unsigned th = 0; th < threads; ++th)
            pool.emplace_back([&] {
                double e[WEIGHT + 1], de[WEIGHT + 1];
                for (int p; (p = next++) < POS;)
                    for (int i = 0; i < N; ++i) {
                        int j = p * N + i;
                        double val[ROWS][17], der[ROWS][17];
                        for (int r = 0; r < ROWS; ++r) {
                            const int8_t* c = cell(r, p);
                            int x[N];
                            double z2 = 0;
                            for (int m = 0; m < N; ++m) {
                                x[m] = c[(i - m) & 255];
                                z2 += incl[m] * x[m] * x[m];
                            }
                            mean2[j] += z2;
                            for (int k = 1; k <= 16; ++k) {
                                if (zero[r * POS + p]) { val[r][k] = 1; der[r][k] = 0; continue; }
                                fill(e, e + WEIGHT + 1, 0.0);
                                fill(de, de + WEIGHT + 1, 0.0);
                                e[0] = 1;
                                double v = 0, d = 0;
                                size_t at = 0;
                                while (at < fam.size() && fam[at].bound > fam[0].bound) ++at;
                                // families are ordered by decreasing bound
                                for (int m = 0; m < fam[0].bound; ++m) {
                                    double cc = ct[k][x[m] + 16], dd = dt[k][x[m] + 16];
                                    for (int t = min(m + 1, WEIGHT); t >= 1; --t) {
                                        de[t] += cc * de[t - 1] + dd * e[t - 1];
                                        e[t] += cc * e[t - 1];
                                    }
                                    for (size_t g = 0; g < fam.size(); ++g)
                                        if (fam[g].bound == m + 1) {
                                            double tv = 1, td = 0;
                                            for (int top : fam[g].tops) {
                                                double c2 = ct[k][x[top] + 16], d2 = dt[k][x[top] + 16];
                                                td = td * c2 + tv * d2;
                                                tv *= c2;
                                            }
                                            v += tv * e[fam[g].free];
                                            d += tv * de[fam[g].free] + td * e[fam[g].free];
                                        }
                                }
                                val[r][k] = v / two98;
                                der[r][k] = d / two98;
                            }
                        }
                        double ex = 0;
                        for (int k = 1; k <= 16; ++k) {
                            double prod = 1, dsum = 0;
                            for (int r = 0; r < ROWS; ++r) prod *= val[r][k];
                            for (int r = 0; r < ROWS; ++r) {
                                double other = der[r][k];
                                for (int q = 0; q < ROWS; ++q)
                                    if (q != r) other *= val[q][k];
                                dsum += other;
                            }
                            phi[size_t(j) * 17 + k] = prod;
                            if (k < 16) ex += -2 * beta[k] * dsum;
                        }
                        meanX[j] = ex;
                    }
            });
        for (auto& t : pool) t.join();
    }
    auto ph = [&](int j, int k) {
        k = ((k % 32) + 32) % 32;
        if (k > 16) k = 32 - k;
        return phi[size_t(j) * 17 + k];
    };
    // frozen[p][k]: k x = 0 mod 32 for every entry x of the cell in every row,
    // so the character of frequency k is the constant 1 at that position.
    vector<char> frozen(POS * 32, 1);
    for (int p = 0; p < POS; ++p)
        for (int k = 0; k < 32; ++k)
            for (int r = 0; r < ROWS && frozen[p * 32 + k]; ++r)
                for (int l = 0; l < N; ++l)
                    if ((k * int(cell(r, p)[l])) % 32 != 0) { frozen[p * 32 + k] = 0; break; }
    double EU = 0, EA = 0, EPar = 0, EW = 0, EX = 0, Vdiag = 0, Phi1 = 0, sumw = 0;
    double worst[17] = {0};
    for (int j = 0; j < NJ; ++j) {
        int w = weightOf(j % N);
        sumw += w;
        double a = 0, q = 0, v = 0;
        for (int k = 1; k < 32; ++k) {
            if (k == 16) continue;
            a += hhat[k] * ph(j, k);
            if (!frozen[(j / N) * 32 + k]) q += fabs(hhat[k] * ph(j, k));
            for (int l = 1; l < 32; ++l)
                if (l != 16) v += hhat[k] * hhat[l] * (ph(j, k + l) - ph(j, k) * ph(j, l));
        }
        for (int k = 1; k <= 16; ++k) worst[k] = max(worst[k], fabs(ph(j, k)));
        EA += w * a;
        Phi1 += w * q;
        Vdiag += w * w * v;
        EPar += w * ph(j, 16);
        EU += w * (hhat[0] + a + hhat[16] * ph(j, 16));
        EW += w * mean2[j];
        EX += w * meanX[j];
    }

    // Part B. Weighted Gram matrix of the signed-shift columns, exact.
    vector<int8_t> col(size_t(COLS) * NJ), colw(size_t(COLS) * NJ);
    for (int r = 0; r < ROWS; ++r)
        for (int m = 0; m < N; ++m)
            for (int p = 0; p < POS; ++p)
                for (int i = 0; i < N; ++i) {
                    int v = cell(r, p)[(i - m) & 255];
                    size_t at = size_t(r * N + m) * NJ + p * N + i;
                    col[at] = v;
                    colw[at] = v * weightOf(i);
                }
    vector<Z> gram(size_t(COLS) * COLS);
    {
        atomic<int> next(0);
        vector<thread> pool;
        for (unsigned th = 0; th < threads; ++th)
            pool.emplace_back([&] {
                for (int a; (a = next++) < COLS;)
                    for (int c = a; c < COLS; ++c) {
                        const int8_t* x = &colw[size_t(a) * NJ];
                        const int8_t* y = &col[size_t(c) * NJ];
                        int32_t acc = 0;
                        for (int j = 0; j < NJ; ++j) acc += int32_t(x[j]) * y[j];
                        gram[size_t(a) * COLS + c] = gram[size_t(c) * COLS + a] = acc;
                    }
            });
        for (auto& t : pool) t.join();
    }
    {
        ofstream g(out + ".gram", ios::binary);
        g.write(reinterpret_cast<const char*>(gram.data()), gram.size() * sizeof(Z));
    }
    vector<int8_t>().swap(col);
    vector<int8_t>().swap(colw);

    // Part C. Pair sum: for distinct coordinates and frequencies outside
    // {0,16}, |character| <= prod_r min(1, kappa * mean|cos|^31).
    double pairSum = 0, pairMax = 0;
    long long pairLarge = 0;
    if (pairs) {
        double classWeight[16] = {0};
        for (int k = 1; k < 32; ++k)
            if (k != 16) classWeight[k % 16] += fabs(hhat[k]);
        static double table[16][16][33 * 33];
        for (int a = 1; a < 16; ++a)
            for (int c = 1; c < 16; ++c)
                for (int x = -16; x <= 16; ++x)
                    for (int y = -16; y <= 16; ++y)
                        table[a][c][(x + 16) * 33 + y + 16] =
                            fabs(cos(PI * (a * x + c * y) / 16)) + 1e-15;
        // sign[v][a][c]: 1 where (k x + k' y) = 16 mod 32, k = a + 16 (v & 1),
        // k' = c + 16 (v >> 1). Used only when every entry is 0 mod 16.
        static uint8_t sign[4][16][16][33 * 33];
        for (int v = 0; v < 4; ++v)
            for (int a = 1; a < 16; ++a)
                for (int c = 1; c < 16; ++c)
                    for (int x = -16; x <= 16; ++x)
                        for (int y = -16; y <= 16; ++y) {
                            int e = (a + 16 * (v & 1)) * x + (c + 16 * (v >> 1)) * y;
                            sign[v][a][c][(x + 16) * 33 + y + 16] = ((e % 32) + 32) % 32 == 16;
                        }
        // signMax[o]: largest |K_31(o'; 126)| / C(126,31) over o' in {o-2, o-1, o}.
        assert(fam[0].free == WEIGHT && fam[0].bound == 126 && fam[0].tops.empty());
        const double mass0 = double(fam[0].count) / two98;
        double kraw[127], signMax[N + 1];
        for (int o = 0; o <= 126; ++o) {
            __int128 sum = 0;
            for (int i = 0; i <= min(o, WEIGHT); ++i) {
                if (WEIGHT - i > 126 - o) continue;
                __int128 term = (__int128)(b[o][i] * b[126 - o][WEIGHT - i]);
                sum += (i & 1) ? -term : term;
            }
            if (sum < 0) sum = -sum;
            kraw[o] = double(sum) / double(b[126][WEIGHT]) * (1 + 1e-12);
        }
        for (int o = 0; o <= N; ++o) {
            signMax[o] = 0;
            for (int q = max(0, o - 2); q <= min(o, 126); ++q) signMax[o] = max(signMax[o], kraw[q]);
        }
        double shiftWeight[N] = {0};
        for (int d = 0; d < N; ++d)
            for (int i = 0; i + d < N; ++i) shiftWeight[d] += weightOf(i) * weightOf(i + d);
        atomic<int> next(0);
        vector<double> part(threads, 0), top(threads, 0);
        vector<long long> large(threads, 0);
        vector<thread> pool;
        for (unsigned th = 0; th < threads; ++th)
            pool.emplace_back([&, th] {
                uint16_t idx[ROWS][N];
                char both[ROWS];
                for (int p; (p = next++) < POS;)
                    for (int q = p; q < POS; ++q)
                        for (int d = (q == p ? 1 : -(N - 1)); d < N; ++d) {
                            for (int r = 0; r < ROWS; ++r) {
                                both[r] = zero[r * POS + p] && zero[r * POS + q];
                                const int8_t* x = cell(r, p);
                                const int8_t* y = cell(r, q);
                                for (int n = 0; n < N; ++n)
                                    idx[r][n] = (x[n] + 16) * 33 + y[(n + d) & 255] + 16;
                            }
                            double local = 0;
                            for (int a = 1; a < 16; ++a)
                                for (int c = 1; c < 16; ++c) {
                                    if (frozen[p * 32 + a] || frozen[q * 32 + c]) continue;
                                    const double* t = table[a][c];
                                    double prod = 1;
                                    for (int r = 0; r < ROWS && prod > 1e-14; ++r) {
                                        if (both[r]) continue;
                                        double sum = 0;
                                        for (int n = 0; n < N; ++n) sum += t[idx[r][n]];
                                        if (sum >= N - 1e-9) {
                                            double worstSign = 0;
                                            for (int v = 0; v < 4; ++v) {
                                                int odd = 0;
                                                for (int n = 0; n < N; ++n) odd += sign[v][a][c][idx[r][n]];
                                                worstSign = max(worstSign, signMax[odd]);
                                            }
                                            prod *= min(1.0, (mass0 * worstSign + (1 - mass0)) * (1 + 1e-12));
                                            continue;
                                        }
                                        double mu = min(1.0, sum / N);
                                        double m2 = mu * mu, m4 = m2 * m2, m8 = m4 * m4, m16 = m8 * m8;
                                        prod *= min(1.0, kappa * m16 * m8 * m4 * m2 * mu * (1 + 1e-12));
                                    }
                                    local += classWeight[a] * classWeight[c] * prod;
                                    top[th] = max(top[th], prod);
                                    if (prod > 1e-6) ++large[th];
                                }
                            part[th] += 2 * shiftWeight[abs(d)] * local;
                        }
            });
        for (auto& t : pool) t.join();
        for (unsigned th = 0; th < threads; ++th) {
            pairSum += part[th];
            pairMax = max(pairMax, top[th]);
            pairLarge += large[th];
        }
    }

    // Part D. Samples of raw proposals, exact integers.
    vector<Z> rec(size_t(samples) * 7);
    {
        const U128 limit = U128(1) << 98;
        vector<thread> pool;
        for (int st = 0; st < STREAMS; ++st)
            pool.emplace_back([&, st] {
                mt19937_64 rng(20261219 + 1000003ULL * st);
                vector<int> order(N), pos(WEIGHT), z(NJ);
                for (int t = st; t < samples; t += STREAMS) {
                    fill(z.begin(), z.end(), 0);
                    for (int r = 0; r < ROWS; ++r) {
                        while (true) {
                            iota(order.begin(), order.end(), 0);
                            for (int i = 0; i < WEIGHT; ++i) {
                                int j = i + int(rng() % uint64_t(N - i));
                                swap(order[i], order[j]);
                                pos[i] = order[i];
                            }
                            sort(pos.begin(), pos.end());
                            U128 rank = 0;
                            for (int i = 0; i < WEIGHT; ++i) rank += b[pos[i]][i + 1];
                            if (rank < limit) break;
                        }
                        for (int k : pos) {
                            int sign = (rng() & 1) ? 1 : -1;
                            if (zero[r * POS]) {
                                bool any = false;
                                for (int p = 0; p < POS && !any; ++p) any = !zero[r * POS + p];
                                if (!any) continue;
                            }
                            for (int p = 0; p < POS; ++p) {
                                if (zero[r * POS + p]) continue;
                                const int8_t* x = &s[(size_t(r) * POS + p) * N];
                                int* y = &z[p * N];
                                for (int l = 0; l < N - k; ++l) y[l + k] += sign * x[l];
                                for (int l = N - k; l < N; ++l) y[l + k - N] -= sign * x[l];
                            }
                        }
                    }
                    Z pass = 1, w = 0, lo = 0, hi = 0, par = 0, cross = 0, big = 0;
                    for (int j = 0; j < NJ; ++j) {
                        int v = z[j], a = balanced(v), h = (v - a) / 32, wt = weightOf(j % N);
                        if (v < -528 || v > 495) pass = 0;
                        big = max<Z>(big, abs(v));
                        w += Z(wt) * v * v;
                        lo += Z(wt) * a * a;
                        hi += Z(wt) * h * h;
                        par += (v & 1) ? -wt : wt;
                        cross += Z(wt) * v * a;
                    }
                    Z* o = &rec[size_t(t) * 7];
                    o[0] = pass; o[1] = w; o[2] = lo; o[3] = hi; o[4] = par; o[5] = cross; o[6] = big;
                }
            });
        for (auto& t : pool) t.join();
        ofstream g(out + ".samples", ios::binary);
        g.write(reinterpret_cast<const char*>(rec.data()), rec.size() * sizeof(Z));
    }

    FILE* c = fopen((out + ".cert").c_str(), "w");
    fprintf(c, "input %s\nE3 %lld\nsamples %d\nfamilies %zu\n", argv[1], e3, samples, fam.size());
    for (auto& g : fam) {
        fprintf(c, "family free %d bound %d mass %.17g tops", g.free, g.bound, double(g.count) / two98);
        for (int m : g.tops) fprintf(c, " %d", m);
        fprintf(c, "\n");
    }
    fprintf(c, "kappa %.17g\nsum_weights %.17g\n", kappa, sumw);
    fprintf(c, "EU %.17g\nEA %.17g\nEPar %.17g\nEW %.17g\nEX %.17g\n", EU, EA, EPar, EW, EX);
    fprintf(c, "EH %.17g\n", (EW + EU - 2 * EX) / 1024);
    fprintf(c, "Vdiag %.17g\nPhi1 %.17g\n", Vdiag, Phi1);
    fprintf(c, "pairs %d\npairSum %.17g\npairMax %.17g\npairLarge %lld\n", int(pairs), pairSum, pairMax, pairLarge);
    fprintf(c, "worst_character");
    for (int k = 1; k <= 16; ++k) fprintf(c, " %.6g", worst[k]);
    fprintf(c, "\n");
    fclose(c);
}
