#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <cassert>
#include <cstring>
#ifdef NDEBUG
#error Enable assertions for the replay
#endif
#include <complex>
#include <cstdint>
#include <cstdio>
#include <random>
#include <string>
using namespace std;
using z = complex<double>;
using uint128 = unsigned __int128;
static int8_t Y[30][1024][128], x[12 * 65536];
static int16_t out[1024][128];
static int masks[30][128];
static uint128 choose[129][32];
static void load(const string &name, void *v, size_t n) {
  auto f = fopen(name.c_str(), "rb");
  assert(f);
  assert(fread(v, 1, n, f) == n);
  fclose(f);
}
static void pack(int8_t *y, int *d) {
  for (int i = 0; i < 128; i++) {
    int a = 4 * (i % 16), j = i / 16 % 4;
    y[i] = !j       ? d[a + i / 64 * 64]
           : i < 64 ? d[a + j] + d[a + 68 - j]
                    : d[a + 64 + j] - d[a + 4 - j];
  }
}
static int sample(const string &path, mt19937_64 &rng, bool check) {
  FILE *f = nullptr;
  if (check) {
    f = fopen((path + "/L2_n0_mask").c_str(), "rb");
    assert(f);
  }
  memset(masks, 0, sizeof(masks));
  memset(out, 0, sizeof(out));
  for (int r = 0; r < 30; r++) {
    int entries[31][2];
    if (check) {
      int n;
      assert(fread(&n, 4, 1, f) == 1 && n == 31);
      assert(fread(entries, 8, 31, f) == 31);
    } else {
      uint128 rank = rng();
      rank |= uint128(rng() & ((1ull << 34) - 1)) << 64;
      auto signs = rng();
      int p = 127;
      for (int k = 31; k > 0; --k) {
        while (choose[p][k] > rank)
          --p;
        entries[k - 1][0] = p;
        entries[k - 1][1] = ((signs >> (k - 1)) & 1) ? -1 : 1;
        rank -= choose[p--][k];
      }
      assert(!rank);
    }
    for (auto &a : entries) {
      int i = a[0], sign = a[1];
      assert(i >= 0 && i < 128 && abs(sign) == 1);
      masks[r][i] = sign;
      for (int k = 0; k < 1024; ++k) {
        auto d = out[k];
        auto s = Y[r][k];
        for (int j = 0; j < i; ++j)
          d[j] -= sign * s[128 + j - i];
        for (int j = i; j < 128; ++j)
          d[j] += sign * s[j - i];
      }
    }
  }
  if (f)
    fclose(f);
  int mh = 0;
  for (int k = 0; k < 1024; k++) {
    int dig[3][128];
    for (int i = 0; i < 128; i++) {
      int v = out[k][i];
      if (v < -2184 || v > 1911)
        return -1;
      for (int t = 0; t < 3; t++) {
        dig[t][i] = ((v + 8) & 15) - 8;
        v = (v + 8) >> 4;
      }
      assert(v == 0);
    }
    for (int t = 0; t < 3; t++) {
      int8_t y[128];
      pack(y, dig[t]);
      int8_t *dest = x + 128 * (k * 3 + t);
      if (check)
        assert(!memcmp(y, dest, 128));
      memcpy(dest, y, 128);
      if (t)
        for (auto v : y)
          mh += v * v;
    }
  }
  if (!check)
    for (int k = 5712; k < 5904; k++) {
      int d[128];
      for (int t = 0; t < 128; t += 64) {
        auto b = rng();
        for (int j = 0; j < 64; j++)
          d[t + j] = -int((b >> j) & 1);
      }
      pack(x + 128 * k, d);
    }
  return mh;
}
int main(int ac, char **av) {
  choose[0][0] = 1;
  for (int i = 1; i <= 128; i++)
    for (int j = 0; j <= 31; j++)
      choose[i][j] = j ? choose[i - 1][j] + choose[i - 1][j - 1] : 1;
  assert(ac > 3);
  int n = 48;
  mt19937_64 rng(strtoull(av[2], nullptr, 10));
  for (int a = 3; a < ac; a++) {
    string path = av[a];
    load(path + "/L2_n0_input.i8", Y, 3908608);
    load(path + "/L3_n0_input.i8", x, 5904 * 128);
    double vec[30][128], w[128] = {}, v = 0;
    z m = 0;
    for (int k = 0; k < 128; k++)
      m += polar(1., M_PI * k / 128) *
           ((k < 16 || (k >= 64 && k < 80)) ? -.5 : (k < 64 ? -1. : 0.));
    double coeff = 3.5 * .625 * (4 * .625 + 1.05 + 4 + .53 * 272. / 512.) /
                   (6 * .625 * .625 + 1.05 * 1.05 + 4 + .53 * .53) / 256e6;
    for (int i = 0; i < 128; i++) {
      double c = real(conj(m) * polar(1., M_PI * i / 128)) * coeff;
      int a = 4 * (i % 16), b = i / 16 % 4;
      if (!b)
        w[a + i / 64 * 64] += c;
      else if (i < 64) {
        w[a + b] += c;
        w[a + 68 - b] += c;
      } else {
        w[a + 64 + b] += c;
        w[a + 4 - b] -= c;
      }
    }
    for (int r = 0; r < 30; r++) {
      double sum[128] = {};
      for (int j = 0; j < 1024; j++)
        for (int k = 0; k < 128; k++)
          sum[k] += Y[r][j][k];
      for (int i = 0; i < 128; i++) {
        double y = 0;
        for (int j = 0; j < 128; j++)
          y += w[j] * (j < i ? -sum[j + 128 - i] : sum[j - i]);
        vec[r][i] = y;
        v += y * y * .2625;
      }
    }
    for (int step = 0; step <= atoi(av[1]); step++) {
      int mh = sample(path, rng, step == 0);
      if (mh < 0) {
        printf("%s %d fail\n", av[a], step);
        continue;
      }
      double ell = 0;
      for (int r = 0; r < 30; r++)
        for (int i = 0; i < 128; i++)
          ell += vec[r][i] * masks[r][i];
      double chk = 0;
      for (int j = 0; j < 1024; j++)
        for (int i = 0; i < 128; i++)
          chk += out[j][i] * w[i];
      assert(abs(chk - ell) < 1e-9);
      double gramBlocks[8] = {};
      double F2 = 0, trp = 0, large = 0, sub = 0, K = 0, rres = 0, direct = 0;
      double op = 0, prices[5] = {}, diag[48] = {}, lm = 0;

      for (int freq = 1; freq < 32; freq += 2) {
        z A[48 * 2048], G[48 * 48], ph[128];
        for (int k = 0; k < 128; k++)
          ph[k] = polar(1., M_PI * freq * k / 128);
        for (int mode = 1; mode >= 0; mode--) {
          for (int r = 0; r < 12; r++)
            for (int j = 0; j < 512; j++) {
              int p = 512 * r + j;
              for (int h = 0; h < 4; h++) {
                z y = 0.;
                for (int k = h; k < 128; k += 4) {
                  double m =
                      (k < 16 || (k >= 64 && k < 80)) ? -.5 : (k < 64 ? -1 : 0);
                  bool mean = p >= 3312 && p < 5712;
                  if (mode > 0 && p < 3072 && p % 3 == 0 && j < 510 &&
                      !(j >= 16 * 8 && j < 17 * 8))
                    mean = true;
                  double c = mean ? m : double(x[128 * p + k]);
                  y += ph[k] * c;
                  if (mode && freq == 1)
                    for (int t = 0; t < 4; t++)
                      diag[4 * r + t] += c * c * ((h + t) % 4 ? 2. : 1.);
                }
                for (int s = 0; s < 4; s++)
                  A[(4 * r + s) * 2048 + 4 * j + (h + s) % 4] =
                      sqrt((h + s) % 4 ? 2. : 1.) * ph[s] * y;
              }
            }
          if (mode)
            for (int c = 0; c < 3; c++) {
              z H[48 * 2048], T[48 * 48];
              for (int i = 0; i < 48; i++)
                for (int j = 0; j < 2048; j++) {
                  int b = i / 4, k = j / 4;
                  double scale = b >= 6 ? 3.25 : b % 3 == c ? 36. : 6.5;
                  H[i * 2048 + j] = ((k % 3 == c) && (k < 510) && (k / 8 != 16))
                                        ? sqrt(scale) * A[i * 2048 + j]
                                        : 0.;
                }
              cblas_zherk(CblasColMajor, CblasUpper, CblasConjTrans, n, 2048,
                          1., H, 2048, 0., T, n);
              z w[2000];
              double rw[500], e[48];
              int l = 2000, info;
              char v = 'N', u = 'U';
              zheev_(&v, &u, &n, (__LAPACK_double_complex *)T, &n, e,
                     (__LAPACK_double_complex *)w, &l, rw, &info);
              assert(!info);
              op = max(op, e[47] / 1e6);
            }
          cblas_zherk(CblasColMajor, CblasUpper, CblasConjTrans, n, 2048, 1., A,
                      2048, 0., G, n);
          z vec[48];
          double len = 0;
          for (int i = 0; i < 48; i++) {
            vec[i] = conj(ph[i % 4]) * (i < 24   ? .625
                                        : i < 28 ? 1.05
                                        : i < 44 ? 1.
                                                 : .53);
            len += norm(vec[i]);
          }
          for (auto &v : vec)
            v /= sqrt(len);
          z bvec[48] = {};
          double dot = 0, sqv = 0;
          if (freq == 1) {
            for (int i = 0; i < 48; i++)
              for (int j = 0; j < 48; j++)
                bvec[i] +=
                    ((i <= j ? G[48 * j + i] : conj(G[48 * i + j])) / 1e6 -
                     double(i == j && i < 24) * 1.5) *
                    vec[j];
            for (int i = 0; i < 48; i++) {
              dot += real(conj(vec[i]) * bvec[i]);
              sqv += norm(bvec[i]);
            }
            if (mode)
              K = dot;
            else {
              direct = dot;
              rres = sqv - dot * dot;
            }
          }
          if (!mode) {
            for (int i = 0; i < 48; i++) {
              for (int j = i; j < 48; j++) {
                z entry = G[48 * j + i] / 1e6;
                if (i == j) {
                  gramBlocks[i < 24 ? 0 : i < 28 ? 1 : 2] += 2 * real(entry);
                  entry -= i < 24 ? 2.9 : i < 28 ? 1.4 : 0;
                }
                if (freq == 1)
                  entry -= 23. * vec[i] * conj(vec[j]);
                int block = i < 24   ? (j < 24   ? 3
                                        : j < 28 ? 4
                                                 : 5)
                            : i < 28 ? (j < 28 ? 6 : 5)
                                     : 7;
                gramBlocks[block] += (i == j ? 2 : 4) * norm(entry);
              }
            }
            z raw[48 * 48];
            memcpy(raw, G, sizeof(G));
            for (int i = 0; i < 24; i++)
              raw[i * 48 + i] -= 1500000.;
            z wr[2000];
            double rwr[500], er[48];
            int lr = 2000, inforet;
            char vr = 'N', ur = 'U';
            zheev_(&vr, &ur, &n, (__LAPACK_double_complex *)raw, &n, er, wr,
                   &lr, rwr, &inforet);
            assert(!inforet);
            if (freq == 1) {
              lm = er[47] / 1e6;
            }
            for (int i = 0; i < (freq == 1 ? 47 : 48); i++) {
              double v = max(0., er[i] / 1e6);
              large = max(large, v);
              trp += 2 * v;
              F2 += 2 * v * v;
            }
            for (int i = 0; i < 48; i++)
              for (int j = i; j < 48; j++) {
                G[48 * j + i] =
                    G[48 * j + i] / 1e6 - double(i == j && i < 24) * 1.5;
                if (freq == 1)
                  G[48 * j + i] += -vec[i] * conj(bvec[j]) -
                                   bvec[i] * conj(vec[j]) +
                                   dot * vec[i] * conj(vec[j]);
              }
            z w[2000];
            double rw[500], e[48];
            int l = 2000, info;
            char v = 'N', u = 'U';
            zheev_(&v, &u, &n, (__LAPACK_double_complex *)G, &n, e,
                   (__LAPACK_double_complex *)w, &l, rw, &info);
            assert(!info);
            sub = max(sub, e[47]);
            continue;
          }
          for (int i = 0; i < 48; i++)
            for (int j = i; j < 48; j++) {
              z b = G[48 * j + i] / 1e6;
              if (i == j && i < 24) {
                int r = i / 4;
                int cells = 0;
                for (int k = 0; k < 510; k++)
                  if ((512 * r + k) % 3 == 0 && k / 8 != 16)
                    cells++;
                b -= 2.9 - 392. * 21 * cells / 1e6;
              }
              if (freq == 1)
                b -= 23. * vec[i] * conj(vec[j]);
              int p = i >= 24                      ? 3
                      : j >= 24                    ? 2
                      : (i / 4) % 3 == (j / 4) % 3 ? 0
                                                   : 1;
              prices[p] += (i == j ? 2 : 4) * norm(b);
            }
        }
      }
      double ot = 0;
      for (int i = 24; i < 48; i++)
        ot += 32 * diag[i] / 1e6;
      double cost = 2.2 * prices[0] + 2.6 * (prices[1] + prices[2]) + prices[3];
      assert(large <= lm);
      printf("%s %d %d %.6f %.6f %.6f %.6f %.6f %.6f %.6f %.6f %.6f %.9f %.9f "
             "%.9f %.9f",
             path.substr(path.rfind('/') + 1).c_str(), step, mh, ot, op, cost,
             sub, K + rres / 17, lm, large, trp, F2, v, ell, direct, rres);
      for (double y : gramBlocks)
        printf(" %.8f", y);
      puts("");
    }
  }
}
