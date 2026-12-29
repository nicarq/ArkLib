#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <cassert>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstring>
#ifdef NDEBUG
#error Enable assertions for the replay
#endif
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <vector>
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
static double openingLog() {
  z M = 0, u[128] = {};
  for (int i = 0; i < 128; i++) {
    z p = polar(1., M_PI * i / 128);
    int j = i / 16 % 4, b = 4 * (i % 16);
    if (!j)
      u[b + i / 64 * 64] += p;
    else if (i < 64) {
      u[b + j] += p;
      u[b + 68 - j] += p;
    } else {
      u[b + 64 + j] += p;
      u[b + 4 - j] -= p;
    }
  }
  for (z p : u)
    M -= .5 * p;
  double coeff = 2 * 3 * 1.75e-6 / 7.72715 * 1.05 *
                 (4 + 1.05 + 4 * .625 + .53 - 2 * .625 * 17 / 256);
  map<vector<int>, double> groups;
  double score = 0;

  for (int r = 0; r < 30; r++)
    if (r < 24 || r == 29) {
      int sums[128] = {};
      for (int k = 0; k < 8; k++) {
        auto row = x + (3072 + 8 * r + k) * 128;
        for (int i = 0; i < 128; i++) {
          int j = i / 16 % 4, b = 4 * (i % 16);
          if (!j)
            sums[b + i / 64 * 64] += 2 * row[i];
          else if (i < 64) {
            sums[b + j] += row[i];
            sums[b + 68 - j] += row[i];
          } else {
            sums[b + 64 + j] += row[i];
            sums[b + 4 - j] -= row[i];
          }
        }
      }
      for (int i = 0; i < 128; i++) {
        vector<int> col;
        int d = 0, s = 0;
        for (int j = 1; j < 1024; j++) {
          int diff = Y[r][j][i] - Y[r][0][i];
          col.push_back(diff);
          d = gcd(d, abs(diff));
          if (!s && diff)
            s = diff > 0 ? 1 : -1;
        }
        double w = coeff * real(conj(M) * u[i]);
        assert(sums[i] % 2 == 0);

        if (!s) {
          continue;
        }
        for (auto &v : col)
          v = v * s / d;
        groups[col] += abs(w);
        score += w * (sums[i] / 2 + 4);
      }
    }
  double v = 0;
  for (auto &[k, a] : groups)
    v += a * a;
  return log1p(score + .6 * score * score) -
         log1p(.000005 + .6 * (170.00001 * v + 1e-9));
}
static double supportLog(const double (&vec)[30][128]) {
  double allCost = 0;
  for (int r = 0; r < 30; r++)
    if (r < 24 || r == 29) {
      long double dp[129][32] = {}, site[128];
      dp[0][0] = 1;
      for (int i = 0; i < 128; i++) {
        double w = vec[r][i];
        double x = sinh(3 * w),
               g = x * x < .5 ? -.5 * log(1 - x * x) : log(2 * abs(x));
        site[i] = exp(g * 32);
        for (int k = 0; k < 32; k++)
          dp[i + 1][k] = dp[i][k] + (k ? site[i] * dp[i][k - 1] : 0);
      }
      uint128 L = uint128(1) << 98;
      int j = 127;
      long double sum = 0, weight = 1;
      for (int k = 31; k >= 1 && L; k--) {
        while (choose[j][k] > L)
          --j;
        sum += weight * dp[j][k];
        weight *= site[j];
        L -= choose[j][k];
        --j;
      }
      assert(!L);
      double z = log(double(sum / ldexp(1.L, 98))) / 32;

      allCost += z;
    }
  return allCost;
}
static double digitProjection(const double (&w)[128]) {
  double ans = 0;
  for (auto &col : out)
    for (int i = 0; i < 128; i++) {
      int y = col[i], lo = ((y + 8) & 15) - 8, q = (y + 8) >> 4,
          mid = ((q + 8) & 15) - 8, hi = (q + 8) >> 4;
      assert(lo + 16 * mid + 256 * hi == y);
      ans += w[i] * 256 * (lo + mid + hi + 1 - 8.5 / 256);
    }
  return ans;
}
int main(int ac, char **av) {
  choose[0][0] = 1;
  for (int i = 1; i <= 128; i++)
    for (int j = 0; j <= 31; j++)
      choose[i][j] = j ? choose[i - 1][j] + choose[i - 1][j - 1] : 1;
  mt19937_64 rng(strtoull(av[2], nullptr, 10));
  for (int a = 3; a < ac; a++) {
    string path = av[a];
    load(path + "/L2_n0_input.i8", Y, 3908608);
    load(path + "/L3_n0_input.i8", x, 5904 * 128);
    double vec[30][128], w[128] = {};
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
      }
    }
    const double opening = openingLog(), support = supportLog(vec);
    for (int step = 0; step <= atoi(av[1]); step++) {
      int mh = sample(path, rng, step == 0);
      if (mh < 0) {
        printf("%s %d fail\n", path.substr(path.rfind('/') + 1).c_str(), step);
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
      static int16_t t[1024][128];
      memcpy(t, out, sizeof(t));
      int v[128][640] = {}, e[128] = {}, n1[128] = {}, n2[128] = {},
          mu[128] = {}, over[128] = {};
      for (int r = 24; r <= 28; r++) {
        for (int j = 0; j < 128; j++)
          if (masks[r][j]) {
            int c = masks[r][j];
            for (int k = 0; k < 1024; k++) {
              auto d = t[k];
              auto s = Y[r][k];
              for (int h = 0; h < j; h++)
                d[h] += c * s[128 + h - j];
              for (int h = j; h < 128; h++)
                d[h] -= c * s[h - j];
            }
            for (int i = 0; i < 128; i++)
              over[i] += !!masks[r][(i + j) & 127];
          }
        for (int i = 0; i < 128; i++) {
          int *row = &v[i][(r - 24) * 128];
          for (int a = 0; a < 128; a++) {
            int s = a <= i ? masks[r][i - a] : -masks[r][128 + i - a];
            int b = 4 * (a % 16), j = a / 16 % 4;
            if (!j)
              row[b + a / 64 * 64] += s;
            else if (a < 64) {
              row[b + j] += s;
              row[b + 68 - j] += s;
            } else {
              row[b + 64 + j] += s;
              row[b + 4 - j] -= s;
            }
          }
        }
      }
      double G = .993612, gl = .99348;
      static double hiG[230000], lowg[230000], tt[4][512],
          amp[] = {0, 2.578, 1.305, .881, .669, .541, .457, .396};
      static bool init = false;
      if (!init) {
        hiG[0] = lowg[0] = 1;
        for (int k = 1; k < 230000; k++) {
          hiG[k] = k > 5000 ? 1e-13 : hiG[k - 1] * G;
          lowg[k] = k > 5000 ? 0 : lowg[k - 1] * gl;
        }
        for (int h = 1; h <= 3; h++) {
          z ff = 0;
          for (int i = 0; i < 256; i++) {
            double y = ((i + 136) % 256) / 16 - 7.5;
            ff += polar(1., -h * M_PI * i / 128) * y / 256.;
          }
          for (int i = 0; i < 512; i++)
            tt[h][i] = 2 * real(ff * polar(1., h * M_PI * i / 256));
        }
        init = true;
      }
      double gain = 0, reserve = 0;
      z sg[128] = {}, M0 = 0;
      for (int i = 0; i < 128; i++) {
        z p = polar(1., M_PI * i / 128);
        int u = 4 * (i % 16), j = i / 16 % 4;
        if (!j)
          sg[u + 64 * (i / 64)] += p;
        else if (i < 64) {
          sg[u + j] += p;
          sg[u + 68 - j] += p;
        } else {
          sg[u + 64 + j] += p;
          sg[u + 4 - j] -= p;
        }
      }
      for (auto u : sg)
        M0 -= .5 * u;
      double rs = .625, d2 = 6 * rs * rs + 1.05 * 1.05 + 4 + .53 * .53,
             t0 = 3 * 1.75e-6 / d2;
      z hiA[1024], hiB[1024], lowcv[1024], midcv[1024], mbar[1024];
      static double baseR[128][128], baseI[128][128];
      double excessvar = 0, diag[128];
      double mv = 0, sigma = 0;
      static double rr[1024][128], ii[1024][128], dd[1024][128], cx[512],
          sy[512], dg[512];
      static double kr[128][128], ki[128][128];
      double costvar[1024] = {};
      z p1 = 0, p2 = 0;
      for (int i = 0; i < 256; i++) {
        double u = ((i + 136) % 256) / 16 - 7.5;
        p1 += polar(1., -M_PI * i / 128) * u / 256.;
        p2 += polar(1., -M_PI * i / 128) * u * u / 256.;
      }
      for (int i = 0; i < 512; i++) {
        auto phase = polar(1., M_PI * i / 256);
        cx[i] = real(phase * p1);
        sy[i] = imag(phase * p1);
        dg[i] = 2 * real(phase * p2);
      }
      double phlog[5] = {};
      for (int i = 1; i <= 4; i++)
        phlog[i] = log(sin(i * M_PI / 16) / (16 * sin(i * M_PI / 256)));
      double fh[128][4];
      for (int j = 0; j < 640; j++) {
        for (int i = 0; i < 128; i++) {
          auto y = v[i][j];
          mu[i] -= y;
          e[i] += y * y;
          n1[i] += abs(y) == 1;
          n2[i] += abs(y) == 2;
        }
        complex<double> raw = 0;
        for (int i = 0; i < 128; i++)
          raw += sg[i] * double(v[i][j]);
        sigma += 2 * 21.25 * norm(raw) * rs * rs / 65536.;
      }
      for (int i = 0; i < 128; i++) {
        double u1 = hiG[e[i]];
        mv += norm(sg[i]) *
              (diag[i] = 21.25 + 2 * .158 * u1 + 2 * 3.16 * pow(u1, 4) +
                         79 * pow(u1, 9) + 79 * pow(.64, 155));
        for (int h = 1; h <= 3; h++) {
          double coeff = 1;
          for (int j = 1; j <= 2; j++) {
            double x = h * j * M_PI / 256;
            coeff *= pow(sin(16 * x) / (16 * sin(x)), j == 1 ? n1[i] : n2[i]);
          }
          fh[i][h] = coeff;
        }
        for (int j = 0; j < i; j++) {
          int c = 0;
          for (int h = 0; h < 640; h++)
            c += v[i][h] * v[j][h];
          c = abs(c);
          int q = e[i] + e[j], r0 = min(e[i], e[j]);
          double val =
              .001 + 28 * 28 * (pow(.64, 155 - over[i - j]) + pow(.64, 155));
          double t1 = 0, t2 = 0;
          for (int k = 0; k < 640; k++) {
            t1 += phlog[abs(v[i][k] + v[j][k])];
            t2 += phlog[abs(v[i][k] - v[j][k])];
          }
          double a = exp(t1) - fh[i][1] * fh[j][1],
                 b = exp(t2) - fh[i][1] * fh[j][1];
          baseR[i][j] = baseR[j][i] = 2 * (a + b);
          baseI[i][j] = baseI[j][i] = 2 * (b - a);
          double d = 2 * real(conj(sg[i]) * sg[j]);
          kr[i][j] = kr[j][i] = d * (a + b);
          ki[i][j] = ki[j][i] = d * (b - a);

          val +=
              2 * .032 * .032 * (hiG[q - 2 * c] + hiG[q + 2 * c] + 2 * hiG[q]);
          for (int h = 1; h <= 7; h++)
            for (int l = h; l <= 7; l++)
              if (l > 1) {
                int k = h * h * q + (l * l - h * h) * r0,
                    a = max(16, (h + l) * (h + l)), z0 = 2 * h * l * c;
                val += (h == l ? 2 : 4) * amp[h] * amp[l] *
                       (2 * hiG[k] + hiG[(k + z0) * 16 / a] +
                        hiG[max(0, k - z0) * 16 / a]);
              }
          excessvar +=
              2 *
              (abs(sg[i]) * abs(sg[j]) - .5 * abs(real(conj(sg[i]) * sg[j]))) *
              val;
          mv += 2 * abs(real(conj(sg[i]) * sg[j])) * val;
        }
      }
      for (int r = 0; r < 30; r++)
        for (int i = 0; i < 128; i++)
          if (masks[r][i]) {
            double y = vec[r][i];
            if (r >= 24 && r <= 28) {
              y = 0;
              for (int j = 0; j < 128; j++) {
                int k = (j - i + 128) % 128;
                double m =
                    (k < 16 || (k >= 64 && k < 80)) ? -.5 : (k < 64 ? -1. : 0.);
                y += w[j] * 1024 * (j < i ? -m : m);
              }
            }
            gain += y * masks[r][i];
            reserve += log(cosh(3 * y));
          }
      for (int k = 0; k < 1024; k++) {
        z u = 0, vv = 0, mm = 0, HH = 0, zz = 0;
        for (int i = 0; i < 128; i++) {
          int y = out[k][i], l = ((y + 8) & 15) - 8,
              m = ((((y + 8) >> 4) + 8) & 15) - 8;
          int h1 = (2 * t[k][i] + mu[i]) & 511;
          rr[k][i] = cx[h1];
          ii[k][i] = sy[h1];
          costvar[k] += norm(sg[i]) * dg[h1] * fh[i][1];
          HH += sg[i] * (((y + 136) >> 8) - 8.5 / 256.);
          zz += sg[i] * (t[k][i] + mu[i] * .5) / 256.;
          u += sg[i] * (l + .5);
          vv += sg[i] * (m + .5);
          for (int h = 1; h <= 3; h++)
            mm += sg[i] * (fh[i][h] * tt[h][(2 * t[k][i] + mu[i]) & 511]);
        }
        hiA[k] = HH * rs;
        hiB[k] = rs * (zz - mm / 16.);
        lowcv[k] = u * rs;
        midcv[k] = vv * rs;
        mbar[k] = mm * rs;
      }
      cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 1024, 128, 128, 1,
                  &rr[0][0], 128, &kr[0][0], 128, 0, &dd[0][0], 128);
      for (int k = 0; k < 1024; k++)
        for (int i = 0; i < 128; i++)
          costvar[k] += rr[k][i] * dd[k][i];
      cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 1024, 128, 128, 1,
                  &ii[0][0], 128, &ki[0][0], 128, 0, &dd[0][0], 128);
      for (int k = 0; k < 1024; k++)
        for (int i = 0; i < 128; i++)
          costvar[k] += ii[k][i] * dd[k][i];
      double directional[1024];
      z pcov[1024] = {};
      for (int part = 0; part < 2; part++) {
        for (int i = 0; i < 128; i++)
          for (int j = 0; j < 128; j++) {
            double w = part ? imag(sg[i] * sg[j]) : real(sg[i] * sg[j]);
            kr[i][j] = baseR[i][j] * w;
            ki[i][j] = baseI[i][j] * w;
          }
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 1024, 128, 128,
                    1, &rr[0][0], 128, &kr[0][0], 128, 0, &dd[0][0], 128);
        for (int k = 0; k < 1024; k++)
          for (int i = 0; i < 128; i++) {
            pcov[k] += z(part == 0, part == 1) * rr[k][i] * dd[k][i];
            if (!part)
              pcov[k] += sg[i] * sg[i] *
                         (diag[i] + dg[(2 * t[k][i] + mu[i]) & 511] * fh[i][1]);
          }
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 1024, 128, 128,
                    1, &ii[0][0], 128, &ki[0][0], 128, 0, &dd[0][0], 128);
        for (int k = 0; k < 1024; k++)
          for (int i = 0; i < 128; i++)
            pcov[k] += z(part == 0, part == 1) * ii[k][i] * dd[k][i];
      }
      for (int k = 0; k < 1024; k++)
        directional[k] =
            rs * rs * ((mv + costvar[k] + abs(pcov[k])) * .5 + excessvar);
      double wordScale = 2 * 3 * 1.75e-6 / 7.72715 * 1.05 *
                         (4 + 1.05 + 4 * .625 + .53 - 2 * .625 * 17 / 256);
      double l[3] = {}, d[3] = {};
      map<vector<int>, int> groups;
      for (int p = 0; p < 432; p++) {
        int r = p / 8;
        int b = p >= 240 ? 2 : r >= 12 && r < 16 ? 1 : 0;
        auto row = x + 128 * (b == 2 ? 5712 + p - 240 : 3072 + p);
        int digs[128] = {};
        for (int i = 0; i < 128; i++) {
          int j = i / 16 % 4, t = 4 * (i % 16);
          if (!j)
            digs[t + i / 64 * 64] += 2 * row[i];
          else if (i < 64) {
            digs[t + j] += row[i];
            digs[t + 68 - j] += row[i];
          } else {
            digs[t + 64 + j] += row[i];
            digs[t + 4 - j] -= row[i];
          }
        }
        for (int i = 0; i < 128; i++) {
          assert(digs[i] % 2 == 0);
          int v = digs[i] / 2;
          if (b == 1 && p % 8 == 0 && step == 0) {
            vector<int> col;
            int g = 0, sign = 0;
            for (int j = 1; j < 1024; j++) {
              int y = Y[r][j][i] - Y[r][0][i];
              col.push_back(y);
              g = gcd(g, abs(y));
              if (y && !sign)
                sign = y > 0 ? 1 : -1;
            }
            assert(g);
            for (auto &a : col)
              a = a * sign / g;
            assert(!groups[col]++);
          }
          double w = wordScale * real(conj(M0) * sg[i]);
          l[b] += w * (v + .5) * (b == 2 ? .53 / 1.05 : 1.);
          d[b] += (v * v - (b == 2 ? .5 : 21.5)) * (i % 4 ? 2 : 1);
        }
      }

      double centered = 0;
      double Ray = 0, price = 0, linear = 0, mp = 0;
      mv *= rs * rs;
      double op = .079, h = .62, hh = .1, loww = .28,
             alpha = (1 - op) * 510 / 512;
      double dO = 1 - 2 * 1.05 * 1.05 * 112 * 21.25 * t0 / op;
      price = op * (log(1.015) - 40 * log(dO));
      for (int j = 0; j < 512; j++) {
        double tt0 = t0 / alpha / (j >= 192 && j < 232 ? dO : 1);
        double d = 1 - 2 * tt0 * 1925 / loww, s = tt0 / d / h;
        z q = (4 + 1.05 + 4 * rs + .53 * (j < 272) - 2 * rs * 17 / 256) * M0;
        for (int rw : {6, 11})
          if ((rw == 6 && j < 240 && !(j >= 192 && j < 232)) ||
              (rw == 11 && j >= 80 && j < 272)) {
            z obs = 0;
            for (int i = 0; i < 128; i++)
              obs += double(x[128 * (512 * rw + j) + i]) *
                     polar(1., M_PI * i / 128);
            q += (obs - M0) * (rw == 6 ? 1.05 : .53);
          }
        double Vhigh = 0, Rhigh = 0;
        z zz = q;
        if (j >= 192 && j < 232) {
          z obs = 0;
          for (int i = 0; i < 128; i++)
            obs +=
                double(x[128 * (512 * 6 + j) + i]) * polar(1., M_PI * i / 128);
          zz += (obs - M0) * 1.05;
        }
        double R[2], Qv[2], Qd[2];
        int n = 0;
        for (int i = 0; i < 6; i++) {
          int k = (512 * i + j) / 3;
          int pos = (512 * i + j) % 3;
          if (pos == 2) {
            zz += hiA[k];
            q += hiB[k];
            Vhigh += pow(sqrt(mv + rs * rs * costvar[k]) +
                             sqrt(rs * rs * 224 * 22) / 16,
                         2) /
                     256;
            Rhigh +=
                (rs * 7.5 * 114 + abs(mbar[k]) + .006 + rs * 7.5 * 114 / 16) /
                16;
          }
          if (pos == 0)
            zz += lowcv[k];
          if (pos == 1) {
            zz += midcv[k];
            q += mbar[k];
            Qd[n] = directional[k];
            Qv[n] = mv + rs * rs * costvar[k];
            R[n++] = .625 * 7.5 * 114 + abs(mbar[k]) + .006;
          }
        }
        assert(n == 2);
        Ray += t0 * norm(zz);
        centered += t0 * norm(zz - (4 + 1.05 + 4 * rs + .53 * 272 / 512) * M0);
        linear += t0 * norm(q);
        double A = R[0], B = R[1], l = abs(q) + .013, U = 2 * s * l * A,
               V = 2 * s * l * B, UA = s * A * A, VB = s * B * B,
               Z = 2 * s * A * B;
        double p = Qv[0] / A / A, r = Qv[1] / B / B;
        auto D = [&](double z) {
          double t = U * z, w = V * z, a = UA * z, b = VB * z, c = Z * z;
          double u = exp(t + a), v = exp(w + b);
          double diff =
              max(0., Qv[0] - Qd[0]) / A / A * exp(a) * (exp(t) - 1 - t) +
              max(0., Qv[1] - Qd[1]) / B / B * exp(b) * (exp(w) - 1 - w);
          return 1 - diff + p * (u - 1 - t) + r * (v - 1 - w) +
                 p * r *
                     (u * v * exp(c) - u * (1 + w + c) - v * (1 + t + c) + 1 +
                      t + w + t * w + c);
        };
        double bb = l + sqrt((Qv[0] + Qv[1]) * D(2));
        double cc = 1 + 2 * s * (A + B) * (A + B);
        double th = .24, nu = tt0 / d / hh;
        double x0 = 2 * nu * cc * sigma / (th * th);
        assert(x0 < 1);
        double a0 = th * (-log(1 - x0) +
                          2 * nu * nu * bb * bb * sigma / (th * th) / (1 - x0));
        double m0 = 2 * nu * bb / (1 - th), m1 = nu * cc / pow(1 - th, 2);
        double a1 = (1 - th) * Vhigh *
                    (exp(m0 * Rhigh + m1 * Rhigh * Rhigh) - 1 - m0 * Rhigh) /
                    (Rhigh * Rhigh);
        price += alpha * (tt0 / d * l * l - loww * log(d) + h * log(D(1)) +
                          hh * (a0 + a1));
        mp += hh * (a0 + a1);
      }
      printf(
          "%s %d %.7f %.7f %.7f %.7f %.7f %.7f %.7f %.7f %.9f %.9f %.9f %.9f",
          path.substr(path.rfind('/') + 1).c_str(), step, Ray, price - 3 * gain,
          sigma, linear - 3 * gain, mp, reserve, gain,
          price - Ray + reserve - 3 * gain, digitProjection(w), opening,
          support, centered);
      for (int i = 0; i < 3; i++)
        printf(" %.10f %.1f", l[i], d[i]);
      puts("");
      fflush(stdout);
    }
  }
}
